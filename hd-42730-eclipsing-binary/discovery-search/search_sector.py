"""Download TESS 2-min SPOC light curves of one sector, search for periodic dips (BLS) and
periodic variability (Lomb-Scargle), write one summary row per star, delete the FITS file.
usage: python3 search_sector.py tesscurl_sector_108_lc.sh START STOP out.csv
(needs toi.csv and ctoi.csv from ExoFOP-TESS in the working directory; see README.md here)
"""
import sys, os, re, subprocess, csv, time, warnings, traceback
import numpy as np
from concurrent.futures import ThreadPoolExecutor
from multiprocessing import Pool
from astropy.io import fits
from astropy.timeseries import BoxLeastSquares, LombScargle
warnings.filterwarnings("ignore")

script, start, stop, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
urls = re.findall(r"https://\S+", open(script).read())[start:stop]
os.makedirs("lc", exist_ok=True); os.makedirs("bin", exist_ok=True)
skip = set()
for f in ("toi.csv", "ctoi.csv"):
    for row in csv.DictReader(open(f)):
        try:
            skip.add(int(row["TIC ID"]))
        except Exception:
            pass


def tic_of(u):
    return int(re.search(r"-s\d{4}-(\d{16})-", u).group(1))


def fetch(u):
    fn = "lc/" + u.split("product/")[1]
    for _ in range(3):
        r = subprocess.run(["curl", "-sS", "-m", "120", "-L", "-o", fn, u], capture_output=True)
        if r.returncode == 0 and os.path.exists(fn) and os.path.getsize(fn) > 100000:
            return fn
        time.sleep(2)
    return None


def running_median(t, f, w):
    out = np.empty_like(f)
    j0 = j1 = 0
    n = len(t)
    for i in range(n):
        while t[j0] < t[i] - w / 2: j0 += 1
        while j1 < n and t[j1] <= t[i] + w / 2: j1 += 1
        out[i] = np.median(f[j0:j1])
    return out


def bin_lc(t, f, dt):
    k = np.floor((t - t[0]) / dt).astype(int)
    cnt = np.bincount(k)
    s = np.bincount(k, f)
    tt = np.bincount(k, t)
    ok = cnt > 2
    return tt[ok] / cnt[ok], s[ok] / cnt[ok]


def analyse(fn):
    h = fits.open(fn)
    hd = h[0].header
    d = h[1].data
    tic = int(hd["TICID"])
    row = dict(tic=tic, tmag=hd.get("TESSMAG"), teff=hd.get("TEFF"), rad=hd.get("RADIUS"),
               ra=hd.get("RA_OBJ"), dec=hd.get("DEC_OBJ"), crowd=h[1].header.get("CROWDSAP"))
    q = (d["QUALITY"] == 0) & np.isfinite(d["PDCSAP_FLUX"]) & np.isfinite(d["TIME"])
    t = np.array(d["TIME"][q], float); f = np.array(d["PDCSAP_FLUX"][q], float)
    h.close()
    if len(t) < 2000:
        return None
    f /= np.nanmedian(f)
    # variability: Lomb-Scargle on raw normalized flux (binned 10 min)
    tb, fb = bin_lc(t, f, 10 / 1440)
    ls = LombScargle(tb, fb)
    fr, pw = ls.autopower(minimum_frequency=1 / 13, maximum_frequency=48, samples_per_peak=5)
    k = np.argmax(pw)
    row.update(ls_per=1 / fr[k], ls_pow=pw[k], rms=np.std(fb), p2p=np.percentile(fb, 99) - np.percentile(fb, 1))
    # transit search: detrend with 1-day running median (on 10-min bins), BLS
    trend = running_median(tb, fb, 1.0)
    r = fb / trend
    mad = np.median(np.abs(r - np.median(r))) * 1.4826
    keep = r < 1 + 4 * mad
    tb2, r2 = tb[keep], r[keep]
    bls = BoxLeastSquares(tb2, r2, dy=np.full(len(r2), mad))
    periods = np.exp(np.linspace(np.log(0.4), np.log(13.5), 6000))
    res = bls.power(periods, [0.04, 0.08, 0.12, 0.2], objective="snr")
    j = np.argmax(res.power)
    P, t0, dur, dep = res.period[j], res.transit_time[j], res.duration[j], res.depth[j]
    sde = (res.power[j] - np.mean(res.power)) / np.std(res.power)
    st = bls.compute_stats(P, dur, t0)
    odd, even = st["depth_odd"][0], st["depth_even"][0]
    sec = st["depth_phased"][0]
    ntr = int(np.sum(st["per_transit_count"] > 0))
    row.update(bls_per=P, bls_t0=t0, bls_dur=dur, bls_depth=dep, bls_snr=res.depth_snr[j], bls_sde=sde,
               depth_odd=odd, depth_even=even, depth_half=sec, ntr=ntr, mad=mad)
    # single-event search on a 2-day running-median detrend
    trend2 = running_median(tb, fb, 2.0)
    r3 = fb / trend2
    sig = np.median(np.abs(r3 - np.median(r3))) * 1.4826
    best = (0, 0, 0, 0); bestpos = 0
    dt = 10 / 1440
    for w in (0.08, 0.15, 0.25, 0.4):
        nw = int(round(w / dt))
        for i0 in range(0, len(tb) - nw, 2):
            seg_t = tb[i0:i0 + nw]
            if seg_t[-1] - seg_t[0] > 1.3 * w:   # gap inside window
                continue
            mval = np.mean(r3[i0:i0 + nw])
            snr = (1 - mval) / (sig / np.sqrt(nw))
            if snr > best[0]:
                best = (snr, seg_t.mean(), w, 1 - mval)
            if -snr > bestpos:
                bestpos = -snr
    row.update(se_snr=best[0], se_time=best[1], se_dur=best[2], se_depth=best[3], se_possnr=bestpos, se_sig=sig)
    np.savez_compressed(f"bin/{tic}.npz", t=tb.astype(np.float64), f=fb.astype(np.float32))
    return row


def work(u):
    fn = fetch(u)
    if fn is None:
        return None
    try:
        return analyse(fn)
    except Exception:
        return None
    finally:
        try:
            os.remove(fn)
        except Exception:
            pass


if __name__ == "__main__":
    urls = [u for u in urls if tic_of(u) not in skip]
    print(len(urls), "non-TOI targets", flush=True)
    t0 = time.time()
    first = not os.path.exists(out)
    with open(out, "a", newline="") as fo, Pool(2) as pool:
        w = None
        for i, row in enumerate(pool.imap_unordered(work, urls, chunksize=4)):
            if row:
                if w is None:
                    w = csv.DictWriter(fo, fieldnames=list(row.keys()))
                    if first:
                        w.writeheader()
                w.writerow(row); fo.flush()
            if i % 200 == 0:
                print(i, f"{time.time()-t0:.0f}s", flush=True)
