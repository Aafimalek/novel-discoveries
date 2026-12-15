"""Create small, reproducible TESS moment tables from the two SPOC target pixel files."""

import hashlib
import sys
from pathlib import Path
from urllib.request import urlretrieve

import numpy as np
from astropy.io import fits
from astropy.wcs import WCS

FILES = {
    6: "tess2018349182500-s0006-0000000388905209-0126-s_tp.fits",
    32: "tess2020324010417-s0032-0000000388905209-0200-s_tp.fits",
}
URL = "https://mast.stsci.edu/api/v0.1/Download/file?uri=mast:TESS/product/"


def summarize(path):
    with fits.open(path) as h:
        z = h[1].data
        m = (
            (z["QUALITY"] == 0)
            & np.isfinite(z["POS_CORR1"] + z["POS_CORR2"] + z["TIME"])
            & np.all(np.isfinite(z["FLUX"]), axis=(1, 2))
        )
        f = z["FLUX"][m].astype(float)
        bg = np.nanmedian(z["FLUX_BKG"][m], axis=(1, 2))
        w = WCS(h[2].header)
        coords = w.all_world2pix([[83.789926, -7.424122], [83.791591, -7.423538]], 0)
        yy, xx = np.indices(f.shape[1:])
        out = {
            "ab": coords,
            "time": z["TIME"][m],
            "dx": z["POS_CORR1"][m],
            "dy": z["POS_CORR2"][m],
            "background": bg,
        }
        for n in (2, 3):
            sl = (abs(xx - 5) <= n) & (abs(yy - 5) <= n)
            basis = np.stack([np.ones_like(xx), xx, yy])[:, sl]
            out[f"mom{n}"] = f[:, sl] @ basis.T
            out[f"ref{n}"] = basis @ np.median(f, axis=0)[sl]
        return out


if __name__ == "__main__":
    cache = Path(sys.argv[1])
    cache.mkdir(exist_ok=True, parents=True)
    for sector, name in FILES.items():
        path = cache / name
        if not path.is_file():
            urlretrieve(URL + name, path)
        print(hashlib.sha256(path.read_bytes()).hexdigest(), name)
        source = summarize(path)
        target = Path(f"data/moments{sector}.npz")
        if "--build" in sys.argv:
            np.savez_compressed(target, **source)
        with np.load(target, allow_pickle=False) as kept:
            for key, v in source.items():
                np.testing.assert_allclose(kept[key], v, atol=1e-8, rtol=1e-9)
        print(f"PASS: sector {sector} pixel moments")
