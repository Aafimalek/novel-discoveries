"""Copy the HypoDD inputs and outputs that the verifier needs from runs/ into data/ (deterministic gzip)."""
import gzip, os, shutil

HERE = os.path.dirname(os.path.abspath(__file__))
os.chdir(HERE)
RUNS = [("main", "main"), ("model2", "model2"), ("model3", "model3"),
        ("synthetic_NP_NE", "synthetic_NP_NE"), ("synthetic_NP_S", "synthetic_NP_S"),
        ("synthetic_modelerror_NP_NE", "synthetic_modelerror_NP_NE"),
        ("synthetic_modelerror_NP_S", "synthetic_modelerror_NP_S"),
        ("synthetic_realnoise_NP_NE", "synthetic_realnoise_NP_NE"), ("synthetic_realnoise_NP_S", "synthetic_realnoise_NP_S"),
        ("extra_ms_noS", "mainshock_no_S")] + [(f"dampscan_{d}", f"damping_{d}") for d in (20, 40, 70, 100, 150, 300)]        + [(f"converge_{d}", f"converge_{d}") for d in (150, 300)]


def gz(src, dst):
    with open(src, "rb") as f, open(dst, "wb") as out:
        with gzip.GzipFile(fileobj=out, mode="wb", mtime=0, filename="") as g:
            g.write(f.read())


def main():
    os.makedirs("data/hypodd/base", exist_ok=True)
    gz("runs/base/dt.ct", "data/dt.ct.gz")
    gz("runs/base/dt.cc", "data/dt.cc.gz")
    for f in ("event.sel", "station.dat", "ph2dt.inp"):
        shutil.copy(os.path.join("runs/base", f), os.path.join("data/hypodd/base", f))
    gz("runs/base/phase.pha", "data/hypodd/base/phase.pha.gz")
    for src, dst in RUNS:
        d = os.path.join("data/hypodd", dst)
        os.makedirs(d, exist_ok=True)
        for f in ("hypoDD.inp", "hypoDD.reloc"):
            shutil.copy(os.path.join("runs", src, f), os.path.join(d, f))
    print("collected")


if __name__ == "__main__":
    main()
