"""Hash-checked replay. Arguments are a cache directory and optionally --spectra."""
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from catalog import CADC, CHIME, NRT, load, sha, spectral_sample

HERE = Path(__file__).resolve().parent


def acquire(root, hashes, name, url):
    path = root / name
    if not path.exists():
        temp = path.with_suffix(".part")
        subprocess.run(["curl", "-fsSL", "--retry", "3", "--max-time", "300",
                        "-o", str(temp), url], check=True)
        if sha(temp) != hashes[name]:
            raise ValueError(f"Unexpected download for {name}")
        temp.replace(path)
    if sha(path) != hashes[name]:
        raise ValueError(f"Cached input changed: {path}")


def main(cache, spectra):
    cache.mkdir(parents=True, exist_ok=True)
    hashes = {line.split()[1]: line.split()[0] for line in
              (HERE / "inputs.sha256").read_text().splitlines()}
    acquire(cache, hashes, "cat.csv", CHIME)
    acquire(cache, hashes, "nrt.csv", NRT)
    subprocess.run([sys.executable, str(HERE / "verify.py"), str(cache)], check=True)
    with TemporaryDirectory() as tmp:
        tasks = [("catalog.py", "events.csv")]
        if spectra:
            for p in spectral_sample(load(cache / "cat.csv")):
                acquire(cache, hashes, p.event + ".h5", CADC + p.event + "_stokesi_dynamic_spectrum.h5")
            tasks.append(("spectra.py", "spectra.csv"))
        for code, table in tasks:
            subprocess.run([sys.executable, str(HERE / code), str(cache), tmp], check=True)
            if (Path(tmp) / table).read_bytes() != (HERE / "results" / table).read_bytes():
                raise ValueError(f"Result mismatch: {table}")
            print(f"PASS: {table} reproduced byte for byte", flush=True)
        from chart import render
        if render(Path(tmp) / "events.csv").encode() != (HERE / "rates.svg").read_bytes():
            raise ValueError("Chart mismatch")
        print("PASS: rates.svg reproduced byte for byte")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(), "--spectra" in sys.argv[2:])
