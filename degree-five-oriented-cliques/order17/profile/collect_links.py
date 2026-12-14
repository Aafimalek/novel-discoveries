"""Fetch hashed Lean modules from the pinned clean CI builds for local assembly.

Only completed links are installed. A partial job can contribute its
already checked rows. The assembly still requires all 299 actual imports.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory
import time
import zipfile

REPO = "Aafimalek/novel-discoveries"
RUNS = {
    49227786303: ("retry", "68e0dead5f4ea57bb167068191ffe0df7908150e"),
    49184489013: ("retry", "5e009b48fa5b923ee4e993f04cd2310e4a736da8"),
    49132289983: ("retry", "fd2f5bf6fade82389fcaa88fffc3a542cf5681a6"),
    49121127055: ("retry", "39cabec4f4b6cb917fefff29f1ffcc3fbe99bed2"),
    49119517204: ("retry", "edfe7e1771bb1220cfa57933ff9a77745c8c21ce"),
    49116464175: ("retry", "c5deadeb9ff1ad1471bdca23fa8b7ee405d9a5be"),
    49115378112: ("retry", "c18166d201b3326220b9a8d0995f09202a6919b1"),
    49114493795: ("retry", "1581f5bd62b1f67f2a6472d5d5abad1e51c93250"),
    49111276018: ("units", "6e1ef36b40a32de7367136a4c7b4a8061176cff5"),
    49111766147: ("search", "dda34ccd04fa538be148ffae253f0d0389a8edee"),
    49112433585: ("archive", "87f0a1db9376f1d442fdbdecf7ca7915e88910ad"),
}
MODULE = re.compile(r"Order17(?:Link(\d+)(?:(?:Steps|Premises|Data)\d*)?|_"
                    r"(?:unitInput|inputProof)(\d+)_Block\d+)\.olean")
FINAL = re.compile(r"Order17Link(\d+)\.olean")


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def download(artifact, dest, chunk=64 * 1024 * 1024):
    """Keep completed byte ranges across interrupted multi-gigabyte transfers."""
    size = artifact["size_in_bytes"]
    path = dest / f".artifact-{int(artifact['id'])}.part"
    endpoint = f"repos/{REPO}/actions/artifacts/{artifact['id']}/zip"
    if path.is_symlink() or size <= 0 or chunk <= 0:
        raise ValueError("invalid download path or size")

    def read_range(start):
        stop = min(size, start + chunk)
        cmd = ["gh", "api", "-H", f"Range: bytes={start}-{stop-1}", endpoint]
        for attempt in range(4):
            try:
                data = subprocess.check_output(cmd, timeout=600)
                if len(data) != stop - start:
                    raise ValueError(f"unexpected byte count for {start}..{stop}")
                return data
            except (subprocess.CalledProcessError, subprocess.TimeoutExpired):
                if attempt == 3:
                    raise
                time.sleep(2 ** attempt)

    # Bound both concurrent requests and the amount buffered in memory.
    with path.open("ab") as out, ThreadPoolExecutor(max_workers=2) as pool:
        offset = out.tell()
        if offset > size:
            raise ValueError("oversized partial artifact")
        for start in range(offset, size, 2 * chunk):
            for data in pool.map(read_range, range(start, min(size, start + 2 * chunk), chunk)):
                out.write(data)
                out.flush()
            print("Downloaded", artifact["id"], out.tell(), "of", size, flush=True)
    if "sha256:" + sha(path) != artifact["digest"]:
        path.unlink()
        raise ValueError("download differs from GitHub artifact digest")
    return path


def fetch(artifact, tmp):
    archive = download(artifact, tmp.parent)
    with zipfile.ZipFile(archive) as bundle:
        if bundle.namelist() != ["modules.tar.zst"]:
            raise ValueError("unexpected artifact contents")
        packed = tmp / "modules.tar.zst"
        with bundle.open(packed.name) as source, packed.open("wb") as target:
            shutil.copyfileobj(source, target)
    return packed


def unpack(packed, tmp):
    names = subprocess.check_output(["tar", "-tf", packed], text=True).splitlines()
    if not all(name == "modules.sha256" or MODULE.fullmatch(name) for name in names):
        raise ValueError("unexpected module name")
    if len(names) != len(set(names)) or "modules.sha256" not in names:
        raise ValueError("missing manifest or duplicate path")
    subprocess.run(["tar", "-xf", packed, "-C", tmp], check=True)
    manifest = {}
    for line in (tmp / "modules.sha256").read_text().splitlines():
        digest, name = line.split("  ", 1)
        if not MODULE.fullmatch(name) or name in manifest:
            raise ValueError(f"invalid manifest entry {name}")
        path = tmp / name
        if path.is_symlink() or not path.is_file() or digest != sha(path):
            raise ValueError(f"bad module {name}")
        manifest[name] = digest
    if set(names) != set(manifest) | {"modules.sha256"}:
        raise ValueError("manifest mismatch")
    return manifest


def install(tmp, dest, manifest):
    indices = {int(m[1]) for name in manifest if (m := FINAL.fullmatch(name))}
    if not indices <= set(range(299)):
        raise ValueError("invalid ledger index")
    selected = {}
    for name in sorted(manifest, key=lambda n: bool(FINAL.fullmatch(n))):
        m = MODULE.fullmatch(name)
        if int(m[1] or m[2]) not in indices:
            continue
        target = dest / name
        if target.exists():
            if sha(target) != manifest[name]:
                raise ValueError(f"refusing to overwrite {name} with different contents")
        else:
            os.link(tmp / name, target)
        selected[name] = manifest[name]
    return sorted(indices), selected


def collect(dest):
    for run, (family, commit) in RUNS.items():
        path = f"repos/{REPO}/actions/runs/{run}/artifacts?per_page=100"
        listing = json.loads(subprocess.check_output(["gh", "api", path]))
        if listing["total_count"] != len(listing["artifacts"]):
            raise ValueError("unexpected extra artifact page")
        for item in listing["artifacts"]:
            workflow = item["workflow_run"]
            if (workflow["id"] != run or workflow["head_sha"] != commit or
                    not re.fullmatch(rf"order17-{family}-\d+", item["name"])):
                raise ValueError(f"unrecognized artifact {item['id']}")
            receipt = dest / f"{run}-{item['id']}.json"
            if receipt.exists():
                continue
            # The last nine archive jobs were also started on extra runners.
            # Use one complete proof per index, even if both builds finish.
            if run in (49112433585, 49227786303):
                index = int(item["name"].rsplit("-", 1)[1])
                if index in (224, 225, 226, 281, 287, 288, 289, 290, 296) and any(
                        index in json.loads(p.read_bytes())["indices"]
                        for p in dest.glob("*-*.json")):
                    continue
            if item["expired"]:
                raise ValueError(f"expired artifact {item['id']}")
            print("Checking", run, item["name"], item["size_in_bytes"], flush=True)
            with TemporaryDirectory(dir=dest) as tmp:
                root = Path(tmp)
                files = unpack(fetch(item, root), root)
                rows, installed = install(root, dest, files)
                report = {"run": run, "commit": commit, "id": item["id"],
                          "digest": item["digest"], "indices": rows, "modules": installed}
                stamp = root / "receipt.json"
                stamp.write_bytes((json.dumps(report, indent=2) + "\n").encode())
                stamp.replace(receipt)
                (dest / f".artifact-{int(item['id'])}.part").unlink()
                print("Installed", rows, flush=True)


def install_local(source, dest):
    """Check an independent local build before joining it to the hosted modules."""
    from audit_links import audit

    manifest = {p.name: sha(p) for p in source.glob("*.olean") if MODULE.fullmatch(p.name)}
    rows = {int(m[1]) for name in manifest if (m := FINAL.fullmatch(name))}
    audit(source, rows)
    indices, files = install(source, dest, manifest)
    report = {"indices": indices, "modules": files}
    payload = (json.dumps(report, sort_keys=True, indent=2) + "\n").encode()
    receipt = dest / ("local-" + hashlib.sha256(payload).hexdigest() + ".json")
    receipt.write_bytes(payload)


def verify(dest, receipts=None):
    rows = set()
    for receipt in (dest.glob("*-*.json") if receipts is None else receipts):
        payload = receipt.read_bytes()
        report = json.loads(payload)
        if receipt.name.startswith("local-"):
            if receipt.stem != "local-" + hashlib.sha256(payload).hexdigest():
                raise ValueError(f"changed local receipt {receipt}")
        elif RUNS[report["run"]][1] != report["commit"]:
            raise ValueError(f"unrecognized source of {receipt}")
        for name, digest in report["modules"].items():
            if not MODULE.fullmatch(name) or sha(dest / name) != digest:
                raise ValueError(f"module changed: {name}")
            if match := FINAL.fullmatch(name):
                rows.add(int(match[1]))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dest", type=Path, help="dedicated directory for these builds")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify-only", action="store_true")
    mode.add_argument("--add-local", type=Path,
                      help="import and audit a separate local replay using lake env")
    mode.add_argument("--watch", action="store_true", help="collect until the runs finish")
    args = parser.parse_args()
    dest = args.dest.resolve()
    dest.mkdir(exist_ok=True, parents=True)
    if args.add_local:
        install_local(args.add_local.resolve(), dest)
    elif not args.verify_only:
        while True:
            try:
                active = args.watch and any(
                    json.loads(subprocess.check_output(["gh", "api", f"repos/{REPO}/actions/runs/{r}"]))
                    ["status"] != "completed" for r in RUNS)
                collect(dest)
                print(f"Collected {len(list(dest.glob('Order17Link*.olean')))} link and support modules",
                      flush=True)
                if not active or all((dest / f"Order17Link{i}.olean").is_file() for i in range(299)):
                    break
            except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as exc:
                if not args.watch or exc.cmd[0] != "gh":
                    raise
                print("GitHub command failed, retrying", exc, flush=True)
            time.sleep(180)
    rows = verify(dest)
    print(f"Verified module hashes for {len(rows)} linked indices")
    missing = sorted(set(range(299)) - rows)
    if missing:
        raise SystemExit(f"Missing {len(missing)} indices: {missing}")


if __name__ == "__main__":
    main()
