#!/usr/bin/env python3
"""Lay out the pinned C14 geometry source closure and independent member groups."""

import argparse
import hashlib
from pathlib import Path
import re
import shutil
import tarfile


IMPORT = re.compile(r"^import (\S+)\n", re.M)
RENAMED = {"if_pos": "ite_eq_left", "if_neg": "ite_eq_right",
           "dif_pos": "dite_eq_left", "dif_neg": "dite_eq_right"}
UNUSED = "    · have h' : C ≠ B := fun he => h (he.trans e)\n      simp [outerPatterns,e,h,h']"


def read(path):
    return path.read_text(encoding="utf-8")


def write(path, text):
    path.write_text(text, encoding="utf-8", newline="\n")


def scoped(source, name):
    return f"\nsection\n-- {name}\n{IMPORT.sub('', source)}\nend\n"


def geometry_dependencies(verification, prepared, output):
    repo = verification.parents[1]
    sources = {}
    for path in sorted((repo / "orthogonal-latin-square-gap" / "lean").glob("*.lean")):
        sources[path.stem] = read(path)
    for path in sorted(verification.rglob("*.lean")):
        sources.setdefault(path.stem, read(path))
    archive = verification / "order17-lean-batch1" / "euler-batch-checked.tar.gz"
    if hashlib.sha256(archive.read_bytes()).hexdigest() != "3d91f9a7115b9922ccd341e3b4a13f7d1ee39404eb7a1a1438ca779b016c3628":
        raise SystemExit("unexpected numbered semantics archive")
    with tarfile.open(archive) as packet:
        sources["EulerBatch.NumberedSemantics"] = packet.extractfile("EulerBatch/NumberedSemantics.lean").read().decode()
    sources["ArchiveCoreBlocks"] = read(prepared / "ArchiveCoreBlocks.lean")
    seen, external, order = set(), set(), []

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        if name not in sources:
            if name.split(".")[0] not in {"Init", "Lean", "Std", "Mathlib"}:
                raise SystemExit(f"missing source module {name}")
            external.add(name)
            return
        source = sources[name]
        if re.search(r"^module\b|include_str|include_bytes", source, re.M):
            raise SystemExit(f"{name} requires its own source root")
        for child in IMPORT.findall(source):
            visit(child)
        source = re.sub(r"\b(?:if_pos|if_neg|dif_pos|dif_neg)\b", lambda m: RENAMED[m[0]], source)
        source = source.replace(UNUSED, "    · simp [outerPatterns,e,h]")
        order.append((name, source))

    visit("EulerAllUsedConditionalRefutations")
    visit("ArchiveCoreBlocks")
    if len(order) != 50:
        raise SystemExit(f"expected 50 geometry dependencies, found {len(order)}")
    groups = []
    for start in range(0, len(order), 8):
        group = f"C14GeometryDeps{len(groups):02d}"
        imports = [groups[-1]] if groups else sorted(external)
        source = "".join(f"import {name}\n" for name in imports)
        source += "".join(scoped(text, name) for name, text in order[start:start + 8])
        write(output / f"{group}.lean", source)
        groups.append(group)
    return groups


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prepared", type=Path, help="split subdirectory from stage-geometry.py")
    parser.add_argument("output", type=Path, help="new build directory")
    parser.add_argument("--direct-core", action="store_true",
                        help="check the signed rows against C14DirectPrefix before terminal replay")
    args = parser.parse_args()
    prepared = args.prepared.resolve()
    output = args.output.resolve()
    output.mkdir()
    verification = Path(__file__).resolve().parents[1]
    order = geometry_dependencies(verification, prepared, output)
    shutil.copyfile(prepared / "C14SignedRows.lean", output / "C14SignedRows.lean")
    write(output / "C14Codes.lean", read(prepared / "C14Codes.lean").replace(
        "import ArchiveCoreBlocks", f"import {order[-1]}"))
    order += ["C14SignedRows", "C14Codes"]
    files = sorted(prepared.glob("C14CoreMembers*.lean"))
    if len(files) != 64:
        raise SystemExit("expected 64 prepared C14 membership shards")
    groups = []
    for start in range(0, len(files), 8):
        group = f"C14GeometryMembers{len(groups):02d}"
        source = "import C14SignedRows\nimport C14Codes\n"
        source += "".join(scoped(read(path), path.name) for path in files[start:start + 8])
        write(output / f"{group}.lean", source)
        groups.append(group)
    order += groups
    linked = read(prepared / "C14Linked.lean")
    membership, conclusion = linked.split("/-- The numbered formula", 1)
    imports = "import C14SignedRows\n" + "".join(f"import {name}\n" for name in groups)
    audit = "#print axioms LatinGap.PairEncoding.C14Linked.all_core_rows_local"
    write(output / "C14GeometryAllMembers.lean", imports + IMPORT.sub("", membership) + "\n"
          + audit + "\nend LatinGap.PairEncoding.C14Linked\n")
    raw = read(prepared / "C14RawFactored.lean")
    core_import = ""
    if args.direct_core:
        core_import, raw = raw.split("\n", 1)
        target = "Euler.Batch.C14Archive.coreUnsat.cnf"
        if not core_import.startswith("import ") or raw.count(target) != 2:
            raise SystemExit("expected the exact C14 archive core theorem")
        raw = "import C14DirectPrefix\n" + raw.replace(target, "Euler.C14.Production.ordered11673.cnf")
        raw = raw.replace("namespace Euler.C14RawFactored",
                          "set_option maxRecDepth 18000\nset_option maxHeartbeats 0\n\nnamespace Euler.C14RawFactored")
        core_import += "\n"
    conclusion = "import C14GeometryAllMembers\nimport C14RawFactored\n" + core_import + "\n" + """namespace LatinGap.PairEncoding.C14Linked
open Euler.C14RawFactored
set_option maxRecDepth 12000
set_option maxHeartbeats 0

""" + "/-- The numbered formula" + conclusion
    write(output / "C14Linked.lean", conclusion)
    write(output / "C14RawFactored.lean", raw)
    shutil.copyfile(prepared / "C14ImportAudit.lean", output / "C14ImportAudit.lean")
    order += ["C14GeometryAllMembers", "C14RawFactored", "C14Linked", "C14ImportAudit"]
    write(output / "build-order.txt", "".join(f"{name}.lean\n" for name in order))
    print(f"{len(order)} Lean build units staged")


if __name__ == "__main__":
    main()
