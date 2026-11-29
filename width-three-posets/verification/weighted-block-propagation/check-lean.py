#!/usr/bin/env python3
"""Fresh-directory build and axiom audit of the block-propagation modules.

Usage (one Lean process at a time, memory capped):

    python3 check-lean.py NEW_BUILD_DIR --lean LEAN_BIN --lean-path BASE_LEAN_PATH \
        --mathlib MATHLIB_CHECKOUT [--memory 2450]

BASE_LEAN_PATH must contain the compiled Mathlib (commit
fc4f59e577feb1a4956671bc04ac18aaaf8cd842) with its dependencies and the Lean
4.36.0 core library, joined with the platform path separator. All sources are
staged with LF line endings and checked against the SHA-256 digests below.
"""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
VER = HERE.parent
ARCHIVE = (VER / "joint-rank-pooling/lean-comparison-frequencies/width-joint-exact-replay.tar.gz",
           "386313742f81e2d0118a25666f19bc419d9499129cec3b4d0a3fcac74398a53e")
COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
PREREQS = ("BranchSwap", "BranchOrder", "MultiRankStep", "JointCapDraft", "AntitonePrefixDraft")
SOURCES = (
    (VER / "joint-rank-pooling/lean-comparison-frequencies/JointBranchOrderDraft.lean",
     "0a1300ece85a5fe92737f813eb5e73718ca5f14c2e3c582a15dec0566a0c6b23", False),
    (VER / "weighted-low-anchors/WeightedClipping.lean",
     "9ce5b967ab0d6e68ce3311fab1765311b3c828ab65c61069bb8c233a925a7dbd", True),
    (VER / "weighted-low-anchors/WeightedAntitone.lean",
     "7ec0e2047e17e8ac3396aec234282fbda1bf84018cf3d13053504d08d651f29e", True),
    (VER / "weighted-low-anchors/WeightedGap.lean",
     "19e4885541d739c91ea667925f11a9a339b85e93d8ee3c919bf99b8036f286ae", True),
    (VER / "weighted-low-anchors/WeightedBranchGap.lean",
     "43e0ce1706fd1b298fcfea9e8c5a093a2403a5c2d036a7a993d58529aa24e7d4", True),
    (VER / "weighted-low-anchors/WeightedAnchorRanks.lean",
     "f9a2d644d7181b85ffd42e24bac8b10ab99e1e2b305eed2a79e9420bbf0d1662", True),
    (HERE / "GateBounds.lean", "6f23f420d40612d8b5c283d306a4a15cc759666545af29de4d4523f69f7bd6d9", True),
    (HERE / "CutPropagation.lean", "6bd8f89f9edd4f4cfafddd61d5b7f4d37a231c71dbcbbf9897722715c97072c3", True),
    (HERE / "TwoRailPropagation.lean", "94aa8005191e3914e6e40156139b416f9e745d0ba76a9bbff1a69b1f46e091aa", True),
    (HERE / "ScalarBlock.lean", "cffc48151d206ecee19c09c135c9efe9219997c722a502a24f3bbceb5de5e559", True),
    (HERE / "OrdinalBlocks.lean", "d835a8589febcccec259397cd1bbf3776e01f76e077e39153b207d51320fe0a0", True),
    (HERE / "IsolatedHalf.lean", "0377d65bc803125803bb9aa9019f8bba006f549aabb8888cf1b730935a025669", True),
    (HERE / "WrittenBlockExample.lean", "971b94145efedc09632a7c82682f8f4445481770c3e7d2c2f67ce48e7f83fdce", True),
    (HERE / "WholeBranchExample.lean", "983a084bedd5d1414689bc6a2e2e60bd417dce4d9bce3ad897c1a5eab5cb431c", True),
)
NEW = {"GateBounds", "CutPropagation", "TwoRailPropagation", "ScalarBlock", "OrdinalBlocks",
       "IsolatedHalf", "WholeBranchExample", "WrittenBlockExample"}
THEOREMS = {
    "BlockPropagation.branchPosition_le_gate",
    "BlockPropagation.branchPosition_le_earlierGate",
    "BlockPropagation.anchorSum_ge",
    "BlockPropagation.weightedHeads_of_gates",
    "BlockPropagation.comparisonCount_mono",
    "BlockPropagation.ranking_card_le_final_cut",
    "BlockPropagation.single_certificate_false",
    "BlockPropagation.weighted_certificate_false",
    "BlockPropagation.exists_balanced_of_cut_certificates",
    "BlockPropagation.filter_eq_take_of_down",
    "BlockPropagation.branchIdeal_eq_railCut",
    "BlockPropagation.exists_balanced_of_rail_certificates",
    "BlockPropagation.weighted_budget_of_max",
    "BlockPropagation.cutCertificate_of_scalar",
    "BlockPropagation.earlierGate_eq_insert",
    "BlockPropagation.card_pooledUpper_eq",
    "BlockPropagation.gateInc_eq_firstSucc",
    "BlockPropagation.exists_railCut_anchors",
    "BlockPropagation.railCut_certificate_of_scalar",
    "BlockPropagation.exists_balanced_of_rail_scalar",
    "BlockPropagation.levelAnchor_bound",
    "BlockPropagation.scalar_of_written",
    "BlockPropagation.exists_balanced_of_written_blocks",
    "BlockPropagation.half_of_isolated",
    "BlockPropagation.WholeBranch.table_valid",
    "BlockPropagation.WholeBranch.cut_certificates",
    "BlockPropagation.WholeBranch.wholeBranch_balanced",
    "BlockPropagation.WrittenExample.written_table",
    "BlockPropagation.WrittenExample.wholeBranch_balanced_written",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\bsorry\b|\badmit\b|^\s*axiom\b|native_decide|implemented_by|extern",
                       re.MULTILINE)


def stage(path, digest, build):
    source = path.read_bytes().replace(b"\r\n", b"\n")
    actual = sha256(source).hexdigest()
    if actual != digest:
        raise ValueError(f"unexpected SHA-256 {actual} for {path}")
    (build / path.name).write_bytes(source)
    print(f"{actual}  {path.name}", flush=True)
    return source.decode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fresh_directory", type=Path)
    parser.add_argument("--lean", default=os.environ.get("LEAN_BIN", "lean"))
    parser.add_argument("--lean-path", default=os.environ.get("LEAN_PATH"))
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--memory", type=int, default=2450)
    args = parser.parse_args()
    if not args.lean_path:
        raise SystemExit("provide --lean-path or LEAN_PATH")
    rev = subprocess.check_output(["git", "-c", f"safe.directory={args.mathlib.resolve().as_posix()}",
                                   "-C", str(args.mathlib), "rev-parse", "HEAD"], text=True).strip()
    if rev != MATHLIB:
        raise ValueError(f"Mathlib checkout at {rev}")
    version = subprocess.check_output([args.lean, "--version"], text=True)
    if f"commit {COMMIT}," not in version:
        raise ValueError(version)
    print(version.strip())
    print(f"Mathlib {MATHLIB}", flush=True)
    build = args.fresh_directory.resolve()
    build.mkdir(parents=True)
    archive, digest = ARCHIVE
    if sha256(archive.read_bytes()).hexdigest() != digest:
        raise ValueError("unexpected archive digest")
    with tarfile.open(archive) as tar:
        tar.extractall(build, filter="data")
    print(f"{digest}  {archive.name}", flush=True)
    env = {**os.environ,
           "LEAN_PATH": os.pathsep.join([str(build), str(build / "prereqs"), args.lean_path])}

    def compile_module(directory, module, strict):
        command = [args.lean, "-j1", f"-M{args.memory}"]
        if strict:
            command.append("-DwarningAsError=true")
        command += ["-o", f"{module}.olean", f"{module}.lean"]
        print("$ " + " ".join(command[:1] + command[1:]), f"(in {directory.name})", flush=True)
        result = subprocess.run(command, cwd=directory, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        return result.stdout

    for module in PREREQS:
        compile_module(build / "prereqs", module, False)
    compile_module(build, "ConditionalBinListDraft", False)
    audited = set()
    for path, digest, strict in SOURCES:
        text = stage(path, digest, build)
        if path.stem in NEW and FORBIDDEN.search(text):
            raise ValueError(f"forbidden token in {path.name}")
        output = compile_module(build, path.stem, strict)
        flat = re.sub(r"\s+", " ", output)
        for name, axioms in re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", flat):
            found = {a.strip() for a in axioms.split(",") if a.strip()}
            if not found <= ALLOWED:
                raise ValueError(f"{name} uses {found}")
            if path.stem in NEW:
                audited.add(name.removeprefix("WidthThree."))
    if audited != THEOREMS:
        raise ValueError(f"audited {sorted(audited)}")
    print(f"Clean build exit 0. All {len(THEOREMS)} block-propagation axiom audits passed "
          "(only propext, Classical.choice, Quot.sound).")


if __name__ == "__main__":
    main()
