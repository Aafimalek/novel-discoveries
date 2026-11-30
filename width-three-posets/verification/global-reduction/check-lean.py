#!/usr/bin/env python3
"""Fresh-directory build and axiom audit of the global-reduction Lean modules.

Usage (one Lean process at a time, memory capped):

    python3 check-lean.py NEW_BUILD_DIR --lean LEAN_BIN --lean-path BASE_LEAN_PATH \
        --mathlib MATHLIB_CHECKOUT [--memory 2450]

Prerequisites (archive, digests, toolchain pins) are taken verbatim from
../weighted-block-propagation/check-lean.py; only the modules up to
CutPropagation are built, then GlobalReduction, DualReduction, ForkCuts,
LinearExtensionCount and Counterexample10 with -DwarningAsError=true.
"""
import argparse
from hashlib import sha256
import importlib.util
import os
from pathlib import Path
import re
import subprocess
import tarfile
import time

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    "wbp_check", HERE.parent / "weighted-block-propagation" / "check-lean.py")
wbp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(wbp)

NEEDED = ("JointBranchOrderDraft", "WeightedClipping", "WeightedAntitone", "WeightedGap",
          "WeightedBranchGap", "WeightedAnchorRanks", "GateBounds", "CutPropagation")
SOURCES = tuple(s for s in wbp.SOURCES if s[0].stem in NEEDED) + (
    (HERE / "GlobalReduction.lean",
     "12a9a54b546d56fc6463aa1386eb48d6a7ce3562ff9cb57ee6704a2b029288cb", True),
    (HERE / "DualReduction.lean",
     "16163879dc02357effb1022d67369988ef05bf3c914f7a6b7a67e4bade330a8a", True),
    (HERE / "ForkCuts.lean",
     "3bfb5fc40f26d9782fe938a113a6a2ccfa71623a1509e4ab2c2692af63ce4989", True),
    (HERE / "LinearExtensionCount.lean",
     "b5462f4fb8767be07a6e1a22beeeb52a7de3273fbb9676fbab5429d2da805874", True),
    (HERE / "Counterexample10.lean",
     "b7a72d15024a9a3265552f2e4e54ae39269803d8a3334680a355ac7bd9fcd90f", True),)
NEW = {"GlobalReduction", "DualReduction", "ForkCuts", "LinearExtensionCount", "Counterexample10"}
THEOREMS = {
    "BlockPropagation.exists_downset_twins",
    "BlockPropagation.branch_incomparable",
    "BlockPropagation.exists_branch_top",
    "BlockPropagation.branch_maxima_of_width_three",
    "BlockPropagation.comparisonCount_add_le",
    "BlockPropagation.exists_good_pair_half",
    "BlockPropagation.exists_balanced_of_cut_certificates_weak",
    "BlockPropagation.exists_balanced_of_width_three",
    "BlockPropagation.singleCertificate_of_chain_branch",
    "BlockPropagation.exists_balanced_of_chain_branch",
    "BlockPropagation.false_of_four_antichain",
    "BlockPropagation.branch_chain_or_branch_chain",
    "BlockPropagation.twin_balanced_or_low",
    "BlockPropagation.hasBalancedPair_of_certifiedGoodPair",
    "BlockPropagation.widthThreeConjecture_of_reduction",
    "BlockPropagation.reductionOrBalanced_iff",
    "BlockPropagation.finset_maxima_of_width_three",
    "BlockPropagation.singleCertificate_of_least_outside",
    "BlockPropagation.certificates_of_fork_certificates",
    "BlockPropagation.exists_balanced_of_fork_certificates",
    "BlockPropagation.not_cutCertificate_bottom_fork",
    "BlockPropagation.certifiedGoodPair_iff_fork",
    "BlockPropagation.no_bottom_fork_of_certifiedGoodPair",
    "BlockPropagation.Counterexample.width",
    "BlockPropagation.Counterexample.notChain",
    "BlockPropagation.Counterexample.good_split",
    "BlockPropagation.Counterexample.no_certifiedGoodPair",
    "BlockPropagation.Counterexample.not_globalCertificateReduction_of_high",
    "BlockPropagation.widthAtMostThree_dual",
    "BlockPropagation.notChain_dual",
    "BlockPropagation.natCard_ranking_dual",
    "BlockPropagation.jointComparisonCount_dual",
    "BlockPropagation.hasBalancedPair_of_dual",
    "BlockPropagation.dualReduction_of_reduction",
    "BlockPropagation.widthThreeConjecture_of_dualReduction",
    "BlockPropagation.card_pooledUpper_eq",
    "BlockPropagation.outsideGate_le_of_singleCertificate",
    "BlockPropagation.singleCertificate_of_outsideGate_le",
    "BlockPropagation.singleCertificate_iff_of_top",
    "BlockPropagation.two_le_outsideGate_of_fork",
    "BlockPropagation.card_earlierGate_eq",
    "BlockPropagation.outside_of_weightedCertificate",
    "BlockPropagation.weightedCertificate_of_top",
    "BlockPropagation.cutCertificate_iff_of_top",
    "LinearExtensionCount.mem_exts",
    "LinearExtensionCount.nodup_exts",
    "LinearExtensionCount.natCard_mem",
    "LinearExtensionCount.toRanking_bijective",
    "LinearExtensionCount.natCard_ranking",
    "LinearExtensionCount.jointComparisonCount_eq",
    "BlockPropagation.Counterexample.exts_length",
    "BlockPropagation.Counterexample.t_eq",
    "BlockPropagation.Counterexample.listed_counts",
    "BlockPropagation.Counterexample.jcc_eq",
    "BlockPropagation.Counterexample.high_counts",
    "BlockPropagation.Counterexample.high",
    "BlockPropagation.Counterexample.not_globalCertificateReduction",
    "BlockPropagation.Counterexample.hasBalancedPair",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fresh_directory", type=Path)
    parser.add_argument("--lean", default=os.environ.get("LEAN_BIN", "lean"))
    parser.add_argument("--lean-path", default=os.environ.get("LEAN_PATH"))
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--memory", type=int, default=2450)
    parser.add_argument("--only-new", action="store_true",
                        help="reuse an existing build directory; rebuild the new modules only")
    parser.add_argument("--min-windows-free-kb", type=int,
                        help="wait before each Lean process for this amount of free host RAM")
    args = parser.parse_args()
    if args.min_windows_free_kb is not None and (os.name != "nt" or args.min_windows_free_kb < 1):
        parser.error("--min-windows-free-kb requires Windows and a positive threshold")

    def memory_gate():
        if args.min_windows_free_kb is None:
            return
        command = ["powershell.exe", "-NoProfile", "-NonInteractive", "-Command",
                   "(Get-CimInstance Win32_OperatingSystem).FreePhysicalMemory"]
        while True:
            free = int(subprocess.check_output(command, text=True).strip())
            if free >= args.min_windows_free_kb:
                return
            print(f"Free host RAM {free} KB; waiting for {args.min_windows_free_kb} KB", flush=True)
            time.sleep(60)
    if not args.lean_path:
        raise SystemExit("provide --lean-path or LEAN_PATH")
    rev = subprocess.check_output(["git", "-c", f"safe.directory={args.mathlib.resolve().as_posix()}",
                                   "-C", str(args.mathlib), "rev-parse", "HEAD"], text=True).strip()
    if rev != wbp.MATHLIB:
        raise ValueError(f"Mathlib checkout at {rev}")
    memory_gate()
    version = subprocess.check_output([args.lean, "--version"], text=True)
    if f"commit {wbp.COMMIT}," not in version:
        raise ValueError(version)
    print(version.strip())
    print(f"Mathlib {wbp.MATHLIB}", flush=True)
    build = args.fresh_directory.resolve()
    if not args.only_new:
        build.mkdir(parents=True)
        archive, digest = wbp.ARCHIVE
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
        print("$ " + " ".join(command), f"(in {directory.name})", flush=True)
        memory_gate()
        result = subprocess.run(command, cwd=directory, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        return result.stdout

    if not args.only_new:
        for module in wbp.PREREQS:
            compile_module(build / "prereqs", module, False)
        compile_module(build, "ConditionalBinListDraft", False)
    audited = set()
    for path, digest, strict in SOURCES:
        if args.only_new and path.stem not in NEW:
            continue
        source = path.read_bytes().replace(b"\r\n", b"\n")
        actual = sha256(source).hexdigest()
        if digest != "0" * 64 and actual != digest:
            raise ValueError(f"unexpected SHA-256 {actual} for {path}")
        (build / path.name).write_bytes(source)
        print(f"{actual}  {path.name}", flush=True)
        text = source.decode("utf-8")
        if path.stem in NEW and wbp.FORBIDDEN.search(text):
            raise ValueError(f"forbidden token in {path.name}")
        output = compile_module(build, path.stem, strict)
        flat = re.sub(r"\s+", " ", output)
        for name, axioms in re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]*)\]", flat):
            found = {a.strip() for a in axioms.split(",") if a.strip()}
            if not found <= wbp.ALLOWED:
                raise ValueError(f"{name} uses {found}")
            if path.stem in NEW:
                audited.add(name.removeprefix("WidthThree."))
        if path.stem in NEW:
            for name in re.findall(r"'([\w.]+)' does not depend on any axioms", flat):
                audited.add(name.removeprefix("WidthThree."))
    if audited != THEOREMS:
        raise ValueError(f"audited {sorted(audited)}")
    print(f"Clean build exit 0. All {len(THEOREMS)} global-reduction axiom audits passed "
          "(only propext, Classical.choice, Quot.sound).")


if __name__ == "__main__":
    main()
