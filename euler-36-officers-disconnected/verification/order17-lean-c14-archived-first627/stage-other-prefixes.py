#!/usr/bin/env python3
"""Select the first 128 additions and all intervening deletions for C15–C17."""

import argparse
import hashlib
from pathlib import Path
import shutil


PINS = {
    15: ("dcff99c040007aa78519e581b7f147b7b81eb5da81129a1fdede015df012a7ed",
         "ac26ff9f2c8b59bc284785c563bbd020e451d2108960f5d1b14eef2a5b9551df"),
    16: ("95bba31d8aa4669a480d4fa7c152b2378964123c90667014608b43df323b8ecf",
         "ded84b8c38f8fc878d5b5d0a66afb81424046311232ac93f88a366529e8febb9"),
    17: ("4ba2a1c35f8a34a0a2d6669ea429ebb0bec6c735d113aca7a96213e476010e08",
         "75ab2b0215d9fa03897d6afe2f14009663542b4887e7201d46c8faa9d1d06cc5"),
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def lrat_prefix(path, expected, count):
    digest = hashlib.sha256()
    prefix = bytearray()
    additions = 0
    endpoint = None
    with path.open("rb") as rows:
        for row in rows:
            digest.update(row)
            if endpoint is None:
                prefix.extend(row)
                fields = row.split()
                if fields[1] != b"d":
                    additions += 1
                    if additions == count:
                        endpoint = int(fields[0])
    if digest.hexdigest() != expected or endpoint is None:
        raise SystemExit(f"unexpected pure RUP trace {path}")
    return endpoint, bytes(prefix)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", type=Path)
    parser.add_argument("rup", type=Path)
    parser.add_argument("output", type=Path, help="directory that does not yet exist")
    parser.add_argument("--next-case", type=int, choices=PINS, help="also stage additions 129–256")
    args = parser.parse_args()
    out = args.output
    out.mkdir()
    shutil.copyfile(Path(__file__).with_name("RupThroughDriver.lean"), out / "RupThroughDriver.lean")
    for case, (core_pin, trace_pin) in PINS.items():
        core = (args.cases / f"c{case}.core.cnf").read_bytes()
        if sha(core) != core_pin:
            raise SystemExit(f"unexpected C{case} core")
        trace = args.rup / f"c{case}.lrat"
        endpoint, prefix = lrat_prefix(trace, trace_pin, 128)
        (out / f"c{case}.cnf").write_bytes(core)
        (out / f"c{case}.128.lrat").write_bytes(prefix)
        source = f"""import RupThroughDriver

namespace Euler.Batch.C{case}

rup_through first128 {endpoint} (include_str "c{case}.cnf") (include_str "c{case}.128.lrat")

#print axioms Euler.Batch.C{case}.first128

end Euler.Batch.C{case}
"""
        (out / f"C{case}First128.lean").write_text(source, encoding="utf-8", newline="\n")
        print(f"C{case} core {core_pin}, complete LRAT {trace_pin}")
        print(f"C{case} first 128 additions through {endpoint}, prefix SHA-256 {sha(prefix)}")
        if case == args.next_case:
            end, second = lrat_prefix(trace, trace_pin, 256)
            shutil.copyfile(Path(__file__).with_name("RupContinueDriver.lean"), out / "RupContinueDriver.lean")
            (out / f"c{case}.256.lrat").write_bytes(second)
            source = f"""import RupContinueDriver
import C{case}First128

namespace Euler.Batch.C{case}

rup_continue through256 Euler.Batch.C{case}.first128 {endpoint} {endpoint} {end}
  (include_str "c{case}.cnf") (include_str "c{case}.256.lrat")

#print axioms Euler.Batch.C{case}.through256

end Euler.Batch.C{case}
"""
            (out / f"C{case}Next128.lean").write_text(source, encoding="utf-8", newline="\n")
            print(f"C{case} next 128 additions through {end}, prefix SHA-256 {sha(second)}")


if __name__ == "__main__":
    main()
