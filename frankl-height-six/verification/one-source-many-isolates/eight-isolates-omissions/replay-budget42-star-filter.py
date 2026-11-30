"""Replay the original Node projection with its existing star deletion moved upstream."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path

parser = ArgumentParser(description=__doc__)
parser.add_argument("output", type=Path)
args = parser.parse_args()

source = Path(__file__).with_name("enumerate-forty.cjs").read_bytes()
digest = sha256(source.replace(b"\r\n", b"\n")).hexdigest()
print(f"{digest}  enumerate-forty.cjs (LF)")
assert digest == "b562e015a997c613e72e2eff6082ce5ae54bbfd8eb864f26f7cfc8a74630ae76"
program = source.decode().replace("\r\n", "\n")
substitutions = [
    (
        "const bitCount=n=>",
        "const starMasks=rank(2).map(q=>fours.reduce((z,f,i)=>"
        "(f&q)===q?z|bit[i]:z,0n));\nconst bitCount=n=>",
    ),
    (
        "if(collect)found.add(mask);",
        "if(collect&&!starMasks.some(z=>(z&mask)===z))found.add(mask);",
    ),
]
for previous, replacement in substitutions:
    assert program.count(previous) == 1
    program = program.replace(previous, replacement)
args.output.write_bytes(program.encode())
print(f"{sha256(args.output.read_bytes()).hexdigest()}  {args.output.name}")
