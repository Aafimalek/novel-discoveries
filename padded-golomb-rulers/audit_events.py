"""Independently enumerate all AW middle-range events using row coordinates.

The affine test is exact: each expression has total degree <=2 because the only
products in position() are block index times row or height. All block indices
are affine with integral slope (their phases are fixed modulo four).
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import argparse
import sys

RUN = 199


def position(e, h, a, offset):
    block, phase = divmod(offset, 4)
    H = h+1
    step = 4*H+2*a+e
    inside = (0, H+a, 2*H+a+e-1-block, 3*H+2*a+e-1-block)
    return block*step + inside[phase]


def row_prefix(e, h, a, offset):
    if e or offset == 0:
        return position(e, h, a, offset)
    return h+1 + position(e, h, a, offset-1)


def coefficients(expression):
    c = expression(0, 0, 0)
    u, v, w = (expression(1,0,0)-c, expression(0,1,0)-c, expression(0,0,1)-c)
    # Pure and mixed second differences determine the entire quadratic part.
    for h, a, j in [(2,0,0),(0,2,0),(0,0,2),(1,1,0),(1,0,1),(0,1,1)]:
        if expression(h,a,j) != c+u*h+v*a+w*j:
            raise ArithmeticError("non-affine event")
    return u, v, w, c


def tail(e, h):
    owners, marks = [], [0]
    for a in range(52, 0, -1):
        base = marks[-1]
        length = 4*a+1-2*e
        owners.extend([a]*length)
        marks.extend(base+row_prefix(e,h,a,s) for s in range(1,length+1))
    if not e:
        owners.append(0)
        marks.append(marks[-1]+h+1)
    before = len(owners)
    for _ in range(RUN):
        owners.append(-1)
        marks.append(marks[-1]+2*h+1+e)
    return owners, marks, before


def events(e):
    rows, points = Counter(), Counter()
    # trim=-1 means a single occurrence per row.
    def add_row(expr, low, trim=-1):
        rows[(*coefficients(expr),low,trim,e-1)] += 1

    for length in range(1,RUN+1):
        for phase in range(4):
            trim=(e+phase+length+3)//4
            def inside(h,a,j):
                i=4*j+phase
                return position(e,h,a,i+length)-position(e,h,a,i)
            add_row(inside,max(1,trim),trim)
        if not e:
            add_row(lambda h,a,j: row_prefix(e,h,a,length),max(1,(length+2)//4))
        for left in range(1,length):
            right=length-left
            # Last left gaps of row a, first right gaps of the next row.
            min_next=max(2,1+(right-1+2*e+3)//4)
            def crossing(h,a,j):
                last=4*a-e
                return (position(e,h,a,last)-position(e,h,a,last-left)
                        +row_prefix(e,h,a-1,right))
            add_row(crossing,max(min_next,(left+e+3)//4))
            if not e and left%4==1:
                a=(left-1)//4
                if a>=min_next:
                    def whole(h):
                        return row_prefix(e,h,a,left)+row_prefix(e,h,a-1,right)
                    points[whole(1)-whole(0),whole(0),0,1] += 1
        points[2*length,(1+e)*length,2,1+e-length] += 1
    owners, at0, before = tail(e,0)
    _, at1, _ = tail(e,1)
    for i in range(before):
        for j in range(i+1,i+RUN+1):
            if owners[j-1]>0 and owners[i]-owners[j-1]<=1:
                continue
            c=at0[j]-at0[i]
            points[at1[j]-at1[i]-c,c,0,1] += 1
    return rows, points


def digest(counter):
    h=sha256()
    for key, count in sorted(counter.items()):
        h.update((" ".join(map(str,(*key,count)))+"\n").encode("ascii"))
    return h.hexdigest()


def reference(folder, parity):
    source=Path(folder)/"middle_events.py"
    if sha256(source.read_bytes()).hexdigest()!="80cef796a85ff19abaab09c606d6b06beef91db726e18840f958c17951c4a6b8":
        raise ValueError("wrong Williams source")
    sys.path.insert(0,str(source.resolve().parent))
    from middle_events import compile_events
    original, point=compile_events(parity)
    rows={(*r.coefficients,r.minimum_row,-1 if r.index_trim is None else r.index_trim,
           r.maximum_row_offset):n for r,n in original.items()}
    points={(p.slope,p.constant,p.weight_h,p.weight_constant):n for p,n in point.items()}
    return rows,points


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--reference", help="directory containing Williams's middle_events.py")
    args=cli.parse_args()
    expected = [
        ("cf2218aa4c771d421216372360eb26300b4f683bafebdd3e79edf011c640b9c4",
         "0db47910d636e835df5f0cb6c3e550e06015c99af83ecf0c5fe8e657fcfdaad9"),
        ("ab44d39088beb07e8ae9613731af97f17cd4e844a50e32bb7b446331bf308c27",
         "5dc010c0a1d053d38a47e4db7331c28914d970590e60d45fc514536636886415"),
    ]
    for e,parity in enumerate(["odd","even"]):
        rows,points=events(e)
        if args.reference and (rows,points)!=reference(args.reference,parity):
            raise ArithmeticError(f"{parity}: event dictionaries differ")
        if (digest(rows),digest(points))!=expected[e]:
            raise ArithmeticError(f"{parity}: archived event digest mismatch")
        print(f"{parity}: {len(rows)} row events and {len(points)} point events verified")
