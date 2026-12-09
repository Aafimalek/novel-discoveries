"""Emit deterministic large witness pairs for audit_large.cpp."""
from witness import uniform_witness


def main():
    for h in (216, 257):
        for k in (2*h+1, 2*h+2):
            for t in (1, 2, k//2, k-1):
                b = (k-1)*(k-2)//2+t
                g, diameter, holes, one_below = uniform_witness(b)
                (deleted,) = set(one_below) - set(holes)
                print(b, diameter, g, deleted, *holes)


if __name__ == "__main__":
    main()
