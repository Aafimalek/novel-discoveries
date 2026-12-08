import sys
from fractions import Fraction as Fr
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from writeband import band
def plan(eta, U1=24):
    out=[]; u=Fr(3)
    while u < U1:
        w = Fr(1,8) if u < Fr(9,2) else Fr(1,2)
        ok=False
        while not ok:
            ok,info = band(eta,u,u+w,'x')
            if not ok:
                w = w/2
                if w < Fr(1,64): raise RuntimeError(f"cannot close band at {u}")
        out.append((u,u+w,info)); u=u+w
    return out
if __name__=='__main__':
    for eta in (0,1):
        P=plan(eta)
        print('eta',eta,'bands',len(P),'facts',sum(len(i['facts']) for _,_,i in P))
        print('  widths:',sorted(set(str(b-a) for a,b,_ in P)))
