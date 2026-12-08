import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from famgen import *
def groups(eta,l):
    G=[('d0',[(0,0,l),(1,1,l)],[(2,2,l),(3,3,l)])]
    if eta==0:
        G.append(('dp',[(0,1,l)],[(2,3,l+1)]))
        if l>=1: G.append(('dm',[(1,0,l)],[(3,2,l-1)]))
        else: G.append(('dm',[(1,0,l)],[]))
    else:
        G.append(('dp',[(0,1,l)],[(2,3,l)]))
        G.append(('dm',[(1,0,l)],[(3,2,l)]))
    return G
def cond_rows(eta,h,d,v,w,l):
    kind,F=within(eta,v,w,l); R=h-1+eta
    return [r for r in range(1,R+1) if F.ev(h,d,r)==0]
# exclusivity: exists d,h with both A and B nonempty?
if __name__=='__main__':
  for eta in (0,1):
    for l in range(0,9):
        for name,Am,Bm in groups(eta,l):
            if not Bm: continue
            clash=False
            for h in range(60,90):
                for d in range(3*h,25*h):
                    if any(cond_rows(eta,h,d,*m) for m in Am) and any(cond_rows(eta,h,d,*m) for m in Bm):
                        clash=True; break
                if clash: break
            if clash: print('NOT exclusive',eta,l,name)
  print('done')
