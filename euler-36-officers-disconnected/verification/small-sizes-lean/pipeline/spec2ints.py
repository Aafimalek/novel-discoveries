import sys
def T(g,a,d): return 1513+36*g+6*a+(d-1)
out=[]
for item in sys.argv[1].split(','):
    if item.startswith('r'): out.append(int(item[1:])); continue
    g,a,f=item.split(':'); g=int(g); a=int(a)
    if f.startswith('>='): out.append(T(g,a,int(f[2:])))
    elif f.startswith('<='):
        d=int(f[2:]);
        if d<6: out.append(-T(g,a,d+1))
    else:
        d=int(f)
        if d>=1: out.append(T(g,a,d))
        if d<6: out.append(-T(g,a,d+1))
print(','.join(map(str,out)))
