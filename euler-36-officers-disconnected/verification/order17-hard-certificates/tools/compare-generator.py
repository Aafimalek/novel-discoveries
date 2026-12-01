import sys, hashlib
def rows(f): return open(f).read().splitlines()[1:]
for n in sys.argv[1:]:
    g=f'/var/tmp/claude-case3/cnf/{n}.noanchor.cnf'; l=f'/var/tmp/claude-hard/dimacs/{n}.cnf'
    G,L=rows(g),rows(l)
    print(n, 'hdr', open(g).readline().strip(), 'identical', open(g,'rb').read()==open(l,'rb').read(),
      'same-order', G==L, 'same-multiset', sorted(G)==sorted(L),
      'same-set-of-sets', sorted(tuple(sorted(map(int,x.split()[:-1]))) for x in G)==sorted(tuple(sorted(map(int,x.split()[:-1]))) for x in L))
