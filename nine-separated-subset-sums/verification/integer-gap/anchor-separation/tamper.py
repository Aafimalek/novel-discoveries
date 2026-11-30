import gzip, json, sys, copy, subprocess
src, tree = sys.argv[1:3]
d = json.loads(gzip.decompress(open(tree, 'rb').read()))
def first_leaf(n):
    while 'farkas' not in n:
        n = n['children'][sorted(n['children'])[0]] if 'anchor' in n else n['pos']
    return n
def first_sep(n):
    st=[n]
    while st:
        x=st.pop()
        if 'sep' in x: return x
        if 'anchor' in x: st += list(x['children'].values())
def run(doc, name):
    open('tampered.json.gz','wb').write(gzip.compress(json.dumps(doc).encode()))
    r = subprocess.run([sys.executable, '-I', 'check_anchor_bb.py', src, 'tampered.json.gz'], capture_output=True, text=True)
    ok = r.returncode != 0
    print(name, 'REJECTED' if ok else 'ACCEPTED (BAD)', (r.stderr.strip().splitlines() or [''])[-1][:120])
t = copy.deepcopy(d); del t['tree']['children']['++++++']; run(t, 'drop one root child:')
t = copy.deepcopy(d); L = first_leaf(t['tree']); L['farkas'][0][1] = str(eval(L['farkas'][0][1].replace('/', '*1.0/')) * 1.001); run(t, 'perturb one multiplier:')
t = copy.deepcopy(d); L = first_leaf(t['tree']); L['farkas'].pop(); run(t, 'drop one leaf row:')
t = copy.deepcopy(d); s = first_sep(t['tree']); s['neg'] = s['pos']; run(t, 'reuse pos subtree as neg:')
t = copy.deepcopy(d); s = first_sep(t['tree']); s['sep'] = [0]*9; run(t, 'zero separation vector:')
t = copy.deepcopy(d); L = first_leaf(t['tree']); L['farkas'].append([['anc','prefix_40','++++++','<='],'1']); run(t, 'off-path anchor row:')
