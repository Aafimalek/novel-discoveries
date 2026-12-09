"""Generate the band-certificate modules for h >= 60.

    python3 gen/generate_bands.py OUTDIR

writes GenFam{O,E}, GenSpk{O,E}, GenVar{O,E}{0..4}, Bands{O,E}{0..12,top}
and MidCover.lean into OUTDIR, plus bands_manifest.json. The output is
deterministic; build.sh compares MidCover.lean with the committed copy.
"""
import sys, os, json
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from fractions import Fraction as Fr
import writefam, writespk, writevar, writeband
from genall import full_plan
from writeband import band
from writemid import cover_module

VPARTS = 4
FACTS_PER_FILE = 700


def fr(x):
    return [x.numerator, x.denominator] if isinstance(x, Fr) else list(x)


def main(out):
    os.makedirs(out, exist_ok=True)
    P = lambda name: os.path.join(out, name)
    manifest = {}
    for eta in (0, 1):
        X = 'O' if eta == 0 else 'E'
        writefam.write(eta, P(f"GenFam{X}.lean"), ('shape', 'within'))
        writespk.write(eta, P(f"GenSpk{X}.lean"))
        items = full_plan(eta)          # (3, 252] bands and the lines 2k (and 3k, even)
        allvar = set().union(*[i['variants'] for *_, i in items])
        variants = sorted(allvar, key=lambda t: (t[0], t[1], t[2], t[3], str(t[4])))
        vfiles = []
        for p in range(VPARTS):
            name = f"GenVar{X}{p}"
            writevar.write(eta, set(variants[p::VPARTS]), P(name + ".lean"), f"GenSpk{X}")
            vfiles.append(name)
        files = []; cur = []; cnt = 0
        for it in items:
            cur.append(it); cnt += len(it[3]['facts'])
            if cnt >= FACTS_PER_FILE:
                files.append(cur); cur = []; cnt = 0
        if cur: files.append(cur)
        entries = []
        for fi, group in enumerate(files):
            mod = f"Bands{X}{fi}"
            imports = "\n".join(f"import {v}" for v in vfiles)
            writeband.write_bands(eta, [(a, b, info) for (_, a, b, info) in group],
                                  P(mod + ".lean"), f"m{fi}", imports.replace('import ', '', 1))
            for idx, (kind, a, b, info) in enumerate(group):
                entries.append(dict(module=mod, name=f"band{X}_m{fi}_{idx}", kind=kind,
                                    u0=fr(a), u1=fr(b), bstar=info['bstar']))
        # the last band [252, 264]; the symbolic bound in Crude.lean starts at 264 h
        ok, info = band(eta, Fr(252), Fr(264), 'x', bstar='all')
        assert ok
        vname = f"GenVar{X}4"
        writevar.write(eta, info['variants'] - allvar, P(vname + ".lean"), f"GenSpk{X}")
        vfiles.append(vname)
        imports = "\n".join(f"import {v}" for v in vfiles)
        mod = f"Bands{X}top"
        writeband.write_bands(eta, [(Fr(252), Fr(264), info)], P(mod + ".lean"), "top",
                              imports.replace('import ', '', 1))
        entries.append(dict(module=mod, name=f"band{X}_top_0", kind='band', u0=[252, 1], u1=[264, 1],
                            bstar='all'))
        manifest[X] = dict(vfiles=vfiles, bandfiles=[f"Bands{X}{fi}" for fi in range(len(files))] + [mod],
                           entries=entries)
    json.dump(manifest, open(P("bands_manifest.json"), 'w'), indent=1)
    open(P("MidCover.lean"), 'w', encoding='utf-8', newline='\n').write(cover_module(manifest))


if __name__ == '__main__':
    main(sys.argv[1])
