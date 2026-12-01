import gzip, json, sys
from hashlib import sha256
out, *ins = sys.argv[1:]
docs = [json.loads(gzip.decompress(open(p, 'rb').read())) for p in ins]
root = {'anchor': docs[0]['tree']['anchor'], 'children': {}}
for d in docs:
    assert d['source_sha256'] == docs[0]['source_sha256'] and d['tree']['anchor'] == root['anchor']
    for k, v in d['tree']['children'].items():
        assert k not in root['children']
        root['children'][k] = v
assert len(root['children']) == 64
blob = gzip.compress(json.dumps({'source_sha256': docs[0]['source_sha256'], 'anchors': docs[0]['anchors'],
                                 'tree': root}, separators=(',', ':')).encode(), mtime=0)
open(out, 'wb').write(blob)
print(out, sha256(blob).hexdigest(), len(blob))
