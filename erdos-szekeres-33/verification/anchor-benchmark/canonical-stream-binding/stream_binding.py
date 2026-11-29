#!/usr/bin/env python3
"""Canonical DIMACS chunk decoder and exact row-by-row binding, without solver."""
from pathlib import Path
from itertools import chain
from hashlib import sha256
from random import Random
import argparse
import sys

SIBLING=Path(__file__).resolve().parent.parent/'numeric-clause-address'
sys.path.insert(0,str(SIBLING))
from replay import RowIndex
from prior_stream import Side,cross,packet
from math import comb

class InvalidCNF(ValueError):
    pass

def nat_word(word):
    if not word or (len(word)>1 and word[0]==48):
        raise InvalidCNF("noncanonical unsigned decimal")
    acc=0
    for b in word:
        if not 48<=b<=57:
            raise InvalidCNF("nondecimal byte")
        acc=10*acc+(b-48)
    return acc

def literal_word(word):
    if word.startswith(b'-'):
        k=nat_word(word[1:])
        if k==0:
            raise InvalidCNF("negative zero")
        return -k
    return nat_word(word)

class CanonicalDecoder:
    """Line DFA: pending incomplete line, validated header, ordered row clock."""
    def __init__(self,on_row,expected_header=None):
        self.on_row=on_row
        self.expected_header=expected_header
        self.header=None
        self.pending=b''
        self.seen=0
        self.finished=False

    def line(self,line):
        words=line.split(b' ')
        if self.header is None:
            if len(words)!=4 or words[:2]!=[b'p',b'cnf']:
                raise InvalidCNF("wrong header grammar")
            header=nat_word(words[2]),nat_word(words[3])
            if self.expected_header is not None and header!=self.expected_header:
                raise InvalidCNF("wrong header values")
            self.header=header
            return
        v,m=self.header
        if self.seen>=m or not words or words[-1]!=b'0':
            raise InvalidCNF("missing terminal zero or extra row")
        row=tuple(literal_word(w) for w in words[:-1])
        if not all(1<=abs(l)<=v for l in row):
            raise InvalidCNF("zero inside row or out-of-range literal")
        self.on_row(self.seen,row)
        self.seen+=1

    def feed(self,chunk):
        if self.finished:
            raise InvalidCNF("feed after EOF")
        lines=(self.pending+chunk).split(b'\n')
        self.pending=lines.pop()
        for line in lines:
            self.line(line)

    def finish(self):
        if self.header is None or self.pending or self.seen!=self.header[1]:
            raise InvalidCNF("missing header, partial line, or wrong row count")
        self.finished=True
        return self.header

def canonical_row(row):
    return b' '.join([*(str(l).encode('ascii') for l in row),b'0'])+b'\n'

def independent_writer(n,k,A,B):
    # Separate route from the decoder's numeric address oracle.
    cap=Side(n,A,False,comb(n,3)); cup=Side(n,B,True,cap.base+cap.size)
    return b''.join(canonical_row(r) for r in chain(cap.rows(n),cup.rows(n),cross(n,k,cap,cup),packet(n)))

def feed_plan(data,small):
    if small:
        # Exercise splitting within p/cnf, every decimal and all line breaks.
        rng=Random(891)
        i=0
        while i<len(data):
            j=i+rng.randrange(1,20)
            yield data[i:j]
            i=j
    else:
        prev=0
        i=1
        while prev<len(data):
            step=((7919*i) % 31013)+1
            yield data[prev:prev+step]
            prev+=step
            i+=1

def verify_chunks(pieces,n,k,A,B):
    idx=RowIndex(n,k,A,B)
    v,m=len(idx.D),idx.start[-1]
    def on_row(i,row):
        want=idx.clause(idx.locate(i))
        if row!=want:
            raise InvalidCNF(f"literal mismatch at body row {i+1}: {row!r} != {want!r}")
    dec=CanonicalDecoder(on_row,(v,m))
    chunks=size=0
    digest=sha256()
    for chunk in pieces:
        dec.feed(chunk)
        chunks+=1
        size+=len(chunk)
        digest.update(chunk)
    assert dec.finish()==(v,m)
    return v,m,chunks,size,digest.hexdigest()

def verify_bytes(data,n,k,A,B,small):
    return verify_chunks(feed_plan(data,small),n,k,A,B)

def decimal_test():
    for k in range(-37365,37366):
        assert literal_word(str(k).encode("ascii"))==k
    return 74731

def wrong_literal_test():
    n,k,A,B=5,4,3,3
    idx=RowIndex(n,k,A,B)
    data=independent_writer(n,k,A,B)
    first, tail = data.split(b"\n",1)
    assert first and not first.startswith(b"-")
    # Same header and row count, canonical negative literal: identity must fail.
    mutated=idx.header()+b"-"+first+b"\n"+tail
    try:
        verify_bytes(mutated,n,k,A,B,True)
    except InvalidCNF as e:
        assert str(e).startswith("literal mismatch at body row 1")
    else:
        raise AssertionError("accepted wrong canonical literal")

def check_all_two_cuts():
    data=b'p cnf 12 4\n-12 2 0\n0\n11 -1 0\n4 3 0\n'
    want=[(-12,2),(),(11,-1),(4,3)]
    count=0
    for s in range(len(data)+1):
        for t in range(s,len(data)+1):
            seen=[]
            dec=CanonicalDecoder(lambda i,row:seen.append(row),(12,4))
            for piece in (data[:s],data[s:t],data[t:]):
                dec.feed(piece)
            assert dec.finish()==(12,4) and seen==want
            count+=1
    return count

def rejected_cases():
    rows=[b'p cnf 01 1\n1 0\n',b'p cnf 2 01\n1 0\n',b'p cnf 2 1\n-0 0\n',
          b'p cnf 2 1\n+1 0\n',b'p cnf 2 1\n01 0\n',b'p cnf 2 1\n1  0\n',
          b'p cnf 2 1\n1 0 \n',b'p cnf 2 1\n1\t0\n',b'p cnf 2 1\r\n1 0\r\n',
          b'p cnf 2 1\n3 0\n',b'p cnf 2 1\n0 1 0\n',b'p cnf 2 1\n1\n',
          b'p cnf 2 1\n1 0',b'p cnf 2 2\n1 0\n',b'p cnf 2 1\n1 0\n1 0\n',
          b'p cnf 2 1\n1 0\n\n',b'p cnf 2 1\n1 0\nX',
          b'c comment\np cnf 2 1\n1 0\n',b'p cnf 2 1\n\xff 0\n']
    for payload in rows:
        dec=CanonicalDecoder(lambda *_:None)
        try:
            for b in payload:
                dec.feed(bytes([b]))
            dec.finish()
        except InvalidCNF:
            continue
        raise AssertionError(f'accepted {payload!r}')
    return len(rows)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--external',type=Path)
    a=p.parse_args()
    wrong_literal_test()
    print("All target-bound decimal words:",decimal_test(),"; wrong canonical literal rejected")
    print("All two-cut segmentations:",check_all_two_cuts()," malformed rejected:",rejected_cases())
    vt=rt=ct=jobs=0
    for n in range(3,10):
        for A,B in ((2,2),(3,6),(7,5)):
            for k in (2,4,7):
                idx=RowIndex(n,k,A,B)
                data=idx.header()+independent_writer(n,k,A,B)
                v,m,c,_,_=verify_bytes(data,n,k,A,B,True)
                vt+=v;rt+=m;ct+=c;jobs+=1
    print(f"Complete small fixtures: {jobs}; {rt} clauses across {ct} arbitrary chunks.")
    idx=RowIndex(32,7,7,6)
    if a.external:
        with a.external.open('rb') as f:
            v,m,c,size,dig=verify_chunks(iter(lambda:f.read(65521),b''),32,7,7,6)
    else:
        data=idx.header()+independent_writer(32,7,7,6)
        v,m,c,size,dig=verify_bytes(data,32,7,7,6,False)
    print(f"Target {'external file' if a.external else 'locally regenerated (not external)'}: "
          f"{v} variables, {m} clauses, {c} chunks, {size} exact bytes; SHA256 {dig}")
