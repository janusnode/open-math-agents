"""Count the framed and turn certificates directly from the Lean sources.

This is a cross-check of the reported statistics. The Lean proofs justify
the prefix tests, graph arguments, products and exclusions of collisions.
Run without Python optimization flags.
"""
from collections import Counter
from pathlib import Path
import json
import re

if not __debug__:
    raise RuntimeError("Use Python without optimization flags.")
src = Path(__file__).resolve().parent / 'lean'
def read(pattern):
    return '\n'.join(f.read_text() for f in sorted(src.glob(pattern+'.lean')))
def bits(s):
    return tuple(v == 'true' for v in s.split(',') if v)

def split(n):
    i = (n >> 2) & 65535
    return ((n >> 18) % (1 << i), n >> (18+i))

def partition(parts, size):
    n = 0
    for start, length in sorted(parts):
        assert n == start
        n += length
    assert n == size

def turn():
    parts = []
    pages = [int(i) for s in re.findall(r'def batch\d+ : List ℕ := \[(.*?)\]', read('TurnPages'))
             for i in s.split(',')]
    assert len(pages) == len(set(pages))
    hits = set()
    count = Counter()
    def sample(w, i):
        if i % 2:
            w = tuple(not b for b in reversed(w))
        return w[i//2:] + (w[:i//2] if len(w)==22 else ())
    def visit(w, n):
        assert len(w) <= 22
        z = n >> 2
        if n % 4 == 0:
            for i, child in enumerate(split(n)):
                visit(w + (bool(i),), child)
        elif n % 4 == 1:
            a = sample(w, z//2)
            if z%2: a = tuple(not b for b in a)
            assert a < w[:len(a)]
            count['earlier'] += 1
        elif n % 4 == 2:
            x = sample(w, z//2//44)
            y = sample(w, z//2%44)
            assert x[0] != y[0]
            if z%2:
                assert min(len(x), len(y))>=12 and x[1:12] == y[1:12]
                count['long_overlap'] += 1
            else:
                assert x[1:6] == y[1:6] and x[6] != y[6]
                count['six_edge_overlap'] += 1
        else:
            assert len(w) == 22
            if z:
                word = sum(b << i for i,b in enumerate(w))
                assert word == pages[z-1] and word not in hits
                hits.add(word)
            else:
                assert w == w[2:]+w[:2]
                count['periodic'] += 1
    for k, w, q in re.findall(r'def cert\d+ : PLift \(tree (\d+) \[(.*?)\] (0x[0-9a-f]+)',read('TurnGroup*')):
        w = bits(w)
        assert len(w) + int(k) == 23
        width = 1 << (22-len(w))
        parts.append((sum(b << (21-i) for i,b in enumerate(w)), width))
        visit(w, int(q,16))
    partition(parts, 2**22)
    assert hits == set(pages)
    small = set(map(int,re.findall(r'theorem tiny\d+ : Denied .dart \(raw 22 (\d+) 0\)',read('TurnList*'))))
    long = set(map(int,re.findall(r'theorem path\d+ : Denied .dart \(raw 22 (\d+) 0\)',read('TurnRoute*'))))
    assert not (small & long) and small | long == hits
    count.update(short_products=len(small), checked_64=len(long))
    return dict(words=2**22, terminal_prefixes=sum(count.values()), blocks=len(parts), counts=dict(count))

def framed(t):
    table = []
    for i, s in re.findall(r'def chunk'+str(t)+r'N(\d+) : List Tagged := \[(.*?)\n?\](?=\n|$)',read('LiftSurvivors'),flags=re.S):
        assert len(table) == int(i)*32
        table.extend((tuple(map(int,w.split(','))), h=='true') for w,h in re.findall(r'\(\[([012,]+)\],(true|false)\)',s))
    assert len(table)==len(set(table)) and table
    parts = []
    hits = set()
    count = Counter()
    def children(i):
        return tuple(j for j in range(3) if j != (0,2,1)[i])
    def visit(w,n):
        assert len(w) <= 22
        z = n//4
        if n%4 == 3:
            for i, child in zip(children(w[-1]), split(n)):
                visit(w+(i,),child)
        elif n%4==0:
            count['earlier'] += 1
        elif n%4==1:
            count['six_edge_overlap'] += 1
        else:
            assert len(w)==22
            count['complete'] += 1
            for bit, code in enumerate((z%(1<<50),z>>50)):
                if code%4==2:
                    index = code//4
                    assert table[index]==(w,bool(bit)) and index not in hits
                    hits.add(index)
    pat = r'theorem liftOk\d+ : Verified '+str(bool(t)).lower()+r' (\d+) \[([012,]+)\] :=\s+\.block \(q := (0x[0-9a-f]+)'
    for k, word, q in re.findall(pat, read('LiftBlock*')):
        w = tuple(map(int,word.split(',')))
        assert w[0]==0 and len(w) + int(k)==22
        start = sum(children(a).index(b) << (20-i) for i,(a,b) in enumerate(zip(w,w[1:])))
        parts.append((start,1<<int(k)))
        visit(w,int(q,16))
    partition(parts, 2**21)
    assert len(table)==len(hits)
    sheets = read('FrameSheet'+str(t)+'N*')
    rows = len(re.findall(r'Check.cons Check.done\d+',sheets))
    stars = sum(len(g.split(',')) for g in re.findall(r'def data\d+X\d+ : List ℕ := \[(.*?)\]',sheets) if g)
    assert rows+stars == len(table)
    return dict(words=2**21, blocks=len(parts), terminal_prefixes=sum(count.values()),
                counts=dict(count), tagged_cases=len(table), rows=rows, stars=stars)

def independent():
    tickets = re.findall(r'⟨(\d+),\[[0-9,]*\],(?:true|false)⟩',read('Thread22Block*'))
    assert len(set(tickets))==len(tickets)==326
    return len(tickets)

if __name__=='__main__':
    print(json.dumps(dict(turn=turn(), coupled=[framed(0),framed(1)], independent_tickets=independent()),
                     sort_keys=True,indent=2))
