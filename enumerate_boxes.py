"""Independent exhaustive dyadic exact covers. No dependencies beyond Python 3.11."""
from itertools import product
from fractions import Fraction
from collections import defaultdict
from pathlib import Path
import json

def covers(mask,through):
    if mask==0:
        yield ()
        return
    p=(mask & -mask).bit_length()-1
    for a in through[p]:
        if a & mask == a:
            for t in covers(mask^a,through):
                yield (a,)+t

def trail(w,s):
    r=0
    for a,b in zip(w,s):
        r=(r+1 if a==b else 0)
    return r

def test(d,n,full=True):
    words=[''.join(x) for x in product('01',repeat=n)]
    cells=list(product(words,repeat=d))
    complete=(1<<len(cells))-1
    through=[[] for _ in cells]
    boxes={}
    for shape in product(range(n+1),repeat=d):
        if full and sum(shape)!=n: continue
        group=defaultdict(int)
        for i,p in enumerate(cells):
            w=tuple(x[:k] for x,k in zip(p,shape))
            group[w]|=1<<i
        for w,b in group.items():
            for i in range(len(cells)):
                if b>>i&1: through[i].append(b)
            boxes[b]=w
    back={w:b for b,w in boxes.items()}
    ranks={}
    for s in words:
        dist=lambda p: sum((int(x,2)^int(s,2)).bit_count() for x in p)
        table=defaultdict(int)
        for i,p in enumerate(cells): table[dist(p)] |= 1<<i
        ranks[s]=[table[x] for x in sorted(table)]
    def first(s,mask):
        for b in ranks[s]:
            u=mask&b
            if u:return (u & -u).bit_length()-1
        raise AssertionError
    k=d-int(full)
    def encode(T,s,mask):
        out=''
        while mask:
            i=first(s,mask)
            a=next(b for b in T if b>>i&1)
            out+=''.join('1'*trail(w,s)+'0' for w in boxes[a][:k])
            mask^=a
        return out
    def decode(code,s,mask,trace=None):
        T=set()
        while mask:
            p=cells[first(s,mask)]
            lengths=[]
            chunk=''
            for x in p[:k]:
                c=code.index('0')+1
                chunk+=code[:c]
                code=code[c:]
                lengths.append(n-trail(x,s)+c-1)
            if full:lengths.append(n-sum(lengths))
            assert all(0<=v<=n for v in lengths)
            w=tuple(x[:v] for x,v in zip(p,lengths))
            a=back[w]
            if trace is not None: trace.append(dict(point=p,box=w,code=chunk))
            assert mask&a==a
            T.add(a)
            mask^=a
        assert code==''
        return T
    count=nocut=trials=paired=0
    longest=0
    sample=None
    masks=[complete] if full else range(complete+1)
    for mask in masks:
        kraft={s:Fraction() for s in words}
        for T in covers(mask,through):
            count+=1
            assert not full or len(T)==2**n
            W={boxes[b] for b in T}
            hard=all(any(not w[i] for w in W) for i in range(d))
            if hard:nocut+=1
            if full and d==3:
                for w in W:
                    if any(not x for x in w):
                        assert any(w[:j]+(x[:-1]+str(1-int(x[-1])),)+w[j+1:] in W
                                   for j,x in enumerate(w) if x)
                        paired+=1
            cost=0
            traces=[]
            for s in words:
                code=encode(T,s,mask)
                row=[] if full and d==3 and n==3 and hard else None
                assert decode(code,s,mask,row)==set(T)
                if row is not None: traces.append(dict(seed=s,length=len(code),steps=row))
                cost+=len(code)
                kraft[s]+=Fraction(1,2**len(code))
                trials+=1
            assert cost<=len(words)*2*k*len(T)
            if traces and (sample is None or max(x['length'] for x in traces)>longest):
                sample=traces
                longest=max(x['length'] for x in traces)
        assert all(v<=1 for v in kraft.values())
    if sample:
        path=Path(__file__).with_name('example.json')
        data=(json.dumps(sample,indent=1)+'\n').encode()
        if path.exists():assert path.read_bytes()==data
        else:path.write_bytes(data)
    print(f'd={d} n={n} masks={len(masks)} partitions={count} decoding_tests={trials}',
          (f'no_midplane={nocut}' if full else 'mixed volumes'),
          (f'spanning_boxes_paired={paired}' if full and d==3 else ''),flush=True)

if __name__=='__main__':
    for d,n in ((2,3),(3,2),(3,3),(4,2),(4,3),(5,2)):
        test(d,n)
    test(3,1,False)
    print('PASS all tests')
