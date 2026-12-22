"""Rational certificates for the written refinement and small-grid tests."""
from fractions import Fraction as Q
from math import comb
from itertools import product
from collections import Counter
from enumerate_boxes import trail

def ln_range(x):
    """Enclose ln(x) by summing the atanh series after binary range reduction."""
    x=Q(x)
    if x<1: raise ValueError()
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x<2**k:k-=1
    def core(y):
        assert 1<=y<=2
        t=(y-1)/(y+1)
        z=sum(2*t**j/j for j in range(1,34,2))
        return z,z+2*t**35/(35*(1-t*t))
    a,b=core(x/2**k)
    c,e=core(Q(2))
    return a+k*c,b+k*e

def bound(d,lim):
    # ln(C_d(r)) <= (r+d)*ln(2) <= r+d.
    # Ratio of successive upper tail terms = (r+d+1)/(2(r+1)).
    R=80
    assert 2*(R+d+1)<=3*(R+1)
    total=Q(0)
    for r in range(R):
        c=comb(r+d-1,d-1)
        total+=Q(c,2**(r+d))*ln_range(c)[1]
    total+=Q(4*comb(R+d-1,d-1)*(R+d),2**(R+d))
    assert total<ln_range(lim)[0]
    print('PASS exact logarithmic comparison in dimension',d,'with ceiling',lim)

def audit(d,n):
    cells=list(product(range(1<<n),repeat=d))
    shapes=[k for k in product(range(n+1),repeat=d) if sum(k)==n]
    # For each point x and tuple s of reference words, the vector of last
    # mismatches is bit_length(x_i XOR s_i). This also handles zero correctly.
    groups=Counter()
    for t in cells:
        b=tuple(z.bit_length() for z in t)
        valid=[k for k in shapes if all(j<=h for j,h in zip(b,k))]
        R=n-sum(b)
        assert len(valid)==(comb(R+d-1,d-1) if R>=0 else 0)
        groups[len(valid)]+=1
    for shape in shapes:
        # Fix a box with all-zero prefixes. Other boxes have the same run
        # histogram by flipping reference bits at the fixed prefix positions.
        empirical=Counter()
        for seeds in cells:
            runs=tuple(trail('0'*k,format(s,'0'+str(n)+'b'))for k,s in zip(shape,seeds))
            empirical[runs]+=1
        assert sum(empirical.values())==2**(n*d)
        for runs,num in empirical.items():
            assert all(0<=t<=k for t,k in zip(runs,shape))
            assert num==2**(n*d-sum(t+int(t<k) for t,k in zip(runs,shape)))
    print('PASS local label counts and truncated run law',d,n,len(shapes),sum(groups.values()))

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    bound(2,Q('2.443'))
    bound(3,Q('7.384'))
    assert Q(1)/Q('7.384')>Q('0.1354')>Q(1,8)
    a,b=1,2
    for n in range(2,17):
        a,b=b,2*b*b-a**4
    assert Q('1.8445')**(1<<16)<b and 2*b<Q('1.8455')**(1<<16)
    print('PASS reciprocal lower bound and planar growth constant rounding')
    bound(4,Q('24.504'))
    for d,n in [(2,4),(3,3),(4,3),(5,2)]:audit(d,n)
