"""Verify the 22-bit construction of Sections 4 to 6, without enumerating 22!.
Bit 0 is the first position. Suffix positions 1 to 21 match the paper.
"""
from collections import defaultdict
from math import fsum, log
from audit import orders

N, K = 22, 11
DEN = 1000*N*N


def prob_numerator(t):
    return DEN//2 + N + 1 - t


def kl(p,q):
    return p*log(p/q) + (1-p)*log((1-p)/(1-q))


def route(h):
    # Group histories as (visible one bits, exact probability numerator).
    # The hidden chronology is never passed to the decoder.
    targets = {i:list(range(K+1, min(N,i+1+h)+1)) for i in range(1,K+1)}
    width = sum(map(len,targets.values()))
    F = 2**(K-1)//width
    seed = prob_numerator(1)
    groups = {1:[(0,DEN-seed),(1,seed)]}
    for t in range(1,K):
        new = defaultdict(list)
        den = 2**(K-t-1)
        for i,states in groups.items():
            quota = (len(targets[i])*F + den-1)//den
            assert quota <= len(states)
            for r,(y,w) in enumerate(states):
                # A skip reveals t+1. A close reveals i.
                choose = t+1 if r<quota else i
                assert choose-i <= h
                dest = i if r<quota else t+1
                p = prob_numerator(t+1)
                new[dest].extend([(y,w*(DEN-p)), (y | (1<<choose),w*p)])
        groups = new
        assert sum(map(len,groups.values())) == 2**(t+1)
        for i,states in groups.items():
            assert len({y for y,w in states})==len(states)
            assert all(0<=y<2**(t+2) and not y>>i&1 for y,w in states)
    # From depth K, the endpoint depends only on the current assignment.
    # All future draws before the close are unrestricted, so they integrate out.
    masses = defaultdict(int)
    for i,states in groups.items():
        js = targets[i]
        assert js and len(states)>=2*F*len(js)
        for r,(y,w) in enumerate(states):
            j = js[r%len(js)]
            assert j-1-i<=h
            mask = ((1<<j)-1) ^ (1<<i)
            masses[mask,i] += w
    assert sum(masses.values())==DEN**K and len(masses)==width
    assert min(masses.values())*1000*2**(K-1)>=998*F*DEN**K
    return {edge:w/DEN**K for edge,w in masses.items()}, F


def check(h,anchor):
    weights,F = route(h)
    if anchor:
        del weights[(1<<K)-1,K]
    unit = .14*.998*F/2**(K-1)
    costs = {}
    for (mask,i),rho in weights.items():
        p = prob_numerator(mask.bit_count()+1)/DEN
        lo,hi = p,.75
        assert rho*kl(p,hi)>=unit
        for _ in range(60):
            q = (lo+hi)/2
            if rho*kl(p,q)<unit:
                lo = q
            else:
                hi = q
        costs[mask,i] = rho*kl(p,hi)
    # No permutation can take two closures. Each tail misses a position
    # in the prefix which every charged head contains.
    prefix = (1<<(K+1))-1
    for mask,i in costs:
        assert mask & prefix != prefix and (mask | 1<<i) & prefix == prefix
    scores = []
    seen = set()
    for perm in orders(N,h,anchor):
        mask = 0
        hits = []
        for j in perm:
            if (mask,j-1) in costs:
                hits.append((mask,j-1))
            mask |= 1<<(j-1)
        assert len(hits)==1
        seen.update(hits)
        scores.append(costs[hits[0]])
    assert seen==set(costs) and len(scores)==len(costs)
    total = fsum(costs.values())
    peak = max(scores)
    assert max(abs(v-unit) for v in scores)<1e-13
    assert abs(total/peak-len(costs))<1e-8
    print(f"h={h:2} anchor={int(anchor)}  tests={len(scores):3}  "
          f"max fixed KL={peak:.9f}  adaptive KL={total:.9f}  ratio={total/peak:.6f}")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    for own in [False,True]:
        for distance in (1,21):
            check(distance,own)
