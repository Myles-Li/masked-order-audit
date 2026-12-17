"""Sample-wise upper bounds on every policy, using one callback per mask.
All position indices passed to callbacks are zero based. The mask is an int.
"""
from functools import cache
from math import log, sqrt
from audit import parameters


def envelope(n, h, row_cost, anchor=False):
    """Return (maximum path sum, sum of all active costs, mask calls).
    row_cost(s, options) returns a mapping {position: cost} for active choices.
    For the second output to be an upper bound, costs must be nonnegative.
    """
    D = parameters(n,h)
    if anchor and D < 2:
        return 0.,0.,0
    total,calls = 0.,0

    def read(s,opts):
        nonlocal total,calls
        active = [a for a in opts if not (anchor and s == (1<<a)-1)]
        row = row_cost(s,active) if active else {}
        calls += bool(active)
        total += sum(row[a] for a in active)
        return {a:row[a] if a in active else 0. for a in opts}

    seed = read(0,[0])[0]
    # At depth t the first hole i is a suffix index starting at one.
    # Keeping only the next layer avoids recursion depth limits.
    layer = {n:0.}
    for t in range(n-1,0,-1):
        new = {}
        for i in range(max(1,t-D+1),t+1):
            s = ((1<<(t+1))-1) ^ (1<<i)
            opts = [i]
            if t+1 < n and t+1-i < D:
                opts.append(t+1)
            c = read(s,opts)
            score = c[i]+layer[t+1]
            if len(opts)>1:
                score = max(score,c[t+1]+layer[i])
            new[i] = score
        layer = new
    return seed+layer[1],total,calls


def upper(mean, span, N, alpha=.05, comparisons=1):
    """One-sided Hoeffding upper limit. Data must satisfy the documented bounds."""
    if not (N>=1 and 0<alpha<1 and comparisons>=1 and span>=0):
        raise ValueError("bad confidence parameters")
    return mean+span*sqrt(log(comparisons/alpha)/(2*N))


def exact(n,h,reference,model):
    """Optimal causal KL given exact positive conditional oracles on a small problem.
    Each oracle maps (mask, visible one bits, location) to P(bit=1).
    """
    parameters(n,h)
    @cache
    def value(s,y):
        left = [a for a in range(n) if not s>>a&1]
        if not left:
            return 0.
        best = 0.
        for a in left[:2 if s else 1]:
            if a-left[0]>h:
                continue
            p,q = reference(s,y,a),model(s,y,a)
            kl = p*log(p/q)+(1-p)*log((1-p)/(1-q))
            z = s|1<<a
            best = max(best,kl+p*value(z,y|1<<a)+(1-p)*value(z,y))
        return best
    result = value(0,0)
    value.cache_clear()
    return result
