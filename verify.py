"""Independent small-state and output-law checks. Run with assertions enabled."""
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
from math import log, sqrt, isclose
from random import Random
from struct import pack, unpack
from envelope import envelope, exact, upper
from audit import orders, summary


def actions(n, h, s):
    gaps = [a for a in range(n) if not s >> a & 1]
    return [a for a in gaps[:2 if s else 1] if a-gaps[0] <= h]


def edges(order):
    s = 0
    for a in order:
        yield s, a
        s |= 1 << a


def graph(n, h):
    todo, seen = [0], {0}
    E = set()
    while todo:
        s = todo.pop()
        for a in actions(n, h, s):
            E.add((s, a))
            z = s | 1 << a
            if z not in seen:
                todo.append(z)
                seen.add(z)
    return E


def lists(n,h,anchor,masks):
    return [tuple(a-1 for a in p) for p in orders(n,h,anchor,masks)]


def check_graph(n, h, anchor):
    info = summary(n,h,anchor)
    E = graph(n,h)
    wanted = E - (set(edges(range(n))) if anchor else set())
    C = {(s,a) for s,a in wanted if
         (s | 1 << a) & ((1 << (n//2+1))-1) == (1 << (n//2+1))-1
         and a <= n//2}
    assert len(C) == info['sharp_factor']
    for masks in (False,True):
        suite = lists(n,h,anchor,masks)
        assert len(set(suite)) == len(suite) == info['mask_orders' if masks else 'score_orders']
        union = set()
        for p in suite:
            assert sorted(p) == list(range(n))
            assert set(edges(p)) <= E
            union.update(edges(p))
        if masks:
            assert {s for s,a in wanted} <= {s for s,a in union}
        else:
            assert wanted <= union
    assert len({s for s,a in wanted}) == info['relevant_masks']
    mx,sm,calls = envelope(n,h,lambda s,opt:dict.fromkeys(opt,1.),anchor)
    assert sm == len(wanted) and calls == info['relevant_masks']
    assert mx<=n
    # Auxiliary cover in Theorem 6 uses entries from the original score suite.
    D = min(n-1,h+1)
    if D>=2:
        r = (D+4)//5
        paths = [set(edges(p)) for p in lists(n,h,anchor,False)]
        simple = set()
        for s,a in wanted:
            i = actions(n,h,s)[0]
            if a!=i or not s or s.bit_count()+1-i<r:
                simple.add((s,a))
        # Rows on an order closing a long block also cover all earlier skips.
        needed = set()
        for e in simple:
            s,a = e
            i = actions(n,h,s)[0]
            if i!=a:
                t = min(n-1,i+D-1)
                e = (((1<<(t+1))-1) ^ (1<<i),i)
            needed.add(next(idx for idx,p in enumerate(paths) if e in p))
        assert simple<=set().union(*(paths[j] for j in needed))
        assert len(needed)<=2*D+r*(r-1)//2
    # Maximal mask for each hole. A pairwise incomparable subfamily certifies the bound.
    last = {}
    for s,a in wanted:
        g = actions(n,h,s)[0]
        if g not in last or s.bit_count() > last[g].bit_count():
            last[g] = s
    w = info['mask_orders']
    A = sorted(last.values(),key=int.bit_count,reverse=True)[:w]
    assert len(A) == w and all(s&t != s for s in A for t in A if s!=t)


def routing(n,h):
    # Temporal binary histories. Group keys are masks, not addresses or ranks.
    k, D = n//2, min(h+1,n-1)
    b = {i: max(0,min(n,i+D)-k) for i in range(1,k+1)}
    W = sum(b.values())
    F = (1 << (k-1))//W
    groups = {1: [(0,), (1,)]}
    for t in range(1,k):
        nxt = defaultdict(list)
        for i,words in groups.items():
            need = (b[i]*F + (1 << (k-t-1))-1) >> (k-t-1)
            assert need <= len(words)
            for rank,w in enumerate(words):
                dest = i if rank<need else t+1
                assert dest != i or t+1-i<=h
                nxt[dest].extend((w+(0,),w+(1,)))
        groups = nxt
    if F:
        counts = Counter()
        for i,words in groups.items():
            assert b[i] and len(words) >= 2*F*b[i]
            for r,w in enumerate(words):
                counts[i,k+1+r%b[i]] += 1
        assert len(counts)==W and min(counts.values())>=2*F
        return W,F,counts


def kl(p,q):
    return p*log(p/q)+(1-p)*log((1-p)/(1-q))


def comparison(n,h,anchor,scale=1000,unequal=False):
    # Construct P from the temporal bits. This small test uses last-bit routing.
    X = range(1<<n)
    k = n//2
    mass, plan, targets = [], {}, defaultdict(dict)
    for x in X:
        s, last, weight = 0,0,1
        for t in range(n):
            opts = actions(n,h,s)
            a = opts[last % len(opts)]
            assert plan.setdefault((s,x&s),a)==a
            z = s | 1<<a
            if a and a<=k and z & ((1<<(k+1))-1)==(1<<(k+1))-1:
                if not anchor or s != (1<<a)-1:
                    targets[s,a][x&s] = t
            last = x>>a&1
            weight *= (scale//2)*n*n+(n-t)*(2*last-1)
            s = z
        mass.append(weight)
    denom = (scale*n*n)**n
    assert sum(mass)==denom
    P = [w/denom for w in mass]
    W = len(targets)
    assert W == summary(n,h,anchor)['sharp_factor']
    @cache
    def weight(s,y):
        return sum(mass[x] for x in X if x&s==y)
    @cache
    def ref(s,y,a):
        return weight(s|1<<a,y|1<<a)/weight(s,y)
    overrides = {}
    hist = {}
    for (s,a),rows in targets.items():
        hist[s,a] = sum(weight(s,y) for y in rows)/denom
    unit = (.14 if scale==1000 else .13)*min(hist.values())
    scores = {e:unit*(j/W if unequal else 1) for j,e in enumerate(sorted(hist),1)}
    for (s,a),rows in targets.items():
        for y in rows:
            p = ref(s,y,a)
            lo,hi = p,.75
            assert kl(p,hi)*hist[s,a]>=unit
            for _ in range(55):
                mid = (lo+hi)/2
                if kl(p,mid)*hist[s,a] < scores[s,a]: lo = mid
                else: hi = mid
            overrides[s,y,a] = hi
    @cache
    def model(s,y,a):
        q = overrides.get((s,y,a),ref(s,y,a))
        assert .25 <= q <= .75
        return q
    # Read every output bit from the model itself. Reconstruct complete laws.
    def law(seq):
        Q = []
        for x in X:
            s, prob = 0,1.
            for t in range(n):
                a = seq[t] if seq is not None else greedy(s,x&s)
                p = model(s,x&s,a)
                prob *= p if x>>a&1 else 1-p
                s |= 1<<a
            Q.append(prob)
        assert abs(sum(Q)-1)<1e-12
        return (sum(p*log(p/q) for p,q in zip(P,Q)),sum(abs(p-q) for p,q in zip(P,Q))/2)
    @cache
    def greedy(s,y):
        return max(actions(n,h,s),key=lambda a:abs(model(s,y,a)-.5))
    margin,ties = [],0
    for (s,y),a in plan.items():
        assert greedy(s,y)==a
        opts = actions(n,h,s)
        if len(opts)==2:
            l,r = [abs(model(s,y,i)-.5) for i in opts]
            margin.append(abs(l-r))
            def half(z):
                return unpack('e',pack('e',z))[0]
            ties += half(.5+l)==half(.5+r)
    assert min(margin) >= 1/(scale*n*n)-1e-14
    adapt,tv = law(None)
    fixed,ftv = zip(*(law(p) for p in permutations(range(n))))
    assert abs(exact(n,h,ref,model)-adapt)<1e-12
    tests = lists(n,h,anchor,False)
    assert abs(adapt-sum(scores.values()))<1e-12 and abs(max(fixed)-unit)<1e-12
    observed = sorted(law(p)[0] for p in tests)
    assert all(abs(v-w)<1e-12 for v,w in zip(observed,sorted(scores.values())))
    if unequal:
        print(f'Unequal tests: {W} scores, sum={sum(observed):.8f}, adaptive={adapt:.8f}')
        return
    if anchor:
        assert law(range(n))[1]<1e-12
    print(f'n={n} h={h} anchor={int(anchor)} scale={scale} W={W} KL={adapt:.8f}/{max(fixed):.8f} '
          f'TV={tv:.8f}/{max(ftv):.8f} gap={min(margin):.3g} fp16-ties={ties}/{len(margin)}')
    from pathlib import Path
    paper = Path(__file__).with_name('paper.typ').read_text(encoding='utf8')
    if scale==1000:
        fields = [str(h),'Own' if anchor else 'External',str(W)] + [
            f'{z:.6f}' for z in (adapt,max(fixed),tv,max(ftv))]
        assert ','.join('['+v+']' for v in fields) in paper
    if h==n-1 and not anchor and scale==1000:
        sampling(n,h,P,ref,model,tests,greedy,adapt)


def sampling(n,h,P,ref,model,tests,greedy,adapt):
    # One reference word is the independent unit. Count a forward when all
    # predictions at a new mask are requested, no batching or cross-word reuse.
    E = graph(n,h)
    masks = {s for s,a in E}
    W = len(tests)
    N,alpha = 4096,.05
    sample = Random(17).choices(range(1<<n),weights=P,k=N)
    total = [0.]*W
    replay = [0.]*4
    count = Counter()
    shared = best_path = 0.
    for x in sample:
        def forward(s,tag):
            count[tag] += 1
            return {a:model(s,s&x,a) for a in range(n) if s>>a&1==0}
        for idx,p in enumerate(tests):
            for s,a in edges(p):
                total[idx] += kl(ref(s,s&x,a),forward(s,'whole')[a])/N
        def costs(s,opts):
            row = forward(s,'cache')
            return {a:kl(ref(s,s&x,a),row[a]) for a in opts}
        bp,ss,ncalls = envelope(n,h,costs)
        assert ncalls==len(masks)
        shared += ss/N
        best_path += bp/N
        for j in range(4):
            s = 0
            for t in range(n):
                row = forward(s,'replay')
                opts = actions(n,h,s)
                if j==0:
                    a = max(opts,key=lambda i:abs(row[i]-.5))
                    assert a==greedy(s,s&x)
                elif j==1: a=opts[0]
                elif j==2: a=opts[-1]
                else: a=opts[(x&s).bit_count()%len(opts)]
                replay[j] += kl(ref(s,s&x,a),row[a])/N
                s |= 1<<a
    L = log(4)
    union = W*upper(max(total),n*L,N,alpha,W)
    single = upper(sum(total),W*n*L,N,alpha)
    dp = upper(best_path,n*L,N,alpha)
    assert abs(best_path-shared)<1e-11
    # Test-specific fact, on any word at most one anomalous edge applies.
    sharp = shared+L*sqrt(log(1/alpha)/(2*N))
    assert isclose(shared,replay[0],abs_tol=1e-11) and isclose(sum(total),shared,abs_tol=1e-11)
    print(f'N={N} simulated table calls {dict(count)} per-word masks={len(masks)} '
          f'replay={[round(r,7) for r in replay]} truth={adapt:.7f}')
    print(f'W*max={W*max(total):.7f} sum={sum(total):.7f} '
          f'UCB(max, sum, path, special)={union:.5f}, {single:.5f}, {dp:.5f}, {sharp:.5f}')


def lookahead():
    def q(s,y,a):
        return .75 if (s==3 and a==2 and y&2) or (s==5 and a==1 and y&4) else .5
    b = kl(.5,.75)
    causal = exact(3,1,lambda *args:.5,q)
    bounds = [envelope(3,1,lambda s,opt:{a:kl(.5,q(s,s&x,a)) for a in opt})
              for x in range(8)]
    path,add = [sum(r[i] for r in bounds)/8 for i in range(2)]
    assert all(abs(x-y)<1e-12 for x,y in zip([causal,path,add],[b/2,.75*b,b]))
    print('Lookahead example, in units of local KL: 0.5, 0.75, 1.0')


def missed():
    # Toggle a private edge only. The one omitted order is essential.
    for n,h in [(5,1),(6,6)]:
        for anchor in [False,True]:
            T = lists(n,h,anchor,False)
            E = graph(n,h) - (set(edges(range(n))) if anchor else set())
            sets = [set(edges(p)) for p in T]
            for k,S in enumerate(sets):
                private = E.intersection(S).difference(*[s for j,s in enumerate(sets) if k!=j])
                assert private
                e = min(private)
                scores = [kl(.5,.75)*int(e in L) for L in sets]
                assert scores[k]>0 and sum(scores)==scores[k]


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    for n in range(1,21):
        for h in range(n+2):
            for anchor in [False,True]:
                check_graph(n,h,anchor)
    from pathlib import Path
    paper = Path(__file__).with_name("paper.typ").read_text(encoding="utf8")
    for label,h,anchor in [('Physical neighbor',1,False),
                           ('Second blank',21,False),
                           ('Second blank, own L2R reference',21,True)]:
        info = summary(22,h,anchor)
        row = ','.join('['+str(x)+']' for x in [label,info['sharp_factor'],
                      info['score_orders'],info['mask_orders']])
        assert row in paper
        assert info['mask_orders']==len(lists(22,h,anchor,True))
    print('Abstract table matched the order lists.')
    missed()
    lookahead()
    print('500 graph and interface checks passed. Deleted-test witnesses passed.')
    for h in (1,2,5):
        for anchor in [False,True]:
            comparison(6,h,anchor)
    comparison(6,5,False,50)
    comparison(6,5,True,unequal=True)
    for n in range(16,25):
        for h in range(n):
            routing(n,h)
    W,F,c = routing(22,21)
    print('Balanced routing n=16..24 passed.')
    print(f'n=22 W={W} F={F} min={min(c.values())}/2048 KL lower bound={W*F*.998*.14/1024:.7f}')
