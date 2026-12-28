"""Finite checks only. Integer additive reports; every legal cycle choice."""
from itertools import permutations, product
from functools import lru_cache

def ensure(b):
    if not b:
        raise AssertionError("failed exact check")

@lru_cache(None)
def cycles(n):
    return tuple(c for k in range(2, n+1) for c in permutations(range(n), k)
                 if c[0] == min(c))

def outcomes(bids, first, priority, final, choice=None):
    n, m = len(bids), len(bids[0])
    agents = range(n)
    cache = {}
    def value(i, mask):
        if (i,mask) not in cache:
            cache[i,mask] = sum(x for j,x in enumerate(bids[i]) if mask & (1 << j))
        return cache[i,mask]
    branches = 0
    def clean(states):
        nonlocal branches
        todo, result = list(states), set()
        while todo:
            a = todo.pop()
            edges = {(i,j) for i in agents for j in agents
                     if value(i,a[j]) > value(i,a[i])}
            count = 0
            for c in cycles(n):
                arcs = list(zip(c, c[1:]+c[:1]))
                if all(e in edges for e in arcs):
                    z = list(a)
                    for i,j in arcs:
                        z[i] = a[j]
                    todo.append(tuple(z))
                    count += 1
            if not count:
                result.add(a)
            branches += int(count > 1)
        return result

    states = {(0,) * n}
    for t in range(m):
        after = set()
        for a in clean(states):
            src = [j for j in agents if all(value(i,a[j]) <= value(i,a[i])
                                             for i in agents)]
            if t == 0:
                p = first
            elif priority:
                p = min(src, key=lambda i: (not any(value(i,b) > value(i,a[i])
                                                      for b in a), i))
            elif choice is not None:
                p = choice[tuple(src)]
            else:
                p = min(src)
            z = list(a)
            z[p] |= 1 << t
            after.add(tuple(z))
        states = after
    if final:
        states = clean(states)
    ensure(states and all(sum(a) == (1 << m)-1 for a in states))
    return states, branches

def check(n, m, base, h, priority, final):
    if priority:
        p, width = 1, 2
    elif m <= n:
        p, width = [i for i in range(n) if i != h][m-2], m
    else:
        p, width = n-1, n
    count = gains = branches = 0
    for rows in product(product(range(base), repeat=m), repeat=n-1):
        def run(k):
            bid = (0,)*(m-k) + (1,)*k
            return outcomes(rows[:p]+(bid,)+rows[p:], h, priority, final)
        true, a = run(1)
        lie, b = run(width)
        branches += a+b
        high = max(z[p] >> (m-1) for z in true)
        low = min(z[p] >> (m-1) for z in lie)
        ensure(high <= low)
        if m > n and not priority:
            ensure(high == 0)
        if priority or (m >= n and h == 0):
            ensure(all(z[p] == 0 for z in true))
        if not priority and m <= n:
            ensure(all(z[p] == 1 << (m-1) for z in lie))
        if not count:
            ensure(high < low)
        gains += int(high < low)
        count += 1
    ensure(count == base**(m*(n-1)))
    return count, gains, branches

def exception(n):
    # Two goods, first recipient not first in the subsequent order.
    # Compare all reports, even across different cycle policies.
    types = list(product(range(3), repeat=2))
    checks = 0
    for h in range(1,n):
        for final in (False, True):
            table = {b: outcomes(b,h,False,final)[0] for b in product(types,repeat=n)}
            for b, states in table.items():
                for i,v in enumerate(b):
                    def util(z):
                        return sum(x for j,x in enumerate(v) if z[i] & (1 << j))
                    for report in types:
                        alt = table[b[:i]+(report,)+b[i+1:]]
                        ensure(min(map(util,states)) >= max(map(util,alt)))
                        checks += 1
    return checks

def prefix(n, m, choice, h, final, priority=False):
    agents = tuple(range(n))
    def pick(s):
        return choice[s] if choice is not None else min(s)
    q = pick(agents)
    p = pick(tuple(i for i in agents if i != h))
    witness = (0,)*m
    if q != p:
        i, t, fake = p, 1, (1,1)
    elif n >= 3:
        i = pick(tuple(j for j in agents if j not in (h,p)))
        t, fake = 2, (1,1,1)
    else:
        # The two-agent split start is covered by the suffix test.
        raise ValueError("not a prefix case")
    tests = seen = 0
    for rows in product(product(range(2), repeat=m), repeat=n-1):
        def run(b):
            return outcomes(rows[:i]+(b,)+rows[i:], h, priority, final, choice)[0]
        lie = run(fake + (0,)*(m-len(fake)))
        ensure(all(a[i] & (1 << t) for a in lie))
        if rows == (witness,)*(n-1):
            truth = run(tuple(int(k == t) for k in range(m)))
            ensure(all(not (a[i] & (1 << t)) for a in truth))
            seen += 1
        tests += 1
    ensure(seen == 1 and tests == 2**(m*(n-1)))
    return tests

def prefix_checks():
    # Every nonempty subset of three agents, all stationary choice maps.
    sets = [tuple(i for i in range(3) if mask & (1 << i)) for mask in range(1,8)]
    count = 0
    for choices in product(*sets):
        c = dict(zip(sets, choices))
        for h in range(3):
            for final in (False, True):
                count += prefix(3,3,c,h,final)
    print("prefix n=3 m=3 all 24 maps, all first agents: tests=%d" % count)
    for n,m in [(2,5),(3,4),(4,3)]:
        count = 0
        for final in (False, True):
            for h in range(n if n > 2 else 1):
                count += prefix(n,m,None,h,final)
            count += prefix(n,m,None,0,final,True)
        print("prefix n=%d m=%d fixed orders and outgoing priority: tests=%d" %
              (n,m,count))

if __name__ == "__main__":
    prefix_checks()
    print("Binary suffix checks:")
    for n,m,base in [(2,2,3),(2,5,3),(3,2,3),(3,3,3),(3,4,2),
                     (4,3,2),(4,4,2)]:
        modes = [(0,False,False),(0,False,True),(0,True,False),(0,True,True)]
        if m > 2:
            modes += [(h,False,False) for h in range(1,n)]
        rows = [check(n,m,base,*mode) for mode in modes]
        print("n=%d m=%d alphabet=0..%d modes=%d tests=%d strict=%d forks=%d" %
              (n,m,base-1,len(modes),*map(sum,zip(*rows))))
    for n in (2,3):
        print("two-good exception n=%d comparisons=%d" % (n,exception(n)))
    print("All finite checks passed.")
