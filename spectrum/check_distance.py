#!/usr/bin/env python3
"""Exact error-correction probabilities. Integer arithmetic, no packages."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, prod


@lru_cache(None)
def prob(k, e, targets):
    """Condition on how many rows split, then impose three distances."""
    def tail(s, rate):
        p, q = rate.numerator, rate.denominator
        return Q(sum(comb(s, i) * p**i * (q-p)**(s-i) for i in range(2*e+1,s+1)), q**s)
    return sum(comb(k,s)*prod(tail(s,t) for t in targets)
               for s in range(k+1))/2**k


def verify(rates, e, bound):
    """A second calculation. Propagate the three capped distances together."""
    cap = 2*e+1
    step = Counter({(0,0,0): Q(1,2)})
    for bits in product(range(2),repeat=3):
        step[bits] += prod(r if b else 1-r for r,b in zip(rates,bits))/2
    assert sum(step.values()) == 1
    den = 2*prod(t.denominator for t in rates)
    assert all(den%v.denominator == 0 for v in step.values())
    step = {x:int(v*den) for x,v in step.items()}
    dp = {(0,0,0):1}
    for k in range(1,bound+1):
        after = Counter()
        for x,mass in dp.items():
            for y,count in step.items():
                after[tuple(min(a+b,cap) for a,b in zip(x,y))] += mass*count
        dp = after
        assert Q(dp[(cap,)*3],den**k) == prob(k,e,rates)
    return bound


if __name__ == '__main__':
    counts = 0
    for target, t in [('Cubic', Q(22,23)), ('All', Q(44,69))]:
        rates = (Q(10,11),Q(22,23),t)
        assert prob(1,0,rates) == (Q(220,529) if target == 'Cubic' else Q(440,1587))
        for e in range(3):
            cuts = [next(k for k in range(1,120) if prob(k,e,rates) >= c)
                    for c in (Q(95,100), Q(99,100), Q(999,1000))]
            counts += verify(rates,e,max(cuts))
            print(target, 'errors', e, 'first k for 95%, 99%, 99.9%', cuts)
    print('Exact joint distance checks:',counts)
