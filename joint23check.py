#!/usr/bin/env python3
"""Exact finite checks for the supplement on rational traces of J0(23).
Usage: python3 joint23check.py [Euler product cutoff]. No external modules.
"""
from fractions import Fraction as Q
import sys
from trace23 import primes, series


def projective_order(a,b,p):
    # Recurrence for the coefficient of F in F^n modulo F^2-(a+b phi)F+p.
    r,s=(1,0),(0,0)
    for j in range(1,531):
        if r==(0,0):
            return j
        x,y=r
        r,s=((a*x+b*y+s[0])%23,(a*y+b*x+b*y+s[1])%23),(-p*x,-p*y)
    raise ArithmeticError("order")


def check_small():
    c=series(13)
    assert [c(p) for p in (2,3,5,7,11,13)]==[(-1,1),(1,-2),(-2,2),(0,2),(-2,-2),(3,0)]
    assert [projective_order(*c(p),p) for p in (2,5)] == [264,265]
    print("Projective orders at 2 and 5 modulo 23 are 264 and 265.")
    assert (-30)%5==0 and 6%5!=0
    assert pow((-12)%5,2,5)==4
    assert 2+15*4+20*2+24*0 == 102
    assert Q(3*100,240)+Q(9*2,240)*Q(13,12)==Q(213,160)
    assert Q(1)+Q(4,5*24)*Q(25,24)==Q(149,144)
    # Independent trace distribution for GL_2(F5) and the first B digit at 5.
    matrices=[(a,b,c,d) for a in range(5) for b in range(5)
               for c in range(5) for d in range(5) if (a*d-b*c)%5]
    hit=sum((x*(a-d)+b*z+c*y)%5==0 for a,b,c,d in matrices
            for x in range(5) for y in range(5) for z in range(5))
    assert len(matrices)==480 and Q(5*hit,480*125)==Q(31,30)
    print("Ramified factor at 5, first precision",Q(5*hit,480*125))


def inert(l):
    L=1+Q(1,l*(l+1))
    minus=Q(l*l,l*l-1)
    return minus+2*(l*l*L-l*(l*l+1))/(l*l*(l**4-1)),minus


def split(l):
    L=1+Q(1,l*(l+1))
    return (l**3*(l**3-l-1)+l*l*L-l)/(l*(l*l-1))**2


def generic(l):
    return split(l) if l%5 in (1,4) else sum(inert(l))/2


def product_interval(n):
    assert n>=23
    plus,minus=inert(23)
    joint=Q(14,9)*plus+minus
    assert joint==Q(38687357,15111360)
    correction=joint-Q(23,9)*(plus+minus)/2
    assert correction==Q(-529,12089088)
    print("23 (+,-):",plus,minus,"joint 2,23:",joint,"correction:",correction)
    prefactor=joint*Q(213,160)*Q(149,144)*Q(15829,14400)
    print("Exceptional joint limit:",prefactor)
    # Directed rounding of a rational interval in fixed-point radix 10^18.
    B=10**18
    lo=hi=B
    for p in [1,*primes(n)]:
        if p in (2,3,5,11,23):
            continue
        f=prefactor if p==1 else generic(p)
        if p>1:
            assert 1<=f<=1+Q(2,p*p)
        lo=lo*f.numerator//f.denominator
        hi=(hi*f.numerator+f.denominator-1)//f.denominator
    # exp(sum_{m>n} 2/m^2) <= exp(2/n) <= n/(n-2).
    hi=(hi*n+n-3)//(n-2)
    print(f"Rigorous interval, cutoff {n}:")
    print(f"{lo}/{B} <= arithmetic limit <= {hi}/{B}")
    print("Display approximation:",lo/B,hi/B)


if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run without -O.")
    check_small()
    product_interval(int(sys.argv[1]) if len(sys.argv)>1 else 1000000)
