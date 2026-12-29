"""Audit the normalization at 3 and the expected cubic symbol at 2."""
import verify_form_law as forms
from math import gcd

test = forms.cube_test
moved = 0
checked = 0


def audit(X, Y, p):
    global moved, checked
    outcome = test(X, Y, p)
    if p == 101:
        assert outcome and (20**3-20-1) % p == 0
        return outcome
    k = (X*X+23*Y*Y)//p
    if k==4:
        assert X%2==Y%2==0
        X,Y,k = X//2,Y//2,1
    assert k in (1,8)
    if Y%3==0:
        X,Y = -801*X+2990*Y,-130*X-801*Y
        k*=101**3
        moved+=1
    assert X*X+23*Y*Y == k*p and gcd(X,Y)==1 and Y%3
    assert k*k%9==1 and gcd(k,Y)==1
    assert outcome == test(X, Y, p)
    # B = X-3sY, s = 1+2 omega. Dividing by s leaves the residue modulo 2 unchanged.
    e=int(k%2==0)
    A,B=(X-3*Y)//(2**e),-6*Y//(2**e)
    assert (A%2,B%2)!=(0,0)
    if X%3==0:
        assert (p*p+1-8*Y*Y)%9==0
    assert (B%2==0)==outcome
    checked+=1
    return outcome


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    forms.verify(1_000_000, audit)
    print("Representations outside p=101:", checked)
    print("Changes of variables at 3:", moved)
