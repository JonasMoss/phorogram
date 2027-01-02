"""Rational checks for the height menu and single-vector obstruction in (SC)."""
from fractions import Fraction as F
from math import factorial

h = F(19, 160)
d = 16*h
tilt = F(2, 5)
pi_lo, pi_hi = F("3.14159"), F("3.14160")


def exponential(x, degree):
    return sum(x**j/factorial(j) for j in range(degree+1))


def integral(t, degree):
    return t*sum((-t*t/2)**j/((2*j+1)*factorial(j)) for j in range(degree+1))


def check_menu():
    loss = F(1, 400)
    for q in range(16, 34):
        v = (q+1)*h/d**2
        b = 8-(q+2)*h/2
        assert b > 0
        loss += 4*(q+1)*v**2/b**2/exponential(b*b/(2*v), 60)
    assert loss < F("0.00251")


def check_cycle():
    # Lower bounds on density and integrated density, respectively.
    for t, density, tail in [(F(".9"), F(".265"), F(".185")),
                             (F("2.155"), F("2.5")/64, F(1, 64))]:
        assert exponential(-t*t/2, 19) > 0 and integral(t, 19) > 0
        assert (exponential(-t*t/2, 19)/density)**2 > 2*pi_hi
        assert (integral(t, 19)/(F(1, 2)-tail))**2 > 2*pi_hi
    assert F(".34460")**2 < h < F(".34461")**2
    assert F("1.77246")**2 > pi_hi
    assert F(".57736")**2 > F(1, 3)
    assert F(".79789")**2 > 2/pi_lo
    g = -(32*h)**2/6+F(".34460")*(32/F("1.77246")+F("2.5")-F(".57736")-F(".79789"))
    assert g > F("4.20")
    assert F(".265")/F(".185") > F("1.43")
    cost = 2*F(".34461")*(F(".9")+8*16*F(".185")**3/(3*F("1.43")))
    assert cost < F(".751")


def check_path_sum():
    assert F(".432")**2 > pi_hi*h/2
    assert (F(".432")+2*tilt*h*h)**2 < F(".52")*d*(1-2*tilt)
    assert tilt**2*(34*h**3+h**3/2)/2 < F(".005")
    assert F("2.237")**2 > 5
    total = F(0)
    for q in range(16, 34):
        x = (F("3.95")*tilt*q*h+max(d, (q-1)*h)**3/150-F(".005")
             - tilt*(F("1.04")+(F(".432")*q*h)**2/F("2.08")))
        assert x > 0
        total += F("2.237")/exponential(x, 12)/(2 if q == 16 else 1)
    assert total < F(".991")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_menu()
    check_cycle()
    check_path_sum()
    print("Height menu and one-vector comparisons passed")
