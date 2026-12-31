"""The constant G = 4^(2/3) Var Z of the taut string, Z = argmax(W(t) - t^2).

Two independent formulas for Var Z, both with the Airy function on the imaginary axis:
  Janson, arXiv:1209.3867, (1.5) with gamma = 1
  Groeneboom's density f(t) = g(t) g(-t) / 2, where g has Fourier transform 2^(1/3) / Ai(i s 2^(-1/3))
Run: python3 chernoff.py   (needs mpmath, takes a few seconds)
"""
import cmath

from mpmath import airyai, linspace, mp, mpc, mpf, pi, quad

mp.dps = 30
third = mpf(1) / 3
integral = quad(lambda y: 2 * (y / airyai(mpc(0, y)) ** 2).imag, linspace(0, 40, 41))
janson = 2 ** (-2 * third) / (6 * pi) * integral

ds, dt = 0.05, 0.02
c = 2.0 ** (1 / 3)
s = [k * ds for k in range(-1000, 1001)]
a = [complex(c / airyai(mpc(0, x / c))) for x in s]
t = [k * dt for k in range(-150, 151)]
g = [sum(w * cmath.exp(-1j * x * y) for w, x in zip(a, s)).real * ds / (2 * cmath.pi) for y in t]
f = [x * y / 2 for x, y in zip(g, reversed(g))]
mass = sum(f) * dt
density = sum(y * y * w for y, w in zip(t, f)) * dt

G = 4 ** (2 * third) * janson
print("Var Z, Janson's integral   ", mp.nstr(janson, 15))
print("Var Z, Groeneboom's density", round(density, 12), " total mass", round(mass, 12))
print("G                          ", mp.nstr(G, 15))
print("bounds in Lean             ", mp.nstr(pi ** (-2 * third), 6), mp.nstr((mpf(3) / 4) ** (2 * third), 6))
