"""What share of the hindsight gain can a bandwidth rule for kernel estimates get?

Evaluates the variances in Theorem 2.1 of Hall and Marron (1987, PTRF 74, p. 570) for the normal
density and the Gaussian kernel. With h0 the best fixed bandwidth and h^ the best one in hindsight,
the share of a rule h is 1 - var(h - h^)/var(h0 - h^). The efficient rule is that of Hall and
Johnstone (1992, p. 483), who give 0.316 for its variance over that of cross-validation.
Used in literature/bins-and-penalties.md. Run: python3 kernel.py
"""
import numpy as np

z = np.linspace(-12, 12, 4801)
integral = lambda g: np.trapezoid(g, z)
K = np.exp(-z * z / 2) / np.sqrt(2 * np.pi)
f, L, f2 = K, z * z * K, (z * z - 1) * K  # density, L=-zK', f''
k = integral(z * z * K) / 2
c0 = (integral(K**2) / (4 * k * k * integral(f2**2))) ** 0.2
smooth = np.array([integral(np.interp(y + z, z, K, 0, 0) * (K - L)) for y in z])
linear = (4 * k * c0) ** 2 * (integral(f2**2 * f) - integral(f2 * f) ** 2)
quadratic = (2 / c0) ** 3 * integral(f * f)
fixed = quadratic * integral(smooth**2) + linear
cv = quadratic * integral(L**2) + linear
print(f"efficient/cv {linear / cv:.3f}")
print(f"normal density:  share of cv {1 - cv / fixed:.2f}, of the efficient rule {1 - linear / fixed:.2f}")
# White noise with a Gaussian kernel, any smooth signal (Hall and Johnstone 1992, 4.4.4-4.4.5):
# excess loss 1+c with c=3/2 for cv and 0 for the efficient rule. The best fixed bandwidth has
# 1/(1-0.458^2), from the correlation of the efficient rule with hindsight.
best = 1 / (1 - 0.458**2)
print(f"white noise:     share of cv {1 - 2.5 / best:.2f}, of the efficient rule {1 - 1 / best:.2f}")
