# Referee report on ratio-one.md

One agent, independent of the author, read [the note](../notes/ratio-one.md) before its revision. This is a summary. The repairs were not reread by the referee.

| Statement | Verdict |
|---|---|
| Theorem 1 | Correct. The order of the constants in step 3 is consistent |
| Corollary 2 | Correct. $c_0$ depends on $\alpha$ and $s$ too |
| Theorem 3 | Correct. The remark on random prices needed two more assumptions |
| Theorem 4 | Correct |
| Item 1 of grid-general.md, 5.5, is false as stated | Correct, for means |
| Table in section 7, (i) for power-small pilots | Gap, repaired: the proof for equal prices in both problems is now at the end of section 4 |

**The failed cases in the note's own test** break the condition $\sqrt{t_1}\ll D_0^{-3}$ of the proof. With $\sqrt{t_1}D_0^3\approx0.3$ separate code found the forced knot in 120 of 120 paths, and in at most 10 of 40 when the condition was broken.

**Also checked by separate code.** The structure of near ties in step 4 by brute force, Theorem 3 on 3000 random instances, and the growth of the cost in Theorem 4.

**Not refereed.** Results quoted from grid-law.md and many-knots-rate.md, the simulation tables of section 6 except one entry, and the heuristics.
