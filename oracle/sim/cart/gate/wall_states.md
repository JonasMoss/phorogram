# Incoming walls for the final signed cuts

[wall_states.csv](wall_states.csv) contains four selected nodes from the
[approximate length-33, state-9 pilot](README.md#sampling-method), seed 57509.
Build `/tmp/gate` as in [Reproduction](README.md#reproduction) and run

```sh
/tmp/gate 33 9 4 16 256 1346 --states |
  grep -E '^(name|d2_p4_i4221_4788|d1_p29_i3066_3380|d2_p69_i1030_1356|d2_p1346_i3213_3494),' |
  diff -u wall_states.csv -
```

The unfiltered command visits the signed tree down to eight cuts. It emits
each surviving, non-forced node with one or two cuts left, after the
[three-wall test](../../../notes/cart-walls.md#1-keep-two-endpoint-constraints-and-one-other-constraint)
and before inspecting the current contrasts. It limits output to intervals
in $[0,19]$. Neither of the initial walls reaches their interior since the
left reach is zero and the right reach is 14. The name encodes remaining
cuts (`d`), one-based path number (`p`) and the two original mesh indices
(`i`, measured from zero).

The child is $[0,\ell]$ in physical units, with $\ell$ in `length`. Subtract
the child's noise chord, extended to all ancestor endpoints, so the child
has zero noise at both ends. Groups 1, 2 and 3 give the left contact,
right contact and extra wall respectively. A blank group imposes no test.
For each group, `a,b` are ancestor endpoints relative to the child's left
end, `wa,wb` are their noise ordinates after subtraction and `m` is the
ancestor's signed maximum. With $p=(x-a)/(b-a)$ use the ceiling
$$
(1-p)w_a+p w_b-\tfrac12(x-a)(b-x)+m\sqrt{(b-a)p(1-p)}
$$
only for $1/4\le p\le 3/4$.

Paths 4 and 29 give two-contact examples. On path 69 all three ceilings
uniquely minimize at interior sites on each of the 4, 8, 12 and 16
subinterval grids. On path 1346 try 16 subintervals, a signed winner
at site 6 of height $0.074$ and its right child. The departing left wall
at site 11 and the inherited extra at site 13 each improve on both
retained contacts. The child length is $0.68603515625$, above the forced
cutoff, so its score is discarded. Its survival mass still enters the
parent's integral.

These are diagnostic examples selected for their geometry. The pilot
prunes on its own mesh. Resampling a pinned bridge under the exported
walls on a new grid changes the law. The four rows carry no frequency
weights or continuum error bounds.
