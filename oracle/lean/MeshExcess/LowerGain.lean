module

public import MeshExcess.LowerLocal

/-! # The gain from a knot at the peak

Section 3 of `oracle/notes/wip/mesh-lower.md`, steps (d) and (e). The knots u and v next to the
knots close to e are low and at distance about 1. So it is cheaper by √r/25 to put a single knot at
e between u and v (`Site.gain`, Lemma 3). -/

noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpCount.Mesh

variable {p W : ℕ → ℝ} {μ : ℝ} {S : Set ℕ} {M e a b u v m n : ℕ} {π : Finset ℕ} {P Q : ℝ}

/-- (d): lower bounds for the cost on the left, first for all heights of u, then if u is high. -/
theorem left_low (h : IsMesh p μ) (ha : a ∈ π) (hu : u ∈ π) (u1 : a ≤ u) (u2 : u < m)
    (ubin : total p W π u m = binCost p W u m) (a2 : p a ≤ P - 1)
    (a4 : ∀ k ∈ π, a < k → P - 1 < p k) (hue : p u ≤ P - (1 - 1/1000))
    (hm2 : -(1/1000) ≤ p m - P) (fa : W a - (Q - 1/5) ≤ 1/10^6) :
    ((P - p a - 1)^3 + (998/1000)^3)/12 + (W m - W a)^2/(p m - p a) ≤ total p W π a m ∧
    (-0.05 < W u - Q → ((P - p a - 1)^3 + (998/1000)^3)/12 + 0.0224/(P - p a - 1 + 0.001) ≤
      total p W π a m) := by
  have mono := h.mono
  have hx : 0 ≤ P - p a - 1 := by linarith
  have cube {L : ℝ} (hL : 998/1000 ≤ L) : (998/1000)^3 ≤ L^3 :=
    pow_le_pow_left₀ (by norm_num) hL 3
  rcases u1.eq_or_lt with h' | h'
  · rw [← h'] at ubin ⊢
    constructor
    · rw [ubin, binCost]
      have := pow_add_pow_le hx (show (0:ℝ) ≤ 998/1000 by norm_num) three_ne_zero
      have := pow_le_pow_left₀ (by linarith) (show P - p a - 1 + 998/1000 ≤ p m - p a by
        linarith [hm2]) 3
      linarith
    · intro h1; norm_num at h1; linarith [fa]
  · obtain ⟨t, ht, t1, -, -, t4⟩ := first_bin (W := W) h ha hu h'
    have c1 : (P - p a - 1)^3 ≤ (p t - p a)^3 :=
      pow_le_pow_left₀ hx (by linarith [a4 t ht t1]) 3
    have c2 := cube (L := p m - p u) (by linarith [hm2])
    have l1 : 0 < p u - p a := sub_pos.2 (mono h')
    have l2 : 0 < p m - p u := sub_pos.2 (mono u2)
    rw [total_add π h'.le u2.le, ubin, binCost]
    constructor
    · have h6 := add_sq_div_le (x := W u - W a) (y := W m - W u) l1 l2
      rw [sub_add_sub_cancel', sub_add_sub_cancel'] at h6
      linarith
    · intro h1
      have h2 : 0.0224/(P - p a - 1 + 0.001) ≤ (W u - W a)^2/(p u - p a) := by
        refine div_le_div₀ (sq_nonneg _) ?_ l1 (by norm_num; linarith)
        norm_num at h1 ⊢; nlinarith [fa]
      have h3 : 0 ≤ (W m - W u)^2/(p m - p u) := by positivity
      linarith

/-- (d): the same on the right. -/
theorem right_low (h : IsMesh p μ) (hb : b ∈ π) (hv : v ∈ π) (v2 : v ≤ b)
    (v1 : n < v) (vbin : total p W π n v = binCost p W n v) (b2 : P + 1 ≤ p b)
    (b4 : ∀ k ∈ π, k < b → p k < P + 1) (hve : P + (1 - 1/1000) ≤ p v)
    (hn2 : p n - P ≤ 1/1000) (fb : W b - (Q - 1/5) ≤ 1/10^6) :
    ((p b - P - 1)^3 + (998/1000)^3)/12 + (W b - W n)^2/(p b - p n) ≤ total p W π n b ∧
    (-0.05 < W v - Q → ((p b - P - 1)^3 + (998/1000)^3)/12 + 0.0224/(p b - P - 1 + 0.001) ≤
      total p W π n b) := by
  have mono := h.mono
  have hy : 0 ≤ p b - P - 1 := by linarith
  have cube {L : ℝ} (hL : 998/1000 ≤ L) : (998/1000)^3 ≤ L^3 :=
    pow_le_pow_left₀ (by norm_num) hL 3
  rcases v2.eq_or_lt with h' | h'
  · rw [h'] at vbin ⊢
    constructor
    · rw [vbin, binCost]
      have := pow_add_pow_le hy (show (0:ℝ) ≤ 998/1000 by norm_num) three_ne_zero
      have := pow_le_pow_left₀ (by linarith) (show p b - P - 1 + 998/1000 ≤ p b - p n by
        linarith [hn2]) 3
      linarith
    · intro h1; norm_num at h1; linarith [fb]
  · obtain ⟨t, ht, -, t1, -, t4⟩ := last_bin (W := W) h hv hb h'
    have c1 : (p b - P - 1)^3 ≤ (p b - p t)^3 :=
      pow_le_pow_left₀ hy (by linarith [b4 t ht t1]) 3
    have c2 := cube (L := p v - p n) (by linarith [hn2])
    have l1 : 0 < p b - p v := sub_pos.2 (mono h')
    have l2 : 0 < p v - p n := sub_pos.2 (mono v1)
    rw [total_add π v1.le h'.le, vbin, binCost]
    constructor
    · have h6 := add_sq_div_le (x := W v - W n) (y := W b - W v) l2 l1
      rw [sub_add_sub_cancel', sub_add_sub_cancel'] at h6
      linarith
    · intro h1
      have h2 : 0.0224/(p b - P - 1 + 0.001) ≤ (W b - W v)^2/(p b - p v) := by
        refine div_le_div₀ (sq_nonneg _) ?_ l1 (by norm_num; linarith)
        norm_num at h1 ⊢; nlinarith [fb]
      have h3 : 0 ≤ (W v - W n)^2/(p v - p n) := by positivity
      linarith

namespace Site
variable (s : Site p W μ S M π e)
include s

/-- **Lemma 3.** A single knot at the peak is cheaper by √r/25. -/
theorem gain : ∃ u ∈ π, ∃ v ∈ π, u < e ∧ e < v ∧ p e - p u ≤ 1.9 ∧ p v - p e ≤ 1.9 ∧
    binCost p W u e + binCost p W e v + √(p (e+1) - p e)/25 ≤ total p W π u v := by
  classical
  obtain ⟨a, ha, b, hb, a1, b1, a2, b2, a3, b3, a4, b4, hU⟩ := s.ends
  have mono := s.mesh.mono
  have hq := Real.sqrt_nonneg (p (e+1) - p e)
  -- the first and the last knot near e
  let N := π.filter fun k => |p k - p e| ≤ 1/1000
  have hN : N.Nonempty := by
    obtain ⟨k, hk, h⟩ := s.has_near; exact ⟨k, Finset.mem_filter.2 ⟨hk, h⟩⟩
  obtain ⟨hm, m1⟩ := Finset.mem_filter.1 (N.min'_mem hN)
  obtain ⟨hn, n1⟩ := Finset.mem_filter.1 (N.max'_mem hN)
  have hmn : N.min' hN ≤ N.max' hN := N.min'_le _ (N.max'_mem hN)
  have hmin : ∀ k ∈ π, |p k - p e| ≤ 1/1000 → N.min' hN ≤ k := fun k hk h =>
    N.min'_le _ (Finset.mem_filter.2 ⟨hk, h⟩)
  have hmax : ∀ k ∈ π, |p k - p e| ≤ 1/1000 → k ≤ N.max' hN := fun k hk h =>
    N.le_max' _ (Finset.mem_filter.2 ⟨hk, h⟩)
  generalize N.min' hN = m at *
  generalize N.max' hN = n at *
  have wm := (s.good.2 m (s.least.le m hm) fun h => s.least.avoid m hm (h ▸ s.mem)).1 m1
  have wn := (s.good.2 n (s.least.le n hn) fun h => s.least.avoid n hn (h ▸ s.mem)).1 n1
  have m2 := abs_le.1 m1
  have n2 := abs_le.1 n1
  have ham : a < m := mono.lt_iff_lt.1 (by linarith [m2.1])
  have hnb : n < b := mono.lt_iff_lt.1 (by linarith [n2.2])
  have hma : 0 < p m - p a := sub_pos.2 (mono ham)
  have hbn : 0 < p b - p n := sub_pos.2 (mono hnb)
  have da : |p a - p e| = p e - p a := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  have db : |p b - p e| = p b - p e := abs_of_nonneg (by linarith)
  have fa := abs_le.1 (s.flat (s.least.le a ha) (by rw [da]; linarith) (by rw [da]; linarith))
  have fb := abs_le.1 (s.flat (s.least.le b hb) (by rw [db]; linarith) (by rw [db]; linarith))
  -- the knot u before m
  obtain ⟨u, hu, u1, u2, u3, -⟩ := last_bin (W := W) s.mesh ha hm ham
  have ubin := total_bin (p := p) (W := W) hu hm u2 fun k hk h => by
    by_contra hc; exact absurd (u3 k hk (not_le.1 hc)) (not_le.2 h)
  have hue : p u ≤ p e - (1 - 1/1000) := by
    have h1 := mono u2
    by_contra h
    have h2 : |p u - p e| ≤ 1/1000 := by
      by_contra h3
      refine s.no_mid hu (not_le.1 h3) (abs_lt.2 ⟨by linarith, by linarith [m2.2]⟩)
    exact absurd (hmin u hu h2) (not_le.2 u2)
  -- the knot v after n
  obtain ⟨v, hv, v1, v2, v3, -⟩ := first_bin (W := W) s.mesh hn hb hnb
  have vbin := total_bin (p := p) (W := W) hn hv v1 v3
  have hve : p e + (1 - 1/1000) ≤ p v := by
    have h1 := mono v1
    by_contra h
    have h2 : |p v - p e| ≤ 1/1000 := by
      by_contra h3
      refine s.no_mid hv (not_le.1 h3) (abs_lt.2 ⟨by linarith [n2.1], by linarith⟩)
    exact absurd (hmax v hv h2) (not_le.2 v1)
  -- both sides
  have hx : 0 ≤ p e - p a - 1 := by linarith
  have hy : 0 ≤ p b - p e - 1 := by linarith
  have sqa : 0.0399996/(p e - p a - 1 + 1.001) ≤ (W m - W a)^2/(p m - p a) := by
    refine div_le_div₀ (sq_nonneg _) ?_ hma (by norm_num; linarith [m2.2])
    norm_num; nlinarith [abs_nonneg (p m - p e), fa.2]
  have sqb : 0.0399996/(p b - p e - 1 + 1.001) ≤ (W b - W n)^2/(p b - p n) := by
    refine div_le_div₀ (sq_nonneg _) ?_ hbn (by norm_num; linarith [n2.1])
    norm_num; nlinarith [abs_nonneg (p n - p e), fb.2]
  have left := left_low (W := W) s.mesh ha hu u1 u2 ubin a2 a4 hue m2.1 fa.2
  have right := right_low (W := W) s.mesh hb hv v2 v1 vbin b2 b4 hve n2.2 fb.2
  -- numbers
  have hmid := total_nonneg (W := W) s.mesh hm hn hmn
  rw [total_add π ham.le (hmn.trans hnb.le), total_add π hmn hnb.le] at hU
  have lowL := side_low hx ((add_le_add_right sqa _).trans left.1)
  have lowR := side_low hy ((add_le_add_right sqb _).trans right.1)
  have xL := lowL.2 (by have := lowR.1; norm_num at this hU ⊢; linarith)
  have xR := lowR.2 (by have := lowL.1; norm_num at this hU ⊢; linarith)
  have kL : W u - W e ≤ -0.05 := by
    by_contra h
    have h1 := neighbour_low hx (left.2 (not_le.1 h))
    have := lowR.1; norm_num at this hU h1; linarith
  have kR : W v - W e ≤ -0.05 := by
    by_contra h
    have h1 := neighbour_low hy (right.2 (not_le.1 h))
    have := lowL.1; norm_num at this hU h1; linarith
  have pau := mono.monotone u1
  have pvb := mono.monotone v2
  norm_num at xL xR
  have bottom {l : ℕ} (hl : l ≤ M) (h1 : 1 - 1/1000 ≤ |p l - p e|) (h2 : |p l - p e| ≤ 2) :
      -0.2001 ≤ W l - W e := by
    rcases le_total |p l - p e| 1 with h | h
    · have := (s.good.2 l hl (s.ne_of_far (by linarith))).2.2.1 h1 h
      norm_num at this ⊢; linarith
    · have := (abs_le.1 (s.flat hl h (by linarith))).1
      norm_num at this ⊢; linarith
  have du : |p u - p e| = p e - p u := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  have dv : |p v - p e| = p v - p e := abs_of_nonneg (by linarith)
  have gL := move_gain (α := p m - p u) (β := p e - p u) (s := |p m - p e|)
    (q := √(p (e+1) - p e)) (h := W m - W e) (k := W u - W e) (by norm_num; linarith [m2.1])
    (by norm_num; linarith [m2.2]) (by norm_num at m1 ⊢; exact m1)
    (le_of_eq (by rw [abs_sub_comm]; congr 1; ring)) hq wm
    (bottom (s.least.le u hu) (by rw [du]; linarith) (by rw [du]; linarith)) kL
  have gR := move_gain (α := p v - p n) (β := p v - p e) (s := |p n - p e|)
    (q := √(p (e+1) - p e)) (h := W n - W e) (k := W v - W e) (by norm_num; linarith [n2.2])
    (by norm_num; linarith [n2.1]) (by norm_num at n1 ⊢; exact n1)
    (le_of_eq (by congr 1; ring)) hq wn
    (bottom (s.least.le v hv) (by rw [dv]; linarith) (by rw [dv]; linarith)) kR
  refine ⟨u, hu, v, hv, mono.lt_iff_lt.1 (by linarith), mono.lt_iff_lt.1 (by linarith),
    by norm_num; linarith, by norm_num; linarith, ?_⟩
  rw [total_add π u2.le (hmn.trans v1.le), total_add π hmn v1.le, ubin, vbin]
  simp only [binCost]
  rw [show (W e - W u)^2 = (W u - W e)^2 by ring,
    show (W v - W n)^2 = (W n - W v)^2 by ring]
  norm_num at gL gR; linarith

end Site

end OracleCount.MeshExcess
