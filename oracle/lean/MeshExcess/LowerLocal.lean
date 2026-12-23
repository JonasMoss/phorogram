module

public import MeshExcess.LowerScalar

/-! # A least partition without a knot at the peak

Section 3 of `oracle/notes/wip/mesh-lower.md`, steps (a) to (c). The path has a peak at the mesh
point e, and π is least among the partitions without knots in S, where e is in S and the other
points of S are far away. Then π has a cheap part around e (`Site.ends`) and has knots very close to
e (`Site.has_near`). -/

noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpCount.Mesh

/-- The setting of Lemma 3. -/
structure Site (p W : ℕ → ℝ) (μ : ℝ) (S : Set ℕ) (M : ℕ) (π : Finset ℕ) (e : ℕ) : Prop where
  mesh : IsMesh p μ
  small : μ ≤ 1/10^10
  centre : IsCentre p M e
  good : Good p W M e
  mem : e ∈ S
  far : ∀ k ∈ S, k ≠ e → 19.4 < |p k - p e|
  least : Least p W S M π

variable {p W : ℕ → ℝ} {μ : ℝ} {S : Set ℕ} {M e a b k : ℕ} {π : Finset ℕ}

/-- The first bin of a partition from a to k, and Cauchy's inequality for all bins. -/
theorem first_bin (h : IsMesh p μ) (ha : a ∈ π) (hk : k ∈ π) (hak : a < k) :
    ∃ b ∈ π, a < b ∧ b ≤ k ∧ (∀ j ∈ π, a < j → b ≤ j) ∧
      (p b - p a)^3/12 + (W k - W a)^2/(p k - p a) ≤ total p W π a k := by
  have h1 := lt_hi hk hak
  have h2 : ∀ j ∈ π, a < j → hi π a ≤ j := fun j hj h => hi_le hj h
  refine ⟨hi π a, hi_mem hk hak, h1, h2 k hk hak, h2, ?_⟩
  have h3 := h2 k hk hak
  have hb := hi_mem hk hak
  rw [total_add π h1.le h3, total_bin ha hb h1 h2, binCost]
  have p1 : 0 < p (hi π a) - p a := sub_pos.2 (h.mono h1)
  rcases h3.eq_or_lt with h4 | h4
  · rw [← h4]; simp [total, tot_self]
  · have h5 := total_ge_sq (W := W) h hb hk h3
    have h6 := add_sq_div_le (x := W (hi π a) - W a) (y := W k - W (hi π a)) p1
      (sub_pos.2 (h.mono h4))
    rw [sub_add_sub_cancel', sub_add_sub_cancel'] at h6
    linarith

/-- The last bin of a partition from k to b, and Cauchy's inequality for all bins. -/
theorem last_bin (h : IsMesh p μ) (hk : k ∈ π) (hb : b ∈ π) (hkb : k < b) :
    ∃ u ∈ π, k ≤ u ∧ u < b ∧ (∀ j ∈ π, j < b → j ≤ u) ∧
      (p b - p u)^3/12 + (W b - W k)^2/(p b - p k) ≤ total p W π k b := by
  have hx : k ≤ b - 1 := by omega
  have h1 : lo π (b-1) < b := by have := lo_le π (b-1); omega
  have h2 : ∀ j ∈ π, j < b → j ≤ lo π (b-1) := fun j hj h => le_lo hj (by omega)
  have h3 := h2 k hk hkb
  have hu := lo_mem hk hx
  refine ⟨lo π (b-1), hu, h3, h1, h2, ?_⟩
  rw [total_add π h3 h1.le, total_bin hu hb h1 fun j hj h => by
    by_contra hc; exact absurd (h2 j hj (not_le.1 hc)) (not_le.2 h), binCost]
  have p1 : 0 < p b - p (lo π (b-1)) := sub_pos.2 (h.mono h1)
  rcases h3.eq_or_lt with h4 | h4
  · rw [← h4]; simp [total, tot_self]
  · have h5 := total_ge_sq (W := W) h hk hu h3
    have h6 := add_sq_div_le (x := W (lo π (b-1)) - W k) (y := W b - W (lo π (b-1)))
      (sub_pos.2 (h.mono h4)) p1
    rw [sub_add_sub_cancel', sub_add_sub_cancel'] at h6
    linarith

namespace Site
variable (s : Site p W μ S M π e)
include s

theorem gap_pos : 0 < p (e+1) - p e := sub_pos.2 (s.mesh.lt e)

theorem gap_le : p (e+1) - p e ≤ 1/10^10 := (s.mesh.gap e).trans s.small

theorem root_le : √(p (e+1) - p e) ≤ 1/10^5 := by
  rw [Real.sqrt_le_left (by norm_num)]; exact s.gap_le.trans (by norm_num)

theorem ne_of_far {l : ℕ} (h : 0 < |p l - p e|) : l ≠ e := by
  rintro rfl; simp at h

/-- The path is flat away from the peak. -/
theorem flat {l : ℕ} (hl : l ≤ M) (h1 : 1 ≤ |p l - p e|) (h2 : |p l - p e| ≤ 20) :
    |W l - (W e - 1/5)| ≤ 1/10^6 := by
  have h := (s.good.2 l hl (s.ne_of_far (by linarith))).2.2.2 h1
  rw [max_eq_right (by linarith), add_zero] at h
  rwa [show W l - (W e - 1/5) = W l - W e + 1/5 by ring]

theorem not_mem {l : ℕ} (h0 : 0 < |p l - p e|) (h : |p l - p e| ≤ 19.4) : l ∉ S :=
  fun hl => absurd (s.far l hl (s.ne_of_far h0)) (not_lt.2 h)

/-- The next mesh point after the peak. -/
theorem next : 0 ≤ W (e+1) - W e ∧ W (e+1) - W e ≤ 2/10^5 ∧ e+1 ∉ S := by
  have h1 := s.gap_pos
  have h2 := s.gap_le
  have h3 := s.root_le
  have h4 := Real.sqrt_nonneg (p (e+1) - p e)
  have h5 : |p (e+1) - p e| = p (e+1) - p e := abs_of_pos h1
  have h6 := (s.good.2 (e+1) s.centre.lt (by omega)).1 (by rw [h5]; linarith)
  rw [h5] at h6
  exact ⟨by linarith, by linarith [s.good.1],
    s.not_mem (by rw [h5]; exact h1) (by rw [h5]; norm_num at h2 ⊢; linarith)⟩

/-- A cheap partition to the left of e+1. -/
theorem left_has (haS : a ∉ S) (ha : p a ≤ p e - 1) :
    Has p W S a (e+1) (0.12515 + tail (p e - p a - 1)) := by
  have hm := s.small
  have hg := s.gap_pos
  have hg2 := s.gap_le
  have hM := s.centre.lt
  obtain ⟨n1, n2, n3⟩ := s.next
  have mono := s.mesh.mono
  have hc := s.centre.left
  have dist {l : ℕ} (hl : p l ≤ p e) : |p l - p e| = p e - p l := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  obtain ⟨c, c1, c2, c3⟩ := s.mesh.cross (z := p e - 1) (M := e) (by linarith) (by linarith)
  have c4 := s.mesh.gap c
  have hac : a ≤ c := Nat.lt_succ_iff.1 (mono.lt_iff_lt.1 (ha.trans_lt c3))
  have ht := tail_nonneg (p e - p a - 1)
  -- the bin that ends at e+1
  have near {l : ℕ} (h1 : p l ≤ p e - 1) (h2 : p e - 1.00501 ≤ p l) :
      binCost p W l (e+1) ≤ 0.1247 := by
    have h3 : l < e := mono.lt_iff_lt.1 (by linarith)
    have h4 := s.flat (l := l) (by omega) (by rw [dist (by linarith)]; linarith)
      (by rw [dist (by linarith)]; norm_num at h2 ⊢; linarith)
    rw [abs_le] at h4
    norm_num at hg2 hm h2 h4 n2
    refine near_cost ?_ ?_ (abs_le.2 ⟨?_, ?_⟩) <;> norm_num <;> linarith [h4.1, h4.2]
  by_cases h1 : p c - p a < 1/200
  · refine (Has.bin (by omega) haS n3 (near ha ?_)).mono (by norm_num at ht ⊢; linarith)
    norm_num at hm ⊢; linarith
  have h1 := not_lt.1 h1
  have hbin : Has p W S c (e+1) 0.1247 := by
    refine Has.bin (by omega) (s.not_mem ?_ ?_) n3 (near c2 (by norm_num at hm ⊢; linarith))
    · rw [dist (by linarith)]; linarith
    · rw [dist (by linarith)]; norm_num at hm ⊢; linarith
  -- a flat piece
  have hflat {q : ℕ} (hq : p e - 16.01 ≤ p q) (hqc : 1/200 ≤ p c - p q) :
      Has p W S q c (3/10^5 * (p c - p q)) := by
    refine flat_has s.mesh (z := W e - 1/5) (by norm_num at hm ⊢; linarith) hqc
      (fun l l1 l2 => ?_) (fun l l1 l2 => ?_)
    all_goals
      have l3 := mono.monotone l1
      have l4 := mono.monotone l2
      norm_num at hq
    · refine s.flat (by omega) ?_ ?_ <;> rw [dist (by linarith)] <;> linarith
    · refine s.not_mem ?_ ?_ <;> rw [dist (by linarith)] <;> norm_num <;> linarith
  by_cases h2 : p e - p a - 1 ≤ 15
  · refine ((hflat (by norm_num; linarith) h1).join hac (by omega) hbin).mono ?_
    norm_num at ht ⊢; linarith
  have h2 := not_le.1 h2
  obtain ⟨q, q1, q2, q3⟩ := s.mesh.cross (z := p e - 15) (M := e) (by linarith) (by linarith)
  have q4 := s.mesh.gap q
  norm_num at hm hg2
  have haq : a < q := mono.lt_iff_lt.1 (by linarith)
  have hqc : q < c := mono.lt_iff_lt.1 (by linarith)
  have hfar : Has p W S a q ((p e - p a - 1 - 14)^3/12 + (p e - p a - 1)) := by
    refine Has.bin haq haS (s.not_mem ?_ ?_) (far_cost (by linarith) (by linarith) ?_)
    · rw [dist (by linarith)]; linarith
    · rw [dist (by linarith)]; norm_num; linarith
    · have e1 := s.flat (l := q) (by omega) (by rw [dist (by linarith)]; linarith)
        (by rw [dist (by linarith)]; linarith)
      have e2 := (s.good.2 a (by omega) (by omega)).2.2.2 (by rw [dist (by linarith)]; linarith)
      rw [dist (by linarith)] at e2
      rw [abs_le] at e1 e2 ⊢
      rcases le_total (p e - p a - 20) 0 with h | h
      · rw [max_eq_right h] at e2; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
      · rw [max_eq_left h] at e2; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  refine ((hfar.join haq.le hqc.le (hflat (by norm_num; linarith) (by linarith))).join hac
    (by omega) hbin).mono ?_
  rw [tail, ite_eq_right (not_le.2 h2)]
  norm_num; linarith

/-- A cheap partition to the right of e+1. -/
theorem right_has (haS : a ∉ S) (haM : a ≤ M) (ha : p e + 1 ≤ p a) :
    Has p W S (e+1) a (0.12515 + tail (p a - p e - 1)) := by
  have hm := s.small
  have hg := s.gap_pos
  have hg2 := s.gap_le
  obtain ⟨n1, n2, n3⟩ := s.next
  have mono := s.mesh.mono
  have hc := s.centre.right
  have h0 := mono.monotone (Nat.zero_le e)
  have dist {l : ℕ} (hl : p e ≤ p l) : |p l - p e| = p l - p e := abs_of_nonneg (by linarith)
  norm_num at hm hg2
  obtain ⟨c', c1, c2, c3⟩ := s.mesh.cross' (z := p e + 1) (M := M) (by linarith) (by linarith)
  have c4 := s.mesh.gap c'
  obtain ⟨c, hcc⟩ : ∃ c, c = c'+1 := ⟨_, rfl⟩
  rw [← hcc] at c3 c4
  have hac : c ≤ a := by
    have : c' < a := mono.lt_iff_lt.1 (by linarith)
    omega
  have hec : e+1 < c := mono.lt_iff_lt.1 (by linarith)
  have ht := tail_nonneg (p a - p e - 1)
  -- the bin that starts at e+1
  have near {l : ℕ} (hl : l ≤ M) (h1 : p e + 1 ≤ p l) (h2 : p l ≤ p e + 1.0051) :
      binCost p W (e+1) l ≤ 0.1247 := by
    have h4 := s.flat (l := l) hl (by rw [dist (by linarith)]; linarith)
      (by rw [dist (by linarith)]; norm_num at h2 ⊢; linarith)
    rw [abs_le] at h4
    norm_num at h2 h4 n2
    refine near_cost ?_ ?_ (abs_le.2 ⟨?_, ?_⟩) <;> norm_num <;> linarith [h4.1, h4.2]
  by_cases h1 : p a - p c < 1/200
  · refine (Has.bin (by omega) n3 haS (near haM ha ?_)).mono (by norm_num at ht ⊢; linarith)
    norm_num; linarith
  have h1 := not_lt.1 h1
  have hbin : Has p W S (e+1) c 0.1247 := by
    refine Has.bin hec n3 (s.not_mem ?_ ?_) (near (by omega) c3 (by norm_num; linarith))
    · rw [dist (by linarith)]; linarith
    · rw [dist (by linarith)]; norm_num; linarith
  -- a flat piece
  have hflat {q : ℕ} (hqM : q ≤ M) (hq : p q ≤ p e + 16.01) (hqc : 1/200 ≤ p q - p c) :
      Has p W S c q (3/10^5 * (p q - p c)) := by
    refine flat_has s.mesh (z := W e - 1/5) (by norm_num; linarith) hqc
      (fun l l1 l2 => ?_) (fun l l1 l2 => ?_)
    all_goals
      have l3 := mono.monotone l1
      have l4 := mono.monotone l2
      norm_num at hq
    · refine s.flat (by omega) ?_ ?_ <;> rw [dist (by linarith)] <;> linarith
    · refine s.not_mem ?_ ?_ <;> rw [dist (by linarith)] <;> norm_num <;> linarith
  by_cases h2 : p a - p e - 1 ≤ 15
  · refine (hbin.join hec.le hac (hflat haM (by norm_num; linarith) h1)).mono ?_
    norm_num at ht ⊢; linarith
  have h2 := not_le.1 h2
  obtain ⟨q', q1, q2, q3⟩ := s.mesh.cross' (z := p e + 15) (M := M) (by linarith) (by linarith)
  have q4 := s.mesh.gap q'
  obtain ⟨q, hqq⟩ : ∃ q, q = q'+1 := ⟨_, rfl⟩
  rw [← hqq] at q3 q4
  have haq : q < a := mono.lt_iff_lt.1 (by linarith)
  have hqc : c < q := mono.lt_iff_lt.1 (by linarith)
  have hfar : Has p W S q a ((p a - p e - 1 - 14)^3/12 + (p a - p e - 1)) := by
    refine Has.bin haq (s.not_mem ?_ ?_) haS (far_cost (by linarith) (by linarith) ?_)
    · rw [dist (by linarith)]; linarith
    · rw [dist (by linarith)]; norm_num; linarith
    · have e1 := s.flat (l := q) (by omega) (by rw [dist (by linarith)]; linarith)
        (by rw [dist (by linarith)]; linarith)
      have e2 := (s.good.2 a haM (by omega)).2.2.2 (by rw [dist (by linarith)]; linarith)
      rw [dist (by linarith)] at e2
      rw [abs_le] at e1 e2 ⊢
      rcases le_total (p a - p e - 20) 0 with h | h
      · rw [max_eq_right h] at e2; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
      · rw [max_eq_left h] at e2; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  refine (hbin.join hec.le hac ((hflat (by omega) (by norm_num; linarith)
    (by linarith)).join hqc.le haq.le hfar)).mono ?_
  rw [tail, ite_eq_right (not_le.2 h2)]
  norm_num; linarith

/-- (a): the part of π between the last knot at distance at least 1 on the left and the first one
on the right. -/
theorem ends : ∃ a ∈ π, ∃ b ∈ π, a < e ∧ e < b ∧ p a ≤ p e - 1 ∧ p e + 1 ≤ p b ∧
    p e - 16 ≤ p a ∧ p b ≤ p e + 16 ∧ (∀ k ∈ π, a < k → p e - 1 < p k) ∧
    (∀ k ∈ π, k < b → p k < p e + 1) ∧ total p W π a b ≤ 0.2503 := by
  have mono := s.mesh.mono
  have hc := s.centre.left
  have hc' := s.centre.right
  have h0 := mono.monotone (Nat.zero_le e)
  have L := s.least
  obtain ⟨c, c1, c2, c3⟩ := s.mesh.cross (z := p e - 1) (M := e) (by linarith) (by linarith)
  obtain ⟨d, d1, d2, d3⟩ := s.mesh.cross' (z := p e + 1) (M := M) (by linarith) (by linarith)
  have ha := lo_mem L.zero (Nat.zero_le c)
  have hac := lo_le π c
  have hb := hi_mem L.last d1
  have hdb := lt_hi L.last d1
  have hA := (mono.monotone hac).trans c2
  have hB : p e + 1 ≤ p (hi π d) := d3.trans (mono.monotone hdb)
  have hA' : ∀ k ∈ π, lo π c < k → p e - 1 < p k := fun k hk h => by
    have : c < k := by by_contra hc; exact absurd (le_lo hk (not_lt.1 hc)) (not_le.2 h)
    exact c3.trans_le (mono.monotone this)
  have hB' : ∀ k ∈ π, k < hi π d → p k < p e + 1 := fun k hk h => by
    have : k ≤ d := by by_contra hc; exact absurd (hi_le hk (not_le.1 hc)) (not_le.2 h)
    exact (mono.monotone this).trans_lt d2
  set a := lo π c
  set b := hi π d
  have hae : a < e := mono.lt_iff_lt.1 (by linarith)
  have heb : e < b := mono.lt_iff_lt.1 (by linarith)
  have hbM := L.le b hb
  have up := L.le_has ha hb (hae.trans heb).le
    ((s.left_has (L.avoid a ha) hA).join (by omega) (by omega)
      (s.right_has (L.avoid b hb) hbM hB))
  -- lower bound
  have hx : 0 ≤ p e - p a - 1 := by linarith
  have hy : 0 ≤ p b - p e - 1 := by linarith
  have low : (p e - p a - 1)^3/12 + (p b - p e - 1)^3/12 ≤ total p W π a b := by
    obtain ⟨u, hu, u1, u2, u3, u4⟩ := first_bin (W := W) s.mesh ha hb (hae.trans heb)
    have x1 : (p e - p a - 1)^3 ≤ (p u - p a)^3 :=
      pow_le_pow_left₀ hx (by linarith [hA' u hu u1]) 3
    rcases u2.eq_or_lt with rfl | u2
    · have x2 : (p e - p a - 1)^3 + (p b - p e - 1)^3 ≤ (p b - p a)^3 := by
        refine (pow_add_pow_le hx hy three_ne_zero).trans ?_
        exact pow_le_pow_left₀ (by linarith) (by linarith) 3
      have : 0 ≤ (W b - W a)^2/(p b - p a) := div_nonneg (sq_nonneg _) (by linarith)
      linarith
    · have x3 := total_bin (p := p) (W := W) ha hu u1 u3
      rw [total_add π u1.le u2.le, x3, binCost]
      obtain ⟨v, hv, v1, v2, v3, v4⟩ := last_bin (W := W) s.mesh hu hb u2
      have x2 : (p b - p e - 1)^3 ≤ (p b - p v)^3 :=
        pow_le_pow_left₀ hy (by linarith [hB' v hv v2]) 3
      have y1 : 0 ≤ (W u - W a)^2/(p u - p a) :=
        div_nonneg (sq_nonneg _) (sub_nonneg.2 (mono.monotone u1.le))
      have y2 : 0 ≤ (W b - W u)^2/(p b - p u) :=
        div_nonneg (sq_nonneg _) (sub_nonneg.2 (mono.monotone u2.le))
      linarith
  have g1 := tail_gain hx
  have g2 := tail_gain hy
  norm_num at up
  have k1 : p e - p a - 1 ≤ 15 := by
    by_contra h; have := g1.2 (not_le.1 h); linarith [g2.1]
  have k2 : p b - p e - 1 ≤ 15 := by
    by_contra h; have := g2.2 (not_le.1 h); linarith [g1.1]
  refine ⟨a, ha, b, hb, hae, heb, hA, hB, by linarith, by linarith, hA', hB', ?_⟩
  rw [tail, tail, ite_eq_left k1, ite_eq_left k2] at up
  norm_num at up ⊢; linarith

/-- (b): no knot of π is near the high part of the path. -/
theorem no_mid (hk : k ∈ π) (h1 : 1/1000 < |p k - p e|) (h2 : |p k - p e| < 1 - 1/1000) :
    False := by
  obtain ⟨a, ha, b, hb, -, -, a2, b2, a3, b3, a4, b4, hU⟩ := s.ends
  have mono := s.mesh.mono
  have hkM := s.least.le k hk
  have high := (s.good.2 k hkM (s.ne_of_far (by linarith))).2.1 h1 h2
  have h3 := abs_lt.1 h2
  have hak : a < k := mono.lt_iff_lt.1 (by linarith [h3.1])
  have hkb : k < b := mono.lt_iff_lt.1 (by linarith [h3.2])
  have tot := total_add (p := p) (W := W) π hak.le hkb.le
  have t1 := total_nonneg (W := W) s.mesh ha hk hak.le
  have t2 := total_nonneg (W := W) s.mesh hk hb hkb.le
  have da : |p a - p e| = p e - p a := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  have db : |p b - p e| = p b - p e := abs_of_nonneg (by linarith)
  have fa := abs_le.1 (s.flat (s.least.le a ha) (by rw [da]; linarith) (by rw [da]; linarith))
  have fb := abs_le.1 (s.flat (s.least.le b hb) (by rw [db]; linarith) (by rw [db]; linarith))
  norm_num at hU
  rcases le_total (p k) (p e) with h | h
  · obtain ⟨u, hu, u1, -, -, u4⟩ := first_bin (W := W) s.mesh ha hk hak
    have c1 : (p e - p a - 1)^3 ≤ (p u - p a)^3 :=
      pow_le_pow_left₀ (by linarith) (by linarith [a4 u hu u1]) 3
    have hL : 0 < p k - p a := sub_pos.2 (mono hak)
    have c2 : 5^2/(p k - p a) ≤ (W k - W a)^2/(p k - p a) := by
      gcongr; linarith [fa.2]
    have := high_cost (x := p e - p a - 1) (by linarith) hL (by linarith)
    linarith
  · obtain ⟨u, hu, -, u2, -, u4⟩ := last_bin (W := W) s.mesh hk hb hkb
    have c1 : (p b - p e - 1)^3 ≤ (p b - p u)^3 :=
      pow_le_pow_left₀ (by linarith) (by linarith [b4 u hu u2]) 3
    have hL : 0 < p b - p k := sub_pos.2 (mono hkb)
    have c2 : 5^2/(p b - p k) ≤ (W b - W k)^2/(p b - p k) := by
      rw [← neg_sq (W b - W k)]; gcongr; linarith [fb.2]
    have := high_cost (x := p b - p e - 1) (by linarith) hL (by linarith)
    linarith

/-- (c): π has a knot very close to e. -/
theorem has_near : ∃ k ∈ π, |p k - p e| ≤ 1/1000 := by
  by_contra hno
  push Not at hno
  obtain ⟨a, ha, b, hb, a1, b1, -, -, -, -, -, -, hU⟩ := s.ends
  have mono := s.mesh.mono
  have out (k : ℕ) (hk : k ∈ π) : 1 - 1/1000 ≤ |p k - p e| :=
    not_lt.1 fun h => s.no_mid hk (hno k hk) h
  have hu := lo_mem ha a1.le
  have hv := hi_mem hb b1
  have u1 := le_lo ha a1.le
  have u2 := lo_le π e
  have v1 := lt_hi hb b1
  have v2 := hi_le hb b1
  have e1 := out _ hu
  have e2 := out _ hv
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (mono.monotone u2))] at e1
  rw [abs_of_pos (sub_pos.2 (mono v1))] at e2
  have huv : lo π e < hi π e := u2.trans_lt v1
  have t1 := total_nonneg (W := W) s.mesh ha hu u1
  have t2 := total_nonneg (W := W) s.mesh hv hb v2
  have t3 := total_bin (p := p) (W := W) hu hv huv fun k hk h => by
    by_contra hc; exact no_knot hk h (not_le.1 hc)
  rw [total_add π (u1.trans huv.le) v2, total_add π u1 huv.le, t3, binCost] at hU
  have c1 : (1998/1000)^3 ≤ (p (hi π e) - p (lo π e))^3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have c2 : 0 ≤ (W (hi π e) - W (lo π e))^2/(p (hi π e) - p (lo π e)) :=
    div_nonneg (sq_nonneg _) (by linarith)
  norm_num at c1 hU; linarith

end Site

end OracleCount.MeshExcess
