module

public import Budget.Defs
import Mathlib.Tactic

/-! # Three new knots in one cell

A count minus a continuous function takes every value that it passes downward (`exists_pass`). So a
cell without a knot, in which the counts of the eight parts have the pattern + - . + - + -, contains
points p < x < q at which the gap is exactly 0, -y and 0. Knots at these points lower the cost by at
least n ℓ³/600 for the linear density, where ℓ is the length of the cell. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk AlmostSure

/-- A monotone function minus a continuous one takes every value that it passes downward. -/
theorem exists_pass {N G : ℝ → ℝ} {x y β : ℝ} (hN : Monotone N) (hG : ContinuousOn G (Icc x y))
    (hxy : x ≤ y) (hx : β ≤ N x - G x) (hy : N y - G y ≤ β) : ∃ z ∈ Icc x y, N z - G z = β := by
  let S := {z ∈ Icc x y | β ≤ N z - G z}
  have hS : S.Nonempty := ⟨x, left_mem_Icc.mpr hxy, hx⟩
  have hb : BddAbove S := ⟨y, fun z hz => hz.1.2⟩
  set s := sSup S
  have hs : s ∈ Icc x y := ⟨le_csSup hb ⟨left_mem_Icc.mpr hxy, hx⟩, csSup_le hS fun z hz => hz.1.2⟩
  have h1 : β ≤ N s - G s := by
    by_contra! hlt
    have h2 : G ⁻¹' Ioi (N s - β) ∈ nhdsWithin s (Icc x y) :=
      hG s hs (Ioi_mem_nhds (by linarith))
    obtain ⟨ε, hε, h3⟩ := Metric.mem_nhdsWithin_iff.mp h2
    obtain ⟨z, hz, h4⟩ := exists_lt_of_lt_csSup hS (show s - ε < s by linarith)
    have h5 : z ≤ s := le_csSup hb hz
    have h6 : N s - β < G z := h3 ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, hz.1⟩
    linarith [hz.2, hN h5]
  refine ⟨s, hs, le_antisymm ?_ h1⟩
  by_contra! hlt
  have h7 : s < y := hs.2.lt_of_ne fun h => by rw [h] at hlt; linarith
  have h2 : G ⁻¹' Iio (N s - β) ∈ nhdsWithin s (Icc x y) :=
    hG s hs (Iio_mem_nhds (by linarith))
  obtain ⟨ε, hε, h3⟩ := Metric.mem_nhdsWithin_iff.mp h2
  let z := min y (s + ε/2)
  have hsz : s < z := lt_min h7 (by linarith)
  have hz : z ∈ Icc x y := ⟨hs.1.trans hsz.le, min_le_left _ _⟩
  have h4 : G z < N s - β := h3 ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_right y (s + ε/2)], hz⟩
  have h5 : z ∈ S := ⟨hz, by linarith [hN hsz.le]⟩
  exact (le_csSup hb h5).not_gt hsz

variable {w : Batch} {a b l r p q x y : ℝ} {n : ℕ} {P : Bins}

/-- The cost of a bin for the linear density. -/
theorem lin_cost (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) : binCost lin n w (l,r) =
    n*(((r+1/2-cnt w l r/(n*(r-l)))^3 - (l+1/2-cnt w l r/(n*(r-l)))^3)/3) := by
  rw [binCost]
  congr 1
  set k := (cnt w l r:ℝ)/(n*(r-l))
  have h1 : ∫ x in l..r, (lin x - k)^2 = ∫ x in l..r, (x + (1/2-k))^2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hlr] at hx
    simp only [lin, ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨hl.trans hx.1, hx.2.trans hr⟩), density]
    ring
  change ∫ x in l..r, (lin x - k)^2 = _
  rw [h1, intervalIntegral.integral_comp_add_right (fun x : ℝ => x^2), integral_pow]
  norm_num
  ring

/-- Lemma 5 of the note. Knots at p, x, q change the cost by a known amount. -/
theorem split_three (hP : PartOn a b P) (he : (l,r) ∈ P) (ha : 0 ≤ a) (hb : b ≤ 1) (hn : 0 < n)
    (hlp : l < p) (hpx : p < x) (hxq : x < q) (hqr : q < r) {K : ℝ}
    (hK : (cnt w l r:ℝ) = K*(r-l)) (h1 : (cnt w l p:ℝ) = K*(p-l))
    (h2 : (cnt w l x:ℝ) = K*(x-l) - y) (h3 : (cnt w l q:ℝ) = K*(q-l)) :
    ∃ P', PartOn a b P' ∧ P'.card = P.card + 3 ∧ ∑ e ∈ P', binCost lin n w e =
      ∑ e ∈ P, binCost lin n w e - (q-p)*(y - y^2/(n*((x-p)*(q-x)))) := by
  have hp := hP.proper _ he
  simp only at hp
  have hl0 : 0 ≤ l := ha.trans hp.1
  have hr1 : r ≤ 1 := hp.2.2.trans hb
  have s1 := hP.split he hlp (by linarith : p < r)
  have m1 : (p,r) ∈ splitBin P l p r := by simp [splitBin]
  have s2 := s1.split m1 hpx (by linarith : x < r)
  have m2 : (x,r) ∈ splitBin (splitBin P l p r) p x r := by simp [splitBin]
  have s3 := s2.split m2 hxq hqr
  have t1 {M : Type} [AddCommMonoid M] (φ : ℝ × ℝ → M) :=
    hP.split_sum he hlp (by linarith : p < r) φ
  have t2 {M : Type} [AddCommMonoid M] (φ : ℝ × ℝ → M) :=
    s1.split_sum m1 hpx (by linarith : x < r) φ
  have t3 {M : Type} [AddCommMonoid M] (φ : ℝ × ℝ → M) := s2.split_sum m2 hxq hqr φ
  refine ⟨_, s3, ?_, ?_⟩
  · have u1 := t1 fun _ => 1
    have u2 := t2 fun _ => 1
    have u3 := t3 fun _ => 1
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at u1 u2 u3
    omega
  · have u1 := t1 (binCost lin n w)
    have u2 := t2 (binCost lin n w)
    have u3 := t3 (binCost lin n w)
    have c1 : (cnt w p x:ℝ) = K*(x-p) - y := by
      have : (cnt w l x:ℝ) = cnt w l p + cnt w p x := by exact_mod_cast cnt_add hlp.le hpx.le
      linarith
    have c2 : (cnt w x q:ℝ) = K*(q-x) + y := by
      have : (cnt w l q:ℝ) = cnt w l x + cnt w x q := by
        exact_mod_cast cnt_add (hlp.trans hpx).le hxq.le
      linarith
    have c3 : (cnt w q r:ℝ) = K*(r-q) := by
      have : (cnt w l r:ℝ) = cnt w l q + cnt w q r := by
        exact_mod_cast cnt_add (hlp.trans (hpx.trans hxq)).le hqr.le
      linarith
    have key : binCost lin n w (l,p) + binCost lin n w (p,x) + binCost lin n w (x,q) +
        binCost lin n w (q,r) = binCost lin n w (l,r) - (q-p)*(y - y^2/(n*((x-p)*(q-x)))) := by
      rw [lin_cost hl0 hlp.le (by linarith), lin_cost (by linarith) hpx.le (by linarith),
        lin_cost (by linarith) hxq.le (by linarith), lin_cost (by linarith) hqr.le hr1,
        lin_cost hl0 (by linarith) hr1, hK, h1, c1, c2, c3]
      have hn' : (n:ℝ) ≠ 0 := by positivity
      have d1 := sub_pos.mpr hlp
      have d2 := sub_pos.mpr hpx
      have d3 := sub_pos.mpr hxq
      have d4 := sub_pos.mpr hqr
      have d5 : 0 < r - l := by linarith
      have e1 (s : ℝ) (hs : 0 < s) : K*s/(n*s) = K/n := by field_simp
      have e2 : (K*(x-p)-y)/(n*(x-p)) = K/n - y/(n*(x-p)) := by field_simp
      have e3 : (K*(q-x)+y)/(n*(q-x)) = K/n + y/(n*(q-x)) := by field_simp
      rw [e1 _ d1, e1 _ d4, e1 _ d5, e2, e3]
      have d2' := d2.ne'
      have d3' := d3.ne'
      field_simp
      ring
    linarith

/-- The gap inside a cell with the pattern. The numbers S k are the counts of the first k parts. -/
theorem pattern_split (hP : PartOn a b P) (he : (l,r) ∈ P) (ha : 0 ≤ a) (hb : b ≤ 1) (hn : 0 < n)
    {u ℓ A : ℝ} (hℓ : 0 < ℓ) (hlu : l ≤ u) (hvr : u+ℓ ≤ r) {K : ℝ}
    (hK : (cnt w l r:ℝ) = K*(r-l)) (h0 : |cnt w l u - K*(u-l)| ≤ A)
    (h1 : |cnt w l (u+ℓ) - K*(u+ℓ-l)| ≤ A)
    (hup : ∀ k ∈ ({1, 4, 6} : Finset ℕ),
      A ≤ cnt w u (u+k*(ℓ/8)) - cnt w u (u+ℓ)*(k/8:ℝ))
    (hdn : ∀ k ∈ ({2, 5, 7} : Finset ℕ),
      cnt w u (u+k*(ℓ/8)) - cnt w u (u+ℓ)*(k/8:ℝ) ≤ -A - n*ℓ^2/256) :
    ∃ P', PartOn a b P' ∧ P'.card = P.card + 3 ∧ ∑ e ∈ P', binCost lin n w e ≤
      ∑ e ∈ P, binCost lin n w e - n*ℓ^3/600 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let z (k : ℕ) : ℝ := u+k*(ℓ/8)
  let G (t : ℝ) : ℝ := (cnt w l t:ℝ) - K*(t-l)
  have hy0 : 0 < n*ℓ^2/256 := by positivity
  have hG (k : ℕ) (hk : k ≤ 8) : cnt w u (z k) - cnt w u (u+ℓ)*(k/8:ℝ) - A ≤ G (z k) ∧
      G (z k) ≤ cnt w u (z k) - cnt w u (u+ℓ)*(k/8:ℝ) + A := by
    have hk' : (k:ℝ)/8 ≤ 1 := by
      rw [div_le_one (by norm_num)]; exact_mod_cast hk
    have hk0 : (0:ℝ) ≤ k/8 := by positivity
    have c1 : (cnt w l (z k):ℝ) = cnt w l u + cnt w u (z k) := by
      exact_mod_cast cnt_add hlu (le_add_of_nonneg_right (by positivity : 0 ≤ (k:ℝ)*(ℓ/8)))
    have c2 : (cnt w l (u+ℓ):ℝ) = cnt w l u + cnt w u (u+ℓ) := by
      exact_mod_cast cnt_add hlu (by linarith)
    have e : G (z k) = (1-k/8)*(cnt w l u - K*(u-l)) + k/8*(cnt w l (u+ℓ) - K*(u+ℓ-l)) +
        (cnt w u (z k) - cnt w u (u+ℓ)*(k/8:ℝ)) := by
      simp only [G, z] at c1 ⊢
      rw [c1, c2]; ring
    rw [abs_le] at h0 h1
    have m1 := mul_le_mul_of_nonneg_left h0.1 (sub_nonneg.mpr hk')
    have m2 := mul_le_mul_of_nonneg_left h0.2 (sub_nonneg.mpr hk')
    have m3 := mul_le_mul_of_nonneg_left h1.1 hk0
    have m4 := mul_le_mul_of_nonneg_left h1.2 hk0
    constructor <;> linarith
  have hu (k : ℕ) (hk : k ∈ ({1, 4, 6} : Finset ℕ)) : 0 ≤ G (z k) := by
    have h8 : k ≤ 8 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
    linarith [hup k hk, (hG k h8).1]
  have hd (k : ℕ) (hk : k ∈ ({2, 5, 7} : Finset ℕ)) : G (z k) ≤ -(n*ℓ^2/256) := by
    have h8 : k ≤ 8 := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
    linarith [hdn k hk, (hG k h8).2]
  have hmono : Monotone fun t => (cnt w l t:ℝ) := fun s t hst =>
    Nat.cast_le.mpr (cnt_mono le_rfl hst)
  have pass (i j : ℕ) (hij : i ≤ j) {β : ℝ} (hi : β ≤ G (z i)) (hj : G (z j) ≤ β) :
      ∃ t ∈ Icc (z i) (z j), G t = β :=
    exists_pass (G := fun t => K*(t-l)) hmono (by fun_prop)
      (by simp only [z]; gcongr) hi hj
  obtain ⟨p, hp, hpG⟩ := pass 1 2 (by norm_num) (hu 1 (by simp))
    ((hd 2 (by simp)).trans (by linarith))
  obtain ⟨x, hx, hxG⟩ := pass 4 5 (by norm_num) (β := -(n*ℓ^2/256))
    (by linarith [hu 4 (by simp)]) (hd 5 (by simp))
  obtain ⟨q, hq, hqG⟩ := pass 6 7 (by norm_num) (hu 6 (by simp))
    ((hd 7 (by simp)).trans (by linarith))
  simp only [z, mem_Icc] at hp hx hq
  push_cast at hp hx hq
  obtain ⟨P', p1, p2, p3⟩ := split_three (w := w) (y := n*ℓ^2/256) hP he ha hb hn
    (by linarith : l < p) (by linarith : p < x) (by linarith : x < q) (by linarith : q < r) hK
    (by simp only [G] at hpG; linarith) (by simp only [G] at hxG; linarith)
    (by simp only [G] at hqG; linarith)
  refine ⟨P', p1, p2, p3.trans_le ?_⟩
  have g1 : ℓ^2/32 ≤ (x-p)*(q-x) := by
    calc ℓ^2/32 = (ℓ/4)*(ℓ/8) := by ring
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have g2 : (n*ℓ^2/256)^2/(n*((x-p)*(q-x))) ≤ n*ℓ^2/2048 := by
    rw [div_le_iff₀ (mul_pos hn' (lt_of_lt_of_le (by positivity) g1))]
    calc (n*ℓ^2/256)^2 = n*ℓ^2/2048*(n*(ℓ^2/32)) := by ring
      _ ≤ _ := by gcongr
  have g3 : ℓ/2 ≤ q - p := by linarith
  have g4 : n*ℓ^3/600 ≤ (q-p)*(n*ℓ^2/256 - (n*ℓ^2/256)^2/(n*((x-p)*(q-x)))) := by
    have : ℓ/2*(7*n*ℓ^2/2048) ≤ (q-p)*(n*ℓ^2/256 - (n*ℓ^2/256)^2/(n*((x-p)*(q-x)))) :=
      mul_le_mul g3 (by linarith) (by positivity) (by linarith)
    refine le_trans ?_ this
    have h9 : 0 ≤ n*ℓ^3 := by positivity
    linarith
  linarith

end OracleCount.Budget
