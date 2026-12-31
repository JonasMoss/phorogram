import OneFraction.Cut
import Mathlib.Tactic

/-! # The scores of two trees with the same prescribed cuts

The score of a tree t exceeds that of a tree s by at most a constant times the sum of the two losses. -/
open Real MeasureTheory Set
noncomputable section
namespace OracleCount.OneFraction
open AllowedBins AllowedBins.CutTree SharpRisk Penalised TwoNormal

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {F : ℝ → ℝ → ℝ} {η l r m : ℝ} {t s : CutTree}

/-- The loss in one bin. -/
def binErr (f : ℝ → ℝ) (X : Fin n → ℝ) (e : ℝ × ℝ) : ℝ := ∫ x in e.1..e.2, (f x - sampleHeight X e.1 e.2)^2

theorem binErr_nonneg {e : ℝ × ℝ} (h : e.1 ≤ e.2) : 0 ≤ binErr f X e :=
  intervalIntegral.integral_nonneg_of_forall h fun _ => sq_nonneg _

theorem height_nonneg' (X : Fin n → ℝ) (h : l < r) : 0 ≤ sampleHeight X l r :=
  div_nonneg (mass_bounds X l r).1 (sub_pos.2 h).le

/-- An additive function on trees. -/
theorem sum_mass (hη : 0 < η) (ht : t.Balanced η) (hlr : l < r) (X : Fin n → ℝ) :
    ∑ e ∈ t.bins l r, sampleMass X e.1 e.2 = sampleMass X l r ∧ ∑ e ∈ t.bins l r, (e.2-e.1) = r-l := by
  induction t generalizing l r with
  | leaf => simp [bins]
  | node p t u iht ihu =>
    obtain ⟨h1, h2⟩ := cut_in hη ht.1 hlr
    obtain ⟨a1, a2⟩ := iht ht.2.1 h1
    obtain ⟨b1, b2⟩ := ihu ht.2.2 h2
    rw [bins, Finset.sum_union (bins_disjoint hη ht hlr), Finset.sum_union (bins_disjoint hη ht hlr),
      a1, a2, b1, b2, mass_split X h1 h2]
    exact ⟨rfl, by ring⟩

theorem sum_int (hη : 0 < η) (ht : t.Balanced η) (hlr : l < r) {u : ℝ → ℝ}
    (hu : ∀ a b, IntervalIntegrable u volume a b) :
    ∑ e ∈ t.bins l r, ∫ x in e.1..e.2, u x = ∫ x in l..r, u x := by
  induction t generalizing l r with
  | leaf => simp [bins]
  | node p t v iht ihu =>
    obtain ⟨h1, h2⟩ := cut_in hη ht.1 hlr
    rw [bins, Finset.sum_union (bins_disjoint hη ht hlr), iht ht.2.1 h1, ihu ht.2.2 h2]
    exact intervalIntegral.integral_add_adjacent_intervals (hu _ _) (hu _ _)

/-- The spread of the heights of the leaves around the height of the root. -/
def spread (X : Fin n → ℝ) (t : CutTree) (l r : ℝ) : ℝ :=
  ∑ e ∈ t.bins l r, (e.2-e.1)*(sampleHeight X e.1 e.2 - sampleHeight X l r)^2

theorem spread_le (hf : Continuous f) (hη : 0 < η) (ht : t.Balanced η) (hlr : l < r) :
    spread X t l r ≤ 2*(∑ e ∈ t.bins l r, binErr f X e + binErr f X (l,r)) := by
  have i (c a b : ℝ) : IntervalIntegrable (fun x => (f x - c)^2) volume a b :=
    ((hf.sub continuous_const).pow 2).intervalIntegrable _ _
  have h := sum_int hη ht hlr (i (sampleHeight X l r))
  change _ = binErr f X (l,r) at h
  rw [← h, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  have hw := ((bins_facts hη ht hlr).1 e he).2.1
  have : (e.2-e.1)*(sampleHeight X e.1 e.2 - sampleHeight X l r)^2 =
      ∫ _ in e.1..e.2, (sampleHeight X e.1 e.2 - sampleHeight X l r)^2 := by simp
  rw [this, binErr, ← intervalIntegral.integral_add (i _ _ _) (i _ _ _), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hw.le intervalIntegrable_const (((i _ _ _).add (i _ _ _)).const_mul 2) fun x _ => ?_
  nlinarith [sq_nonneg (f x - sampleHeight X e.1 e.2 + (f x - sampleHeight X l r))]

/-- The gain over one bin: never negative, and at most a constant times the spread. -/
theorem part_gain (s : Score) (hη : 0 < η) (ht : t.Balanced η) (hlr : l < r) :
    part s X (l,r) ≤ ∑ e ∈ t.bins l r, part s X e ∧ (0 < m → (s = .likelihood → m/2 ≤ sampleHeight X l r) →
      ∑ e ∈ t.bins l r, part s X e - part s X (l,r) ≤ (1+4/m)*spread X t l r) := by
  have hw (e) (he : e ∈ t.bins l r) := ((bins_facts hη ht hlr).1 e he).2.1
  obtain ⟨s1, s2⟩ := sum_mass hη ht hlr X
  set z := sampleHeight X l r
  have hz : sampleMass X l r = (r-l)*z := mass_height X hlr
  have z0 : 0 ≤ z := height_nonneg' X hlr
  have sp : 0 ≤ spread X t l r := Finset.sum_nonneg fun e he => mul_nonneg (sub_pos.2 (hw e he)).le (sq_nonneg _)
  have zero : ∑ e ∈ t.bins l r, (e.2-e.1)*(sampleHeight X e.1 e.2 - z) = 0 := by
    have : ∑ e ∈ t.bins l r, (e.2-e.1)*(sampleHeight X e.1 e.2 - z) =
        ∑ e ∈ t.bins l r, sampleMass X e.1 e.2 - (∑ e ∈ t.bins l r, (e.2-e.1))*z := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun e he => by rw [mass_height X (hw e he)]; ring
    rw [this, s1, s2, hz, sub_self]
  cases s with
  | squares =>
    have e1 : ∑ e ∈ t.bins l r, part .squares X e - part .squares X (l,r) = spread X t l r := by
      have : spread X t l r = ∑ e ∈ t.bins l r, part .squares X e -
          2*z*∑ e ∈ t.bins l r, (e.2-e.1)*(sampleHeight X e.1 e.2 - z) - (∑ e ∈ t.bins l r, (e.2-e.1))*z^2 := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e he => by simp only [part]; ring
      rw [this, zero, s2]; simp only [part]; ring
    refine ⟨by linarith, fun hm _ => ?_⟩
    rw [e1]
    have : 0 ≤ 4/m*spread X t l r := by positivity
    linarith
  | likelihood =>
    have e1 : ∑ e ∈ t.bins l r, part .likelihood X e - part .likelihood X (l,r) =
        2*∑ e ∈ t.bins l r, (e.2-e.1)*(sampleHeight X e.1 e.2*(log (sampleHeight X e.1 e.2) - log z)) := by
      have : part .likelihood X (l,r) = ∑ e ∈ t.bins l r, 2*(sampleMass X e.1 e.2*log z) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul, s1]; rfl
      rw [this, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e he => by simp only [part]; rw [mass_height X (hw e he)]; ring
    constructor
    · rcases z0.eq_or_lt with hz0 | hz0
      · have h0 : ∀ e ∈ t.bins l r, sampleMass X e.1 e.2 = 0 := by
          rw [← hz0, mul_zero] at hz
          rw [hz] at s1
          exact (Finset.sum_eq_zero_iff_of_nonneg fun e _ => (mass_bounds X e.1 e.2).1).1 s1
        have : ∑ e ∈ t.bins l r, part .likelihood X e = 0 := Finset.sum_eq_zero fun e he => by
          simp [part, h0 e he]
        rw [this]; simp only [part]; rw [hz, ← hz0]; simp
      · have : 0 ≤ ∑ e ∈ t.bins l r, (e.2-e.1)*(sampleHeight X e.1 e.2*(log (sampleHeight X e.1 e.2) - log z)) := by
          rw [← zero]
          exact Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left
            (xlog (height_nonneg' X (hw e he)) hz0).1 (sub_pos.2 (hw e he)).le
        linarith
    · intro hm hz2
      have hz2 := hz2 rfl
      have hz0 : 0 < z := by linarith
      rw [e1]
      have : ∑ e ∈ t.bins l r, (e.2-e.1)*(sampleHeight X e.1 e.2*(log (sampleHeight X e.1 e.2) - log z)) ≤
          1/z*spread X t l r := by
        have h := Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left
            (xlog (height_nonneg' X (hw e he)) hz0).2 (sub_pos.2 (hw e he)).le
        refine h.trans (le_of_eq ?_)
        have : 1/z*spread X t l r = 1/z*spread X t l r + ∑ e ∈ t.bins l r, (e.2-e.1)*(sampleHeight X e.1 e.2 - z) := by
          rw [zero, add_zero]
        rw [this, spread, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => by ring
      have k : 1/z ≤ 2/m := by rw [div_le_div_iff₀ hz0 hm]; linarith
      have := mul_le_mul_of_nonneg_right k sp
      have e4 : 4/m*spread X t l r = 2*(2/m*spread X t l r) := by ring
      linarith

theorem sum_node {p : ℝ} {u : CutTree} (hη : 0 < η) (ht : (node p t u).Balanced η) (hlr : l < r) (φ : ℝ × ℝ → ℝ) :
    ∑ e ∈ (node p t u).bins l r, φ e = ∑ e ∈ t.bins l (l+p*(r-l)), φ e + ∑ e ∈ u.bins (l+p*(r-l)) r, φ e := by
  rw [bins, Finset.sum_union (bins_disjoint hη ht hlr)]

set_option maxHeartbeats 800000 in
theorem versus (sc : Score) (hf : Continuous f) (hη : 0 < η) (hF : ∀ e, one F e ⊆ Icc η (1-η)) (hm : 0 < m)
    (ht : t.Uses (one F) l r) (hs : s.Uses (one F) l r) (hlr : l < r)
    (hh : sc = .likelihood → ∀ e ∈ s.bins l r, m/2 ≤ sampleHeight X e.1 e.2) :
    ∑ e ∈ t.bins l r, part sc X e - ∑ e ∈ s.bins l r, part sc X e ≤
      2*(1+4/m)*(∑ e ∈ t.bins l r, binErr f X e + ∑ e ∈ s.bins l r, binErr f X e) := by
  have hbt := ht.balanced hF
  have hbs := hs.balanced hF
  have c0 : 0 ≤ 1+4/m := by positivity
  induction t generalizing s l r with
  | leaf =>
    have a := (part_gain (X := X) (m := m) sc hη hbs hlr).1
    have b : 0 ≤ ∑ e ∈ leaf.bins l r, binErr f X e := Finset.sum_nonneg fun e he =>
      binErr_nonneg ((bins_facts hη hbt hlr).1 e he).2.1.le
    have c : 0 ≤ ∑ e ∈ s.bins l r, binErr f X e := Finset.sum_nonneg fun e he =>
      binErr_nonneg ((bins_facts hη hbs hlr).1 e he).2.1.le
    have : ∑ e ∈ leaf.bins l r, part sc X e = part sc X (l,r) := by simp [bins]
    rw [this]
    have : 0 ≤ 2*(1+4/m)*(∑ e ∈ leaf.bins l r, binErr f X e + ∑ e ∈ s.bins l r, binErr f X e) := by positivity
    linarith
  | node p t u iht ihu =>
    cases s with
    | leaf =>
      have a := (part_gain (X := X) (m := m) sc hη hbt hlr).2 hm (fun h => hh h _ (Finset.mem_singleton_self _))
      have b := mul_le_mul_of_nonneg_left (spread_le (X := X) hf hη hbt hlr) c0
      simp only [bins, Finset.sum_singleton] at a b ⊢
      linarith
    | node p' t' u' =>
      have : p' = p := hs.1.trans ht.1.symm
      subst this
      obtain ⟨h1, h2⟩ := cut_in hη hbt.1 hlr
      have a := iht ht.2.1 hs.2.1 h1 (fun h e he => hh h e (Finset.mem_union_left _ he)) hbt.2.1 hbs.2.1
      have b := ihu ht.2.2 hs.2.2 h2 (fun h e he => hh h e (Finset.mem_union_right _ he)) hbt.2.2 hbs.2.2
      have k (x1 x2 y1 y2 u1 u2 v1 v2 c : ℝ) (a : x1 - y1 ≤ c*(u1+v1)) (b : x2 - y2 ≤ c*(u2+v2)) :
          (x1+x2) - (y1+y2) ≤ c*((u1+u2)+(v1+v2)) := by linarith
      rw [sum_node hη hbt hlr, sum_node hη hbs hlr, sum_node hη hbt hlr, sum_node hη hbs hlr]
      exact k _ _ _ _ _ _ _ _ _ a b
end OracleCount.OneFraction
