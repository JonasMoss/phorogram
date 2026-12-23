module

public import SharpCount.DeficitPieces
public import SharpCount.ContactGain
public import SharpCount.LowerReplace
import Mathlib.Tactic

/-! # Few pieces allow a gain

At a good contact the knot can be moved a little, and this lowers the loss against the pilot by at
least c₁/n³ (Lemma 7). Every second piece can be changed at the same time. So a near fit has few
good contacts. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk
variable {n : ℕ} {X : Fin n → ℝ} {P : Bins} {g : ℝ → ℝ}

/-- The constant extension of an absolutely continuous function is an integral function. -/
theorem ext_ac (hg : AbsolutelyContinuousOnInterval g 0 1) : Continuous (ext g) ∧
    (∀ a b, IntervalIntegrable ((Ioc (0:ℝ) 1).indicator (deriv g)) volume a b) ∧
    ∀ a b, ext g b - ext g a = ∫ t in a..b, (Ioc (0:ℝ) 1).indicator (deriv g) t := by
  have hi (a b : ℝ) : IntervalIntegrable ((Ioc (0:ℝ) 1).indicator (deriv g)) volume a b := by
    have : Integrable ((Ioc (0:ℝ) 1).indicator (deriv g)) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        hg.intervalIntegrable_deriv).integrable_indicator measurableSet_Ioc
    exact this.intervalIntegrable
  have hin (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      g y - g 0 = ∫ t in (0:ℝ)..y, (Ioc (0:ℝ) 1).indicator (deriv g) t := by
    rw [← (hg.mono (c := 0) (d := y) (by
      rw [uIcc_of_le hy.1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right hy.2)).integral_deriv_eq_sub]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le hy.1] at ht
    rw [indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht.1, ht.2.trans hy.2⟩)]
  have key (x : ℝ) : ext g x - g 0 = ∫ t in (0:ℝ)..x, (Ioc (0:ℝ) 1).indicator (deriv g) t := by
    rcases le_total x 0 with hx | hx
    · rw [ext, min_eq_left (hx.trans zero_le_one), max_eq_left hx, sub_self]
      symm
      rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ))
        (Eventually.of_forall fun t ht => ?_), intervalIntegral.integral_zero]
      rw [uIoc_of_ge hx] at ht
      exact indicator_of_notMem (fun h' : t ∈ Ioc (0:ℝ) 1 => ht.2.not_gt h'.1) _
    · rcases le_total x 1 with h1 | h1
      · rw [ext_eq ⟨hx, h1⟩]; exact hin x ⟨hx, h1⟩
      · rw [ext, min_eq_right h1, max_eq_right zero_le_one, hin 1 ⟨zero_le_one, le_rfl⟩,
          ← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 x),
          intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ)) (a := 1) (b := x)
            (Eventually.of_forall fun t ht => ?_), intervalIntegral.integral_zero, add_zero]
        rw [uIoc_of_le h1] at ht
        exact indicator_of_notMem (fun h' : t ∈ Ioc (0:ℝ) 1 => h'.2.not_gt ht.1) _
  refine ⟨?_, hi, fun a b => ?_⟩
  · have hc := hg.continuousOn
    rw [uIcc_of_le zero_le_one] at hc
    exact hc.comp_continuous (by fun_prop) clip_mem
  · rw [← intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a), ← key, ← key]; ring

/-- The two bins of a piece are all bins between its ends, and as one bin they have the same
loss. -/
theorem Piece.inside {u x v h : ℝ} (hP : FreePartition P) (p : Piece X P u x v h)
    (hg : Continuous g) : OracleCount.IsKnot P u ∧ OracleCount.IsKnot P v ∧
      lossOf g X (insideBins P u v) = binLossOf g X u v := by
  classical
  obtain ⟨-, h1, h2, -⟩ := p.lt hP
  obtain ⟨k1, -, -⟩ := bin_knots hP p.left
  obtain ⟨-, k2, -⟩ := bin_knots hP p.right
  refine ⟨k1, k2, ?_⟩
  have e1 : insideBins P u v = {(u,x), (x,v)} := by
    ext e
    simp only [insideBins, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he, h3, h4⟩
      have h5 := (hP.proper e he).2.1
      rcases hP.sep _ he _ p.left with h | h | h
      · exact .inl h
      · simp only at h; linarith
      rcases hP.sep _ he _ p.right with h' | h' | h'
      · exact .inr h'
      · simp only at h h'; linarith
      · simp only at h h'; linarith
    · rintro (rfl | rfl)
      · exact ⟨p.left, le_rfl, h2.le⟩
      · exact ⟨p.right, h1.le, le_rfl⟩
  have hne : (u,x) ≠ (x,v) := fun h => h1.ne (congrArg Prod.fst h)
  have w1 := (sub_pos.mpr h1).ne'
  have w2 := (sub_pos.mpr h2).ne'
  have w3 := (sub_pos.mpr (h1.trans h2)).ne'
  have m : sampleMass X u v = h*(v-u) := by
    rw [sampleMass_eq X (h1.trans h2).le, show leftCDF X v - leftCDF X u =
      (leftCDF X x - leftCDF X u) + (leftCDF X v - leftCDF X x) by ring, ← sampleMass_eq X h1.le,
      ← sampleMass_eq X h2.le, p.mass_left, p.mass_right]
    ring
  have e2 : sampleHeight X u x = h := by rw [sampleHeight, p.mass_left, mul_div_cancel_right₀ _ w1]
  have e3 : sampleHeight X x v = h := by rw [sampleHeight, p.mass_right, mul_div_cancel_right₀ _ w2]
  have e4 : sampleHeight X u v = h := by rw [sampleHeight, m, mul_div_cancel_right₀ _ w3]
  have hc : Continuous fun z => (g z - h)^2 := by fun_prop
  rw [e1, lossOf, Finset.sum_pair hne]
  simp only [binLossOf, e2, e3, e4]
  exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)

/-- **Few good contacts.** N is a set of contacts of a near fit P to g that satisfy the conditions
of Lemma 7. -/
theorem card_gain {c M β : ℝ} (hc : 0 < c) (hM : 0 < M) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ n : ℕ in atTop, ∀ (X : Fin n → ℝ) (g : ℝ → ℝ) (P : Bins) (τ : ℝ)
      (N : Finset ℝ) (u v h a : ℝ → ℝ), AbsolutelyContinuousOnInterval g 0 1 → PilotNear g X P τ →
      (∀ x ∈ N, Piece X P (u x) x (v x) (h x) ∧ c ≤ |a x| ∧ h x ≤ M ∧
        (∫ z in (u x)..(v x), |deriv g z - a x|) ≤ |a x|/4*(v x - u x) ∧
        (0 < a x → ∀ i, X i ∉ Ico x (x + β/(n*h x))) ∧
        (a x < 0 → ∀ i, X i ∉ Ico (x - β/(n*h x)) x)) →
      c₁*N.card ≤ 2*(n:ℝ)^3*τ := by
  obtain ⟨c₁, hc₁, h1⟩ := contact_gain hc hM hβ hβ1
  refine ⟨c₁, hc₁, ?_⟩
  filter_upwards [h1, eventually_gt_atTop 0] with n h1 hn X g P τ N u v h a hg hP hN
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨g1, g2, g3⟩ := ext_ac hg
  obtain ⟨M', hM', hcard, hord⟩ := exists_disjoint hP.1 fun x hx => (hN x hx).1
  have hy (x) (hx : x ∈ M') : ∃ y ∈ Ioo (u x) (v x), c₁/(n:ℝ)^3 ≤
      binLossOf (ext g) X (u x) (v x) - binLossOf (ext g) X (u x) y -
        binLossOf (ext g) X y (v x) := by
    obtain ⟨p, ha, hhM, hs, o1, o2⟩ := hN x (hM' hx)
    obtain ⟨l0, l1, l2, l3⟩ := p.lt hP.1
    refine h1 X (ext g) _ (a x) (u x) x (v x) (h x) g1 g2 (fun s t => g3 s t) ha ?_ l1 l2 p.pos hhM
      p.mass_left p.mass_right o1 o2
    refine le_trans (le_of_eq ?_) hs
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun z hz => ?_)
    rw [uIoc_of_le (l1.trans l2).le] at hz
    rw [indicator_of_mem (show z ∈ Ioc (0:ℝ) 1 from ⟨l0.trans_lt hz.1, hz.2.trans l3⟩)]
  choose! y hy hgain using hy
  have hloss (Q : Bins) (hQ : FreePartition Q) : lossOf (ext g) X Q = histLoss g X Q := by
    rw [← hQ.histLoss_cont X g1, histLoss_ext]
  have hsum := gains_le (f := ext g) (X := X) (K := lossOf (ext g) X P - τ) (fun Q hQ => by
      rw [hloss Q hQ, hloss P hP.1]; linarith [hP.2 Q hQ]) (l := u) (r := v)
    (C := fun x => {(u x, y x)} ∪ {(y x, v x)}) M' hP.1 (fun x hx => by
      obtain ⟨p, -⟩ := hN x (hM' hx)
      obtain ⟨l0, l1, l2, l3⟩ := p.lt hP.1
      obtain ⟨k1, k2, -⟩ := p.inside hP.1 g1
      exact ⟨l0, l1.trans l2, l3, k1, k2,
        (split_patch (f := ext g) (X := X) (hy x hx).1 (hy x hx).2).1⟩)
    fun x hx z hz hne => by
      rcases lt_or_gt_of_ne hne with h | h
      · exact .inl (hord x hx z hz h)
      · exact .inr (hord z hz x hx h)
  have h2 : (M'.card:ℝ)*(c₁/(n:ℝ)^3) ≤ τ := by
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum M' _ _ fun x hx => ?_).trans (hsum.trans_eq (by ring))
    obtain ⟨p, -⟩ := hN x (hM' hx)
    rw [(p.inside hP.1 g1).2.2, (split_patch (hy x hx).1 (hy x hx).2).2]
    linarith [hgain x hx]
  have h3 : (N.card:ℝ) ≤ 2*M'.card := by exact_mod_cast hcard
  rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h2
  nlinarith

end OracleCount.SharpCount
