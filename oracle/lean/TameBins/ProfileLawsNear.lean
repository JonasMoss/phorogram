module

public import TameBins.ProfileLawInterface
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# The integrals `∫ ρ_k(s) s^(-1/p) ds` near `p = 1`

`(1 - 1 / p) weight ρ p k` tends to the constant of the sparse law as `p ↓ 1`. The integral over
`(0, δ)` is cut into the cells `((1 - κ) t, t)`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Laws

variable {ρ : ℕ → ℝ → ℝ} {k : ℕ} {p q s t δ κ c ε : ℝ}

/-! ## Integrability -/

theorem le_all (h : IsProfile ρ) (k : ℕ) (hs : 0 < s) : ρ k s ≤ ρ 0 s := by
  rcases k with - | k
  · exact le_rfl
  · exact le_hasSum (h.sum s hs) k fun j _ => (h.mem (j + 1) s hs).1

theorem aesm (h : IsProfile ρ) (k : ℕ) (p : ℝ) {S : Set ℝ} (hS : S ⊆ Ioi 0) (hm : MeasurableSet S) :
    AEStronglyMeasurable (fun s => ρ k s * s ^ (-(1 / p))) (volume.restrict S) :=
  (((h.cont k).mono hS).mul (continuousOn_id.rpow_const fun _ hx =>
    .inl (ne_of_gt (hS hx)))).aestronglyMeasurable hm

theorem int_far (h : IsProfile ρ) (k : ℕ) (hp : 1 ≤ p) (hp' : p < 3 / 2) (hδ : 0 < δ) :
    IntegrableOn (fun s => ρ k s * s ^ (-(1 / p))) (Ioi δ) := by
  obtain ⟨C, hC⟩ := h.large
  have hsub : Ioi δ ⊆ Ioi 0 := Ioi_subset_Ioi hδ.le
  have h1 : (2 / 3 : ℝ) < 1 / p := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (a := -(1 / 3) + -(1 / p)) (by linarith)
    hδ).const_mul C) (aesm h k p hsub measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => ?_))
  have hs : 0 < s := hsub hs
  have h2 := (h.mem k s hs).1
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_add hs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_all h k hs).trans (hC s hs)) (by positivity)

theorem exponent (hp : 1 < p) : -1 < -(1 / p) := by
  rw [neg_lt_neg_iff, div_lt_one (by linarith)]; exact hp

theorem int_near (h : IsProfile ρ) (k : ℕ) (hp : 1 < p) (hδ : 0 ≤ δ) :
    IntegrableOn (fun s => ρ k s * s ^ (-(1 / p))) (Ioc 0 δ) := by
  have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ).1
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ) (exponent hp))
  refine Integrable.mono' h1 (aesm h k p (fun x hx => hx.1) measurableSet_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => ?_))
  have h2 := h.mem k s hs.1
  have h3 := Real.rpow_nonneg hs.1.le (-(1 / p))
  rw [Real.norm_of_nonneg (mul_nonneg h2.1 h3)]
  exact mul_le_of_le_one_left h3 h2.2

theorem int_all (h : IsProfile ρ) (k : ℕ) (hp : 1 < p) (hp' : p < 3 / 2) :
    IntegrableOn (fun s => ρ k s * s ^ (-(1 / p))) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact (int_near h k hp zero_le_one).union (int_far h k hp.le hp' one_pos)

/-- One bound for all exponents between two. -/
theorem dominated (h : IsProfile ρ) (k : ℕ) (hp : 0 < p) {p₁ p₂ : ℝ} (h1 : 0 < p₁) (h2 : p₁ ≤ p)
    (h3 : p ≤ p₂) (hs : 0 < s) : ‖ρ k s * s ^ (-(1 / p))‖ ≤
      ρ 0 s * s ^ (-(1 / p₁)) + ρ 0 s * s ^ (-(1 / p₂)) := by
  have a1 := (h.mem k s hs).1
  have a2 := (h.mem 0 s hs).1
  have b1 := Real.rpow_nonneg hs.le (-(1 / p₁))
  have b2 := Real.rpow_nonneg hs.le (-(1 / p₂))
  have c1 := one_div_le_one_div_of_le h1 h2
  have c2 := one_div_le_one_div_of_le hp h3
  have key : s ^ (-(1 / p)) ≤ s ^ (-(1 / p₁)) + s ^ (-(1 / p₂)) := by
    rcases le_total s 1 with h4 | h4
    · linarith [Real.rpow_le_rpow_of_exponent_ge hs h4 (neg_le_neg c1)]
    · linarith [Real.rpow_le_rpow_of_exponent_le h4 (neg_le_neg c2)]
  rw [Real.norm_of_nonneg (mul_nonneg a1 (Real.rpow_nonneg hs.le _)), ← mul_add]
  exact mul_le_mul (le_all h k hs) key (Real.rpow_nonneg hs.le _) a2

/-! ## Cells -/

/-- If the integral over each cell `((1 - κ) t, t)` is at most zero, so is the whole integral. -/
theorem telescope {g : ℝ → ℝ} (hκ : κ ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    (hg : IntervalIntegrable g volume 0 δ)
    (h : ∀ t ∈ Ioc 0 δ, ∫ s in (1 - κ) * t..t, g s ≤ 0) : ∫ s in (0 : ℝ)..δ, g s ≤ 0 := by
  have h0 : 0 < 1 - κ := by linarith [hκ.2]
  have h1 : 1 - κ < 1 := by linarith [hκ.1]
  have hmem : ∀ j : ℕ, (1 - κ) ^ j * δ ∈ Ioc 0 δ := fun j =>
    ⟨by positivity, mul_le_of_le_one_left hδ.le (pow_le_one₀ h0.le h1.le)⟩
  have hsub : ∀ a ∈ Ioc 0 δ, ∀ b ∈ Ioc 0 δ, IntervalIntegrable g volume a b := fun a ha b hb =>
    hg.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le hδ.le]; exact ⟨ha.1.le, ha.2⟩)
      (by rw [uIcc_of_le hδ.le]; exact ⟨hb.1.le, hb.2⟩))
  have h2 : ∀ j : ℕ, ∫ s in (1 - κ) ^ j * δ..δ, g s ≤ 0 := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have h3 := h _ (hmem j)
      rw [← mul_assoc, ← pow_succ'] at h3
      rw [← intervalIntegral.integral_add_adjacent_intervals (hsub _ (hmem (j + 1)) _ (hmem j))
        (hsub _ (hmem j) _ ⟨hδ, le_rfl⟩)]
      linarith
  have h3 : ContinuousWithinAt (fun x => ∫ s in x..δ, g s) (uIcc 0 δ) 0 :=
    intervalIntegral.continuousOn_primitive_interval_left
      ((intervalIntegrable_iff' (by simp)).1 hg) 0 left_mem_uIcc
  have h4 : Tendsto (fun j : ℕ => (1 - κ) ^ j * δ) atTop (𝓝[uIcc 0 δ] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun j => ?_⟩
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).mul_const δ
    · rw [uIcc_of_le hδ.le]; exact ⟨(hmem j).1.le, (hmem j).2⟩
  exact le_of_tendsto (h3.tendsto.comp h4) (.of_forall h2)

/-- On one cell the two weights are the same up to a constant and the factor `1 / (1 - κ)`. -/
theorem cell (h : IsProfile ρ) (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hp : 1 < p) (hp' : p < 21 / 20)
    (ht : 0 < t) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (hcell : |(∫ s in (1 - κ) * t..t, ρ k s * s ^ (-(20 / 21) : ℝ)) -
      c * ∫ s in (1 - κ) * t..t, s ^ (-(20 / 21) : ℝ)| ≤ ε * ∫ s in (1 - κ) * t..t,
        s ^ (-(20 / 21) : ℝ)) :
    (∫ s in (1 - κ) * t..t, ρ k s * s ^ (-(1 / p))) ≤
      (1 - κ)⁻¹ * (c + ε) * ∫ s in (1 - κ) * t..t, s ^ (-(1 / p)) ∧
    c * (∫ s in (1 - κ) * t..t, s ^ (-(1 / p))) ≤
      (1 - κ)⁻¹ * (∫ s in (1 - κ) * t..t, ρ k s * s ^ (-(1 / p))) +
        (1 - κ)⁻¹ * ε * ∫ s in (1 - κ) * t..t, s ^ (-(1 / p)) := by
  have h0 : 0 < 1 - κ := by linarith [hκ.2]
  have h1 : 1 - κ < 1 := by linarith [hκ.1]
  have hu : 0 < (1 - κ) * t := by positivity
  have hut : (1 - κ) * t ≤ t := by nlinarith
  have hpos : ∀ s ∈ Icc ((1 - κ) * t) t, 0 < s := fun s hs => hu.trans_le hs.1
  have iw : ∀ r : ℝ, IntervalIntegrable (fun s : ℝ => s ^ r) volume ((1 - κ) * t) t := fun r =>
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hut]
      exact continuousOn_id.rpow_const fun s hs => .inl (hpos s hs).ne')
  have iρ : ∀ r : ℝ, IntervalIntegrable (fun s : ℝ => ρ k s * s ^ r) volume ((1 - κ) * t) t :=
    fun r => ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hut]
      exact ((h.cont k).mono hpos).mul
        (continuousOn_id.rpow_const fun s hs => .inl (hpos s hs).ne'))
  set K := (1 - κ)⁻¹ with hK
  set a := 20 / 21 - 1 / p with ha
  set m := t ^ a with hm
  have hm0 : 0 < m := Real.rpow_pos_of_pos ht a
  have hK0 : 0 < K := inv_pos.2 h0
  have h2 : 20 / 21 < 1 / p := by rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have h3 : 1 / p < 1 := (div_lt_one (by linarith)).2 hp
  have key : ∀ s ∈ Icc ((1 - κ) * t) t, m * s ^ (-(20 / 21) : ℝ) ≤ s ^ (-(1 / p)) ∧
      s ^ (-(1 / p)) ≤ K * m * s ^ (-(20 / 21) : ℝ) := fun s hs => by
    have hs0 := hpos s hs
    have e : s ^ (-(1 / p)) = s ^ a * s ^ (-(20 / 21) : ℝ) := by
      rw [← Real.rpow_add hs0]; congr 1; rw [ha]; ring
    have h4 := Real.rpow_nonneg hs0.le (-(20 / 21) : ℝ)
    have h5 : m ≤ s ^ a := Real.rpow_le_rpow_of_nonpos hs0 hs.2 (by linarith)
    have h6 : s ^ a ≤ K * m := by
      refine (Real.rpow_le_rpow_of_nonpos hu hs.1 (by linarith)).trans ?_
      rw [Real.mul_rpow h0.le ht.le]
      refine mul_le_mul_of_nonneg_right ?_ hm0.le
      rw [hK, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge h0 h1.le (by linarith)
    rw [e]
    exact ⟨mul_le_mul_of_nonneg_right h5 h4, mul_le_mul_of_nonneg_right h6 h4⟩
  have a1 : m * (∫ s in (1 - κ) * t..t, s ^ (-(20 / 21) : ℝ)) ≤
      ∫ s in (1 - κ) * t..t, s ^ (-(1 / p)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hut ((iw _).const_mul _) (iw _) fun s hs => (key s hs).1
  have a2 : (∫ s in (1 - κ) * t..t, s ^ (-(1 / p))) ≤
      K * m * ∫ s in (1 - κ) * t..t, s ^ (-(20 / 21) : ℝ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hut (iw _) ((iw _).const_mul _) fun s hs => (key s hs).2
  have a3 : m * (∫ s in (1 - κ) * t..t, ρ k s * s ^ (-(20 / 21) : ℝ)) ≤
      ∫ s in (1 - κ) * t..t, ρ k s * s ^ (-(1 / p)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hut ((iρ _).const_mul _) (iρ _) fun s hs => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (key s hs).1 (h.mem k s (hpos s hs)).1
  have a4 : (∫ s in (1 - κ) * t..t, ρ k s * s ^ (-(1 / p))) ≤
      K * m * ∫ s in (1 - κ) * t..t, ρ k s * s ^ (-(20 / 21) : ℝ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hut (iρ _) ((iρ _).const_mul _) fun s hs => ?_
    rw [mul_left_comm (K * m)]
    exact mul_le_mul_of_nonneg_left (key s hs).2 (h.mem k s (hpos s hs)).1
  set V := ∫ s in (1 - κ) * t..t, s ^ (-(20 / 21) : ℝ)
  set R := ∫ s in (1 - κ) * t..t, ρ k s * s ^ (-(20 / 21) : ℝ)
  obtain ⟨b1, b2⟩ := abs_le.1 hcell
  have hKm : 0 < K * m := mul_pos hK0 hm0
  constructor
  · calc _ ≤ K * m * R := a4
      _ ≤ K * m * ((c + ε) * V) := mul_le_mul_of_nonneg_left (by linarith) hKm.le
      _ = K * (c + ε) * (m * V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a1 (by positivity)
  · calc _ ≤ c * (K * m * V) := mul_le_mul_of_nonneg_left a2 hc
      _ = K * m * (c * V) := by ring
      _ ≤ K * m * (R + ε * V) := mul_le_mul_of_nonneg_left (by linarith) hKm.le
      _ = K * (m * R) + K * ε * (m * V) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left a3 hK0.le)
        (mul_le_mul_of_nonneg_left a1 (by positivity))

end TameBins.Profile.Laws
