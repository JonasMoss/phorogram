module

public import H1Counts.Main

/-! # An interval on which f' is close to a constant

The constants a, lo, hi come first. Then for any demands K and θ there is an interval on which the
exceptional set and the square deviation of f' are small. The density may vanish elsewhere. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {f g : ℝ → ℝ}

theorem wide_mono {a hi H H' L L' : ℝ} (w : Wide a hi H L) (h1 : 1 ≤ H') (h2 : H' ≤ H)
    (h3 : L ≤ L') : Wide a hi H' L' := by
  have hL := w.one
  have ha := abs_nonneg a
  refine ⟨w.slope, hL.trans h3, w.hi_one, h1, w.first.trans ?_, le_trans ?_ (w.second.trans ?_)⟩
  · gcongr
  · gcongr
  · gcongr

theorem inner_spot (hD : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ a lo hi : ℝ, a ≠ 0 ∧ 0 < lo ∧ 1 ≤ hi ∧ ∀ K θ : ℝ, 0 < K → 0 < θ → ∃ (A B c₀ : ℝ) (O : Set ℝ),
      (0 < A ∧ B < 1) ∧ Spot f lo hi A B ∧ MeasurableSet O ∧ Calm g a A B O ∧ 0 < c₀ ∧
      (∀ (n : ℕ) (X : Fin n → ℝ) (P : Bins), FreePartition P → lossOf f X P < c₀ →
        ∀ e ∈ P, ∀ x ∈ Icc (A+(B-A)/4) (B-(B-A)/4), x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ B) ∧
      K*volume.real (O ∩ Icc A B) + (∫ x in A..B, (g x - a)^2) ≤
        θ*(prim f (B-(B-A)/4) - prim f (A+(B-A)/4)) := by
  obtain ⟨x₀, hx⟩ := hD.exists_good hne
  set a := g x₀ with ha
  have ha0 : a ≠ 0 := hx.slope
  have ha' := abs_pos.mpr ha0
  have hf0 := hx.pos
  let lo := f x₀/2
  let hi := 1 + 2*f x₀
  have hlo : 0 < lo := by positivity
  refine ⟨a, lo, hi, ha0, hlo, by unfold hi; linarith, fun K₀ θ hK₀ hθ => ?_⟩
  obtain ⟨δ₀, hδ₀, hcont⟩ := Metric.continuous_iff.mp hD.cont x₀ (f x₀/2) (by positivity)
  let K := K₀*(32/|a|) + 1
  have hK : 0 < K := by positivity
  let t := min 1 (min (|a|/8) (θ*lo/2/K))
  have ht : 0 < t := by positivity
  obtain ⟨δ₂, hδ₂, hmean⟩ := hx.mean hD (sq_pos_of_pos ht)
  let r := min (min δ₀ δ₂) (min x₀ (1-x₀))/2
  have hx1 := hx.mem
  have hr : 0 < r := by
    have := sub_pos.mpr hx1.2; have := hx1.1; positivity
  have r1 : r < δ₀ := by
    have : min (min δ₀ δ₂) (min x₀ (1-x₀)) ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
    unfold r; linarith
  have r2 : r < δ₂ := by
    have : min (min δ₀ δ₂) (min x₀ (1-x₀)) ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    unfold r; linarith
  have r3 : r < x₀ := by
    have : min (min δ₀ δ₂) (min x₀ (1-x₀)) ≤ x₀ := (min_le_right _ _).trans (min_le_left _ _)
    unfold r; linarith [hx1.1]
  have r4 : r < 1-x₀ := by
    have : min (min δ₀ δ₂) (min x₀ (1-x₀)) ≤ 1-x₀ := (min_le_right _ _).trans (min_le_right _ _)
    unfold r; linarith [hx1.2]
  let A := x₀-r
  let B := x₀+r
  have hAB : A < B := by unfold A B; linarith
  have hsp : Spot f lo hi A B := by
    have hb (x) (h : x ∈ Icc A B) : |f x - f x₀| < f x₀/2 := by
      have := hcont x (by
        rw [Real.dist_eq, abs_lt]
        have h1 := h.1; have h2 := h.2
        unfold A at h1; unfold B at h2
        constructor <;> linarith)
      rwa [Real.dist_eq] at this
    refine ⟨by unfold A; linarith, hAB, by unfold B; linarith, hlo, fun x h => ?_, fun x h => ?_⟩
    · have := (abs_lt.mp (hb x h)).1; unfold lo; linarith
    · have := (abs_lt.mp (hb x h)).2; unfold hi; linarith
  have hw := sub_pos.mpr hAB
  have hsq : (∫ x in A..B, (g x - a)^2) ≤ t^2*(B-A) :=
    hmean A B (by unfold A; linarith) (by unfold B; linarith) (by unfold A; linarith)
      (by unfold B; linarith)
  have habs : (∫ x in A..B, |g x - a|) ≤ t*(B-A) := by
    have h1 := integral_cauchy hAB (hD.dev_int a A B) (by
      simp only [sq_abs]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hAB.le).mpr
        ((win_int hD hAB.le).mono_set Ioc_subset_Icc_self))
    simp only [sq_abs] at h1
    refine abs_le_of_sq_le_sq' (h1.trans ?_) (by positivity) |>.2
    calc _ ≤ (B-A)*(t^2*(B-A)) := mul_le_mul_of_nonneg_left hsq hw.le
      _ = _ := by ring
  obtain ⟨O, hO, hcalm, hvol⟩ := hD.exists_calm ha0 hAB.le
  obtain ⟨c₀, hc₀, hins⟩ := inside_of_cheap hD hsp (a := a) (by
    have h1 : t ≤ |a|/8 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 hw.le
    have h3 : 0 < |a| * (B-A) := mul_pos ha' hw
    linarith)
  refine ⟨A, B, c₀, O, ⟨by unfold A; linarith, by unfold B; linarith⟩, hsp, hO,
    hcalm, hc₀, hins, ?_⟩
  have h1 := (hsp.time hD.cont zero_le_one (show A ≤ A+(B-A)/4 by linarith)
    (show A+(B-A)/4 ≤ B-(B-A)/4 by linarith) (by linarith)).1
  have h2 : lo*((B-A)/2) ≤ prim f (B-(B-A)/4) - prim f (A+(B-A)/4) := by
    rw [one_mul, one_mul, one_mul] at h1; linarith
  have h3 : volume.real (O ∩ Icc A B) ≤ 32/|a| * (t*(B-A)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left habs (by positivity))
    have hI : 0 ≤ ∫ x in A..B, |g x - a| :=
      intervalIntegral.integral_nonneg_of_forall hAB.le fun _ => abs_nonneg _
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((measure_mono inter_subset_left).trans hvol)
  have h4 : t^2 ≤ t := by nlinarith [min_le_left 1 (min (|a|/8) (θ*lo/2/K))]
  have h5 : t*K ≤ θ*lo/2 :=
    (le_div_iff₀ hK).mp ((min_le_right _ _).trans (min_le_right _ _))
  calc _ ≤ K₀*(32/|a| * (t*(B-A))) + t*(B-A) := by
        refine add_le_add (mul_le_mul_of_nonneg_left h3 hK₀.le) (hsq.trans ?_)
        gcongr
    _ = t*K*(B-A) := by unfold K; ring
    _ ≤ θ*lo/2*(B-A) := by gcongr
    _ = θ*(lo*((B-A)/2)) := by ring
    _ ≤ _ := by gcongr

theorem good_spot (hD : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ a lo hi : ℝ, a ≠ 0 ∧ 0 < lo ∧ 1 ≤ hi ∧ ∀ K θ : ℝ, 0 < K → 0 < θ → ∃ (A B c₀ : ℝ) (O : Set ℝ),
      Spot f lo hi A B ∧ MeasurableSet O ∧ Calm g a A B O ∧ 0 < c₀ ∧
      (∀ (n : ℕ) (X : Fin n → ℝ) (P : Bins), FreePartition P → lossOf f X P < c₀ →
        ∀ e ∈ P, ∀ x ∈ Icc (A+(B-A)/4) (B-(B-A)/4), x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ B) ∧
      K*volume.real (O ∩ Icc A B) + (∫ x in A..B, (g x - a)^2) ≤
        θ*(prim f (B-(B-A)/4) - prim f (A+(B-A)/4)) := by
  obtain ⟨a, lo, hi, ha, hlo, hhi, h⟩ := inner_spot hD hne
  refine ⟨a, lo, hi, ha, hlo, hhi, fun K θ hK hθ => ?_⟩
  obtain ⟨A, B, c₀, O, -, h⟩ := h K θ hK hθ
  exact ⟨A, B, c₀, O, h⟩

end OracleCount.GridH1
