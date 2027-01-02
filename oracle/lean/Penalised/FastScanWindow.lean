module
public import Penalised.FastScanReflection
import Mathlib.Tactic

/-! One-sided Brownian scan on a rescaled window. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanReflection
open Real MeasureTheory ProbabilityTheory Set TauCeti.Probability ScanCover
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

def inc (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) := fun s ω => W (t+s) ω - W t ω

theorem control (hc : ∀ ω, Continuous (W · ω)) {u r : ℝ} (hp : 0 < u)
    (hr : 1/2 ≤ r) {s x y T : ℝ≥0} (hT : (T:ℝ) = 1/u^2)
    (hx : x ∈ Icc s (s+T)) (hy : y ∈ Icc s (s+T)) (ω : Ω) :
    u * (W y ω - W x ω) ≤ √r * (strip (inc W s) T 4 ω / 2) := by
  have hc' : ∀ ω, Continuous (inc W s · ω) := fun ω =>
    ((hc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have h := strip_controls hc' (x := x-s) (y := y-s) (T := T)
    (tsub_le_iff_right.mpr (by rw [add_comm]; exact hx.2))
    (tsub_le_iff_right.mpr (by rw [add_comm]; exact hy.2)) ω
  have hn := strip_controls hc' (x := T) (y := T) le_rfl le_rfl ω
  rw [sub_self] at hn
  simp only [inc, add_tsub_cancel_of_le hx.1, add_tsub_cancel_of_le hy.1, sub_sub_sub_cancel_right] at h
  have hs : 1/2 ≤ √r := by nlinarith [sq_sqrt (show 0 ≤ r by linarith), sqrt_nonneg r]
  refine (mul_le_mul_of_nonneg_left h hp.le).trans ?_
  unfold strip
  rw [hT, sqrt_div (by norm_num), sqrt_one, sqrt_sq hp.le]
  have hn' := mul_le_mul_of_nonneg_right hs hn
  field_simp
  linarith

theorem brownian_window (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ ω, Continuous (W · ω)) {u : ℝ} (hu : 2 ≤ u) :
    P.real {ω | ∃ x ∈ Icc (0:ℝ) 3, ∃ y ∈ Icc (0:ℝ) 3,
      1 ≤ y - x ∧ u * √(y-x) < W y.toNNReal ω - W x.toNNReal ω} ≤
        32 * (4 * exp ((2*4)^2/2)) * (√(2*π))⁻¹ * u^3 * exp (-(u^2)/2) := by
  have hp : 0 < u := by linarith
  let T : ℝ≥0 := ⟨1/u^2, by positivity⟩
  have ht : 0 < T := NNReal.coe_pos.mp (by change (0:ℝ) < 1/u^2; positivity)
  let g : Grid u → ℝ≥0 := fun i => ⟨(i.val : ℝ)/u^2, by positivity⟩
  let s : Box u → ℝ≥0 := fun p => g p.1
  let a : Box u → ℝ≥0 := fun p => s p + T
  let b : Box u → ℝ≥0 := fun p => max (g p.2) (a p + 1/2)
  have hab (p : Box u) : a p < b p := lt_of_lt_of_le
    (lt_add_of_pos_right _ (by norm_num : (0:ℝ≥0) < 1/2)) (le_max_right _ _)
  let G := fun p ω => (W (b p) ω - W (a p) ω) / √((b p:ℝ) - a p)
  let base := fun q : Box u × Bool => if q.2 then b q.1 else s q.1
  let V := fun q => strip (inc W (base q)) T 4
  have hcont (t : ℝ≥0) : ∀ ω, Continuous (inc W t · ω) := fun ω =>
    ((hc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hm (q : Box u × Bool) := strip_moment (hW.shift (base q)) (hcont _)
    (fun ω => by simp) ht 4
  refine window_upper hu (fun x => W x.toNNReal) G V ?_ ?_ ?_ ?_ ?_
    (fun q => (hm q).1) (fun q => (hm q).2) (by positivity)
  · intro i j x y ω A B hx hy hxa hax hby hyb hr
    have ha : (a (i,j) : ℝ) = A := rfl
    have hb : (b (i,j) : ℝ) = B := by
      change ((max (g j) (a (i,j) + 1/2) : ℝ≥0):ℝ) = B
      rw [NNReal.coe_max, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat, ha]
      exact max_eq_left (show A + 1/2 ≤ B by linarith)
    have hA : A.toNNReal = a (i,j) := by rw [← ha, Real.toNNReal_coe]
    have hB : B.toNNReal = b (i,j) := by rw [← hb, Real.toNNReal_coe]
    rw [hA,hB]
    refine ⟨by unfold G; rw [ha,hb], ?_, ?_⟩
    · apply control hc hp hr (s := g i) (T := T) rfl _ ⟨le_self_add,le_rfl⟩
      have hs : (g i:ℝ) = (i.val:ℝ)/u^2 := rfl
      constructor <;> rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx.1]
      · rw [hs]
        unfold A at hax
        linarith
      exact hxa
    · apply control hc hp hr (s := b (i,j)) (T := T) rfl ⟨le_rfl,le_self_add⟩
      constructor <;> rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hy.1]
      · exact hb.trans_le hby
      rw [NNReal.coe_add,hb]
      exact hyb
  · intro q
    exact (adapted_strip (hW.shift (base q)) (hcont _) T 4).mono
      (Filtration.le _ _) le_rfl
  · intro p
    exact (((hW.adapted (b p)).mono (ℱ.le _) le_rfl).sub
      ((hW.adapted (a p)).mono (ℱ.le _) le_rfl)).div_const _
  · intro p
    have h := normalized_law (hW.shift (a p)) (tsub_pos_of_lt (hab p))
    rw [add_tsub_cancel_of_le (hab p).le, NNReal.coe_sub (hab p).le] at h
    exact h
  · rintro ⟨p, _|_⟩
    · have h := left_indep (hW.shift (s p)) (hcont _)
        (show T ≤ b p - s p from le_tsub_of_add_le_left (hab p).le) 4
        (√((b p:ℝ) - a p))
      have hsb : s p ≤ b p := le_trans (show s p ≤ a p from le_self_add) (hab p).le
      simp only [add_tsub_cancel_of_le hsb, sub_sub_sub_cancel_right] at h
      exact h
    exact right_indep hW hc (hab p).le T 4 _

/-- The absolute scan bound on a length-three window, without a prescribed
filtration. Each path must be continuous. -/
theorem brownian_abs_window (hW : IsPreBrownianReal W P)
    (hm : ∀ t, Measurable (W t)) (hc : ∀ ω, Continuous (W · ω))
    {u : ℝ} (hu : 2 ≤ u) :
    P.real {ω | ∃ x ∈ Icc (0:ℝ) 3, ∃ y ∈ Icc (0:ℝ) 3,
      1 ≤ y - x ∧ u * √(y-x) < |W y.toNNReal ω - W x.toNNReal ω|} ≤
        64 * (4 * exp ((2*4)^2/2)) * (√(2*π))⁻¹ * u^3 * exp (-(u^2)/2) := by
  have hf := hW.isFilteredPreBrownianReal_natural (fun t => (hm t).stronglyMeasurable)
  have hp := brownian_window hf hc hu
  have hn := brownian_window (filtered_neg hf) (fun ω => (hc ω).neg) hu
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hp hn).trans_eq (by ring)))
  rintro ω ⟨x,hx,y,hy,hd,hw⟩
  rcases lt_abs.mp hw with h|h
  · exact Or.inl ⟨x,hx,y,hy,hd,h⟩
  exact Or.inr ⟨x,hx,y,hy,hd,by simp only [Pi.neg_apply]; linarith⟩

end OracleCount.Penalised.Extreme.Fast.ScanReflection
