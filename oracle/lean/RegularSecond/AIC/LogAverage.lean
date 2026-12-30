module
public import RegularSecond.AIC.LogBand
public import RegularSecond.Noise.Avg
/-! # A negligible likelihood window average
See oracle/notes/regular-ranking.md sections 13.3 and 15.10. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}
variable {a : ℕ → ℝ} {R : ℕ → ℕ} {W : ℕ → Finset ℕ} {s t : ℝ}

def average (f : ℝ → ℝ) (W : ℕ → Finset ℕ) (t : ℝ) (n M : ℕ) (w : Fin M → ℝ) :=
  (∑ m ∈ W n, fluct f n M m t w) / (W n).card

theorem average_small (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (ha : Tendsto a atTop atTop)
    (cube : ∀ n : ℕ, a n ^ 3 = fisher f f' * n / 6) (hr : refines a R)
    (hw : ∀ T : ℕ, ∀ᶠ n in atTop, ∀ m ∈ W n, (n,m) ∈ nearSet a T)
    (hne : ∀ᶠ n in atTop, 0 < ((W n).card:ℝ)) (t : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => (normalLaw (Fin (R n))).real
      {w | ε * gainScale a n < |average f W t n (R n) w|}) atTop (𝓝 0) := by
  set C := (1+t)^2 + 2 + (4*|1+t|)^2
  have cp : 0 < C := by unfold C; positivity
  let z (n : ℕ) := ε / (2 * √C) * √(log (a n))
  have hz : Tendsto z atTop atTop :=
    (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp ha)).const_mul_atTop (by positivity)
  have lim : Tendsto (fun n => 2 * exp (1-z n)) atTop (𝓝 0) := by
    have h := (tendsto_exp_atBot.comp ((tendsto_const_nhds (x := (1:ℝ))).add_atBot
      (tendsto_neg_atTop_atBot.comp hz))).const_mul 2
    simpa [Function.comp_def, sub_eq_add_neg] using h
  obtain ⟨L, -, hL⟩ := (nearF_basis _).eventually_iff.mp
    (hr.and (((nearF_m ha).eventually_gt_atTop 0).and
      ((tilt_diag hf hc hb ha cube hr t).eventually_lt_const
        (show (1+t)^2+1 < (1+t)^2+2 by linarith))))
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ lim
  filter_upwards [hw L, hne, ha.eventually_ge_atTop 1,
    eventually_gt_atTop 0] with n h hN h1 hn
  let A (m : ℕ) := tiltMat f n (R n) m t
  let b := vec f n (R n)
  set V := a n / (n:ℝ)^2
  have ap : 0 < a n := by linarith
  have np : (0:ℝ) < n := by positivity
  have vp : 0 < V := by unfold V; positivity
  have op (m) (hm : m ∈ W n) : OpBound (A m) (|1+t|/(2*n:ℝ)) :=
    tilt_op hf hc hb (hL (h m hm)).2.1 (hn.trans_le (hL (h m hm)).1.1)
      (hL (h m hm)).1.2 n t
  have hv (m) (hm : m ∈ W n) : gVar (A m) (b m) ≤ C * V := by
    have u : tiltCov f a t n (R n) m m < (1+t)^2+2 := (hL (h m hm)).2.2
    rw [tiltCov, div_lt_iff₀ (by positivity)] at u
    refine u.le.trans (mul_le_mul ?_ ?_ (by positivity) cp.le)
    · unfold C; linarith [sq_nonneg (4*|1+t|)]
    · unfold V; gcongr; nlinarith
  have hs (m : ℕ) : (A m).IsSymm := by
    unfold A
    rw [tiltMat, Matrix.IsSymm, Matrix.transpose_smul, mat_symm]
  have tail := gauss_tail (A := ((W n).card:ℝ)⁻¹ • ∑ k ∈ W n, A k)
    (q := |1+t|/(2*n:ℝ)) (V := C*V)
    (by rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sum,
          Finset.sum_congr rfl fun k _ => hs k])
    (by
      have u := Maxima.opBound_smul (opBound_sum op) ((W n).card:ℝ)⁻¹
      rwa [abs_of_pos (inv_pos.mpr hN), ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul] at u)
    (((W n).card:ℝ)⁻¹ • ∑ k ∈ W n, b k) (by positivity)
    (by
      apply le_sqrt_of_sq_le
      calc
        _ = (4*|1+t|)^2 * (1/(n:ℝ)^2) := by ring
        _ ≤ C * V := by
          have hC : (4*|1+t|)^2 ≤ C := by unfold C; nlinarith [sq_nonneg (1+t)]
          unfold V
          gcongr)
    (gVar_avg (card_pos.mp (by exact_mod_cast hN)) A b hv) (z n)
  refine (measureReal_mono ?_).trans tail
  intro w hw'
  change _ ≤ |gForm _ _ _|
  rw [Maxima.gForm_smul, gForm_sum, ← div_eq_inv_mul]
  refine le_trans (le_of_eq ?_) hw'.le
  unfold z gainScale V
  rw [sqrt_mul cp.le, sqrt_div ap.le, sqrt_sq np.le, sqrt_mul ap.le]
  field_simp

theorem point_small (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (ha : Tendsto a atTop atTop)
    (cube : ∀ n : ℕ, a n ^ 3 = fisher f f' * n / 6) (hr : refines a R)
    (hw : LocalWindow a W) {k : ℕ → ℕ}
    (hk : ∀ᶠ n in atTop, k n ∈ W n) (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => (normalLaw (Fin (R n))).real
      {w | ε * gainScale a n < |fluct f n (R n) (k n) t w|}) atTop (𝓝 0) := by
  simpa [average] using average_small hf hc hb ha cube hr (W := fun n => {k n})
    (fun T => by
      filter_upwards [hw.close T, hk] with n h u m hm
      rw [mem_singleton.mp hm]
      exact h _ u) (by simp) t he

end OracleCount.RegularSecond.AIC.LogScore
