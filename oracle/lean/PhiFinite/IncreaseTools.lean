module

public import PhiFinite.OneSide
import Mathlib.Tactic

/-! # Lower bounds for one-sided walks

(7.8) of `oracle/notes/phi-law-finite.md`, with a shorter proof than there. Let |μ|√n ≤ 1.

* `up_low`: the walk is nonnegative at the times 1, …, n with probability at least c/√n. By the
  rotation lemma the positive part M of its least value has mean at least c/√n. By `stay_side` the
  mean of M² is at most K/√n. So M is positive with probability at least c²/(K√n).
* `harris`: increasing functions of finitely many steps are positively correlated.
* `between_low`: the walk stays between 0 and its end with probability at least c/n. The conditions
  0 ≤ S_j and S_j ≤ S_n are both increasing in the steps, and each has probability at least c/√n. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess SharpCount.Mesh

/-! ### Harris' inequality -/

theorem unit_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {u : Ω → ℝ}
    (hu : Measurable u) (h0 : ∀ x, 0 ≤ u x) (h1 : ∀ x, u x ≤ 1) : Integrable u P :=
  Integrable.of_bound hu.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h0 x)]; exact h1 x)

theorem unit_mul {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a*b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb

/-- Two increasing functions of one variable are positively correlated. -/
theorem mono_corr {P : Measure ℝ} [IsProbabilityMeasure P] {u v : ℝ → ℝ} (hu : Monotone u)
    (hv : Monotone v) (hu0 : ∀ x, 0 ≤ u x) (hu1 : ∀ x, u x ≤ 1) (hv0 : ∀ x, 0 ≤ v x)
    (hv1 : ∀ x, v x ≤ 1) : (∫ x, u x ∂P)*(∫ x, v x ∂P) ≤ ∫ x, u x*v x ∂P := by
  have iu : Integrable u P := unit_int hu.measurable hu0 hu1
  have iv : Integrable v P := unit_int hv.measurable hv0 hv1
  have iuv : Integrable (fun x => u x*v x) P := unit_int (hu.measurable.mul hv.measurable)
    (fun x => mul_nonneg (hu0 x) (hv0 x)) fun x => unit_mul (hu1 x) (hv0 x) (hv1 x)
  set U := ∫ x, u x ∂P
  set V := ∫ x, v x ∂P
  set T := ∫ x, u x*v x ∂P
  have h1 (y : ℝ) : 0 ≤ T - v y*U - u y*V + u y*v y := by
    have h2 : 0 ≤ ∫ x, (u x*v x - v y*u x - u y*v x + u y*v y) ∂P := by
      refine integral_nonneg fun x => ?_
      have h3 : 0 ≤ (u x - u y)*(v x - v y) := by
        rcases le_total x y with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hu h)) (sub_nonpos.mpr (hv h))
        · exact mul_nonneg (sub_nonneg.mpr (hu h)) (sub_nonneg.mpr (hv h))
      change 0 ≤ u x*v x - v y*u x - u y*v x + u y*v y
      linarith
    have i1 := iuv.sub (iu.const_mul (v y))
    have i2 := i1.sub (iv.const_mul (u y))
    have e : ∫ x, (u x*v x - v y*u x - u y*v x + u y*v y) ∂P = T - v y*U - u y*V + u y*v y := by
      have e1 := integral_add i2 (integrable_const (u y*v y))
      have e2 := integral_sub i1 (iv.const_mul (u y))
      have e3 := integral_sub iuv (iu.const_mul (v y))
      simp only [Pi.sub_apply, integral_const_mul, integral_const, probReal_univ, one_smul]
        at e1 e2 e3
      rw [e1, e2, e3]
    rwa [e] at h2
  have h2 : 0 ≤ ∫ y, (T - v y*U - u y*V + u y*v y) ∂P := integral_nonneg h1
  have i1 := (integrable_const T).sub (iv.mul_const U)
  have i2 := i1.sub (iu.mul_const V)
  have e1 := integral_add i2 iuv
  have e2 := integral_sub i1 (iu.mul_const V)
  have e3 := integral_sub (integrable_const T) (iv.mul_const U)
  simp only [Pi.sub_apply, integral_mul_const, integral_const, probReal_univ, one_smul]
    at e1 e2 e3
  rw [e1, e2, e3] at h2
  change 0 ≤ T - V*U - U*V + T at h2
  linarith

/-- **Harris' inequality** for increasing functions of the first n steps. -/
theorem harris (n : ℕ) {F G : (ℕ → ℝ) → ℝ} (hF : Monotone F) (hG : Monotone G)
    (mF : Measurable F) (mG : Measurable G) (hF0 : ∀ g, 0 ≤ F g) (hF1 : ∀ g, F g ≤ 1)
    (hG0 : ∀ g, 0 ≤ G g) (hG1 : ∀ g, G g ≤ 1)
    (dF : ∀ g h : ℕ → ℝ, (∀ l < n, g l = h l) → F g = F h)
    (dG : ∀ g h : ℕ → ℝ, (∀ l < n, g l = h l) → G g = G h) :
    (∫ g, F g ∂gaussLaw)*(∫ g, G g ∂gaussLaw) ≤ ∫ g, F g*G g ∂gaussLaw := by
  induction n generalizing F G with
  | zero =>
    have e1 : F = fun _ => F 0 := funext fun g => dF g 0 fun l hl => absurd hl (Nat.not_lt_zero l)
    have e2 : G = fun _ => G 0 := funext fun g => dG g 0 fun l hl => absurd hl (Nat.not_lt_zero l)
    rw [e1, e2]; simp
  | succ n ih =>
    have hup := update_measurable n
    -- the mean over the last step
    have key {H : (ℕ → ℝ) → ℝ} (mH : Measurable H) (h0 : ∀ g, 0 ≤ H g) (h1 : ∀ g, H g ≤ 1) :
        Measurable (fun g => ∫ z, H (Function.update g n z) ∂gaussianReal 0 1) ∧
        ∫ g, (∫ z, H (Function.update g n z) ∂gaussianReal 0 1) ∂gaussLaw =
          ∫ g, H g ∂gaussLaw := by
      have m1 : Measurable fun p : (ℕ → ℝ) × ℝ => H (Function.update p.1 n p.2) :=
        mH.comp (hup.comp measurable_swap)
      refine ⟨m1.stronglyMeasurable.integral_prod_right.measurable, ?_⟩
      conv_rhs => rw [← gauss_update n, integral_map hup.aemeasurable mH.aestronglyMeasurable]
      have h2 : Integrable (fun p : ℝ × (ℕ → ℝ) => H (Function.update p.2 n p.1))
          ((gaussianReal 0 1).prod gaussLaw) :=
        unit_int (mH.comp hup) (fun p => h0 _) fun p => h1 _
      rw [integral_prod_symm _ h2]
    have hmono {H : (ℕ → ℝ) → ℝ} (hH : Monotone H) (g : ℕ → ℝ) :
        Monotone fun z => H (Function.update g n z) :=
      fun a b hab => hH (update_le_update_iff.mpr ⟨hab, fun _ _ => le_rfl⟩)
    have hsec {H : (ℕ → ℝ) → ℝ} (mH : Measurable H) (h0 : ∀ g, 0 ≤ H g) (h1 : ∀ g, H g ≤ 1)
        (g : ℕ → ℝ) : Integrable (fun z => H (Function.update g n z)) (gaussianReal 0 1) :=
      unit_int (mH.comp (hup.comp (measurable_id.prodMk measurable_const))) (fun _ => h0 _)
        fun _ => h1 _
    have hbar0 {H : (ℕ → ℝ) → ℝ} (h0 : ∀ g, 0 ≤ H g) (g : ℕ → ℝ) :
        0 ≤ ∫ z, H (Function.update g n z) ∂gaussianReal 0 1 := integral_nonneg fun _ => h0 _
    have hbar1 {H : (ℕ → ℝ) → ℝ} (mH : Measurable H) (h0 : ∀ g, 0 ≤ H g) (h1 : ∀ g, H g ≤ 1)
        (g : ℕ → ℝ) : ∫ z, H (Function.update g n z) ∂gaussianReal 0 1 ≤ 1 :=
      (integral_mono (hsec mH h0 h1 g) (integrable_const 1) fun _ => h1 _).trans_eq (by simp)
    have hbarm {H : (ℕ → ℝ) → ℝ} (hH : Monotone H) (mH : Measurable H) (h0 : ∀ g, 0 ≤ H g)
        (h1 : ∀ g, H g ≤ 1) :
        Monotone fun g => ∫ z, H (Function.update g n z) ∂gaussianReal 0 1 :=
      fun a b hab => integral_mono (hsec mH h0 h1 a) (hsec mH h0 h1 b) fun z =>
        hH (update_le_update_iff.mpr ⟨le_rfl, fun i _ => hab i⟩)
    have hbard {H : (ℕ → ℝ) → ℝ} (dH : ∀ g h : ℕ → ℝ, (∀ l < n+1, g l = h l) → H g = H h)
        (g h : ℕ → ℝ) (hgh : ∀ l < n, g l = h l) :
        ∫ z, H (Function.update g n z) ∂gaussianReal 0 1 =
          ∫ z, H (Function.update h n z) ∂gaussianReal 0 1 := by
      refine integral_congr_ae (ae_of_all _ fun z => dH _ _ fun l hl => ?_)
      rcases eq_or_ne l n with rfl | h1
      · simp
      · rw [Function.update_of_ne h1, Function.update_of_ne h1]; exact hgh l (by omega)
    have hFG0 (g) : 0 ≤ F g*G g := mul_nonneg (hF0 g) (hG0 g)
    have hFG1 (g) : F g*G g ≤ 1 := unit_mul (hF1 g) (hG0 g) (hG1 g)
    have mFG : Measurable fun g => F g*G g := mF.mul mG
    have h1 := ih (hbarm hF mF hF0 hF1) (hbarm hG mG hG0 hG1) (key mF hF0 hF1).1
      (key mG hG0 hG1).1 (hbar0 hF0) (hbar1 mF hF0 hF1) (hbar0 hG0) (hbar1 mG hG0 hG1)
      (hbard dF) (hbard dG)
    rw [(key mF hF0 hF1).2, (key mG hG0 hG1).2] at h1
    refine h1.trans ?_
    rw [← (key mFG hFG0 hFG1).2]
    refine integral_mono (unit_int ((key mF hF0 hF1).1.mul (key mG hG0 hG1).1)
      (fun g => mul_nonneg (hbar0 hF0 g) (hbar0 hG0 g))
      fun g => unit_mul (hbar1 mF hF0 hF1 g) (hbar0 hG0 g) (hbar1 mG hG0 hG1 g))
      (unit_int (key mFG hFG0 hFG1).1 (hbar0 hFG0) (hbar1 mFG hFG0 hFG1)) fun g => ?_
    exact mono_corr (hmono hF g) (hmono hG g) (fun _ => hF0 _) (fun _ => hF1 _) (fun _ => hG0 _)
      fun _ => hG1 _

/-- Harris' inequality for events. -/
theorem harris_event (n : ℕ) {A B : Set (ℕ → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (iA : ∀ g h, g ≤ h → g ∈ A → h ∈ A) (iB : ∀ g h, g ≤ h → g ∈ B → h ∈ B)
    (dA : ∀ g h : ℕ → ℝ, (∀ l < n, g l = h l) → g ∈ A → h ∈ A)
    (dB : ∀ g h : ℕ → ℝ, (∀ l < n, g l = h l) → g ∈ B → h ∈ B) :
    gaussLaw.real A*gaussLaw.real B ≤ gaussLaw.real (A ∩ B) := by
  have h0 (C : Set (ℕ → ℝ)) (g) : 0 ≤ C.indicator (1 : (ℕ → ℝ) → ℝ) g :=
    indicator_nonneg (fun _ _ => zero_le_one) g
  have h1 (C : Set (ℕ → ℝ)) (g) : C.indicator (1 : (ℕ → ℝ) → ℝ) g ≤ 1 :=
    indicator_le_self' (fun _ _ => zero_le_one) g
  have hm {C : Set (ℕ → ℝ)} (iC : ∀ g h, g ≤ h → g ∈ C → h ∈ C) :
      Monotone (C.indicator (1 : (ℕ → ℝ) → ℝ)) := by
    intro g h hgh
    by_cases hg : g ∈ C
    · rw [indicator_of_mem hg, indicator_of_mem (iC g h hgh hg)]; rfl
    · rw [indicator_of_notMem hg]; exact h0 C h
  have hd {C : Set (ℕ → ℝ)} (dC : ∀ g h : ℕ → ℝ, (∀ l < n, g l = h l) → g ∈ C → h ∈ C)
      (g h : ℕ → ℝ) (hgh : ∀ l < n, g l = h l) :
      C.indicator (1 : (ℕ → ℝ) → ℝ) g = C.indicator 1 h := by
    by_cases hg : g ∈ C
    · rw [indicator_of_mem hg, indicator_of_mem (dC g h hgh hg)]; rfl
    · rw [indicator_of_notMem hg,
        indicator_of_notMem fun hh => hg (dC h g (fun l hl => (hgh l hl).symm) hh)]
  have h := harris n (hm iA) (hm iB) (measurable_one.indicator hA) (measurable_one.indicator hB)
    (h0 A) (h1 A) (h0 B) (h1 B) (hd dA) (hd dB)
  rw [integral_indicator_one hA, integral_indicator_one hB] at h
  refine h.trans_eq ?_
  rw [← integral_indicator_one (hA.inter hB), inter_indicator_one]
  rfl

/-! ### The lower bound for one side -/

/-- The end is above 2√n with positive probability. -/
theorem end_low {n : ℕ} {μ : ℝ} (hn : 1 ≤ n) (hμ : |μ| * √n ≤ 1) :
    bigStep ≤ gaussLaw.real {g | 2*√n ≤ drift μ g n} := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn'
  have hm : MeasurableSet {g : ℕ → ℝ | 3 ≤ g 0} :=
    measurableSet_le measurable_const (measurable_pi_apply 0)
  have h1 : bigStep = gaussLaw.real (groupSum n ⁻¹' {g | 3 ≤ g 0}) := by
    rw [bigStep]
    conv_lhs => rw [← gaussLaw_group hn]
    rw [measureReal_def, measureReal_def, Measure.map_apply (groupSum_measurable n) hm]
  rw [h1]
  refine measureReal_mono fun g hg => ?_
  have h2 : 3 ≤ groupSum n g 0 := hg
  have h3 := drift_group μ g (b := n) hn 1
  rw [mul_one] at h3
  change 2*√n ≤ drift μ g n
  rw [h3, drift_eq, Finset.sum_range_one]
  have h4 := (abs_le.mp (show |μ*√n| ≤ 1 by rwa [abs_mul, abs_of_pos hr])).1
  nlinarith

/-- The mean of the square of the positive part of the least value. -/
theorem least_sq : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (hn : 0 < n) (μ : ℝ), |μ| * √n ≤ 1 →
    Integrable (fun g => (max 0 (least (drift μ g) hn))^2) gaussLaw ∧
    ∫ g, (max 0 (least (drift μ g) hn))^2 ∂gaussLaw ≤ K/√n := by
  obtain ⟨K, hK, hside⟩ := stay_side
  have i4 : Integrable (fun z : ℝ => 16*(1+z^4)) (gaussianReal 0 1) := by
    have h1 := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by norm_num)
    refine ((integrable_const (1:ℝ)).add (h1.congr (ae_of_all _ fun z => ?_))).const_mul 16
    simp only [id, Real.norm_eq_abs]
    exact (by decide : Even 4).pow_abs z
  set C := ∫ z, 16*(1+z^4) ∂gaussianReal 0 1
  have hC : 0 ≤ C := integral_nonneg fun z => by positivity
  refine ⟨2*K*C + 2*C + 1, by positivity, fun n hn μ hμ => ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr hn'
  have hμ1 : |μ| ≤ 1 := by nlinarith [abs_nonneg μ]
  let F (g : ℕ → ℝ) : ℝ := (max 0 (least (drift μ g) hn))^2
  have hFm : Measurable F := (measurable_const.max (least_meas μ hn)).pow_const 2
  have hF0 (g) : 0 ≤ F g := sq_nonneg _
  have hi : Integrable F gaussLaw := by
    refine (drift_sq_int μ n).integrable_sq.mono' hFm.aestronglyMeasurable
      (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg (hF0 g), ← sq_abs (drift μ g n)]
    exact pow_le_pow_left₀ (le_max_left _ _)
      (max_le (abs_nonneg _) ((least_le (drift μ g) hn hn le_rfl).trans (le_abs_self _))) 2
  refine ⟨hi, ?_⟩
  have hup := update_measurable 0
  have hi2 : Integrable (fun p : ℝ × (ℕ → ℝ) => F (Function.update p.2 0 p.1))
      ((gaussianReal 0 1).prod gaussLaw) := by
    rw [← gauss_update 0] at hi
    exact hi.comp_measurable hup
  have e1 : ∫ g, F g ∂gaussLaw =
      ∫ z, ∫ g, F (Function.update g 0 z) ∂gaussLaw ∂gaussianReal 0 1 := by
    conv_lhs => rw [← gauss_update 0]
    rw [integral_map hup.aemeasurable hFm.aestronglyMeasurable, integral_prod _ hi2]
  -- the value after the first step
  have d1 (g : ℕ → ℝ) (z : ℝ) : drift μ (Function.update g 0 z) 1 = μ + z := by
    rw [drift_eq]; simp
  have hin (z : ℝ) : ∫ g, F (Function.update g 0 z) ∂gaussLaw ≤
      (2*K + 2)/√n*(16*(1+z^4)) := by
    have hz : (|μ+z|)^2*(1+|μ+z|) ≤ 16*(1+z^4) := by
      have h1 : |μ+z| ≤ 1+|z| := (abs_add_le _ _).trans (by linarith)
      have h2 : z^4 = |z|^4 := ((by decide : Even 4).pow_abs z).symm
      rw [h2]
      calc _ ≤ (1+|z|)^2*(1+(1+|z|)) := by gcongr
        _ ≤ _ := by
          set t := |z|
          have ht : 0 ≤ t := abs_nonneg z
          nlinarith [sq_nonneg (t^2-1), sq_nonneg (t-1), sq_nonneg (t^2-t), pow_nonneg ht 3,
            sq_nonneg t]
    have hz0 : 0 ≤ (|μ+z|)^2 := by positivity
    let A : Set (ℕ → ℝ) := {g | (fun l => g (1+l)) ∈ Up μ |μ+z| (n-1)}
    have hA : MeasurableSet A := (Up_meas _ _ _).preimage (by fun_prop)
    have hb (g : ℕ → ℝ) : F (Function.update g 0 z) ≤ A.indicator (fun _ => (|μ+z|)^2) g := by
      set g' := Function.update g 0 z
      by_cases hg : g ∈ A
      · rw [indicator_of_mem hg]
        refine pow_le_pow_left₀ (le_max_left _ _) (max_le (abs_nonneg _) ?_) 2
        exact ((least_le (drift μ g') hn le_rfl hn).trans_eq (d1 g z)).trans (le_abs_self _)
      · rw [indicator_of_notMem hg]
        have h1 : least (drift μ g') hn ≤ 0 := by
          by_contra! h2
          refine hg (mem_Up.mpr fun j h3 h4 => ?_)
          have h5 := h2.trans_le (least_le (drift μ g') hn (j := 1+j) (by omega) (by omega))
          rw [drift_add, d1] at h5
          have h6 : (fun l => g' (1+l)) = fun l => g (1+l) :=
            funext fun l => Function.update_of_ne (by omega) _ _
          rw [h6] at h5
          linarith [le_abs_self (μ+z)]
        simp only [F]
        rw [max_eq_left h1]; simp
    have hs : ∫ g, F (Function.update g 0 z) ∂gaussLaw ≤ (|μ+z|)^2*gaussLaw.real A := by
      refine (integral_mono_of_nonneg (ae_of_all _ fun g => hF0 _)
        ((integrable_const _).indicator hA) (ae_of_all _ hb)).trans_eq ?_
      rw [integral_indicator_const _ hA, smul_eq_mul, mul_comm]
    have hP : gaussLaw.real A ≤ (2*K+2)*(1+|μ+z|)/√n := by
      rw [comp_prob (add_right_injective 1) (Up_meas _ _ _)]
      rcases Nat.lt_or_ge n 2 with h | h
      · obtain rfl : n = 1 := by omega
        refine measureReal_le_one.trans ?_
        rw [Nat.cast_one, Real.sqrt_one, div_one]
        nlinarith [abs_nonneg (μ+z), mul_nonneg hK.le (abs_nonneg (μ+z))]
      · have h1 : (0:ℝ) < (n-1 : ℕ) := by exact_mod_cast (by omega : 0 < n-1)
        have h2 : √((n-1 : ℕ):ℝ) ≤ √n := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)
        have h3 : √(n:ℝ) ≤ 2*√((n-1 : ℕ):ℝ) := by
          have : (n:ℝ) ≤ 2^2*(n-1 : ℕ) := by exact_mod_cast (by omega : n ≤ 2^2*(n-1))
          refine (Real.sqrt_le_sqrt this).trans_eq ?_
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
        have h4 := hside (n-1) μ |μ+z| (by omega)
          ((mul_le_mul_of_nonneg_left h2 (abs_nonneg μ)).trans hμ) (abs_nonneg _)
        refine h4.trans ?_
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr h1) (by linarith)]
        calc _ ≤ K*(1+|μ+z|)*(2*√((n-1 : ℕ):ℝ)) := by gcongr
          _ ≤ _ := by
            have : 0 ≤ (1+|μ+z|)*√((n-1 : ℕ):ℝ) := by positivity
            nlinarith
    calc _ ≤ (|μ+z|)^2*((2*K+2)*(1+|μ+z|)/√n) := hs.trans (by gcongr)
      _ = (2*K+2)/√n*((|μ+z|)^2*(1+|μ+z|)) := by ring
      _ ≤ _ := by gcongr
  change ∫ g, F g ∂gaussLaw ≤ _
  rw [e1]
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => integral_nonneg fun g => hF0 _)
    (i4.const_mul _) (ae_of_all _ hin)).trans ?_
  rw [integral_const_mul]
  change (2*K+2)/√n*C ≤ _
  rw [div_mul_eq_mul_div]
  gcongr
  linarith

/-- **The second bound of (7.8).** -/
theorem up_low : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (μ : ℝ), 1 ≤ n → |μ| * √n ≤ 1 →
    c/√n ≤ gaussLaw.real (Up μ 0 n) := by
  obtain ⟨K, hK, hsq⟩ := least_sq
  have hp := bigStep_pos
  refine ⟨4*bigStep^2/K, by positivity, fun n μ hn hμ => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn'
  have hs : √(n:ℝ)*√n = n := Real.mul_self_sqrt hn'.le
  obtain ⟨i2, h2⟩ := hsq n hn μ hμ
  let m (g : ℕ → ℝ) : ℝ := max 0 (least (drift μ g) hn)
  -- the mean of m
  have h1 : 2*bigStep/√n ≤ ∫ g, m g ∂gaussLaw := by
    change _ ≤ ∫ g, max 0 (least (drift μ g) hn) ∂gaussLaw
    rw [mean_min μ hn, le_div_iff₀ hn']
    have h3 : MeasurableSet {g | 2*√n ≤ drift μ g n} :=
      measurableSet_le measurable_const (drift_meas μ n)
    have h4 : 2*√n*gaussLaw.real {g | 2*√n ≤ drift μ g n} ≤
        ∫ g, max 0 (drift μ g n) ∂gaussLaw := by
      rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ h3]
      refine integral_mono ((integrable_const _).indicator h3) ?_ fun g => ?_
      · exact ((drift_sq_int μ n).integrable one_le_two).pos_part.congr
          (ae_of_all _ fun g => max_comm _ _)
      · by_cases hg : g ∈ {g | 2*√n ≤ drift μ g n}
        · rw [indicator_of_mem hg]; exact le_max_of_le_right hg
        · rw [indicator_of_notMem hg]; exact le_max_left _ _
    refine le_trans ?_ h4
    have h5 := end_low hn hμ
    calc 2*bigStep/√n*n = 2*√n*bigStep := by
          nth_rewrite 2 [← hs]; field_simp
      _ ≤ _ := by gcongr
  -- m is positive only on the event
  let T := K/(2*bigStep)
  have hT : 0 < T := by positivity
  have hb (g : ℕ → ℝ) : m g ≤ (Up μ 0 n).indicator (fun _ => T/2) g + (m g)^2/(2*T) := by
    have h6 : m g ≤ T/2 + (m g)^2/(2*T) := by
      rw [← sub_nonneg]
      have : T/2 + (m g)^2/(2*T) - m g = (m g - T)^2/(2*T) := by field_simp; ring
      rw [this]; positivity
    by_cases hg : g ∈ Up μ 0 n
    · rw [indicator_of_mem hg]; exact h6
    · rw [indicator_of_notMem hg, zero_add]
      have h7 : m g = 0 := by
        refine max_eq_left ?_
        by_contra! h8
        refine hg (mem_Up.mpr fun j h3 h4 => ?_)
        rw [zero_add]
        exact h8.le.trans (least_le (drift μ g) hn h3 h4)
      rw [h7]; simp
  have hU := Up_meas μ 0 n
  have i1 : Integrable ((Up μ 0 n).indicator fun _ => T/2) gaussLaw :=
    (integrable_const _).indicator hU
  have h3 : ∫ g, m g ∂gaussLaw ≤ gaussLaw.real (Up μ 0 n)*(T/2) + (K/√n)/(2*T) := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun g => le_max_left _ _)
      (i1.add (i2.div_const (2*T))) (ae_of_all _ hb)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add i1 (i2.div_const _), integral_indicator_const _ hU, smul_eq_mul, integral_div]
    gcongr
  have h4 : (K/√n)/(2*T) = bigStep/√n := by simp only [T]; field_simp
  rw [h4] at h3
  have h5 : bigStep/√n ≤ gaussLaw.real (Up μ 0 n)*(T/2) := by
    have : 2*bigStep/√n = bigStep/√n + bigStep/√n := by ring
    linarith
  rw [← div_le_iff₀ (by positivity)] at h5
  refine le_trans (le_of_eq ?_) h5
  simp only [T]; field_simp; ring

/-! ### Between 0 and the end -/

/-- The walk seen backwards from n is nonnegative up to y at the times 1, …, J. -/
def Back (μ y : ℝ) (J n : ℕ) : Set (ℕ → ℝ) :=
  {g | (fun l => g (SharpCount.Mesh.refl n l)) ∈ Up μ y J}

theorem mem_Back {μ y : ℝ} {J n : ℕ} (hJ : J ≤ n) {g : ℕ → ℝ} :
    g ∈ Back μ y J n ↔ ∀ j, 1 ≤ j → j ≤ J → drift μ g (n-j) ≤ drift μ g n + y := by
  rw [Back, mem_ofPred_eq, mem_Up]
  refine forall_congr' fun j => forall_congr' fun _ => forall_congr' fun h => ?_
  rw [← drift_back μ g (h.trans hJ)]
  constructor <;> intro h <;> linarith

theorem Back_meas (μ y : ℝ) (J n : ℕ) : MeasurableSet (Back μ y J n) :=
  (Up_meas μ y J).preimage (by fun_prop)

theorem Back_prob (μ y : ℝ) (J n : ℕ) :
    gaussLaw.real (Back μ y J n) = gaussLaw.real (Up μ y J) :=
  comp_prob (refl_injective n) (Up_meas μ y J)

theorem drift_mono (μ : ℝ) {g h : ℕ → ℝ} (hgh : g ≤ h) (k : ℕ) : drift μ g k ≤ drift μ h k := by
  rw [drift_eq, drift_eq]
  exact Finset.sum_le_sum fun l _ => add_le_add le_rfl (hgh l)

theorem drift_congr (μ : ℝ) {g h : ℕ → ℝ} {k : ℕ} (hgh : ∀ l < k, g l = h l) :
    drift μ g k = drift μ h k := by
  rw [drift_eq, drift_eq]
  exact Finset.sum_congr rfl fun l hl => by rw [hgh l (Finset.mem_range.mp hl)]

/-- **The first bound of (7.8).** The walk stays between 0 and its end. -/
theorem between_low : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (μ : ℝ), 1 ≤ n → |μ| * √n ≤ 1 →
    c/n ≤ gaussLaw.real (Up μ 0 n ∩ Back μ 0 n n) := by
  obtain ⟨c, hc, h⟩ := up_low
  refine ⟨c^2, by positivity, fun n μ hn hμ => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hr : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn'
  have h1 := h n μ hn hμ
  have h2 := harris_event n (Up_meas μ 0 n) (Back_meas μ 0 n n)
    (fun g h hgh hg => mem_Up.mpr fun j h1 h2 =>
      (mem_Up.mp hg j h1 h2).trans (by gcongr; exact drift_mono μ hgh j))
    (fun g h hgh hg => mem_Up.mpr fun j h1 h2 => (mem_Up.mp hg j h1 h2).trans (by
      gcongr; exact drift_mono μ (fun l => hgh _) j))
    (fun g h hgh hg => mem_Up.mpr fun j h1 h2 => by
      rw [← drift_congr μ fun l hl => hgh l (hl.trans_le h2)]; exact mem_Up.mp hg j h1 h2)
    (fun g h hgh hg => (mem_Back le_rfl).mpr fun j h1 h2 => by
      rw [← drift_congr μ fun l hl => hgh l (hl.trans_le (Nat.sub_le n j)),
        ← drift_congr μ hgh]
      exact (mem_Back le_rfl).mp hg j h1 h2)
  rw [Back_prob] at h2
  refine le_trans ?_ h2
  calc c^2/n = c/√n*(c/√n) := by
        rw [div_mul_div_comm, Real.mul_self_sqrt hn'.le, sq]
    _ ≤ _ := mul_le_mul h1 h1 (by positivity) measureReal_nonneg

end OracleCount.PhiFinite
