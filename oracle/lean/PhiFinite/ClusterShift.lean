module

public import PhiFinite.Defs
public import SharpCount.Flat

/-! # A smooth change of the height

Stage 4 of `oracle/notes/phi-law-finite.md`, section 7. T has the two parts [A, A+w] and [B, B+w],
and J is [A+w, B].

* `lift`: the path W + θψ, where ψ is 1 on J, 0 outside J and T, and linear on both parts of T.
* `psum_lift`: its height, with `hat` for ψ/√δ.
* `lift_prob`: P(S)^4 ≤ exp(3E) P(g^θ ∈ S) with E = θ²/(δw).
* `lift_mean`: the same with the mean measure of the set of θ in [0,1]. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh (shift dens shift_measurable shift_integral dens_integrable dens_sq dens_mean
  dens_pos)
variable {δ θ : ℝ} {A w B k : ℕ} {g : ℕ → ℝ}

/-- The path with the height changed by θ on J. -/
def lift (δ : ℝ) (A w B : ℕ) (θ : ℝ) (g : ℕ → ℝ) : ℕ → ℝ :=
  shift (-(θ * (1/(√δ*w)))) (Finset.Ico B (B+w)) (shift (θ * (1/(√δ*w))) (Finset.Ico A (A+w)) g)

/-- The height ψ/√δ. -/
def hat (δ : ℝ) (A w B k : ℕ) : ℝ :=
  1/(√δ*w) * (((min (k-A) w : ℕ):ℝ) - ((min (k-B) w : ℕ):ℝ))

theorem min_step (A w k : ℕ) : ((min (k+1-A) w : ℕ):ℝ) - ((min (k-A) w : ℕ):ℝ) =
    if k ∈ Finset.Ico A (A+w) then 1 else 0 := by
  split_ifs with h
  · rw [Finset.mem_Ico] at h
    have : min (k+1-A) w = min (k-A) w + 1 := by omega
    rw [this]; push_cast; ring
  · rw [Finset.mem_Ico] at h
    have : min (k+1-A) w = min (k-A) w := by omega
    rw [this, sub_self]

theorem hat_succ (δ : ℝ) (A w B k : ℕ) : hat δ A w B (k+1) - hat δ A w B k = 1/(√δ*w) *
    ((if k ∈ Finset.Ico A (A+w) then 1 else 0) - (if k ∈ Finset.Ico B (B+w) then 1 else 0)) := by
  rw [← min_step A w k, ← min_step B w k, hat, hat]; ring

theorem lift_cell (δ : ℝ) (A w B : ℕ) (θ : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    lift δ A w B θ g k = g k + θ * (hat δ A w B (k+1) - hat δ A w B k) := by
  rw [hat_succ, lift, shift, shift]
  split_ifs <;> ring

theorem hat_zero (δ : ℝ) (A w B : ℕ) : hat δ A w B 0 = 0 := by simp [hat]

theorem psum_lift (δ : ℝ) (A w B : ℕ) (θ : ℝ) (g : ℕ → ℝ) (k : ℕ) :
    psum (lift δ A w B θ g) k = psum g k + θ * hat δ A w B k := by
  induction k with
  | zero => simp [psum_zero, hat_zero]
  | succ k ih => rw [psum_succ, psum_succ, ih, lift_cell]; ring

theorem hat_left (h : k ≤ A) (hAB : A + w ≤ B) : hat δ A w B k = 0 := by
  have h1 : k - A = 0 := by omega
  have h2 : k - B = 0 := by omega
  simp [hat, h1, h2]

theorem hat_mid (hw : 0 < w) (h1 : A + w ≤ k) (h2 : k ≤ B) : hat δ A w B k = 1/√δ := by
  have h3 : min (k-A) w = w := by omega
  have h4 : min (k-B) w = 0 := by omega
  have : (w:ℝ) ≠ 0 := by positivity
  rw [hat, h3, h4, Nat.cast_zero, sub_zero, one_div_mul_eq_div, mul_comm, div_mul_cancel_left₀ this,
    one_div]

theorem hat_right (h : B + w ≤ k) (hAB : A + w ≤ B) : hat δ A w B k = 0 := by
  have h3 : min (k-A) w = w := by omega
  have h4 : min (k-B) w = w := by omega
  rw [hat, h3, h4, sub_self, mul_zero]

theorem hat_nonneg (hAB : A ≤ B) : 0 ≤ hat δ A w B k := by
  have h : min (k-B) w ≤ min (k-A) w := by omega
  have h1 : ((min (k-B) w : ℕ):ℝ) ≤ ((min (k-A) w : ℕ):ℝ) := Nat.cast_le.2 h
  exact mul_nonneg (by positivity) (by linarith)

theorem hat_le (δ : ℝ) (A w B k : ℕ) : hat δ A w B k ≤ 1/√δ := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [hat]
  have h : ((min (k-A) w : ℕ):ℝ) ≤ w := Nat.cast_le.2 (min_le_right _ _)
  have h1 : (0:ℝ) ≤ ((min (k-B) w : ℕ):ℝ) := Nat.cast_nonneg _
  have hw0 : (w:ℝ) ≠ 0 := by positivity
  calc hat δ A w B k ≤ 1/(√δ*w) * w := by unfold hat; gcongr; linarith
    _ = 1/√δ := by rw [one_div_mul_eq_div, mul_comm, div_mul_cancel_left₀ hw0, one_div]

theorem hat_step (δ : ℝ) (A w B k : ℕ) :
    |hat δ A w B (k+1) - hat δ A w B k| ≤ 1/(√δ*w) := by
  rw [hat_succ, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/(√δ*w))]
  refine mul_le_of_le_one_right (by positivity) ?_
  split_ifs <;> norm_num

/-- The energy of ψ. -/
theorem hat_energy (hδ : 0 < δ) (hw : 0 < w) (hAB : A + w ≤ B) (m : ℕ) :
    ∑ l ∈ Finset.range m, (hat δ A w B (l+1) - hat δ A w B l)^2 ≤ 2/(δ*w) := by
  have hw0 : (0:ℝ) < w := by positivity
  have h1 (l : ℕ) : (hat δ A w B (l+1) - hat δ A w B l)^2 = 1/(δ*w^2) *
      ((if l ∈ Finset.Ico A (A+w) then 1 else 0) + (if l ∈ Finset.Ico B (B+w) then 1 else 0)) := by
    have h2 : (1/(√δ*w))^2 = 1/(δ*w^2) := by rw [div_pow, mul_pow, Real.sq_sqrt hδ.le, one_pow]
    rw [hat_succ, mul_pow, h2]
    congr 1
    by_cases ha : l ∈ Finset.Ico A (A+w) <;> by_cases hb : l ∈ Finset.Ico B (B+w)
    · rw [Finset.mem_Ico] at ha hb; omega
    all_goals simp [ha, hb]
  have h3 (C : ℕ) : ∑ l ∈ Finset.range m, (if l ∈ Finset.Ico C (C+w) then (1:ℝ) else 0) ≤ w := by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    have := Finset.card_le_card
      (Finset.inter_subset_right (s₁ := Finset.range m) (s₂ := Finset.Ico C (C+w)))
    rw [Nat.card_Ico, Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  simp only [h1]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  calc _ ≤ 1/(δ*w^2) * ((w:ℝ) + w) := by gcongr <;> exact h3 _
    _ = _ := by field_simp; ring

theorem lift_add (δ : ℝ) (A w B : ℕ) (θ h : ℝ) (g : ℕ → ℝ) :
    lift δ A w B h (lift δ A w B θ g) = lift δ A w B (θ+h) g := by
  funext k; simp only [lift_cell]; ring

theorem lift_neg (δ : ℝ) (A w B : ℕ) (θ : ℝ) (g : ℕ → ℝ) :
    lift δ A w B θ (fun l => -g l) = fun l => -lift δ A w B (-θ) g l := by
  funext k; simp only [lift_cell]; ring

theorem lift_off {l : ℕ} (h1 : l ∉ Finset.Ico A (A+w)) (h2 : l ∉ Finset.Ico B (B+w)) :
    lift δ A w B θ g l = g l := by simp [lift, shift, h1, h2]

theorem flagF_congr {g g' : ℕ → ℝ} (h1 : g (k-1) = g' (k-1)) (h2 : g (k-2) = g' (k-2)) :
    flagF g k = flagF g' k := by unfold flagF; rw [h1, h2]

theorem lift_measurable (δ : ℝ) (A w B : ℕ) :
    Measurable fun p : ℝ × (ℕ → ℝ) => lift δ A w B p.1 p.2 := by
  refine measurable_pi_iff.2 fun l => ?_
  simp only [lift_cell]
  exact ((measurable_pi_apply l).comp measurable_snd).add (measurable_fst.mul_const _)

/-! ### Change of the law -/

/-- One shift. -/
theorem shift_prob (θ : ℝ) (e : Finset ℕ) {S : Set (ℕ → ℝ)} (hS : MeasurableSet S) :
    gaussLaw.real S ^ 2 ≤ Real.exp (e.card*θ^2) * gaussLaw.real {g | shift θ e g ∈ S} := by
  have hS' : MeasurableSet {g | shift θ e g ∈ S} := shift_measurable θ e hS
  set T : Set (ℕ → ℝ) := {g | shift θ e g ∈ S} with hT
  have h0 (g : ℕ → ℝ) : shift θ e (shift (-θ) e g) = g := by
    funext l; simp only [shift]; split_ifs <;> ring
  set I : (ℕ → ℝ) → ℝ := T.indicator fun _ => (1:ℝ) with hI
  have hF : Measurable I := measurable_const.indicator hS'
  have hiI : Integrable I gaussLaw := (integrable_const 1).indicator hS'
  have hTm : ∫ g, I g ∂gaussLaw = gaussLaw.real T := integral_indicator_one hS'
  -- P(S) is the mean of the density on T
  have h1 := (shift_integral (-θ) e hF).1
  have h2 : ∫ g, I (shift (-θ) e g) ∂gaussLaw = gaussLaw.real S := by
    have : (fun g => I (shift (-θ) e g)) = S.indicator 1 := by
      funext g
      by_cases hg : g ∈ S
      · rw [indicator_of_mem hg, hI, indicator_of_mem (by change shift θ e _ ∈ S; rwa [h0])]; rfl
      · rw [indicator_of_notMem hg, hI,
          indicator_of_notMem (by change shift θ e _ ∉ S; rwa [h0])]
    rw [this, integral_indicator_one hS]
  rw [h2] at h1
  -- Cauchy and Schwarz, by a square
  set p := gaussLaw.real S
  set E := Real.exp (e.card*θ^2) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hd2 : Integrable (fun g => dens (-θ) e g ^ 2) gaussLaw := by
    simp only [dens_sq]; exact (dens_integrable _ _).const_mul _
  have hd3 : ∫ g, dens (-θ) e g ^ 2 ∂gaussLaw = E := by
    simp only [dens_sq]; rw [integral_const_mul, dens_mean, mul_one, neg_sq]
  have hT0 : 0 ≤ gaussLaw.real T := measureReal_nonneg
  rcases (measureReal_nonneg (μ := gaussLaw) (s := S)).eq_or_lt with hp | hp
  · change 0 = p at hp
    rw [← hp, zero_pow two_ne_zero]; positivity
  change 0 < p at hp
  have hi1 : Integrable (fun g => p/E * dens (-θ) e g^2/2) gaussLaw :=
    (hd2.const_mul _).div_const _
  have hi2 : Integrable (fun g => E/p * I g / 2) gaussLaw := (hiI.const_mul _).div_const _
  have h3 : p ≤ ∫ g, (p/E * dens (-θ) e g^2/2 + E/p * I g / 2) ∂gaussLaw := by
    calc p = ∫ g, I g * dens (-θ) e g ∂gaussLaw := h1
      _ ≤ _ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun g => mul_nonneg
          (indicator_nonneg (fun _ _ => zero_le_one) _) (dens_pos _ _ _).le) (hi1.add hi2)
          (ae_of_all _ fun g => ?_)
        change I g * dens (-θ) e g ≤ p/E * dens (-θ) e g^2/2 + E/p * I g / 2
        have hd := dens_pos (-θ) e g
        by_cases hg : g ∈ T
        · rw [hI, indicator_of_mem hg]
          have h6 : p/E * dens (-θ) e g^2/2 + E/p*1/2 - 1 * dens (-θ) e g =
            (p * dens (-θ) e g - E)^2 / (2*(p*E)) := by field_simp; ring
          have h7 : 0 ≤ (p * dens (-θ) e g - E)^2 / (2*(p*E)) := by positivity
          linarith
        · rw [hI, indicator_of_notMem hg]
          simp only [zero_mul, mul_zero, zero_div, add_zero]
          positivity
  rw [integral_add hi1 hi2, integral_div, integral_div, integral_const_mul, integral_const_mul,
    hd3, hTm, div_mul_cancel₀ _ hE0.ne'] at h3
  have h6 : p ≤ E * gaussLaw.real T / p := by rw [mul_div_right_comm]; linarith
  rw [le_div_iff₀ hp] at h6
  rw [sq]; exact h6

/-- **Both shifts.** -/
theorem lift_prob (hδ : 0 < δ) (hw : 0 < w) (θ : ℝ) {S : Set (ℕ → ℝ)} (hS : MeasurableSet S) :
    gaussLaw.real S ^ 4 ≤
      Real.exp (3*(θ^2/(δ*w))) * gaussLaw.real {g | lift δ A w B θ g ∈ S} := by
  have hw0 : (0:ℝ) < w := by positivity
  have hE (C : ℕ) (s : ℝ) (hs : s^2 = θ^2 * (1/(√δ*w))^2) :
      ((Finset.Ico C (C+w)).card:ℝ) * s^2 = θ^2/(δ*w) := by
    rw [Nat.card_Ico, Nat.add_sub_cancel_left, hs, div_pow, mul_pow, Real.sq_sqrt hδ.le]
    field_simp
  have h1 := shift_prob (-(θ * (1/(√δ*w)))) (Finset.Ico B (B+w)) hS
  have h2 := shift_prob (θ * (1/(√δ*w))) (Finset.Ico A (A+w))
    (shift_measurable (-(θ * (1/(√δ*w)))) (Finset.Ico B (B+w)) hS)
  rw [hE _ _ (by ring)] at h1 h2
  set E := θ^2/(δ*w)
  set P := gaussLaw.real {g | shift (-(θ * (1/(√δ*w)))) (Finset.Ico B (B+w)) g ∈ S}
  have h3 : P^2 ≤ Real.exp E * gaussLaw.real {g | lift δ A w B θ g ∈ S} := h2
  calc gaussLaw.real S ^ 4 = (gaussLaw.real S ^ 2)^2 := by ring
    _ ≤ (Real.exp E * P)^2 := by gcongr
    _ = Real.exp E ^ 2 * P^2 := by ring
    _ ≤ Real.exp E ^ 2 * (Real.exp E * gaussLaw.real {g | lift δ A w B θ g ∈ S}) := by gcongr
    _ = _ := by
      rw [← mul_assoc, ← pow_succ, ← Real.exp_natCast_mul]; norm_num

/-- The mean measure of the set of heights. -/
theorem lift_mean (hδ : 0 < δ) (hw : 0 < w) {S : Set (ℕ → ℝ)} (hS : MeasurableSet S) :
    ENNReal.ofReal (gaussLaw.real S ^ 4) ≤ ENNReal.ofReal (Real.exp (3*(1/(δ*w)))) *
      ∫⁻ g, volume {θ | θ ∈ Icc (0:ℝ) 1 ∧ lift δ A w B θ g ∈ S} ∂gaussLaw := by
  have hw0 : (0:ℝ) < w := by positivity
  have hm := lift_measurable δ A w B
  set C := Real.exp (3*(1/(δ*w)))
  have h1 (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) : ENNReal.ofReal (gaussLaw.real S ^ 4) ≤
      ENNReal.ofReal C * gaussLaw {g | lift δ A w B θ g ∈ S} := by
    have h2 := lift_prob (A := A) (B := B) hδ hw θ hS
    have h3 : Real.exp (3*(θ^2/(δ*w))) ≤ C := by
      refine Real.exp_le_exp.2 ?_
      have : θ^2 ≤ 1 := by nlinarith [hθ.1, hθ.2]
      gcongr
    rw [← ofReal_measureReal (μ := gaussLaw), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (h2.trans (by gcongr))
  set T : Set (ℝ × (ℕ → ℝ)) := {p | p.1 ∈ Icc (0:ℝ) 1 ∧ lift δ A w B p.1 p.2 ∈ S} with hTd
  have hT : MeasurableSet T := (measurable_fst measurableSet_Icc).inter (hm hS)
  have h4 : ∫⁻ g, volume {θ | θ ∈ Icc (0:ℝ) 1 ∧ lift δ A w B θ g ∈ S} ∂gaussLaw =
      ∫⁻ θ in Icc (0:ℝ) 1, gaussLaw {g | lift δ A w B θ g ∈ S} := by
    have h5 := Measure.prod_apply (μ := (volume : Measure ℝ)) (ν := gaussLaw) hT
    have h6 := Measure.prod_apply_symm (μ := (volume : Measure ℝ)) (ν := gaussLaw) hT
    rw [h5] at h6
    refine Eq.trans h6.symm ?_
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun θ => ?_
    by_cases hθ : θ ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem hθ]
      congr 1; ext g; exact and_iff_right hθ
    · rw [indicator_of_notMem hθ]
      have : Prod.mk θ ⁻¹' T = ∅ := eq_empty_of_forall_notMem fun g hg => hθ hg.1
      rw [this, measure_empty]
  rw [h4, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal (gaussLaw.real S ^ 4)
      = ∫⁻ _ in Icc (0:ℝ) 1, ENNReal.ofReal (gaussLaw.real S ^ 4) := by
        rw [setLIntegral_const, Real.volume_Icc]; simp
    _ ≤ _ := setLIntegral_mono' measurableSet_Icc h1

end OracleCount.PhiFinite
