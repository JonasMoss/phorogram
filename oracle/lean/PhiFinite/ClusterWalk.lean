module

public import PhiFinite.OneSide
import Mathlib.Tactic

/-! # The height of a walk that stays on one side

A normal walk with small drift starts at y ≥ 0 and stays nonnegative for J steps. At the time
J₁ ≤ J/2 its height is of order √J₁. It is above H, or below H, with small relative probability
(`stay_above`, `stay_below`).

Both follow from a bound for the first J₁ steps, because the rest of the walk starts afresh
(`stay_join`). For heights below H this bound is (4.3'). For heights above H it is a fourth moment:
the second and the fourth moment of the walk on the event to stay satisfy simple recursions, by
(4.3) (`stay_moment`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess SharpCount.Mesh

/-! ### Moments on the event to stay -/

theorem step_law (j : ℕ) : HasLaw (fun g : ℕ → ℝ => g j) (gaussianReal 0 1) gaussLaw :=
  ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩

theorem normal_pow_int (v : ℝ≥0) (n : ℕ) : Integrable (fun x : ℝ => x^n) (gaussianReal 0 v) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero]; exact integrable_const _
  have h := (memLp_id_gaussianReal' (μ := 0) (v := v) (n:ENNReal)
    (ENNReal.natCast_ne_top n)).integrable_norm_pow (by omega)
  refine h.mono (by fun_prop) (ae_of_all _ fun x => ?_)
  simp

theorem psum_pow_int (j n : ℕ) :
    Integrable (fun g : ℕ → ℝ => MeshExcess.psum g j ^ n) gaussLaw := by
  have h := normal_pow_int (Finset.range j).card n
  rw [← (gaussLaw_sum (Finset.range j)).map_eq] at h
  exact h.comp_aemeasurable (gaussLaw_sum _).aemeasurable

theorem step_pow_int (j n : ℕ) : Integrable (fun g : ℕ → ℝ => g j ^ n) gaussLaw := by
  have h := normal_pow_int 1 n
  rw [← (step_law j).map_eq] at h
  exact h.comp_aemeasurable (step_law j).aemeasurable

theorem step_odd (j : ℕ) {n : ℕ} (hn : Odd n) : ∫ g : ℕ → ℝ, g j ^ n ∂gaussLaw = 0 := by
  have h1 : ∫ g : ℕ → ℝ, g j ^ n ∂gaussLaw = ∫ x, x^n ∂gaussianReal 0 1 := by
    rw [← (step_law j).map_eq, integral_map (step_law j).aemeasurable (by fun_prop)]
  have h2 : ∫ x, x^n ∂gaussianReal 0 1 = ∫ x, (-x)^n ∂gaussianReal 0 1 := by
    have h3 : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    conv_lhs => rw [← h3]
    rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [hn.neg_pow, integral_neg] at h2
  rw [h1]; linarith

theorem step_two (j : ℕ) : ∫ g : ℕ → ℝ, g j ^ 2 ∂gaussLaw = 1 := by
  simpa using gaussLaw_sum_sq {j}

theorem step_four (j : ℕ) : ∫ g : ℕ → ℝ, g j ^ 4 ∂gaussLaw = fourth := by
  simpa using sum_fourth {j}

/-- An event, a power of the walk up to j and a power of the next step. -/
theorem next_step {j : ℕ} {A : Set (ℕ → ℝ)} (hA : MeasurableSet[sig (Iio j)] A) (n k : ℕ) :
    IntegrableOn (fun g : ℕ → ℝ => MeshExcess.psum g j ^ n * g j ^ k) A gaussLaw ∧
    ∫ g in A, MeshExcess.psum g j ^ n * g j ^ k ∂gaussLaw =
      (∫ g in A, MeshExcess.psum g j ^ n ∂gaussLaw) * ∫ g : ℕ → ℝ, g j ^ k ∂gaussLaw := by
  have hA' : MeasurableSet A := sig_le _ _ hA
  let X : (ℕ → ℝ) → ℝ := A.indicator fun g => MeshExcess.psum g j ^ n
  let Y : (ℕ → ℝ) → ℝ := fun g => g j ^ k
  have hs : Measurable[sig (Iio j)] fun g : ℕ → ℝ => MeshExcess.psum g j :=
    sig_sum (s := Finset.range j) fun l hl => Finset.mem_range.mp hl
  have hX : Measurable[sig (Iio j)] X :=
    Measurable.indicator ((measurable_id.pow_const n).comp hs) hA
  have hY : Measurable[sig (Ici j)] Y :=
    (measurable_id.pow_const k).comp (sig_eval (S := Ici j) (l := j) self_mem_Ici)
  have hi : IndepFun X Y gaussLaw := by
    have h1 : iIndepFun (fun (l : ℕ) (g : ℕ → ℝ) => g l) gaussLaw :=
      iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ x => x)
        fun _ => measurable_id
    have h2 : Indep (sig (Iio j)) (sig (Ici j)) gaussLaw :=
      indep_iSup_of_disjoint (fun l => (measurable_pi_apply l).comap_le) h1
        (Iio_disjoint_Ici le_rfl)
    exact (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le_left (indep_of_indep_of_le_right h2 hY.comap_le) hX.comap_le)
  have iX : Integrable X gaussLaw := (psum_pow_int j n).indicator hA'
  have e : A.indicator (fun g : ℕ → ℝ => MeshExcess.psum g j ^ n * g j ^ k) = X * Y := by
    ext g
    by_cases hg : g ∈ A <;> simp [X, Y, hg]
  constructor
  · rw [← integrable_indicator_iff hA', e]
    exact hi.integrable_mul iX (step_pow_int j k)
  · rw [← integral_indicator hA', e, hi.integral_mul_eq_mul_integral iX.aestronglyMeasurable
      (step_pow_int j k).aestronglyMeasurable, integral_indicator hA']

theorem next_two {j : ℕ} {A : Set (ℕ → ℝ)} (hA : MeasurableSet[sig (Iio j)] A) :
    ∫ g in A, MeshExcess.psum g (j+1) ^ 2 ∂gaussLaw =
      ∫ g in A, MeshExcess.psum g j ^ 2 ∂gaussLaw + gaussLaw.real A := by
  have h (n k : ℕ) := next_step hA n k
  have e (g : ℕ → ℝ) : MeshExcess.psum g (j+1) ^ 2 = MeshExcess.psum g j ^ 2 * g j ^ 0 +
      (2 * (MeshExcess.psum g j ^ 1 * g j ^ 1) + MeshExcess.psum g j ^ 0 * g j ^ 2) := by
    rw [MeshExcess.psum, Finset.sum_range_succ, ← MeshExcess.psum]; ring
  simp only [e]
  have i1 : IntegrableOn (fun g : ℕ → ℝ => 2 * (MeshExcess.psum g j ^ 1 * g j ^ 1) +
      MeshExcess.psum g j ^ 0 * g j ^ 2) A gaussLaw := ((h 1 1).1.const_mul 2).add (h 0 2).1
  rw [integral_add (h 2 0).1 i1, integral_add ((h 1 1).1.const_mul 2) (h 0 2).1,
    integral_const_mul, (h 1 1).2, (h 0 2).2, step_odd j odd_one, step_two]
  simp

theorem next_four {j : ℕ} {A : Set (ℕ → ℝ)} (hA : MeasurableSet[sig (Iio j)] A) :
    ∫ g in A, MeshExcess.psum g (j+1) ^ 4 ∂gaussLaw =
      ∫ g in A, MeshExcess.psum g j ^ 4 ∂gaussLaw +
        (6 * ∫ g in A, MeshExcess.psum g j ^ 2 ∂gaussLaw + fourth * gaussLaw.real A) := by
  have h (n k : ℕ) := next_step hA n k
  have e (g : ℕ → ℝ) : MeshExcess.psum g (j+1) ^ 4 = MeshExcess.psum g j ^ 4 * g j ^ 0 +
      (4 * (MeshExcess.psum g j ^ 3 * g j ^ 1) + (6 * (MeshExcess.psum g j ^ 2 * g j ^ 2) +
        (4 * (MeshExcess.psum g j ^ 1 * g j ^ 3) + MeshExcess.psum g j ^ 0 * g j ^ 4))) := by
    rw [MeshExcess.psum, Finset.sum_range_succ, ← MeshExcess.psum]; ring
  simp only [e]
  have i1 : IntegrableOn (fun g : ℕ → ℝ => 4 * (MeshExcess.psum g j ^ 1 * g j ^ 3) +
      MeshExcess.psum g j ^ 0 * g j ^ 4) A gaussLaw := ((h 1 3).1.const_mul 4).add (h 0 4).1
  have i2 : IntegrableOn (fun g : ℕ → ℝ => 6 * (MeshExcess.psum g j ^ 2 * g j ^ 2) +
      (4 * (MeshExcess.psum g j ^ 1 * g j ^ 3) + MeshExcess.psum g j ^ 0 * g j ^ 4)) A gaussLaw :=
    ((h 2 2).1.const_mul 6).add i1
  have i3 : IntegrableOn (fun g : ℕ → ℝ => 4 * (MeshExcess.psum g j ^ 3 * g j ^ 1) +
      (6 * (MeshExcess.psum g j ^ 2 * g j ^ 2) + (4 * (MeshExcess.psum g j ^ 1 * g j ^ 3) +
        MeshExcess.psum g j ^ 0 * g j ^ 4))) A gaussLaw := ((h 3 1).1.const_mul 4).add i2
  rw [integral_add (h 4 0).1 i3, integral_add ((h 3 1).1.const_mul 4) i2,
    integral_add ((h 2 2).1.const_mul 6) i1, integral_add ((h 1 3).1.const_mul 4) (h 0 4).1,
    integral_const_mul, integral_const_mul, integral_const_mul, (h 3 1).2, (h 2 2).2, (h 1 3).2,
    (h 0 4).2, step_odd j odd_one, step_odd j (by decide : Odd 3), step_two, step_four]
  simp [mul_comm]

/-- The fourth moment of the walk on the event to stay nonnegative. -/
theorem stay_moment : ∃ K : ℝ, 0 < K ∧ ∀ (J : ℕ) (μ y : ℝ), |μ| * √J ≤ 1 → 0 ≤ y →
    ∫ g in Up μ y J, MeshExcess.psum g J ^ 4 ∂gaussLaw ≤ K * (1 + y) * (J * √J) := by
  obtain ⟨K, hK, hside⟩ := stay_side
  have hf := fourth_nonneg
  refine ⟨6*(3*K+1) + fourth, by positivity, fun J μ y hμ hy => ?_⟩
  have hU (j : ℕ) : MeasurableSet[sig (Iio j)] (Up μ y j) := Up_sig μ y fun _ hl => hl
  have mono (j n : ℕ) (hn : Even n) : ∫ g in Up μ y (j+1), MeshExcess.psum g (j+1) ^ n ∂gaussLaw ≤
      ∫ g in Up μ y j, MeshExcess.psum g (j+1) ^ n ∂gaussLaw :=
    setIntegral_mono_set (psum_pow_int _ _).integrableOn (ae_of_all _ fun g => hn.pow_nonneg _)
      (ae_of_all _ fun g hg => Up_mono le_rfl j.le_succ hg)
  have root (j : ℕ) : 0 ≤ √(j:ℝ) := Real.sqrt_nonneg _
  have root1 (j : ℕ) : √((j+1:ℕ):ℝ)^2 = j + 1 := by
    rw [Real.sq_sqrt (by positivity)]; push_cast; ring
  have two (j : ℕ) (hj : j ≤ J) : ∫ g in Up μ y j, MeshExcess.psum g j ^ 2 ∂gaussLaw ≤
      (3*K+1) * (1 + y) * √j := by
    induction j with
    | zero => simp [psum_zero]
    | succ j ih =>
      have h1 := (mono j 2 even_two).trans_eq (next_two (hU j))
      have h2 := ih (by omega)
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have h3 : gaussLaw.real (Up μ y 0) ≤ 1 := measureReal_le_one
        simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero] at h2
        simp only [zero_add, Nat.cast_one, Real.sqrt_one, mul_one] at h1 ⊢
        nlinarith
      · have h3 := hside j μ y hj0 ((mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : j ≤ J))) (abs_nonneg μ)).trans hμ) hy
        change gaussLaw.real (Up μ y j) ≤ _ at h3
        have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj0
        have hr : 0 < √(j:ℝ) := Real.sqrt_pos.mpr (by linarith)
        have hr2 : √(j:ℝ)^2 = j := Real.sq_sqrt (by linarith)
        have h4 : √((j+1:ℕ):ℝ) ≤ 2*√j := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          rw [mul_pow, hr2]; push_cast; linarith
        have h5 : 1/√(j:ℝ) ≤ 3*(√((j+1:ℕ):ℝ) - √j) := by
          rw [div_le_iff₀ hr]
          have h6 : √(j:ℝ) ≤ √((j+1:ℕ):ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast j.le_succ)
          nlinarith [root1 j]
        have h6 : K*(1+y)/√j ≤ (3*K+1)*(1+y)*(√((j+1:ℕ):ℝ) - √j) := by
          have h7 : 0 ≤ √((j+1:ℕ):ℝ) - √j := by
            have : 0 < 1/√(j:ℝ) := by positivity
            linarith
          calc K*(1+y)/√j = K*(1+y)*(1/√j) := by ring
            _ ≤ K*(1+y)*(3*(√((j+1:ℕ):ℝ) - √j)) := by gcongr
            _ = 3*K*(1+y)*(√((j+1:ℕ):ℝ) - √j) := by ring
            _ ≤ _ := by gcongr; linarith
        linarith
  have four (j : ℕ) (hj : j ≤ J) : ∫ g in Up μ y j, MeshExcess.psum g j ^ 4 ∂gaussLaw ≤
      (6*(3*K+1) + fourth) * (1 + y) * (j*√j) := by
    induction j with
    | zero => simp [psum_zero]
    | succ j ih =>
      have h1 := (mono j 4 (by decide)).trans_eq (next_four (hU j))
      have h2 := ih (by omega)
      have h3 := two j (by omega)
      have h4 : gaussLaw.real (Up μ y j) ≤ 1 := measureReal_le_one
      have h5 : √(j:ℝ) ≤ √((j+1:ℕ):ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast j.le_succ)
      have h6 : 1 ≤ √((j+1:ℕ):ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.succ_pos j)
      have h7 : (j:ℝ)*√j + √((j+1:ℕ):ℝ) ≤ ((j+1:ℕ):ℝ)*√((j+1:ℕ):ℝ) := by
        push_cast at h5 ⊢
        nlinarith [mul_le_mul_of_nonneg_left h5 j.cast_nonneg]
      have h8 : 6*((3*K+1)*(1+y)*√j) ≤ 6*(3*K+1)*(1+y)*√((j+1:ℕ):ℝ) := by
        rw [← mul_assoc, ← mul_assoc]; gcongr
      have h9 : fourth*gaussLaw.real (Up μ y j) ≤ fourth*(1+y)*√((j+1:ℕ):ℝ) := by
        calc fourth*gaussLaw.real (Up μ y j) ≤ fourth*1*1 := by rw [mul_one]; gcongr
          _ ≤ _ := by gcongr; linarith
      calc _ ≤ (6*(3*K+1) + fourth)*(1+y)*(j*√j + √((j+1:ℕ):ℝ)) := by linarith
        _ ≤ _ := by gcongr
  exact four J le_rfl

/-! ### The walk starts afresh -/

/-- The rest of the walk, from a random height φ that is known at the time n. -/
theorem stay_join : ∃ K : ℝ, 0 < K ∧ ∀ (n m : ℕ) (μ : ℝ) (A : Set (ℕ → ℝ)) (φ : (ℕ → ℝ) → ℝ),
    1 ≤ m → |μ| * √m ≤ 1 → MeasurableSet[sig (Iio n)] A → Measurable[sig (Iio n)] φ →
    (∀ g ∈ A, 0 ≤ φ g) → gaussLaw {g | g ∈ A ∧ (fun l => g (n+l)) ∈ Up μ (φ g) m} ≤
      ∫⁻ g in A, ENNReal.ofReal (K * (1 + φ g) / √m) ∂gaussLaw := by
  obtain ⟨K, hK, hside⟩ := stay_side
  refine ⟨K, hK, fun n m μ A φ hm hμ hA hφ h0 => ?_⟩
  have hφ' : Measurable φ := hφ.mono (sig_le _) le_rfl
  have hA' : MeasurableSet A := sig_le _ _ hA
  let ψ : (ℕ → ℝ) → ℝ := A.indicator fun _ => 1
  have hψ : Measurable[sig (Iio n)] ψ := (@measurable_const _ _ _ (sig (Iio n)) 1).indicator hA
  have hX : Measurable[sig (Iio n)] fun g => (φ g, ψ g) := hφ.prodMk hψ
  have hX' : Measurable fun g => (φ g, ψ g) := hX.mono (sig_le _) le_rfl
  let N (g : ℕ → ℝ) : ℕ → ℝ := fun l => g (n+l)
  have hN : Measurable[sig (Ici n)] N := fun B hB => shift_sig n hB
  have hN' : Measurable N := hN.mono (sig_le _) le_rfl
  have hi : IndepFun (fun g => (φ g, ψ g)) N gaussLaw := by
    have h1 : iIndepFun (fun (l : ℕ) (g : ℕ → ℝ) => g l) gaussLaw :=
      iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ x => x)
        fun _ => measurable_id
    have h2 : Indep (sig (Iio n)) (sig (Ici n)) gaussLaw :=
      indep_iSup_of_disjoint (fun l => (measurable_pi_apply l).comap_le) h1
        (Iio_disjoint_Ici le_rfl)
    exact (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le_left (indep_of_indep_of_le_right h2 hN.comap_le) hX.comap_le)
  let D : Set ((ℝ × ℝ) × (ℕ → ℝ)) := {p | p.1.2 = 1 ∧ p.2 ∈ Up μ p.1.1 m}
  have hdr (j : ℕ) : Measurable fun g : ℕ → ℝ => drift μ g j :=
    (measurable_const_add _).comp (MeshExcess.psum_measurable j)
  have hD : MeasurableSet D := by
    have e : D = {p | p.1.2 = 1} ∩ ⋂ j ∈ Finset.Icc 1 m, {p | 0 ≤ p.1.1 + drift μ p.2 j} := by
      ext p; simp only [D, Up, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    rw [e]
    exact (measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_const).inter
      (Finset.measurableSet_biInter _ fun j _ => measurableSet_le measurable_const
        ((measurable_fst.comp measurable_fst).add ((hdr j).comp measurable_snd)))
  have e1 : {g | g ∈ A ∧ (fun l => g (n+l)) ∈ Up μ (φ g) m} =
      (fun g => ((φ g, ψ g), N g)) ⁻¹' D := by
    ext g
    simp only [D, ψ, N, mem_ofPred_eq, mem_preimage]
    refine and_congr_left fun _ => ?_
    by_cases hg : g ∈ A <;> simp [hg]
  have hlaw : gaussLaw.map N = gaussLaw := gaussLaw_shift n
  rw [e1, ← Measure.map_apply (hX'.prodMk hN') hD,
    (indepFun_iff_map_prod_eq_prod_map_map hX'.aemeasurable hN'.aemeasurable).mp hi,
    Measure.prod_apply hD, hlaw, lintegral_map (measurable_measure_prodMk_left hD) hX',
    ← lintegral_indicator hA']
  refine lintegral_mono fun g => ?_
  by_cases hg : g ∈ A
  · rw [indicator_of_mem hg]
    have e2 : Prod.mk (φ g, ψ g) ⁻¹' D = Up μ (φ g) m := by
      ext w; simp [D, ψ, hg]
    rw [e2, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hside m μ (φ g) hm hμ (h0 g hg))
  · have e2 : Prod.mk (φ g, ψ g) ⁻¹' D = ∅ := by
      ext w; simp [D, ψ, hg]
    rw [e2, measure_empty]; exact bot_le

/-- The walk after the time J₁. -/
theorem stay_split {J J₁ : ℕ} (h : J₁ ≤ J) (μ y : ℝ) (Q : ℝ → Prop) :
    {g | (∀ j ∈ Finset.Icc 1 J, 0 ≤ y + drift μ g j) ∧ Q (y + drift μ g J₁)} ⊆
      {g | g ∈ Up μ y J₁ ∩ {g | Q (y + drift μ g J₁)} ∧
        (fun l => g (J₁+l)) ∈ Up μ (y + drift μ g J₁) (J-J₁)} := by
  rintro g ⟨h1, h2⟩
  have h1' : g ∈ Up μ y J := h1
  refine ⟨⟨Up_mono le_rfl h h1', h2⟩, mem_Up.mpr fun j h3 h4 => ?_⟩
  have h5 := mem_Up.mp h1' (J₁+j) (by omega) (by omega)
  rw [drift_add] at h5; linarith

/-- The second half is long. -/
theorem rest_len {J J₁ : ℕ} (h1 : 1 ≤ J₁) (h : 2 * J₁ ≤ J) {μ : ℝ} (hμ : |μ| * √J ≤ 1) :
    1 ≤ J-J₁ ∧ |μ| * √((J-J₁:ℕ):ℝ) ≤ 1 ∧ |μ| * √J₁ ≤ 1 ∧ √(J:ℝ)/2 ≤ √((J-J₁:ℕ):ℝ) := by
  have h2 {k : ℕ} (hk : k ≤ J) : |μ| * √k ≤ 1 := (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by exact_mod_cast hk)) (abs_nonneg μ)).trans hμ
  refine ⟨by omega, h2 (Nat.sub_le _ _), h2 (by omega), ?_⟩
  have h3 : (J:ℝ) ≤ 4*((J-J₁:ℕ):ℝ) := by exact_mod_cast (by omega : J ≤ 4*(J-J₁))
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, Real.sq_sqrt J.cast_nonneg]; linarith

/-- The walk stays nonnegative for J steps and is not above H at the time J₁. -/
theorem stay_below : ∃ K : ℝ, 0 < K ∧ ∀ (J J₁ : ℕ) (μ y H : ℝ), 1 ≤ J₁ → 2 * J₁ ≤ J →
    |μ| * √J ≤ 1 → 0 ≤ y → 0 ≤ H →
    gaussLaw.real {g | (∀ j ∈ Finset.Icc 1 J, 0 ≤ y + drift μ g j) ∧ y + drift μ g J₁ ≤ H} ≤
      K * (1 + y) / √J * ((1 + H) / √J₁)^3 := by
  obtain ⟨K, hK, hjoin⟩ := stay_join
  obtain ⟨K', hK', hend⟩ := stay_end
  refine ⟨2*K*K', by positivity, fun J J₁ μ y H h1 h2 hμ hy hH => ?_⟩
  obtain ⟨m1, m2, m3, m4⟩ := rest_len h1 h2 hμ
  have hJ : (0:ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hJ1 : (0:ℝ) < J₁ := by exact_mod_cast h1
  have hr : 0 < √(J:ℝ) := Real.sqrt_pos.mpr hJ
  have hr1 : 0 < √(J₁:ℝ) := Real.sqrt_pos.mpr hJ1
  have hr1s : √(J₁:ℝ)^2 = J₁ := Real.sq_sqrt hJ1.le
  have hr3 : (J₁:ℝ)*√J₁ = √J₁^3 := by rw [pow_succ, hr1s]
  let φ (g : ℕ → ℝ) : ℝ := y + drift μ g J₁
  have hφ : Measurable[sig (Iio J₁)] φ := (measurable_const_add y).comp (sig_drift μ fun _ h => h)
  let A : Set (ℕ → ℝ) := Up μ y J₁ ∩ {g | φ g ≤ H}
  have hA : MeasurableSet[sig (Iio J₁)] A :=
    MeasurableSet.inter (Up_sig μ y fun _ h => h) (hφ measurableSet_Iic)
  have h0 : ∀ g ∈ A, 0 ≤ φ g := fun g hg => mem_Up.mp hg.1 J₁ h1 le_rfl
  -- the height at the time J₁
  have hP : gaussLaw.real A ≤ K'*(1+y)*(1+H)^2/(J₁*√J₁) := by
    have h3 : A ⊆ ⋃ z ∈ Finset.range (⌊H⌋₊+1), {g | (∀ j ∈ Finset.Icc 1 J₁, 0 ≤ y + drift μ g j) ∧
        y + drift μ g J₁ ∈ Icc (z:ℝ) (z+1)} := by
      intro g hg
      have h4 := h0 g hg
      simp only [mem_iUnion]
      refine ⟨⌊φ g⌋₊, ?_, hg.1, Nat.floor_le h4, (Nat.lt_floor_add_one _).le⟩
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.floor_le_floor hg.2)
    have h5 : ((⌊H⌋₊+1:ℕ):ℝ) ≤ 1+H := by push_cast; linarith [Nat.floor_le hH]
    calc gaussLaw.real A ≤ ∑ z ∈ Finset.range (⌊H⌋₊+1), K'*(1+y)*(1+H)/(J₁*√J₁) := by
          refine (measureReal_mono h3 (measure_ne_top _ _)).trans
            ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun z hz => ?_))
          refine (hend J₁ μ y z h1 m3 hy z.cast_nonneg).trans ?_
          have h6 : (z:ℝ) ≤ H :=
            (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hz))).trans (Nat.floor_le hH)
          gcongr
      _ = ((⌊H⌋₊+1:ℕ):ℝ)*(K'*(1+y)*(1+H)/(J₁*√J₁)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (1+H)*(K'*(1+y)*(1+H)/(J₁*√J₁)) := by gcongr
      _ = _ := by ring
  have h7 := (measure_mono (stay_split (by omega) μ y fun x => x ≤ H)).trans
    (hjoin J₁ (J-J₁) μ A φ m1 m2 hA hφ h0)
  have h8 : ∫⁻ g in A, ENNReal.ofReal (K*(1+φ g)/√((J-J₁:ℕ):ℝ)) ∂gaussLaw ≤
      ENNReal.ofReal (K*(1+H)/(√J/2)*gaussLaw.real A) := by
    refine (setLIntegral_mono' (sig_le _ _ hA) fun g hg =>
      ENNReal.ofReal_le_ofReal (?_ : _ ≤ K*(1+H)/(√J/2))).trans_eq ?_
    · have h9 : φ g ≤ H := hg.2
      have h10 := h0 g hg
      gcongr
    · rw [setLIntegral_const, ENNReal.ofReal_mul (by positivity), ofReal_measureReal]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) (h7.trans h8)).trans ?_
  calc _ ≤ K*(1+H)/(√J/2)*(K'*(1+y)*(1+H)^2/(J₁*√J₁)) := by gcongr
    _ = _ := by
      rw [hr3]; field_simp

/-- The walk stays nonnegative for J steps and is above H at the time J₁. -/
theorem stay_above : ∃ K : ℝ, 0 < K ∧ ∀ (J J₁ : ℕ) (μ y H : ℝ), 1 ≤ J₁ → 2 * J₁ ≤ J →
    |μ| * √J ≤ 1 → 0 ≤ y → 4 * (1 + y) ≤ H →
    gaussLaw.real {g | (∀ j ∈ Finset.Icc 1 J, 0 ≤ y + drift μ g j) ∧ H ≤ y + drift μ g J₁} ≤
      K * (1 + y) / √J * (√J₁ / H)^3 := by
  obtain ⟨K, hK, hjoin⟩ := stay_join
  obtain ⟨K', hK', hmom⟩ := stay_moment
  obtain ⟨K₀, hK₀, hside⟩ := stay_side
  refine ⟨64*K*(K'+K₀), by positivity, fun J J₁ μ y H h1 h2 hμ hy hH => ?_⟩
  obtain ⟨m1, m2, m3, m4⟩ := rest_len h1 h2 hμ
  have hJ : (0:ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hJ1 : (0:ℝ) < J₁ := by exact_mod_cast h1
  have hH0 : 0 < H := by linarith
  have hr : 0 < √(J:ℝ) := Real.sqrt_pos.mpr hJ
  have hr1 : 0 < √(J₁:ℝ) := Real.sqrt_pos.mpr hJ1
  have hr1s : √(J₁:ℝ)^2 = J₁ := Real.sq_sqrt hJ1.le
  have hr3 : (J₁:ℝ)*√J₁ = √J₁^3 := by rw [pow_succ, hr1s]
  let φ (g : ℕ → ℝ) : ℝ := y + drift μ g J₁
  have hφ : Measurable[sig (Iio J₁)] φ := (measurable_const_add y).comp (sig_drift μ fun _ h => h)
  let A : Set (ℕ → ℝ) := Up μ y J₁ ∩ {g | H ≤ φ g}
  have hA : MeasurableSet[sig (Iio J₁)] A :=
    MeasurableSet.inter (Up_sig μ y fun _ h => h) (hφ measurableSet_Ici)
  have h0 : ∀ g ∈ A, 0 ≤ φ g := fun g hg => mem_Up.mp hg.1 J₁ h1 le_rfl
  -- a high end needs a large fourth power
  have big (g : ℕ → ℝ) (hg : H ≤ φ g) :
      1 + φ g ≤ 32*(MeshExcess.psum g J₁ ^ 4 + (J₁:ℝ)^2)/H^3 := by
    rw [le_div_iff₀ (by positivity)]
    set s := MeshExcess.psum g J₁
    have b1 : φ g = y + (μ*J₁ + s) := rfl
    have b2 : (μ*J₁)^4 ≤ (J₁:ℝ)^2 := by
      have h3 : |μ*J₁| ≤ √J₁ := by
        rw [abs_mul, abs_of_pos hJ1]
        calc |μ| * J₁ = |μ| * √J₁ * √J₁ := by rw [mul_assoc, Real.mul_self_sqrt hJ1.le]
          _ ≤ 1*√J₁ := by gcongr
          _ = _ := one_mul _
      calc (μ*J₁)^4 = |μ*J₁|^4 := (Even.pow_abs (by decide) _).symm
        _ ≤ √J₁^4 := by gcongr
        _ = _ := by rw [show √(J₁:ℝ)^4 = (√(J₁:ℝ)^2)^2 by ring, hr1s]
    have b3 : (μ*J₁ + s)^4 ≤ 8*(s^4 + (μ*J₁)^4) := by
      nlinarith [sq_nonneg (μ*J₁ - s), sq_nonneg ((μ*J₁)^2 - s^2), sq_nonneg (μ*J₁ + s),
        mul_nonneg (sq_nonneg (μ*J₁ - s)) (sq_nonneg (μ*J₁ + s)),
        mul_nonneg (sq_nonneg (μ*J₁ - s)) (sq_nonneg (μ*J₁)),
        mul_nonneg (sq_nonneg (μ*J₁ - s)) (sq_nonneg s), sq_nonneg ((μ*J₁ - s)^2)]
    have b4 : φ g ≤ 4/3*(μ*J₁ + s) := by linarith
    have b5 : 0 < φ g := hH0.trans_le hg
    calc (1 + φ g)*H^3 ≤ (5/4*φ g)*(φ g)^3 := by gcongr; linarith
      _ = 5/4*(φ g)^4 := by ring
      _ ≤ 5/4*(4/3*(μ*J₁ + s))^4 := by gcongr
      _ = 320/81*(μ*J₁ + s)^4 := by ring
      _ ≤ 4*(μ*J₁ + s)^4 := by gcongr; norm_num
      _ ≤ _ := by linarith
  let F (g : ℕ → ℝ) : ℝ := K*(32*(MeshExcess.psum g J₁ ^ 4 + (J₁:ℝ)^2)/H^3)/(√J/2)
  have iF : Integrable F gaussLaw :=
    (((((psum_pow_int J₁ 4).add (integrable_const _)).const_mul _).div_const _).const_mul
      _).div_const _
  have hF (g : ℕ → ℝ) : 0 ≤ F g := by
    have : 0 ≤ MeshExcess.psum g J₁ ^ 4 := Even.pow_nonneg (by decide) _
    positivity
  have h7 := (measure_mono (stay_split (by omega) μ y fun x => H ≤ x)).trans
    (hjoin J₁ (J-J₁) μ A φ m1 m2 hA hφ h0)
  have h8 : ∫⁻ g in A, ENNReal.ofReal (K*(1+φ g)/√((J-J₁:ℕ):ℝ)) ∂gaussLaw ≤
      ENNReal.ofReal (∫ g in Up μ y J₁, F g ∂gaussLaw) := by
    rw [ofReal_integral_eq_lintegral_ofReal iF.integrableOn (ae_of_all _ hF)]
    refine (setLIntegral_mono' (sig_le _ _ hA) fun g hg => ENNReal.ofReal_le_ofReal ?_).trans
      (lintegral_mono_set inter_subset_left)
    have h9 := big g hg.2
    have h10 := h0 g hg
    simp only [F]
    gcongr
  refine (ENNReal.toReal_le_of_le_ofReal (integral_nonneg hF) (h7.trans h8)).trans ?_
  have h11 : ∫ g in Up μ y J₁, (MeshExcess.psum g J₁ ^ 4 + (J₁:ℝ)^2) ∂gaussLaw ≤
      (K'+K₀)*(1+y)*(J₁*√J₁) := by
    rw [integral_add (psum_pow_int J₁ 4).integrableOn (integrable_const _), setIntegral_const,
      smul_eq_mul]
    have h12 := hmom J₁ μ y m3 hy
    have h13 : gaussLaw.real (Up μ y J₁) ≤ K₀*(1+y)/√J₁ := hside J₁ μ y h1 m3 hy
    have h14 : K₀*(1+y)/√J₁*(J₁:ℝ)^2 = K₀*(1+y)*(J₁*√J₁) := by
      have h16 : (J₁:ℝ)^2 = J₁*√J₁*√J₁ := by rw [mul_assoc, Real.mul_self_sqrt hJ1.le, sq]
      rw [h16]; field_simp
    have h15 := mul_le_mul_of_nonneg_right h13 (sq_nonneg (J₁:ℝ))
    linarith
  simp only [F]
  rw [integral_div, integral_const_mul, integral_div, integral_const_mul]
  calc _ ≤ K*(32*((K'+K₀)*(1+y)*(J₁*√J₁))/H^3)/(√J/2) := by gcongr
    _ = _ := by
      rw [hr3]; field_simp; norm_num

end OracleCount.PhiFinite
