module

public import PhiFinite.Rotation
public import SharpCount.WindowProb
import Mathlib.Tactic

/-! # A walk with drift stays on one side

(4.3) and (4.3') of `oracle/notes/phi-law-finite.md`. A normal walk of J steps with drift μ,
|μ|√J ≤ 1, that starts at y ≥ 0 stays nonnegative with probability at most K(1+y)/√J
(`stay_side`). It also ends in [z, z+1] with probability at most K(1+y)(1+z)/J^(3/2) (`stay_end`).

For y ≤ 1 the first inequality comes from the rotation lemma: with a first step above 3 the least
value of J+1 steps is at least 1. For large y look only at the multiples of ⌈y²⌉. For the second
one split the time in three parts. The last part is seen backwards, and the middle part has a
bounded density. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess SharpCount.Mesh

/-! ### The event -/

/-- The walk from y is nonnegative at the times 1, …, J. -/
def Up (μ y : ℝ) (J : ℕ) : Set (ℕ → ℝ) := {g | ∀ j ∈ Finset.Icc 1 J, 0 ≤ y + drift μ g j}

theorem mem_Up {μ y : ℝ} {J : ℕ} {g : ℕ → ℝ} :
    g ∈ Up μ y J ↔ ∀ j, 1 ≤ j → j ≤ J → 0 ≤ y + drift μ g j := by
  simp only [Up, mem_ofPred_eq, Finset.mem_Icc, and_imp]

theorem sig_drift (μ : ℝ) {S : Set ℕ} {k : ℕ} (h : ∀ l < k, l ∈ S) :
    Measurable[sig S] fun g => drift μ g k :=
  (measurable_const_add (μ*k)).comp (sig_sum (s := Finset.range k) fun l hl =>
    h l (Finset.mem_range.mp hl))

theorem Up_sig (μ y : ℝ) {J : ℕ} {S : Set ℕ} (h : ∀ l < J, l ∈ S) :
    MeasurableSet[sig S] (Up μ y J) := by
  have e : Up μ y J = {g | ∀ j, (1 ≤ j ∧ j ≤ J) → g ∈ {g | 0 ≤ y + drift μ g j}} := by
    ext g; simp [mem_Up]
  rw [e]
  exact sig_forall fun j hj => sig_nonneg
    ((measurable_const_add y).comp (sig_drift μ fun l hl => h l (hl.trans_le hj.2)))

theorem Up_meas (μ y : ℝ) (J : ℕ) : MeasurableSet (Up μ y J) :=
  sig_le univ _ (Up_sig μ y fun _ _ => mem_univ _)

theorem Up_mono {μ y y' : ℝ} {J J' : ℕ} (hy : y ≤ y') (hJ : J' ≤ J) : Up μ y J ⊆ Up μ y' J' :=
  fun g hg => mem_Up.mpr fun j h1 h2 => by linarith [mem_Up.mp hg j h1 (h2.trans hJ)]

theorem drift_add (μ : ℝ) (g : ℕ → ℝ) (i j : ℕ) :
    drift μ g (i+j) = drift μ g i + drift μ (fun l => g (i+l)) j := by
  simp only [drift_eq]; exact Finset.sum_range_add _ _ _

/-- The last i of J steps are the first i steps backwards. -/
theorem drift_back (μ : ℝ) (g : ℕ → ℝ) {i J : ℕ} (h : i ≤ J) :
    drift μ g J - drift μ g (J-i) = drift μ (fun l => g (SharpCount.Mesh.refl J l)) i := by
  have h1 := drift_add μ g (J-i) i
  rw [Nat.sub_add_cancel h] at h1
  rw [h1, add_sub_cancel_left, drift_eq, drift_eq, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := Finset.mem_range.mp hl
  rw [SharpCount.Mesh.refl, ite_eq_left (by omega)]
  congr 2; omega

theorem drift_neg (μ : ℝ) (g : ℕ → ℝ) (j : ℕ) : drift (-μ) (fun l => -g l) j = -drift μ g j := by
  simp only [drift_eq, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

/-! ### (4.3) -/

/-- The mean of the positive part of the end. -/
theorem mean_end (μ : ℝ) {k : ℕ} (hk : 0 < k) :
    ∫ g, max 0 (drift μ g k) ∂gaussLaw ≤ |μ| * k + √k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hr : 0 < √(k:ℝ) := Real.sqrt_pos.mpr hk'
  have hsq : √(k:ℝ)^2 = k := Real.sq_sqrt hk'.le
  have h1 := gaussLaw_sum_sq_integrable (Finset.range k)
  have h2 := gaussLaw_sum_sq (Finset.range k)
  rw [Finset.card_range] at h2
  have i1 : Integrable (fun g : ℕ → ℝ => (∑ l ∈ Finset.range k, g l)^2/√k) gaussLaw :=
    h1.div_const _
  have i2 : Integrable (fun g : ℕ → ℝ => ((∑ l ∈ Finset.range k, g l)^2/√k + √k)/2) gaussLaw :=
    (i1.add (integrable_const _)).div_const _
  have hi : Integrable (fun g : ℕ → ℝ => |μ| * k + ((∑ l ∈ Finset.range k, g l)^2/√k + √k)/2)
      gaussLaw := (integrable_const _).add i2
  refine (integral_mono_of_nonneg (ae_of_all _ fun g => le_max_left _ _) hi
    (ae_of_all _ fun g => ?_)).trans_eq ?_
  · dsimp only
    set s := ∑ l ∈ Finset.range k, g l
    have h3 : |s| ≤ (s^2/√k + √k)/2 := by
      rw [le_div_iff₀ two_pos, ← sq_abs, ← sub_nonneg]
      have : |s|^2/√k + √k - |s| * 2 = (|s| - √k)^2/√k := by field_simp; ring
      rw [this]; positivity
    have h4 : 0 ≤ |μ| * k := by positivity
    have h5 : μ*k ≤ |μ| * k := by gcongr; exact le_abs_self μ
    change max (0:ℝ) (μ*k + s) ≤ |μ| * k + (s^2/√k + √k)/2
    refine max_le (by linarith [abs_nonneg s]) ?_
    linarith [le_abs_self s]
  · rw [integral_add (integrable_const _) i2, integral_div, integral_add i1 (integrable_const _),
      integral_div, h2]
    simp only [integral_const, probReal_univ, one_smul]
    have h3 : (k:ℝ)/√k = √k := Real.div_sqrt
    rw [h3]; ring

/-- The probability of a step above 3. -/
def bigStep : ℝ := gaussLaw.real {g | 3 ≤ g 0}

theorem bigStep_pos : 0 < bigStep := by
  have h1 : HasLaw (fun g : ℕ → ℝ => g 0) (gaussianReal 0 1) gaussLaw :=
    ⟨(measurable_pi_apply 0).aemeasurable, Measure.infinitePi_map_eval _ 0⟩
  have h2 : bigStep = (gaussianReal 0 1).real (Ici 3) := by
    rw [← h1.map_eq, measureReal_def, Measure.map_apply (measurable_pi_apply 0) measurableSet_Ici]
    rfl
  rw [h2, measureReal_def, ENNReal.toReal_pos_iff]
  refine ⟨?_, measure_lt_top _ _⟩
  have h3 : volume ≪ gaussianReal 0 1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  refine pos_iff_ne_zero.mpr fun h4 => ?_
  have := h3 h4
  simp at this

/-- (4.3) for y ≤ 1. -/
theorem stay_unit {J : ℕ} {μ : ℝ} (hJ : 1 ≤ J) (hμ : |μ| * √J ≤ 1) :
    gaussLaw.real (Up μ 1 J) ≤ 2/bigStep/√J := by
  have hp := bigStep_pos
  have hJ' : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hr : 1 ≤ √(J:ℝ) := Real.one_le_sqrt.mpr hJ'
  have hμ1 : |μ| ≤ 1/√J := (le_div_iff₀ (by linarith)).mpr hμ
  have hμ2 : |μ| ≤ 1 := hμ1.trans ((div_le_one (by linarith)).mpr hr)
  -- the first step is large
  let E : Set (ℕ → ℝ) := {g | 3 ≤ g 0} ∩ {g | (fun l => g (1+l)) ∈ Up μ 1 J}
  have hE : gaussLaw.real E = bigStep*gaussLaw.real (Up μ 1 J) := by
    have h1 : MeasurableSet[sig (Iio 1)] {g : ℕ → ℝ | 3 ≤ g 0} :=
      (sig_eval (S := Iio 1) (l := 0) (by simp)) measurableSet_Ici
    have h2 : Disjoint (Iio 1) (Ici 1) := Set.disjoint_left.mpr fun l h2 h3 =>
      absurd (show l < 1 from h2) (not_lt.mpr h3)
    rw [sig_indep h2 h1
      (shift_sig 1 (Up_meas μ 1 J)), comp_prob (add_right_injective 1) (Up_meas μ 1 J)]
    rfl
  have hEm : MeasurableSet E := (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
    ((Up_meas μ 1 J).preimage (by fun_prop : Measurable fun (g : ℕ → ℝ) l => g (1+l)))
  have hk : 0 < J+1 := J.succ_pos
  have h1 := mean_min μ hk
  have h2 : gaussLaw.real E ≤ ∫ g, max 0 (least (drift μ g) hk) ∂gaussLaw := by
    have hi : Integrable (fun g => max 0 (least (drift μ g) hk)) gaussLaw := by
      refine ((drift_sq_int μ (J+1)).integrable one_le_two).abs.mono'
        (measurable_const.max (least_meas μ hk)).aestronglyMeasurable (ae_of_all _ fun g => ?_)
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg _) ((least_le (drift μ g) hk hk le_rfl).trans (le_abs_self _))
    rw [← integral_indicator_one hEm]
    refine integral_mono ((integrable_const 1).indicator hEm) hi fun g => ?_
    by_cases hg : g ∈ E
    · rw [indicator_of_mem hg]
      refine le_max_of_le_right (le_least hk fun j h3 h4 => ?_)
      have h5 : drift μ g 1 = μ + g 0 := by rw [drift_eq]; simp
      have h6 : 3 ≤ g 0 := hg.1
      have h7 := (abs_le.mp hμ2).1
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h3
      rw [drift_add, h5]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [drift_zero]; simp only [Pi.one_apply]; linarith
      · have := mem_Up.mp hg.2 i hi (by omega)
        simp only [Pi.one_apply]; linarith
    · rw [indicator_of_notMem hg]; exact le_max_left _ _
  rw [hE] at h2
  have h3 := mean_end μ hk
  have hk' : (0:ℝ) < (J+1 : ℕ) := by exact_mod_cast hk
  have h4 : ∫ g, max 0 (least (drift μ g) hk) ∂gaussLaw ≤ 2/√J := by
    refine h1.trans_le ?_
    rw [div_le_iff₀ hk']
    refine h3.trans ?_
    have h5 : √((J+1 : ℕ):ℝ) ≤ 1/√J*(J+1 : ℕ) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
      calc _ ≤ √((J+1 : ℕ):ℝ)*√((J+1 : ℕ):ℝ) := by gcongr; exact J.le_succ
        _ = _ := Real.mul_self_sqrt hk'.le
    have h6 : |μ| * (J+1 : ℕ) ≤ 1/√J*(J+1 : ℕ) := by gcongr
    calc _ ≤ 1/√J*(J+1 : ℕ) + 1/√J*(J+1 : ℕ) := add_le_add h6 h5
      _ = _ := by ring
  rw [div_right_comm, le_div_iff₀ hp]
  linarith

/-- A walk seen at the multiples of b. -/
theorem drift_group (μ : ℝ) (g : ℕ → ℝ) {b : ℕ} (hb : 0 < b) (j : ℕ) :
    drift μ g (b*j) = √b*drift (μ*√b) (groupSum b g) j := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hr : 0 < √(b:ℝ) := Real.sqrt_pos.mpr hb'
  have h1 := sum_groupSum b g 0 j (Nat.zero_le j)
  rw [mul_zero, ← Finset.range_eq_Ico, ← Finset.range_eq_Ico] at h1
  have h2 : √(b:ℝ)*√b = b := Real.mul_self_sqrt hb'.le
  rw [drift, drift, MeshExcess.psum, MeshExcess.psum, h1, mul_add, mul_inv_cancel_left₀ hr.ne']
  push_cast
  linear_combination (-(μ*j))*h2

/-- (4.3). -/
theorem stay_side : ∃ K : ℝ, 0 < K ∧ ∀ (J : ℕ) (μ y : ℝ), 1 ≤ J → |μ| * √J ≤ 1 → 0 ≤ y →
    gaussLaw.real {g | ∀ j ∈ Finset.Icc 1 J, 0 ≤ y + drift μ g j} ≤ K * (1 + y) / √J := by
  have hp := bigStep_pos
  have hK : 0 < 2/bigStep := by positivity
  refine ⟨2/bigStep*2 + 1, by positivity, fun J μ y hJ hμ hy => ?_⟩
  change gaussLaw.real (Up μ y J) ≤ _
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hr : 0 < √(J:ℝ) := Real.sqrt_pos.mpr hJ'
  rcases le_or_gt y 1 with hy1 | hy1
  · refine (measureReal_mono (Up_mono hy1 le_rfl)).trans ((stay_unit hJ hμ).trans ?_)
    gcongr
    nlinarith
  let b := ⌈y^2⌉₊
  have hb1 : y^2 ≤ b := Nat.le_ceil _
  have hb2 : (b:ℝ) ≤ y^2+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hb' : (0:ℝ) < b := by nlinarith
  have hb : 0 < b := by exact_mod_cast hb'
  have hrb : 0 < √(b:ℝ) := Real.sqrt_pos.mpr hb'
  have hrb1 : √(b:ℝ) ≤ 1+y := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hrb2 : y ≤ √b := Real.le_sqrt_of_sq_le hb1
  rcases lt_or_ge J b with h | h
  · refine measureReal_le_one.trans ?_
    rw [le_div_iff₀ hr]
    have h1 : √(J:ℝ) ≤ √b := Real.sqrt_le_sqrt (by exact_mod_cast h.le)
    nlinarith
  let N := J/b
  have hN : 1 ≤ N := (Nat.one_le_div_iff hb).mpr h
  have hNJ : b*N ≤ J := Nat.mul_div_le J b
  have hNJ' : √(b:ℝ)*√N ≤ √J := by
    rw [← Real.sqrt_mul hb'.le]; exact Real.sqrt_le_sqrt (by exact_mod_cast hNJ)
  have hN2 : √(J:ℝ) ≤ 2*(√b*√N) := by
    have h1 : J < b*(N+1) := Nat.lt_mul_div_succ J hb
    have h2 : (J:ℝ) ≤ 2^2*(b*N) := by
      have : J ≤ 2^2*(b*N) := by nlinarith
      exact_mod_cast this
    calc √(J:ℝ) ≤ √(2^2*(b*N)) := Real.sqrt_le_sqrt h2
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two,
        Real.sqrt_mul hb'.le]
  have hμ' : |μ*√b| * √N ≤ 1 := by
    rw [abs_mul, abs_of_pos hrb, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hNJ' (abs_nonneg μ)).trans hμ
  have hsub : Up μ y J ⊆ groupSum b ⁻¹' Up (μ*√b) 1 N := by
    intro g hg
    refine mem_Up.mpr fun j h1 h2 => ?_
    have h3 := mem_Up.mp hg (b*j) (Nat.mul_pos hb h1) ((Nat.mul_le_mul_left b h2).trans hNJ)
    rw [drift_group μ g hb] at h3
    refine le_of_mul_le_mul_left ?_ hrb
    linarith
  have h1 : gaussLaw.real (groupSum b ⁻¹' Up (μ*√b) 1 N) = gaussLaw.real (Up (μ*√b) 1 N) := by
    conv_rhs => rw [← gaussLaw_group hb]
    rw [measureReal_def, measureReal_def, Measure.map_apply (groupSum_measurable b) (Up_meas _ _ _)]
  refine (measureReal_mono hsub).trans (h1.trans_le ((stay_unit hN hμ').trans ?_))
  have hrN : 0 < √(N:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  rw [div_le_div_iff₀ hrN hr]
  calc 2/bigStep*√J ≤ 2/bigStep*(2*((1+y)*√N)) := by
        gcongr; exact hN2.trans (by gcongr)
    _ ≤ _ := by nlinarith [mul_pos (by linarith : 0 < 1+y) hrN]

/-! ### (4.3') -/

/-- A normal variable is rarely in a given interval of length 1. -/
theorem gauss_unit {v : ℝ≥0} (hv : v ≠ 0) (z : ℝ) :
    (gaussianReal 0 v).real (Icc z (z+1)) ≤ 1/√v := by
  have hv0 : (0:ℝ) < v := by positivity
  have hs : 0 < √(v:ℝ) := Real.sqrt_pos.2 hv0
  have hp : √(v:ℝ) ≤ √(2*Real.pi*v) := Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
  have h1 : ∀ x ∈ Icc z (z+1), gaussianPDFReal 0 v x ≤ (√(v:ℝ))⁻¹ := fun x _ => by
    rw [gaussianPDFReal]
    calc _ ≤ (√(2*Real.pi*v))⁻¹ * 1 := by
          gcongr
          refine Real.exp_le_one_iff.2 ?_
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
      _ ≤ _ := by rw [mul_one]; gcongr
  have h2 : ∫ x in Icc z (z+1), gaussianPDFReal 0 v x ≤ ∫ _x in Icc z (z+1), (√(v:ℝ))⁻¹ :=
    setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn
      (integrableOn_const (by simp)) measurableSet_Icc h1
  have h3 : ∫ _x in Icc z (z+1), (√(v:ℝ))⁻¹ = 1/√v := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    field_simp; ring
  rw [measureReal_def, gaussianReal_apply_eq_integral _ hv]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (ENNReal.ofReal_le_ofReal ?_)
  rw [← h3]; exact h2

/-- An event and a sum of other increments, which has a bounded density. -/
theorem unit_prob {S : Set ℕ} {s : Finset ℕ} (hs : ∀ l ∈ s, l ∉ S) (h0 : 0 < s.card)
    {A : Set (ℕ → ℝ)} (hA : MeasurableSet[sig S] A) {φ : (ℕ → ℝ) → ℝ} (hφ : Measurable[sig S] φ)
    (z : ℝ) : gaussLaw.real {g | g ∈ A ∧ φ g + ∑ l ∈ s, g l ∈ Icc z (z+1)} ≤
      gaussLaw.real A * (1/√s.card) := by
  have hφ' : Measurable φ := hφ.mono (sig_le S) le_rfl
  have hA' : MeasurableSet A := sig_le S _ hA
  let ψ : (ℕ → ℝ) → ℝ := A.indicator fun _ => 1
  have hψ : Measurable[sig S] ψ := (@measurable_const _ _ _ (sig S) 1).indicator hA
  have hψ' : Measurable ψ := hψ.mono (sig_le S) le_rfl
  let N (g : ℕ → ℝ) : ℝ := ∑ l ∈ s, g l
  have hN : Measurable N := by fun_prop
  have hi : IndepFun (fun g => (φ g, ψ g)) N gaussLaw := by
    have h1 : iIndepFun (fun (l : ℕ) (g : ℕ → ℝ) => g l) gaussLaw :=
      iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ x => x)
        fun _ => measurable_id
    have h2 : Indep (sig S) (sig s) gaussLaw :=
      indep_iSup_of_disjoint (fun l => (measurable_pi_apply l).comap_le) h1
        (Set.disjoint_right.mpr fun l hl => hs l hl)
    have h3 : Measurable[sig S] fun g => (φ g, ψ g) := hφ.prodMk hψ
    have h4 : Measurable[sig s] N := sig_sum fun l hl => hl
    exact (IndepFun_iff_Indep _ _ _).mpr
      (indep_of_indep_of_le_left (indep_of_indep_of_le_right h2 h4.comap_le) h3.comap_le)
  have hlaw := (gaussLaw_sum s).map_eq
  let D : Set ((ℝ × ℝ) × ℝ) := {p | p.1.2 = 1 ∧ p.1.1 + p.2 ∈ Icc z (z+1)}
  have hD : MeasurableSet D := by
    have h1 : Measurable fun p : (ℝ × ℝ) × ℝ => p.1.2 := by fun_prop
    change MeasurableSet ((fun p : (ℝ × ℝ) × ℝ => p.1.2) ⁻¹' {1} ∩
      (fun p : (ℝ × ℝ) × ℝ => p.1.1 + p.2) ⁻¹' Icc z (z+1))
    refine (h1 (measurableSet_singleton 1)).inter ?_
    exact measurableSet_Icc.preimage (by fun_prop : Measurable fun p : (ℝ × ℝ) × ℝ => p.1.1 + p.2)
  have hsc : (s.card : ℝ≥0) ≠ 0 := by exact_mod_cast h0.ne'
  have e1 : {g | g ∈ A ∧ φ g + ∑ l ∈ s, g l ∈ Icc z (z+1)} =
      (fun g => ((φ g, ψ g), N g)) ⁻¹' D := by
    ext g
    simp only [D, ψ, N, mem_ofPred_eq, mem_preimage]
    refine and_congr_left fun _ => ?_
    by_cases hg : g ∈ A <;> simp [hg]
  have hX : Measurable fun g => (φ g, ψ g) := hφ'.prodMk hψ'
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hN.aemeasurable).mp hi
  have e2 : gaussLaw A = (gaussLaw.map fun g => (φ g, ψ g)) {p | p.2 = 1} := by
    rw [Measure.map_apply hX (measurableSet_eq_fun measurable_snd measurable_const)]
    congr 1
    ext g
    by_cases hg : g ∈ A <;> simp [ψ, hg]
  have hb (p : ℝ × ℝ) : (gaussianReal 0 s.card) (Prod.mk p ⁻¹' D) ≤
      {p : ℝ × ℝ | p.2 = 1}.indicator (fun _ => ENNReal.ofReal (1/√s.card)) p := by
    by_cases hp : p.2 = 1
    · rw [indicator_of_mem (by exact hp)]
      have e3 : Prod.mk p ⁻¹' D = Icc (z-p.1) (z-p.1+1) := by
        ext x
        simp only [D, mem_preimage, mem_ofPred_eq, hp, true_and, mem_Icc]
        constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
      rw [e3, ← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (gauss_unit hsc _)
    · have e3 : Prod.mk p ⁻¹' D = ∅ := by
        ext x; simp [D, hp]
      rw [e3, measure_empty]; exact bot_le
  have hfin : gaussLaw {g | g ∈ A ∧ φ g + ∑ l ∈ s, g l ∈ Icc z (z+1)} ≤
      ENNReal.ofReal (1/√s.card) * gaussLaw A := by
    rw [e1, ← Measure.map_apply (hX.prodMk hN) hD, h1, Measure.prod_apply hD, e2]
    change ∫⁻ p, (gaussLaw.map fun g : ℕ → ℝ => ∑ l ∈ s, g l) (Prod.mk p ⁻¹' D) ∂_ ≤ _
    rw [hlaw]
    refine (lintegral_mono hb).trans_eq ?_
    rw [lintegral_indicator (measurableSet_eq_fun measurable_snd measurable_const),
      setLIntegral_const]
  rw [measureReal_def, measureReal_def, mul_comm]
  refine (ENNReal.toReal_mono (by finiteness) hfin).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- (4.3'). -/
theorem stay_end : ∃ K : ℝ, 0 < K ∧ ∀ (J : ℕ) (μ y z : ℝ), 1 ≤ J → |μ| * √J ≤ 1 → 0 ≤ y → 0 ≤ z →
    gaussLaw.real {g | (∀ j ∈ Finset.Icc 1 J, 0 ≤ y + drift μ g j) ∧
      y + drift μ g J ∈ Icc z (z + 1)} ≤ K * (1 + y) * (1 + z) / (J * √J) := by
  obtain ⟨K, hK, hside⟩ := stay_side
  refine ⟨2*K^2*(5*√5) + 3*√3, by positivity, fun J μ y z hJ hμ hy hz => ?_⟩
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hr : 0 < √(J:ℝ) := Real.sqrt_pos.mpr hJ'
  have hyz : 1 ≤ (1+y)*(1+z) := by nlinarith [mul_nonneg hy hz]
  rcases lt_or_ge J 3 with h | h
  · refine measureReal_le_one.trans ?_
    rw [le_div_iff₀ (by positivity), one_mul]
    have h1 : (J:ℝ) ≤ 3 := by exact_mod_cast h.le
    calc (J:ℝ)*√J ≤ 3*√3 := by gcongr
      _ ≤ (2*K^2*(5*√5) + 3*√3)*1 := by rw [mul_one]; exact le_add_of_nonneg_left (by positivity)
      _ ≤ _ := by rw [mul_assoc _ (1+y)]; gcongr
  let a := J/3
  have ha : 1 ≤ a := (Nat.one_le_div_iff (by norm_num)).mpr h
  have ha3 : 3*a ≤ J := Nat.mul_div_le J 3
  have ha5 : J ≤ 5*a := by omega
  have haJ : √(a:ℝ) ≤ √J := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : a ≤ J))
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hra : 0 < √(a:ℝ) := Real.sqrt_pos.mpr ha'
  have hμa : |μ| * √a ≤ 1 := (mul_le_mul_of_nonneg_left haJ (abs_nonneg μ)).trans hμ
  let S : Set ℕ := Iio a ∪ Ico (J-a) J
  -- the first part, and the last part backwards
  let A₁ := Up μ y a
  let τ (g : ℕ → ℝ) : ℕ → ℝ := fun l => -g (SharpCount.Mesh.refl J l)
  have hτ : Measurable τ := by fun_prop
  let A₂ := τ ⁻¹' Up (-μ) (z+1) a
  have hd (g : ℕ → ℝ) (j : ℕ) (hj : j ≤ J) :
      drift (-μ) (τ g) j = -(drift μ g J - drift μ g (J-j)) := by
    rw [drift_back μ g hj, ← drift_neg]
  have hs₁ : MeasurableSet[sig (Iio a)] A₁ := Up_sig μ y fun l hl => hl
  have hs₂ : MeasurableSet[sig (Ico (J-a) J)] A₂ := by
    have e : A₂ = {g | ∀ j, (1 ≤ j ∧ j ≤ a) →
        g ∈ {g | 0 ≤ z+1 + (-(μ*j)) + -∑ l ∈ Finset.Ico (J-j) J, g l}} := by
      ext g
      simp only [A₂, mem_preimage, mem_Up, mem_ofPred_eq, and_imp]
      refine forall_congr' fun j => forall_congr' fun _ => forall_congr' fun h2 => ?_
      have h3 : j ≤ J := by omega
      rw [hd g j h3, drift, drift, Nat.cast_sub h3, ← psum_sub g (Nat.sub_le J j)]
      constructor <;> intro h <;> linarith
    rw [e]
    refine sig_forall fun j hj => sig_nonneg ((measurable_const_add _).comp
      (measurable_neg.comp (sig_sum fun l hl => ?_)))
    have := Finset.mem_Ico.mp hl
    exact ⟨by omega, this.2⟩
  have hdis : Disjoint (Iio a) (Ico (J-a) J) := by
    rw [Set.disjoint_left]; intro l h1 h2
    have h3 : l < a := h1
    have := h2.1; omega
  have hA : gaussLaw.real (A₁ ∩ A₂) ≤ (K*(1+y)/√a)*(K*(1+(z+1))/√a) := by
    rw [sig_indep hdis hs₁ hs₂]
    have h1 : gaussLaw.real A₂ = gaussLaw.real (Up (-μ) (z+1) a) := by
      have h2 : MeasurableSet {g : ℕ → ℝ | (fun l => -g l) ∈ Up (-μ) (z+1) a} :=
        (Up_meas _ _ _).preimage (by fun_prop : Measurable fun (g : ℕ → ℝ) l => -g l)
      rw [← neg_prob (Up_meas (-μ) (z+1) a), ← comp_prob (refl_injective J) h2]
      rfl
    rw [h1]
    exact mul_le_mul (hside a μ y ha hμa hy)
      (hside a (-μ) (z+1) ha (by rwa [abs_neg]) (by linarith)) measureReal_nonneg (by positivity)
  have hAs : MeasurableSet[sig S] (A₁ ∩ A₂) :=
    MeasurableSet.inter (sig_mono subset_union_left _ hs₁) (sig_mono subset_union_right _ hs₂)
  let φ (g : ℕ → ℝ) : ℝ := y + μ*J + (∑ l ∈ Finset.range a, g l + ∑ l ∈ Finset.Ico (J-a) J, g l)
  have hφ : Measurable[sig S] φ := (measurable_const_add (y+μ*J)).comp
    (Measurable.add (sig_sum fun l hl => .inl (Finset.mem_range.mp hl))
      (sig_sum fun l hl => .inr (Finset.mem_Ico.mp hl)))
  have hsub : {g | (∀ j ∈ Finset.Icc 1 J, 0 ≤ y + drift μ g j) ∧
      y + drift μ g J ∈ Icc z (z+1)} ⊆
      {g | g ∈ A₁ ∩ A₂ ∧ φ g + ∑ l ∈ Finset.Ico a (J-a), g l ∈ Icc z (z+1)} := by
    rintro g ⟨h1, h2⟩
    have h1' : g ∈ Up μ y J := h1
    refine ⟨⟨Up_mono le_rfl (by omega) h1', mem_Up.mpr fun j h3 h4 => ?_⟩, ?_⟩
    · rw [hd g j (by omega)]
      have h5 : 0 ≤ y + drift μ g (J-j) := mem_Up.mp h1' _ (by omega) (by omega)
      linarith [h2.2]
    · have e : φ g + ∑ l ∈ Finset.Ico a (J-a), g l = y + drift μ g J := by
        simp only [φ, drift, MeshExcess.psum]
        rw [← Finset.sum_range_add_sum_Ico g (show a ≤ J by omega),
          ← Finset.sum_Ico_consecutive g (show a ≤ J-a by omega) (Nat.sub_le J a)]
        ring
      rw [e]; exact h2
  have hcard : (Finset.Ico a (J-a)).card = J-a-a := Nat.card_Ico _ _
  have h1 := unit_prob (S := S) (s := Finset.Ico a (J-a)) (fun l hl => by
    have h3 := Finset.mem_Ico.mp hl
    rintro (h4 | h4)
    · have : l < a := h4; omega
    · have := h4.1; omega) (by rw [hcard]; omega) hAs hφ z
  refine (measureReal_mono hsub).trans (h1.trans ?_)
  have h2 : 1/√((Finset.Ico a (J-a)).card:ℝ) ≤ 1/√a := by
    rw [hcard]
    exact one_div_le_one_div_of_le hra (Real.sqrt_le_sqrt (by exact_mod_cast (by omega)))
  have h3 : (J:ℝ)*√J ≤ 5*√5*(a*√a) := by
    have h4 : (J:ℝ) ≤ 5*a := by exact_mod_cast ha5
    calc (J:ℝ)*√J ≤ (5*a)*√(5*a) := by gcongr
      _ = _ := by rw [Real.sqrt_mul (by norm_num)]; ring
  calc _ ≤ (K*(1+y)/√a)*(K*(1+(z+1))/√a)*(1/√a) :=
        mul_le_mul hA h2 (by positivity) (by positivity)
    _ = K^2*(1+y)*(2+z)/(a*√a) := by
        have h5 : √(a:ℝ)*√a = a := Real.mul_self_sqrt ha'.le
        rw [div_mul_div_comm, div_mul_div_comm, h5]; ring
    _ ≤ 2*K^2*(5*√5)*(1+y)*(1+z)/(J*√J) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc _ ≤ K^2*(1+y)*(2*(1+z))*(5*√5*(a*√a)) := by gcongr; linarith
          _ = _ := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)

end OracleCount.PhiFinite
