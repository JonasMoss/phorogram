module

public import MeshExcess.UpperMain
import Mathlib.Tactic

/-! # The maximum of finitely many normal variables, and the cost of a forced knot

`exists_max`: N standard normal variables have squares below a variable V with
E exp(V/4) ≤ 1 + 2N. So E V ≤ 4 log(1 + 2N) (`max_mean`).

`risk_le`: on a mesh of m cells of width h the least mean cost is at most
(sharpC + K √h) m h + 16 log m + 40. A knot can be forced at the price of two terms ΔW²/L, so twice
the optimum on m cells is at most the optimum on 2m cells plus a logarithm. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CountGap
open SharpRisk GeneralPilot

/-! ### The maximum -/

theorem exp_sq_quarter : Integrable (fun z : ℝ => Real.exp (z^2/4)) (gaussianReal 0 1) ∧
    ∫ z, Real.exp (z^2/4) ∂gaussianReal 0 1 ≤ 2 := by
  have e (z : ℝ) : gaussianPDFReal 0 1 z * Real.exp (z^2/4) =
      (√(2*Real.pi))⁻¹ * Real.exp (-(1/4)*z^2) := by
    rw [gaussianPDFReal, mul_assoc, ← Real.exp_add]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 2; ring
  have h1 : Integrable fun z : ℝ => Real.exp (-(1/4)*z^2) := integrable_exp_neg_mul_sq (by norm_num)
  constructor
  · rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
        (ae_of_all _ fun x => gaussianPDF_lt_top)]
    refine (h1.const_mul (√(2*Real.pi))⁻¹).congr (ae_of_all _ fun z => ?_)
    simp only [toReal_gaussianPDF, smul_eq_mul]
    exact (e z).symm
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, e]
    rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have := Real.pi_pos
    field_simp
    norm_num

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem exists_max (I : Finset ι) (Y : ι → Ω → ℝ) (hY : ∀ i ∈ I, Measurable (Y i))
    (hl : ∀ i ∈ I, μ.map (Y i) = gaussianReal 0 1) : ∃ V : Ω → ℝ, Measurable V ∧ (∀ ω, 0 ≤ V ω) ∧
      (∀ ω, ∀ i ∈ I, (Y i ω)^2 ≤ V ω) ∧ Integrable (fun ω => Real.exp (V ω/4)) μ ∧
      ∫ ω, Real.exp (V ω/4) ∂μ ≤ 1 + 2*I.card := by
  have h1 (i) (hi : i ∈ I) : Integrable (fun ω => Real.exp ((Y i ω)^2/4)) μ ∧
      ∫ ω, Real.exp ((Y i ω)^2/4) ∂μ ≤ 2 := by
    obtain ⟨h, h'⟩ := exp_sq_quarter
    rw [← hl i hi] at h h'
    refine ⟨h.comp_measurable (hY i hi), ?_⟩
    rwa [integral_map (hY i hi).aemeasurable (by fun_prop)] at h'
  let Z (ω : Ω) := 1 + ∑ i ∈ I, Real.exp ((Y i ω)^2/4)
  have hZ (ω : Ω) : 1 ≤ Z ω := le_add_of_nonneg_right (by positivity)
  have hs : Integrable (fun ω => ∑ i ∈ I, Real.exp ((Y i ω)^2/4)) μ :=
    integrable_finsetSum _ fun i hi => (h1 i hi).1
  have hm : Measurable Z := by
    refine measurable_const.add (Finset.measurable_fun_sum _ fun i hi => ?_)
    exact Real.measurable_exp.comp (((hY i hi).pow_const 2).div_const 4)
  have e (ω : Ω) : Real.exp (4*Real.log (Z ω)/4) = Z ω := by
    rw [mul_div_cancel_left₀ _ (by norm_num), Real.exp_log (by linarith [hZ ω])]
  refine ⟨fun ω => 4*Real.log (Z ω), (Real.measurable_log.comp hm).const_mul 4,
    fun ω => mul_nonneg (by norm_num) (Real.log_nonneg (hZ ω)), fun ω i hi => ?_, ?_, ?_⟩
  · have h2 : Real.exp ((Y i ω)^2/4) ≤ Z ω :=
      (Finset.single_le_sum (f := fun i => Real.exp ((Y i ω)^2/4))
        (fun i _ => (Real.exp_pos _).le) hi).trans (le_add_of_nonneg_left zero_le_one)
    have := (Real.le_log_iff_exp_le (by linarith [hZ ω])).2 h2
    linarith
  · simp only [e]; exact (integrable_const _).add hs
  · simp only [e, Z]
    rw [integral_add (integrable_const _) hs, integral_finsetSum _ fun i hi => (h1 i hi).1]
    have := Finset.sum_le_card_nsmul I (fun i => ∫ ω, Real.exp ((Y i ω)^2/4) ∂μ) 2
      fun i hi => (h1 i hi).2
    simp only [nsmul_eq_mul] at this
    simp; linarith

theorem max_mean {V : Ω → ℝ} (hm : Measurable V) (h0 : ∀ ω, 0 ≤ V ω) {N : ℝ} (hN : 0 < N)
    (hi : Integrable (fun ω => Real.exp (V ω/4)) μ) (he : ∫ ω, Real.exp (V ω/4) ∂μ ≤ N) :
    Integrable V μ ∧ ∫ ω, V ω ∂μ ≤ 4*Real.log N := by
  have key (ω : Ω) : V ω ≤ 4*(Real.log N - 1) + 4/N*Real.exp (V ω/4) := by
    have h1 := Real.add_one_le_exp (V ω/4 - Real.log N)
    rw [Real.exp_sub, Real.exp_log hN] at h1
    have : 4/N*Real.exp (V ω/4) = 4*(Real.exp (V ω/4)/N) := by ring
    linarith
  have hb := (integrable_const (4*(Real.log N - 1))).add (hi.const_mul (4/N))
  have hV : Integrable V μ := hb.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (h0 ω)]; exact key ω)
  refine ⟨hV, (integral_mono hV hb key).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul (4/N)]
  have h2 := mul_le_mul_of_nonneg_left he (show 0 ≤ 4/N by positivity)
  rw [div_mul_cancel₀ _ hN.ne'] at h2
  simp; linarith

/-! ### A forced knot -/

variable {h : ℝ}

theorem opt_force {c : ℕ → ℕ → ℝ} {m N : ℕ} {E : ℝ} (hE : 0 ≤ E)
    (hc : ∀ i j, i < m → m < j → j ≤ N → c i m + c m j ≤ c i j + E) (j : ℕ) (hj : m ≤ j)
    (hN : j ≤ N) : opt c m + opt (fun a b => c (m+a) (m+b)) (j-m) ≤ opt c j + E := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases hj.eq_or_lt with rfl | hj
    · rw [Nat.sub_self, opt_zero]; linarith
    obtain ⟨i, hi, he⟩ := opt_eq c (Nat.zero_lt_of_lt hj)
    rcases lt_or_ge i m with h1 | h1
    · have h2 := opt_le c h1
      have h3 := opt_le (fun a b => c (m+a) (m+b)) (Nat.sub_pos_of_lt hj)
      simp only [opt_zero, add_zero, Nat.add_sub_cancel' hj.le] at h3
      linarith [hc i j h1 hj hN]
    · have h2 := ih i hi h1 (by omega)
      have h3 := opt_le (fun a b => c (m+a) (m+b)) (show i-m < j-m by omega)
      simp only [Nat.add_sub_cancel' hj.le, Nat.add_sub_cancel' h1] at h3
      linarith

private theorem inc_std {i j : ℕ} (hij : i < j) :
    gaussLaw.map (fun g => (∑ l ∈ Finset.Ico i j, g l)/√((j:ℝ)-i)) = gaussianReal 0 1 := by
  have h1 := (gaussLaw_sum (Finset.Ico i j)).map_eq
  have h2 : (0:ℝ) < (j:ℝ)-i := sub_pos.2 (Nat.cast_lt.2 hij)
  have h3 : gaussLaw.map (fun g => (∑ l ∈ Finset.Ico i j, g l)/√((j:ℝ)-i)) =
      (gaussLaw.map fun g => ∑ l ∈ Finset.Ico i j, g l).map (· / √((j:ℝ)-i)) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have h4 : (j:ℝ)-i = ((j-i : ℕ):ℝ) := (Nat.cast_sub hij.le).symm
  rw [h3, h1, gaussianReal_map_div_const]
  rw [h4] at h2 ⊢
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt h2.le, tsub_eq_zero_iff_le, hij]

/-- Two halves cost at most a logarithm more than the whole. -/
theorem risk_double (hh : 0 ≤ h) {m : ℕ} (hm : 0 < m) :
    2 * modelRisk 1 1 h m ≤ modelRisk 1 1 h (2*m) + 8*Real.log (1+2*((2*m+1)^2:ℝ)) := by
  classical
  let I := (Finset.range (2*m+1) ×ˢ Finset.range (2*m+1)).filter fun p => p.1 < p.2
  have hI : (I.card:ℝ) ≤ (2*m+1)^2 := by
    have := Finset.card_filter_le (Finset.range (2*m+1) ×ˢ Finset.range (2*m+1)) fun p => p.1 < p.2
    rw [Finset.card_product, Finset.card_range] at this
    have : (I.card:ℝ) ≤ ((2*m+1)*(2*m+1) : ℕ) := by exact_mod_cast this
    push_cast at this; linarith
  obtain ⟨V, hVm, hV0, hV, hVi, hVe⟩ := exists_max (μ := gaussLaw) I
    (fun p g => (∑ l ∈ Finset.Ico p.1 p.2, g l)/√((p.2:ℝ)-p.1)) (fun p _ => by fun_prop)
    fun p hp => inc_std (Finset.mem_filter.1 hp).2
  obtain ⟨i1, e1⟩ := max_mean hVm hV0 (N := 1+2*((2*m+1)^2:ℝ)) (by positivity) hVi (by linarith)
  have hV' {i j : ℕ} (hij : i < j) (hj : j ≤ 2*m) (g : ℕ → ℝ) :
      (∑ l ∈ Finset.Ico i j, g l)^2/((j:ℝ)-i) ≤ V g := by
    have hm : (i, j) ∈ I := by
      simp only [I, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    have := hV g (i, j) hm
    rwa [div_pow, Real.sq_sqrt (sub_nonneg.2 (Nat.cast_le.2 hij.le))] at this
  have key (g : ℕ → ℝ) : opt (modelCost 1 1 h g) m +
      opt (modelCost 1 1 h fun l => g (m+l)) m ≤ opt (modelCost 1 1 h g) (2*m) + 2*V g := by
    have h1 := opt_force (c := modelCost 1 1 h g) (m := m) (N := 2*m) (E := 2*V g)
      (by linarith [hV0 g]) (fun i j hi hj hN => ?_) (2*m) (by omega) le_rfl
    · have e2 : (fun a b => modelCost 1 1 h g (m+a) (m+b)) = modelCost 1 1 h fun l => g (m+l) := by
        funext a b; exact modelCost_shift 1 1 h g m a b
      rwa [e2, show 2*m-m = m by omega] at h1
    · have h2 := hV' hi (by omega) g
      have h3 := hV' hj hN g
      have a1 : 0 ≤ ((m:ℝ)-i)*h := mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 hi.le)) hh
      have a2 : 0 ≤ ((j:ℝ)-m)*h := mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 hj.le)) hh
      have h4 : (((m:ℝ)-i)*h)^3 + (((j:ℝ)-m)*h)^3 ≤ (((j:ℝ)-i)*h)^3 := by
        have : ((j:ℝ)-i)*h = ((m:ℝ)-i)*h + ((j:ℝ)-m)*h := by ring
        rw [this]
        nlinarith [mul_nonneg a1 a2, mul_nonneg (mul_nonneg a1 a2) (add_nonneg a1 a2)]
      have h5 : 0 ≤ (∑ l ∈ Finset.Ico i j, g l)^2/((j:ℝ)-i) :=
        div_nonneg (sq_nonneg _) (sub_nonneg.2 (Nat.cast_le.2 (hi.trans hj).le))
      unfold modelCost
      simp only [one_pow, one_mul]
      linarith
  have i2 := modelOpt_integrable 1 1 h m
  have hsh : Measurable fun (g : ℕ → ℝ) l => g (m+l) := by fun_prop
  have i3 : Integrable (fun g : ℕ → ℝ => opt (modelCost 1 1 h fun l => g (m+l)) m) gaussLaw := by
    have := i2; rw [← gaussLaw_shift m] at this; exact this.comp_measurable hsh
  have e3 : ∫ g : ℕ → ℝ, opt (modelCost 1 1 h fun l => g (m+l)) m ∂gaussLaw =
      modelRisk 1 1 h m := by
    have := integral_map (μ := gaussLaw) hsh.aemeasurable
      (f := fun g => opt (modelCost 1 1 h g) m) (by
        rw [gaussLaw_shift]; exact (modelOpt_measurable 1 1 h m).aestronglyMeasurable)
    rw [gaussLaw_shift] at this
    exact this.symm
  have h6 := integral_mono (i2.add i3) ((modelOpt_integrable 1 1 h (2*m)).add (i1.const_mul 2)) key
  simp only [Pi.add_apply] at h6
  rw [integral_add i2 i3, e3, integral_add (modelOpt_integrable 1 1 h (2*m)) (i1.const_mul 2),
    integral_const_mul] at h6
  unfold modelRisk at h6 ⊢
  linarith

/-- The least mean cost on m cells, against the limit for the same mesh. -/
theorem risk_grid (hh : 0 < h) {m : ℕ} (hm : 0 < m) :
    modelRisk 1 1 h m ≤ GridGeneral.gridC 1 1 h * (m*h) + (40 + 16*Real.log m) := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hd {k : ℕ} (hk : 0 < k) : 2 * modelRisk 1 1 h k ≤
      modelRisk 1 1 h (2*k) + (24 + 16*Real.log k) := by
    refine (risk_double hh.le hk).trans ?_
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have h1 : 1+2*((2*k+1)^2:ℝ) ≤ Real.exp 3 * k^2 := by
      have h2 : (19:ℝ) ≤ Real.exp 3 := by
        have := Real.exp_one_gt_d9
        rw [show (3:ℝ) = (3:ℕ)*1 by norm_num, Real.exp_natCast_mul]
        have h3 : (2.7:ℝ)^3 ≤ Real.exp 1^3 := by gcongr; linarith
        exact le_trans (by norm_num) h3
      nlinarith
    have h3 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow] at h3
    push_cast at h3
    linarith
  have h1 (J : ℕ) : modelRisk 1 1 h m - (40 + 16*Real.log m) ≤
      modelRisk 1 1 h (2^J*m) / 2^J := by
    suffices H : ∀ J, 2^J*(modelRisk 1 1 h m - (40 + 16*Real.log m)) ≤
        modelRisk 1 1 h (2^J*m) - (40 + 16*Real.log ((2^J*m : ℕ):ℝ)) by
      rw [le_div_iff₀ (by positivity), mul_comm]
      refine (H J).trans (sub_le_self _ ?_)
      have : (1:ℝ) ≤ ((2^J*m : ℕ):ℝ) := by
        exact_mod_cast Nat.mul_pos (by positivity) hm
      have := Real.log_nonneg this
      linarith
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      have hk : 0 < 2^J*m := Nat.mul_pos (by positivity) hm
      have h2 := hd hk
      have e : 2^(J+1)*m = 2*(2^J*m) := by rw [pow_succ]; ring
      rw [e, Nat.cast_mul 2, Nat.cast_ofNat, Real.log_mul two_ne_zero (Nat.cast_ne_zero.2 hk.ne')]
      have h3 : Real.log 2 ≤ 1 := by
        linarith [Real.log_two_lt_d9]
      rw [pow_succ]
      linarith
  have hr := GridGeneral.gridC_tendsto 1 zero_le_one hh
  have h2 : Tendsto (fun J : ℕ => 2^J*m) atTop atTop :=
    Filter.tendsto_atTop_mono (fun J => Nat.le_mul_of_pos_right _ hm)
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h3 := (hr.comp h2).mul_const (m*h)
  have h4 := ge_of_tendsto' h3 fun J => by
    refine (h1 J).trans (le_of_eq ?_)
    simp only [Function.comp_apply]
    push_cast
    field_simp
  linarith

/-- **The least mean cost on a mesh.** -/
theorem risk_le : ∃ K : ℝ, 0 < K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ m : ℕ, 0 < m →
    modelRisk 1 1 h m ≤ (sharpC + K*√h) * (m*h) + (40 + 16*Real.log m) := by
  obtain ⟨K, hK⟩ := MeshExcess.mesh_excess_upper
  refine ⟨|K|+1, by positivity, fun h hh hh1 m hm => (risk_grid hh hm).trans ?_⟩
  have h1 := hK (1/h) ((one_le_div hh).2 hh1)
  rw [GridGeneral.phi, one_div_one_div, Real.sqrt_div zero_le_one, Real.sqrt_one, div_div_eq_mul_div,
    div_one] at h1
  have h2 : K*√h ≤ (|K|+1)*√h :=
    mul_le_mul_of_nonneg_right ((le_abs_self K).trans (by linarith)) (Real.sqrt_nonneg h)
  have h3 : 0 ≤ (m:ℝ)*h := by positivity
  have := mul_le_mul_of_nonneg_right (show GridGeneral.gridC 1 1 h ≤ sharpC + (|K|+1)*√h by linarith) h3
  linarith

end OracleCount.CountGap
