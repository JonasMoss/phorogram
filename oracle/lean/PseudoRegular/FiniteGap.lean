module

public import PseudoRegular.LogDensity
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open ProbabilityTheory SharpRisk

private theorem opt_extend {c : ℕ → ℕ → ℝ} {i j : ℕ} {s : ℝ} (hs : 0 ≤ s) (h : i ≤ j) :
    opt (fun a b => runEdge c a b + s) j ≤ opt (fun a b => runEdge c a b + s) i +
      (∑ k ∈ Finset.range j, c k (k+1)) - (∑ k ∈ Finset.range i, c k (k+1)) + s := by
  rcases h.eq_or_lt with rfl|hlt
  · linarith
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  have he := runEdge_le c (i := i) (j := i+r) (w := 1) one_pos
    (show 0 < r by omega) (by simp)
  rw [Finset.sum_range_add]
  simp only [stretch,mul_one,← add_assoc] at he
  have hh := opt_le (fun a b => runEdge c a b + s) hlt
  linarith

private theorem opt_rebate {c : ℕ → ℕ → ℝ} {s : ℝ} (hs : 0 ≤ s) (Y : ℕ → ℝ)
    (hy : ∀ k, Y k = 0 ∨ c (2*k) (2*k+2) + 2*s + Y k ≤
      c (2*k) (2*k+1) + c (2*k+1) (2*k+2)) (m j : ℕ) (hj : 2*m ≤ j) :
    opt (fun a b => runEdge c a b + s) j ≤ (∑ k ∈ Finset.range j, c k (k+1)) + s -
      ∑ k ∈ Finset.range m, Y k := by
  induction m generalizing j with
  | zero =>
    simpa [opt_zero] using opt_extend (c := c) hs (Nat.zero_le j)
  | succ m ih =>
    rw [Finset.sum_range_succ (f := Y)]
    rcases hy m with h0|hm
    · rw [h0, add_zero]; exact ih _ (by omega)
    have h1 := ih (2*m) le_rfl
    have h2 := opt_le (fun a b => runEdge c a b + s) (show 2*m < 2*m+2 by omega)
    have h3 := runEdge_single c (show 2*m < 2*m+2 by omega)
    have h4 := opt_extend (c := c) hs (show 2*m+2 ≤ j by omega)
    rw [Finset.sum_range_succ,Finset.sum_range_succ] at h4
    linarith

private def shock (s : ℝ) (i : ℕ) := {g : ℕ → ℝ | 2*s+5 < g i ∧ g (i+1) < 0}

private theorem shock_meas (s : ℝ) (i : ℕ) : MeasurableSet (shock s i) :=
  (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
    (measurableSet_lt (measurable_pi_apply (i+1)) measurable_const)

private theorem shock_shift (s : ℝ) (i : ℕ) : gaussLaw.real (shock s i) =
    gaussLaw.real (shock s 0) := by
  have h : MeasurePreserving (fun g : ℕ → ℝ => fun l => g (i+l)) gaussLaw gaussLaw :=
    ⟨by fun_prop,gaussLaw_shift i⟩
  simpa [shock,preimage] using h.measureReal_preimage (shock_meas s 0).nullMeasurableSet

private theorem shock_pos (s : ℝ) : 0 < gaussLaw.real (shock s 0) := by
  let S := fun i : Fin 2 => if i = 0 then Ioi (2*s+5) else Iio (0:ℝ)
  have hi (i) : MeasurableSet (S i) := by
    unfold S
    split <;> measurability
  have hp (i) : 0 < gaussianReal 0 1 (S i) := by
    refine pos_iff_ne_zero.mpr fun hz => ?_
    have h := gaussianReal_absolutelyContinuous' 0 one_ne_zero hz
    unfold S at h
    split at h <;> simp at h
  have he : MeasurePreserving (fun g : ℕ → ℝ => fun i : Fin 2 => g i) gaussLaw
      (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) := ⟨by fun_prop,gaussLaw_fin 2⟩
  have hm := MeasurableSet.univ_pi hi
  have hh := he.measure_preimage hm.nullMeasurableSet
  rw [Measure.pi_pi] at hh
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (s := (fun g : ℕ → ℝ => fun i : Fin 2 => g i)
    ⁻¹' Set.univ.pi S) ?_))
  · rw [hh]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hp i).ne')
  · intro g hg
    exact ⟨hg 0 (mem_univ _),by simpa [S] using hg 1 (mem_univ _)⟩


private theorem shock_gain {s δ : ℝ} (hs : 0 ≤ s) (hd : δ^3 = 6) (i : ℕ) (g : ℕ → ℝ)
    (hg : g ∈ shock s i) :
    modelCost 1 1 δ g i (i+2) + 2*s + 1 ≤
      modelCost 1 1 δ g i (i+1) + modelCost 1 1 δ g (i+1) (i+2) := by
  have he : ∑ l ∈ Finset.Ico i (i+2), g l = g i + g (i+1) := by
    rw [← Finset.sum_Ico_consecutive g (show i ≤ i+1 by omega) (show i+1 ≤ i+2 by omega)]
    simp
  have h1 : (2*s+5)^2 ≤ (g i-g (i+1))^2 := pow_le_pow_left₀ (by positivity)
    (by linarith [hg.1,hg.2]) _
  unfold modelCost
  rw [he]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,add_sub_cancel_left,
    one_pow,one_mul,mul_pow,hd,div_one,
    show (i:ℝ)+2-(i+1) = 1 by ring]
  simp
  nlinarith [sq_nonneg s]

/-- A fixed finite price always leaves room for a strict improvement.
A sufficiently large contrast on a pair pays for both extra starts. -/
theorem priceU_strict {s : ℝ} (hs : 0 ≤ s) : priceU s < regularK := by
  let δ := (6:ℝ)^(1/3:ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  have hc : δ^3 = 6 := by
    unfold δ
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 6)]
    norm_num
  have hp := shock_pos s
  obtain ⟨m,hm⟩ := exists_nat_gt (s / gaussLaw.real (shock s 0))
  have hm' : 0 < m := by exact_mod_cast (div_nonneg hs hp.le).trans_lt hm
  let Y := fun k => (shock s (2*k)).indicator (fun _ => (1:ℝ))
  let Z (k : ℕ) (g : ℕ → ℝ) := modelCost 1 1 δ g k (k+1)
  have iy (k) : Integrable (Y k) gaussLaw := (integrable_const _).indicator (shock_meas _ _)
  have iz (k) : Integrable (Z k) gaussLaw := modelCost_integrable _ _ _ _ _
  have ey (k) : (∫ g, Y k g ∂gaussLaw) = gaussLaw.real (shock s 0) := by
    unfold Y
    rw [integral_indicator (shock_meas _ _),setIntegral_const,smul_eq_mul,mul_one,shock_shift]
  have ez (k) : (∫ g, Z k g ∂gaussLaw) = 3/2 := by
    unfold Z modelCost
    rw [integral_add (integrable_const _)
      (((gaussLaw_sum_sq_integrable _).const_mul _).div_const _),
      integral_div _ fun g : ℕ → ℝ => 1 * (∑ l ∈ Finset.Ico k (k+1), g l)^2,
      integral_const_mul,gaussLaw_sum_sq]
    simp [hc]
    norm_num
  have iY := integrable_finsetSum (Finset.range m) fun k _ => iy k
  have iZ := integrable_finsetSum (Finset.range (2*m)) fun k _ => iz k
  have hb : runRisk s 1 1 δ (2*m) ≤
      ∫ g, ((∑ k ∈ Finset.range (2*m), Z k g) + s - ∑ k ∈ Finset.range m, Y k g) ∂gaussLaw := by
    refine integral_mono (optU_integrable _ _ _ _ _) ((iZ.add (integrable_const s)).sub iY) fun g =>
      opt_rebate (c := modelCost 1 1 δ g) hs (fun k => Y k g) (fun k => ?_) m _ le_rfl
    by_cases hg : g ∈ shock s (2*k)
    · right
      unfold Y
      rw [indicator_of_mem hg]
      exact shock_gain hs hc _ g hg
    · exact Or.inl (indicator_of_notMem hg _)
  rw [integral_sub (f := fun g => (∑ k ∈ Finset.range (2*m), Z k g) + s)
      (iZ.add (integrable_const s)) iY,integral_add iZ (integrable_const _),
    integral_finsetSum _ (fun k _ => iz k),integral_finsetSum _ (fun k _ => iy k)] at hb
  simp only [ez,ey,Finset.sum_const,Finset.card_range,nsmul_eq_mul,integral_const,probReal_univ,
    one_smul] at hb
  have hh := (priceU_mul_le hs hδ (show 0 < 2*m by positivity)).trans hb
  change priceU s < 3/(2*δ)
  rw [lt_div_iff₀ (by positivity)]
  push_cast at hh
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α := ℝ) m)
  linarith only [hh,(div_lt_iff₀ hp).mp hm]


theorem runG_strict {f : ℝ → ℝ} (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {t : ℝ} (ht : 0 ≤ t) : runG f t < limitingC f := by
  refine (runG_le h ht).lt_of_ne fun he => ?_
  let V := fun x => runWeight f x * priceU (t/f x)
  let W := fun x => runWeight f x * regularK
  have hi : Integrable V unitVol := (run_integrable h ht).1
  have hw : Integrable W unitVol := (runWeight_int h).mul_const _
  have hle : V ≤ᵐ[unitVol] W := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hf := h.nonneg x (Ioc_subset_Icc_self hx)
    exact mul_le_mul_of_nonneg_left (priceU_le_regularK (div_nonneg ht hf))
      (by unfold runWeight; positivity)
  have heq : (∫ x, V x ∂unitVol) = ∫ x, W x ∂unitVol := by
    unfold W
    rw [integral_mul_const,mul_comm,← run_unit_integral,← run_unit_integral]
    exact he
  have hj := Information.J_pos h hne
  rw [run_unit_integral] at hj
  refine hj.ne (integral_eq_zero_of_ae ?_).symm
  filter_upwards [(integral_eq_iff_of_ae_le hi hw hle).mp heq,
    ae_restrict_mem measurableSet_Ioc] with x hx hx'
  have hf := h.nonneg x (Ioc_subset_Icc_self hx')
  by_contra h0
  exact (priceU_strict (div_nonneg ht hf)).ne (mul_left_cancel₀ h0 hx)

end OracleCount.PseudoRegular
