module

public import PseudoRegular.Disjoint
public import PseudoRegular.NetProbability
import AlmostSure.RegProb
import Mathlib.Tactic

/-! Fixed families may leave gaps and have unequal widths. -/
open MeasureTheory ProbabilityTheory Real Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

theorem fixed_family_exp {f : ℝ → ℝ} (h : H1Density f) {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {ι : Type*} [Fintype ι] (e : ι → ℝ × ℝ),
      (∀ i, 0 ≤ (e i).1 ∧ (e i).1 < (e i).2 ∧ (e i).2 ≤ 1) →
      Pairwise (fun i j => Disjoint (Ico (e i).1 (e i).2) (Ico (e j).1 (e j).2)) →
      (∀ i, a ≤ scale n * width (e i)) →
      (poissonSample (densLaw f) n).real
        (draw n '' {X | ε ≤ |∑ i, sampleGap f X (e i)|}) ≤
        (2+4*(1/a)) * exp (-(c * scale n)) := by
  have : IsProbabilityMeasure (densLaw f) := by rw [← h.law_ext]; exact h.dens.prob
  obtain ⟨F,hF⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image h.dens.cont.continuousOn
  let M := max 1 F
  have hm : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hcap (x) (hx : x ∈ Icc (0:ℝ) 1) : ext f x ≤ M :=
    (hF ⟨x,hx,rfl⟩).trans (le_max_right _ _)
  obtain ⟨c,L,hc,hbound⟩ := disjoint_square_exp (show 0 < 1/a by positivity) hm he
  refine ⟨c,hc,?_⟩
  filter_upwards [scale_limit.eventually (eventually_ge_atTop L),
    scale_limit.eventually (eventually_ge_atTop (1/(M*a))),eventually_gt_atTop 0]
    with n hL hT hn
  intro ι _ e hp hd hw
  let S (i : ι) := Ico (e i).1 (e i).2
  let b (i : ι) := (n:ℝ) * width (e i)
  have ht := scale_pos hn
  have hnum : (Fintype.card ι:ℝ) ≤ 1/a * scale n := by
    have hvol : ∑ i, width (e i) ≤ 1 := by
      have hsub : (⋃ i, S i) ⊆ Ico (0:ℝ) 1 :=
        iUnion_subset fun i => Ico_subset_Ico (hp i).1 (hp i).2.2
      have hv := measureReal_mono (μ := volume) hsub
      rw [measureReal_iUnion_fintype (f := S) hd (fun _ => measurableSet_Ico)
        (fun i => by unfold S; finiteness),volume_real_Ico] at hv
      have hv' (i) : volume.real (S i) = width (e i) := by
        unfold S; rw [volume_real_Ico,max_eq_left (sub_nonneg.mpr (hp i).2.1.le)]; rfl
      simpa only [hv',sub_zero,max_eq_left zero_le_one] using hv
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hw i)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at hs
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    exact hs.trans (mul_le_mul_of_nonneg_left hvol ht.le |>.trans_eq (mul_comm _ _))
  have hmass (i) : n * (densLaw f).real (S i) ≤ M * b i := by
    obtain ⟨hl,hr,hu⟩ := hp i
    unfold S; rw [← h.law_ext,densLaw_Ico h.dens hl hr.le hu]
    unfold b width
    rw [mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (AlmostSure.prim_le h.dens hcap hl hr.le hu) (by positivity)
  have hexp (i) : scale n ≤ M*b i := by
    have h1 := (div_le_iff₀ (mul_pos hm ha)).mp hT
    unfold b
    rw [← scale_cube]
    linarith only [mul_le_mul_of_nonneg_right h1 ht.le,
      mul_le_mul_of_nonneg_left (hw i) (show 0 ≤ M*scale n^2 by positivity)]
  refine (measureReal_mono ?_).trans
    (hbound (scale n) hL n S b hnum (fun _ => measurableSet_Ico) hd hmass hexp)
  rintro _ ⟨X,hX,rfl⟩
  have heq (i) : squareCount (densLaw f) n (S i) (b i) (draw n X) -
      n * (densLaw f).real (S i) / b i = scale n * sampleGap f X (e i) := by
    rw [← (squareCount_mean (μ := densLaw f) (show MeasurableSet (S i) from measurableSet_Ico) n (b i)).2]
    exact (sampleGap_centered h hn X (hp i).1 (hp i).2.1 (hp i).2.2).symm
  simp only [mem_ofPred_eq,heq,← Finset.mul_sum,abs_mul,abs_of_pos ht]
  rw [mul_comm ε]
  exact mul_le_mul_of_nonneg_left hX ht.le


/-- A fixed disjoint family in the original iid experiment. The prefactor
comes from conditioning on the exact total number of observations. -/
theorem fixed_family_iid {f : ℝ → ℝ} (h : H1Density f) {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {ι : Type*} [Fintype ι] (e : ι → ℝ × ℝ),
      (∀ i, 0 ≤ (e i).1 ∧ (e i).1 < (e i).2 ∧ (e i).2 ≤ 1) →
      Pairwise (fun i j => Disjoint (Ico (e i).1 (e i).2) (Ico (e j).1 (e j).2)) →
      (∀ i, a ≤ scale n * width (e i)) →
      (sampleLaw f n).real {X | ε ≤ |∑ i, sampleGap f X (e i)|} ≤
        A * √n * exp (-(c * scale n)) := by
  have : IsProbabilityMeasure (densLaw f) := by rw [← h.law_ext]; exact h.dens.prob
  obtain ⟨C,hC,hcond⟩ := condition_outer
  have hc : 0 < C := by linarith
  obtain ⟨c,hc',hh⟩ := fixed_family_exp h ha he
  refine ⟨C * (2+4*(1/a)),c,by positivity,hc',?_⟩
  filter_upwards [hh,eventually_gt_atTop 0] with n hb hn
  intro ι _ e hp hd hw
  let E := {X : Fin n → ℝ | ε ≤ |∑ i, sampleGap f X (e i)|}
  calc
    _ ≤ (sampleLaw f n).real (draw n ⁻¹' (draw n '' E)) :=
      measureReal_mono (subset_preimage_image _ _)
    _ ≤ _ := hcond (densLaw f) n hn (draw n '' E)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb e hp hd hw) (by positivity : 0 ≤ C * √n)
    _ = _ := by ring

end OracleCount.PseudoRegular
