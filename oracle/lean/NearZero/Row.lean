module
public import NearZero.Front
public import NearZero.Power
public import WidthPower.Mean
import Mathlib.Tactic

/-! One sample size: with chance one half the bins before r can be merged for half a unit of score. -/
noncomputable section
@[expose] public section
namespace OracleCount.NearZero
open Set MeasureTheory Penalised Real
open Penalised.Extreme.Fast (criterion)
open scoped Classical

variable {n m : ℕ} {w r α p : ℝ}

theorem loss_integrable {f : ℝ → ℝ} (hf : H1Density f) (hw : 0 < w) {fit : (Fin n → ℝ) → Bins}
    (hc : Coded fit) (hv : ∀ X, Valid w (fit X)) :
    Integrable (fun X => histLoss f X (fit X)) (iidLaw (densLaw f) n) := by
  have := hf.prob
  obtain ⟨U,hU,hUb⟩ := WidthPower.dens_top hf
  have hm : Measurable fun X => histLoss f X (fit X) := by
    have h1 := Extreme.Fast.coded_realized_measurable hc 1 (ext f)
    simp_rw [fun X => Extreme.Fast.realized_one hf.dens.cont (hv X).1 X,← histLoss_ext] at h1
    exact h1
  refine Integrable.of_bound hm.aestronglyMeasurable ((1/w+U)^2) (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (histLoss_nonneg _ _ _)]
  exact WidthPower.loss_cap hf hw hUb (hv X) X

/-- With high probability all cells before r have the expected order. -/
theorem cells_ok (hn : 0 < n) (hw : 0 < w) (hwr : w ≤ r) (hr : 2*r ≤ 1) :
    (iidLaw (densLaw (powDens m)) n).real {X | ∃ k : ℕ, (k:ℝ)*w < r ∧
      w*(2*powDens m (2*r)) < sampleMass X (k*w) ((k+1:ℕ)*w)} ≤
        2*r/(n*w^2*powDens m (2*r)) := by
  have hf := powDens_h1 m
  have hr0 : 0 < r := hw.trans_le hwr
  have hF : 0 < powDens m (2*r) := by unfold powDens; positivity
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have := hf.prob
  have hsub : {X : Fin n → ℝ | ∃ k : ℕ, (k:ℝ)*w < r ∧
      w*(2*powDens m (2*r)) < sampleMass X (k*w) ((k+1:ℕ)*w)} ⊆
      ⋃ k ∈ Finset.range ⌈r/w⌉₊, {X | 2*(w*powDens m (2*r)) < sampleMass X (k*w) ((k+1:ℕ)*w)} := by
    rintro X ⟨k,hk,h⟩
    simp only [mem_iUnion,Finset.mem_range,exists_prop]
    refine ⟨k,Nat.lt_ceil.mpr ((lt_div_iff₀ hw).mpr hk),?_⟩
    change _ < _
    linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (1/(n*(w*powDens m (2*r)))) fun k hk => ?_).trans ?_
  · have h1 := (lt_div_iff₀ hw).mp (Nat.lt_ceil.mp (Finset.mem_range.mp hk))
    have h2 : ((k+1:ℕ):ℝ)*w = k*w+w := by push_cast; ring
    have h3 : (k:ℝ)*w ≤ (k+1:ℕ)*w := by linarith
    have h4 : (0:ℝ) ≤ k*w := by positivity
    rw [← hf.law_ext]
    refine mass_tail hf.dens hn (by positivity) h4 h3 (by linarith) ?_
    refine (pow_mass (b := 2*r) h4 h3 (by linarith) (by linarith)).trans_eq ?_
    rw [h2]; ring
  · rw [Finset.card_range,nsmul_eq_mul]
    have h1 : (⌈r/w⌉₊:ℝ) ≤ 2*r/w := by
      have := Nat.ceil_lt_add_one (div_nonneg hr0.le hw.le)
      have h2 : 1 ≤ r/w := (one_le_div hw).mpr hwr
      rw [mul_div_assoc]; linarith
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
    field_simp

theorem row (hn : 0 < n) (hm : m ≠ 0) (hα : 1 ≤ α) (hp : 0 ≤ p) (hw : 0 < w) (hwr : w ≤ r) (hr : 2*r ≤ 1)
    (h1 : n*(r*(6*powDens m (2*r))^(1+α))+p*(6*powDens m (2*r))^α ≤ 1/2)
    (h2 : 2*r/(n*w^2*powDens m (2*r)) ≤ 1/2) :
    ∃ fit : (Fin n → ℝ) → Bins, Coded fit ∧ (∀ X, NearMax w 1 (criterion α p X) (fit X)) ∧
      r/8*((r/4)^m/2)^2/2 ≤ mise (powDens m) fit := by
  have hf := powDens_h1 m
  have hr0 : 0 < r := hw.trans_le hwr
  have hr1 : r ∈ Ioo (0:ℝ) 1 := ⟨hr0,by linarith⟩
  have hF : 0 < powDens m (2*r) := by unfold powDens; positivity
  have := hf.prob
  obtain ⟨base,hc,hb⟩ := Extreme.Fast.exists_power_fit (α := α) n (by linarith) hw (by linarith) hp
    (show (0:ℝ) < 1/2 by norm_num)
  let T := fun (X : Fin n → ℝ) B => criterion α p X B-1/2 ≤ criterion α p X (mergeFront B r)
  have hT (B) : MeasurableSet {X | T X B} := measurableSet_le
    ((Extreme.Fast.criterion_measurable (by linarith) p n B).sub_const _)
    (Extreme.Fast.criterion_measurable (by linarith) p n _)
  let fit := fun X => if T X (base X) then mergeFront (base X) r else base X
  have hfit : Coded fit := coded_select hc T hT fun B => mergeFront B r
  have hmax (X) : NearMax w 1 (criterion α p X) (fit X) := by
    unfold fit
    split_ifs with h
    · convert criterion_near (hb X) (mergeFront_valid (hb X).valid hw ⟨hr1.1.le,hr1.2⟩) h using 1
      norm_num
    · exact ⟨(hb X).valid,fun C hC => ((hb X).bound C hC).trans (by linarith)⟩
  refine ⟨fit,hfit,hmax,?_⟩
  let S := {X : Fin n → ℝ | ∃ k : ℕ, (k:ℝ)*w < r ∧
      w*(2*powDens m (2*r)) < sampleMass X (k*w) ((k+1:ℕ)*w)}
  have hS : MeasurableSet S := by
    have e : S = ⋃ k : ℕ, {X | (k:ℝ)*w < r ∧
      w*(2*powDens m (2*r)) < sampleMass X (k*w) ((k+1:ℕ)*w)} := by ext X; simp [S]
    rw [e]
    exact MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter
      (measurableSet_lt measurable_const (measurable_sampleMass n _ _))
  have hPS : (iidLaw (densLaw (powDens m)) n).real S ≤ 1/2 := (cells_ok hn hw hwr hr).trans h2
  have hgood (X) (hX : X ∈ Sᶜ) : r/8*((r/4)^m/2)^2 ≤ histLoss (powDens m) X (fit X) := by
    have hcap (l s : ℝ) (hl : 0 ≤ l) (hs : w ≤ s-l) (hsr : s ≤ r) :
        sampleHeight X l s ≤ 6*powDens m (2*r) := by
      refine (height_cap (T := 2*powDens m (2*r)) hw hl hs fun k hk => ?_).trans_eq (by ring)
      by_contra! h
      exact hX ⟨k,hk.trans_le hsr,h⟩
    have h3 : T X (base X) := by
      have := mergeFront_score (X := X) hα hp (hb X).valid hw ⟨hr1.1.le,hr1.2⟩ (by positivity) hcap
      unfold T; linarith
    unfold fit
    rw [ite_eq_left h3]
    obtain ⟨e,he,u,hu,h4,h5,-⟩ := mergeFront_bin (hb X).valid hr1
    exact fit_loss hm (mergeFront_valid (hb X).valid hw ⟨hr1.1.le,hr1.2⟩).1 he hr0 hu h4 h5
  have hi := loss_integrable hf hw hfit fun X => (hmax X).valid
  have h5 := setIntegral_mono_on (μ := iidLaw (densLaw (powDens m)) n)
    (integrableOn_const (C := r/8*((r/4)^m/2)^2)) hi.integrableOn hS.compl hgood
  rw [setIntegral_const,smul_eq_mul,probReal_compl_eq_one_sub hS] at h5
  have h6 := setIntegral_le_integral (s := Sᶜ) hi (ae_of_all _ fun X => histLoss_nonneg _ _ _)
  have h7 : 0 ≤ r/8*((r/4)^m/2)^2 := by positivity
  unfold mise
  nlinarith

end OracleCount.NearZero
