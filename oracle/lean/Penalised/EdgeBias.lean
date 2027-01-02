module
public import Penalised.GlueExpected
import Mathlib.Tactic

/-! Local integral identities and the fine-partition Sobolev bound between two cuts. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {a b w : ℝ} {C : Bins} {f g : ℝ → ℝ} {n : ℕ}

theorem sum_children_interval (hc : FreePartition C) (hcuts : HasCuts {a,b} C)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {F : ℝ → ℝ}
    (hF : IntervalIntegrable F volume a b) :
    (∑ e ∈ children C (a,b), ∫ x in e.1..e.2, F x) = ∫ x in a..b, F x := by
  have hu : (⋃ e ∈ children C (a,b), Ico e.1 e.2) = Ico a b := by
    apply Subset.antisymm
    · refine iUnion₂_subset fun e he => ?_
      obtain ⟨_,hl,hr⟩ := Finset.mem_filter.mp he
      exact Ico_subset_Ico hl hr
    intro t ht
    obtain ⟨e,he,he'⟩ := hc.covers t (Ico_subset_Ico ha hb ht)
    refine mem_iUnion₂.mpr ⟨e, Finset.mem_filter.mpr ⟨he,?_,?_⟩,he'⟩
    · exact (hcuts a (by simp) e he).resolve_left (ht.1.trans_lt he'.2).not_ge
    · exact (hcuts b (by simp) e he).resolve_right (he'.1.trans_lt ht.2).not_ge
  have hdis : Set.PairwiseDisjoint (↑(children C (a,b)) : Set (ℝ × ℝ))
      (fun e => Ico e.1 e.2) :=
    fun _ he _ hd hne => hc.disjoint (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp hd).1 hne
  have hint (e) (he : e ∈ children C (a,b)) : IntegrableOn F (Ico e.1 e.2) volume := by
    obtain ⟨_,hl,hr⟩ := Finset.mem_filter.mp he
    rw [integrableOn_congr_set_ae Ico_ae_eq_Ioc]
    exact hF.1.mono_set (Ioc_subset_Ioc hl hr)
  rw [intervalIntegral.integral_of_le hab, ← integral_Ico_eq_integral_Ioc, ← hu,
    integral_biUnion_finset _ (fun _ _ => measurableSet_Ico) hdis hint]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [intervalIntegral.integral_of_le (hc.proper e (Finset.mem_filter.mp he).1).2.1.le,
    integral_Ico_eq_integral_Ioc]

theorem sum_children_loss (hc : FreePartition C) (hcuts : HasCuts {a,b} C)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hf : H1Density f) (X : Fin n → ℝ) :
    (∑ e ∈ children C (a,b), binLossOf f X e.1 e.2) =
      ∫ x in a..b, (f x - histogram X C x)^2 := by
  have hs : uIcc a b ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha hb
  rw [← sum_children_interval hc hcuts ha hab hb ((Local.glue_patch_int hf hc X).mono_set hs)]
  refine Finset.sum_congr rfl fun e he => ?_
  have hem := (Finset.mem_filter.mp he).1
  have hl := (hc.proper e hem).2.1.le
  rw [binLossOf,intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le hl,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico fun t ht => by rw [hc.histogram_eq X hem ht]

theorem fine_risk_children (hf : Dens f g) (hc : Valid w C) (hcuts : HasCuts {a,b} C)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hw : 0 < w)
    (hsmall : ∀ e ∈ C, e.2-e.1 ≤ 2*w) (X : Fin n → ℝ) :
    (∑ e ∈ children C (a,b), binLossOf f X e.1 e.2) ≤
      (2*w)^2 * (∫ x in a..b, g x ^ 2) +
        ∑ e ∈ children C (a,b), massErr f X e.1 e.2 ^ 2 / (e.2-e.1) := by
  rw [← sum_children_interval hc.1 hcuts ha hab hb (hf.sq a b), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  have hem := (Finset.mem_filter.mp he).1
  have hl := (hc.1.proper e hem).2.1
  refine (hf.loss_le (X := X) hl).trans (add_le_add_left ?_ _)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw.le.trans (hc.2 _ hem))
      (hsmall _ hem) 2)
    (intervalIntegral.integral_nonneg_of_forall hl.le fun _ => sq_nonneg _)

end OracleCount.Penalised
