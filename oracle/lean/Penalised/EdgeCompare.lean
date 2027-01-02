module
public import Penalised.GlueExpected
import Mathlib.Tactic

/-! Local penalised comparison on a union of complete bins. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {n : ℕ} {a b w δ p : ℝ} {X : Fin n → ℝ} {D C : Bins} {f : ℝ → ℝ}

private theorem inside_of_overlap (hz : HasCuts {a,b} D) {e} (he : e ∈ D)
    (ha : a < e.2) (hb : e.1 < b) : a ≤ e.1 ∧ e.2 ≤ b :=
  ⟨(hz a (by simp) e he).resolve_left ha.not_ge, (hz b (by simp) e he).resolve_right hb.not_ge⟩

private theorem edge_competitor (hd : Valid w D) (hz : HasCuts {a,b} D)
    (hc : Valid w C) (hr : Refines C D) :
    ∃ A, Valid w A ∧ ∀ F : ℝ × ℝ → ℝ, (∑ e ∈ A, F e) =
      (∑ e ∈ D, F e) - (∑ e ∈ children D (a,b), F e) + ∑ e ∈ children C (a,b), F e := by
  let R := D \ children D (a,b)
  have hR : R ⊆ D := Finset.sdiff_subset
  have hC : children C (a,b) ⊆ C := Finset.filter_subset _ _
  have hcross : ∀ e ∈ R, ∀ d ∈ children C (a,b), e.2 ≤ d.1 ∨ d.2 ≤ e.1 := by
    intro e he d hdm
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hdm
    by_contra! h
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr
      ⟨hR he, inside_of_overlap hz (hR he) (h₁.trans_lt h.1) (h.2.trans_le h₂)⟩)
  have hdis : Disjoint R (children C (a,b)) := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hf
    exact (hd.1.proper e (hR he)).2.1.not_ge ((hcross e he e hf).elim id id)
  refine ⟨R ∪ children C (a,b), ⟨⟨?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩,?_⟩,?_⟩
  · intro e he
    exact (Finset.mem_union.mp he).elim (fun h => hd.1.proper e (hR h))
      (fun h => hc.1.proper e (hC h))
  · intro e he d hdm
    rcases Finset.mem_union.mp he with he|he <;>
      rcases Finset.mem_union.mp hdm with hdm|hdm
    · exact hd.1.sep e (hR he) d (hR hdm)
    · exact Or.inr (hcross e he d hdm)
    · exact Or.inr (hcross d hdm e he).symm
    · exact hc.1.sep e (hC he) d (hC hdm)
  · intro t ht
    by_cases h : t ∈ Ico a b
    · obtain ⟨e,he,hte⟩ := hc.1.covers t ht
      obtain ⟨d,hm,hl,hu⟩ := hr e he
      have hf := inside_of_overlap hz hm ((h.1.trans_lt hte.2).trans_le hu)
        (hl.trans_lt (hte.1.trans_lt h.2))
      exact ⟨e,Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨he,hf.1.trans hl,hu.trans hf.2⟩),hte⟩
    obtain ⟨e,he,hte⟩ := hd.1.covers t ht
    refine ⟨e,Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he,?_⟩),hte⟩
    intro hi
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hi
    exact h ⟨h₁.trans hte.1,hte.2.trans_le h₂⟩
  · intro e he
    exact (Finset.mem_union.mp he).elim (fun h => hd.2 e (hR h)) (fun h => hc.2 e (hC h))
  · intro F
    have hI : children D (a,b) ⊆ D := Finset.filter_subset _ _
    rw [Finset.sum_union hdis, Finset.sum_sdiff_eq_sub hI]

private theorem edge_children (hd : FreePartition D) (hz : HasCuts {a,b} D)
    (hc : FreePartition C) (hr : Refines C D) (F : ℝ × ℝ → ℝ) :
    (∑ d ∈ children D (a,b), ∑ e ∈ children C d, F e) = ∑ e ∈ children C (a,b), F e := by
  let P := fun e : ℝ × ℝ => a ≤ e.1 ∧ e.2 ≤ b
  unfold children
  rw [Finset.sum_filter,Finset.sum_filter,← hr.sum_children hd hc
    (fun e => if P e then F e else 0)]
  refine Finset.sum_congr rfl fun d hd' => ?_
  split
  · next h =>
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨_,hl,hu⟩ := Finset.mem_filter.mp he
      exact (ite_eq_left (show P e from ⟨h.1.trans hl,hu.trans h.2⟩)).symm
  · next h =>
      symm
      refine Finset.sum_eq_zero fun e he => ite_eq_right ?_
      intro he'
      obtain ⟨hem,hl,hu⟩ := Finset.mem_filter.mp he
      have hlt := (hc.proper e hem).2.1
      exact h (inside_of_overlap hz hd' (he'.1.trans_lt (hlt.trans_le hu))
        (hl.trans_lt (hlt.trans_le he'.2)))

private theorem edge_mass (hc : FreePartition C) (X : Fin n → ℝ) :
    (∑ e ∈ children C (a,b), sampleMass X e.1 e.2) ≤ sampleMass X a b := by
  unfold sampleMass
  rw [← Finset.sum_div, Finset.sum_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : ∃ e ∈ children C (a,b), X i ∈ Ico e.1 e.2
  · obtain ⟨e,he,hx⟩ := h
    obtain ⟨hem,hl,hu⟩ := Finset.mem_filter.mp he
    rw [Finset.sum_eq_single_of_mem e he,ite_eq_left (show e.1 ≤ X i ∧ X i < e.2 from hx),
      ite_eq_left (show a ≤ X i ∧ X i < b from ⟨hl.trans hx.1,hx.2.trans_le hu⟩)]
    intro d hd hne
    exact ite_eq_right (fun hdx => Set.disjoint_left.mp (hc.disjoint
      (Finset.mem_filter.mp hd).1 hem hne) hdx hx)
  · have ht : (∑ e ∈ children C (a,b), if e.1 ≤ X i ∧ X i < e.2 then (1:ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun e he => ite_eq_right (fun hxe => h ⟨e,he,hxe⟩)
    rw [ht]
    split <;> norm_num

private theorem edge_weight (hc : Valid w C) (hw : 0 < w) (X : Fin n → ℝ) :
    0 ≤ weight X (children C (a,b)) ∧ weight X (children C (a,b)) ≤ sampleMass X a b / w := by
  have hh (e : ℝ × ℝ) (he : e ∈ children C (a,b)) : 0 ≤ sampleHeight X e.1 e.2 :=
    div_nonneg (mass_bounds X _ _).1 (hw.le.trans (hc.2 _ (Finset.mem_filter.mp he).1))
  constructor
  · exact Finset.sum_nonneg fun e he =>
      mul_nonneg (hh e he) (sub_nonneg.mpr (mass_bounds X _ _).2)
  · refine le_trans ?_ (div_le_div_of_nonneg_right (edge_mass hc.1 X) hw.le)
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun e he => ?_
    exact (mul_le_of_le_one_right (hh e he) (sub_le_self _ (mass_bounds X _ _).1)).trans
      (div_le_div_of_nonneg_left (mass_bounds X _ _).1 hw (hc.2 _ (Finset.mem_filter.mp he).1))

private theorem edge_risk (hd : FreePartition D) (hz : HasCuts {a,b} D)
    (hc : FreePartition C) (hr : Refines C D) (hf : Continuous f) (X : Fin n → ℝ) :
    ise f X (children D (a,b)) ≤ 2 * ise f X (children C (a,b)) +
      2 * (energy X (children C (a,b)) - energy X (children D (a,b))) := by
  unfold ise energy
  rw [← edge_children hd hz hc hr (fun e => ∫ x in e.1..e.2, (f x - sampleHeight X e.1 e.2)^2),
      ← edge_children hd hz hc hr (fun e => (e.2-e.1)*sampleHeight X e.1 e.2 ^ 2),
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b hm' => ?_
  have hm := (Finset.mem_filter.mp hm').1
  rw [← child_gain hr hd hc hm,
    ← hr.sum_integral hd hc hm (F := fun x => (f x - sampleHeight X b.1 b.2)^2) (by apply Continuous.intervalIntegrable; fun_prop),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  have hl := (hc.proper e (Finset.mem_filter.mp he).1).2.1
  let u := sampleHeight X e.1 e.2
  let v := sampleHeight X b.1 b.2
  calc
    _ ≤ ∫ x in e.1..e.2, 2 * (f x - u)^2 + 2 * (u - v)^2 := by
      apply intervalIntegral.integral_mono_on hl.le
        (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)
      intro x _
      change (f x - v)^2 ≤ _
      nlinarith [sq_nonneg (f x - 2*u + v)]
    _ = _ := by
      rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
          intervalIntegrable_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul]
      dsimp [u,v]
      ring

theorem edge_comparison (_ha : 0 ≤ a) (_hab : a < b) (_hb : b ≤ 1)
    (h : NearMax w δ (lsScore X p) D) (hz : HasCuts {a,b} D) (hw : 0 < w)
    (hp : 0 ≤ p) (hn : 0 < n) (hf : Continuous f) (hc : Valid w C) (hr : Refines C D) :
    (∑ e ∈ children D (a,b), binLossOf f X e.1 e.2) ≤
      2 * (∑ e ∈ children C (a,b), binLossOf f X e.1 e.2) +
      2 * ((p * sampleMass X a b / w + δ) / n) := by
  apply (edge_risk h.valid.1 hz hc.1 hr hf X).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)), mul_div_assoc]
  obtain ⟨A,hA,hs⟩ := edge_competitor h.valid hz hc hr
  have hb := h.bound A hA
  have he : energy X A = energy X D - energy X (children D (a,b)) +
      energy X (children C (a,b)) := hs (fun e => (e.2-e.1)*sampleHeight X e.1 e.2 ^ 2)
  have ht : weight X A = weight X D - weight X (children D (a,b)) +
      weight X (children C (a,b)) :=
    hs (fun e => sampleHeight X e.1 e.2 * (1 - sampleMass X e.1 e.2))
  unfold lsScore at hb
  rw [he,ht] at hb
  linarith only [hb, mul_le_mul_of_nonneg_left (edge_weight (a:=a) (b:=b) hc hw X).2 hp,
    mul_nonneg hp (edge_weight (a:=a) (b:=b) h.valid hw X).1]

end OracleCount.Penalised
