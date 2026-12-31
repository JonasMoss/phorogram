module
public import WidthPower.Gain
import Mathlib.Tactic

/-! The weighted gain as an integral over a union of selected parents. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology MeasureTheory Penalised

variable {n : ℕ} {X : Fin n → ℝ} {B C : Bins} {a p w Δ W θ : ℝ} {q : ℝ × ℝ → Prop}

/-- The union of the bins of B with property q. -/
def zone (B : Bins) (q : ℝ × ℝ → Prop) : Set ℝ := {x | ∃ b ∈ B, q b ∧ x ∈ Ico b.1 b.2}

theorem zone_eq (B : Bins) (q : ℝ × ℝ → Prop) [DecidablePred q] :
    zone B q = ⋃ b ∈ B.filter q, Ico b.1 b.2 := by
  ext x
  simp only [zone,mem_ofPred_eq,mem_iUnion,Finset.mem_filter,exists_prop,and_assoc]

theorem zone_meas (B : Bins) (q : ℝ × ℝ → Prop) : MeasurableSet (zone B q) := by
  classical
  rw [zone_eq]
  exact Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico

theorem zone_sub (hB : FreePartition B) : zone B q ⊆ Ico 0 1 := by
  rintro x ⟨b,hb,-,hx⟩
  obtain ⟨h1,-,h2⟩ := hB.proper b hb
  exact ⟨h1.trans hx.1,hx.2.trans_le h2⟩

theorem zone_measure (hB : FreePartition B) : volume.real (zone B q) ≤ 1 := by
  refine (measureReal_mono (zone_sub hB) (by simp)).trans ?_
  simp

/-- Integrals over a union of parents, summed over the children. -/
theorem step_zone (hB : FreePartition B) (hC : FreePartition C) (hr : Refines C B)
    [DecidablePred q] {G : ℝ → ℝ} {c : ℝ × ℝ → ℝ}
    (h : ∀ e ∈ C, ∀ x ∈ Ico e.1 e.2, G x = c e) :
    IntegrableOn G (zone B q) ∧
    ∫ x in zone B q, G x = ∑ b ∈ B.filter q, ∑ e ∈ children C b, (e.2-e.1)*c e := by
  have hi (e) (he : e ∈ C) : IntegrableOn G (Ico e.1 e.2) :=
    (integrableOn_const (μ := volume) (C := c e) (by simp)).congr_fun
      (fun x hx => (h e he x hx).symm) measurableSet_Ico
  have hb (b) (hm : b ∈ B) : IntegrableOn G (Ico b.1 b.2) ∧
      ∫ x in Ico b.1 b.2, G x = ∑ e ∈ children C b, (e.2-e.1)*c e := by
    rw [← hr.children_union hB hC hm]
    have hd : (↑(children C b) : Set (ℝ × ℝ)).PairwiseDisjoint fun e => Ico e.1 e.2 :=
      hC.disjoint.subset (by exact_mod_cast Finset.filter_subset _ _)
    have hi' : ∀ e ∈ children C b, IntegrableOn G (Ico e.1 e.2) :=
      fun e he => hi e (Finset.mem_filter.mp he).1
    refine ⟨integrableOn_finset_iUnion.mpr hi',?_⟩
    rw [integral_biUnion_finset _ (fun _ _ => measurableSet_Ico) hd hi']
    refine Finset.sum_congr rfl fun e he => ?_
    have hec := (Finset.mem_filter.mp he).1
    rw [setIntegral_congr_fun measurableSet_Ico (fun x hx => h e hec x hx),setIntegral_const]
    simp [(hC.proper e hec).2.1.le]
  have hd : (↑(B.filter q) : Set (ℝ × ℝ)).PairwiseDisjoint fun e => Ico e.1 e.2 :=
    hB.disjoint.subset (by exact_mod_cast Finset.filter_subset _ _)
  have hi' : ∀ b ∈ B.filter q, IntegrableOn G (Ico b.1 b.2) :=
    fun b hm => (hb b (Finset.mem_filter.mp hm).1).1
  rw [zone_eq]
  refine ⟨integrableOn_finset_iUnion.mpr hi',?_⟩
  rw [integral_biUnion_finset _ (fun _ _ => measurableSet_Ico) hd hi']
  exact Finset.sum_congr rfl fun b hm => (hb b (Finset.mem_filter.mp hm).1).2

theorem zone_true (hB : FreePartition B) : zone B (fun _ => True) = Ico 0 1 := by
  refine (zone_sub hB).antisymm fun x hx => ?_
  obtain ⟨e,he,h⟩ := hB.covers x hx
  exact ⟨e,he,trivial,h⟩

theorem step_int (hC : FreePartition C) {G : ℝ → ℝ} {c : ℝ × ℝ → ℝ}
    (h : ∀ e ∈ C, ∀ x ∈ Ico e.1 e.2, G x = c e) : IntegrableOn G (Ico 0 1) := by
  classical
  have hr : Refines C C := fun e he => ⟨e,he,le_rfl,le_rfl⟩
  rw [← zone_true hC]
  exact (step_zone hC hC hr h).1

/-- Values of the two histograms on one child. -/
theorem child_values (hB : FreePartition B) (hC : FreePartition C) (hr : Refines C B)
    (X : Fin n → ℝ) {e : ℝ × ℝ} (he : e ∈ C) : ∃ b ∈ B, e ∈ children C b ∧
      ∀ x ∈ Ico e.1 e.2, histogram X C x = sampleHeight X e.1 e.2 ∧
        histogram X B x = sampleHeight X b.1 b.2 := by
  obtain ⟨b,hb,h1,h2⟩ := hr e he
  exact ⟨b,hb,Finset.mem_filter.mpr ⟨he,h1,h2⟩,fun x hx => ⟨hC.histogram_eq X he hx,
    hB.histogram_eq X hb ⟨h1.trans hx.1,hx.2.trans_le h2⟩⟩⟩

theorem pair_int (hB : FreePartition B) (hC : FreePartition C) (hr : Refines C B)
    (X : Fin n → ℝ) (F : ℝ → ℝ → ℝ) :
    IntegrableOn (fun x => F (histogram X C x) (histogram X B x)) (Ico 0 1) := by
  refine step_int hC (c := fun e => F (histogram X C e.1) (histogram X B e.1)) ?_
  intro e he x hx
  obtain ⟨b,-,-,h⟩ := child_values hB hC hr X he
  have hl := (hC.proper e he).2.1
  simp only [(h x hx).1,(h x hx).2,(h e.1 ⟨le_rfl,hl⟩).1,(h e.1 ⟨le_rfl,hl⟩).2]

/-- The weighted gain inequality after a pointwise comparison. Q collects squared
differences, R the price. -/
theorem gain_master (hn : 0 < n) (hp : 0 ≤ p) (hw : 0 < w)
    (hB : NearMax w Δ (Extreme.Fast.criterion a p X) B)
    (hC : Valid w C) (hr : Refines C B) (hW : 0 ≤ W) (Q R : ℝ → ℝ → ℝ) (ω : ℝ → ℝ)
    (hω : ∀ b ∈ B, q b → 0 ≤ ω (sampleHeight X b.1 b.2) ∧ ω (sampleHeight X b.1 b.2) ≤ W)
    (h : ∀ b ∈ B, q b → ∀ e ∈ children C b,
      let u := sampleHeight X e.1 e.2
      let g := sampleHeight X b.1 b.2
      Q u g - p/(n*w)*R u g ≤ ω g*(dev a u g - p/(n*w)*u^a)) :
    ∫ x in zone B q, Q (histogram X C x) (histogram X B x) ≤
      p/(n*w)*(∫ x in zone B q, R (histogram X C x) (histogram X B x)) + W*Δ/n := by
  classical
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hg := gain_weighted hp hw hB hC hr
    (fun b => if q b then ω (sampleHeight X b.1 b.2) else 0) hW (fun b hb => by
      split_ifs with hq
      · exact hω b hb hq
      · exact ⟨le_rfl,hW⟩)
  have hval (F : ℝ → ℝ → ℝ) : ∫ x in zone B q, F (histogram X C x) (histogram X B x) =
      ∑ b ∈ B.filter q, ∑ e ∈ children C b, (e.2-e.1)*
        F (sampleHeight X e.1 e.2) (sampleHeight X b.1 b.2) := by
    rw [(step_zone hB.valid.1 hC.1 hr (c := fun e => F (histogram X C e.1) (histogram X B e.1))
      (fun e he x hx => by
        obtain ⟨b,-,-,h⟩ := child_values hB.valid.1 hC.1 hr X he
        have hl := (hC.1.proper e he).2.1
        simp only [(h x hx).1,(h x hx).2,(h e.1 ⟨le_rfl,hl⟩).1,(h e.1 ⟨le_rfl,hl⟩).2])).2]
    refine Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun e he => ?_
    obtain ⟨hec,h1,h2⟩ := Finset.mem_filter.mp he
    have hl := (hC.1.proper e hec).2.1
    rw [hC.1.histogram_eq X hec ⟨le_rfl,hl⟩,
      hB.valid.1.histogram_eq X (Finset.mem_filter.mp hb).1 ⟨h1,hl.trans_le h2⟩]
  rw [hval,hval]
  have hs : ∑ b ∈ B.filter q, ∑ e ∈ children C b, ((e.2-e.1)*
      Q (sampleHeight X e.1 e.2) (sampleHeight X b.1 b.2) - p/(n*w)*((e.2-e.1)*
      R (sampleHeight X e.1 e.2) (sampleHeight X b.1 b.2))) ≤ W*Δ/n := by
    rw [le_div_iff₀ hn']
    refine le_trans ?_ hg
    simp only [ite_mul,zero_mul]
    rw [← Finset.sum_filter,Finset.sum_mul]
    refine Finset.sum_le_sum fun b hb => ?_
    obtain ⟨hbB,hq⟩ := Finset.mem_filter.mp hb
    unfold netGain
    rw [Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have hl := (hC.1.proper e (Finset.mem_filter.mp he).1).2.1
    have := mul_le_mul_of_nonneg_left (h b hbB hq e he)
      (mul_nonneg (sub_nonneg.mpr hl.le) hn'.le)
    refine le_of_eq_of_le ?_ (this.trans_eq ?_)
    · ring
    · field_simp
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at hs
  linarith

end OracleCount.WidthPower
