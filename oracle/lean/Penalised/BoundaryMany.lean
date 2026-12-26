module
public import Penalised.BoundaryFamily
public import Penalised.BoundaryCost
public import Penalised.BoundaryRepair
public import Penalised.BoundaryWeight
import Mathlib.Tactic

/-! Disjoint repair windows make the squared distances additive. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

variable {w M z : ℝ} {n : ℕ} {X : Fin n → ℝ} {B C D : Bins} {Z : Finset ℝ}

def fitDistSq (X : Fin n → ℝ) (B C : Bins) :=
  ∫ t in (0:ℝ)..1, (histogram X B t - histogram X C t)^2

theorem fitDistSq_add (h : ChangedOnly w Z B C) (g : ChangedOnly w {z} C D)
    (hs : ∀ y ∈ Z, 6*w ≤ |z-y|) (hb : FreePartition B)
    (hc : FreePartition C) (hd : FreePartition D) (X : Fin n → ℝ) :
    fitDistSq X B D = fitDistSq X B C + fitDistSq X C D := by
  unfold fitDistSq
  rw [← intervalIntegral.integral_add (boundary_dist_int hb hc X) (boundary_dist_int hc hd X),
    intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Ico_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico fun _ hx => h.add_sq g hs hb hc hd X hx

theorem fitDistSq_tri (hb : FreePartition B) (hc : FreePartition C) (hd : FreePartition D)
    (X : Fin n → ℝ) : fitDistSq X D B ≤ 2*fitDistSq X C D + 2*fitDistSq X C B := by
  unfold fitDistSq
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((boundary_dist_int hc hd X).const_mul _)
      ((boundary_dist_int hc hb X).const_mul _)]
  apply intervalIntegral.integral_mono_on zero_le_one (boundary_dist_int hd hb X)
    (((boundary_dist_int hc hd X).const_mul _).add ((boundary_dist_int hc hb X).const_mul _))
  intro t _
  linarith [sq_nonneg (2*histogram X C t - histogram X D t - histogram X B t)]

theorem repair_many (hw : 0 < w) (hm : 0 ≤ M) (hM : HeightCap X w M)
    (hb : Valid w B) (hs : SeparatedCuts w Z) (hf : ∀ z ∈ Z, FineAt w z B)
    {v L : ℝ → ℝ} (hl : ∀ z ∈ Z, LocalHeights X w z (v z) (L z)) :
    ∃ D, Valid w D ∧ HasCuts Z D ∧ ChangedOnly w Z B D ∧ ChangedOnly w Z D B ∧
      weight X D ≤ weight X B + 2*M*Z.card ∧
      energy X B - energy X D ≤ 6*w*∑ z ∈ Z, L z ^ 2 ∧
      fitDistSq X B D ≤ 24*w*∑ z ∈ Z, L z ^ 2 := by
  induction Z using Finset.induction_on with
  | empty => exact ⟨B,hb,by simp [HasCuts],by simp [ChangedOnly],by simp [ChangedOnly],
      by simp,by simp,by simp [fitDistSq]⟩
  | @insert z Z hz ih =>
    have mem (y) (hy : y ∈ Z) : y ∈ insert z Z := Finset.mem_insert_of_mem hy
    have hz' := Finset.mem_insert_self z Z
    have sep (y) (hy : y ∈ Z) : 6*w ≤ |z-y| :=
      hs.2 z hz' y (mem y hy) (by rintro rfl; contradiction)
    obtain ⟨C,hc,hcut,hbc,hcb,hwt,hen,hdi⟩ := ih
      ⟨fun y hy => hs.1 y (mem y hy),
        fun y hy u hu => hs.2 y (mem y hy) u (mem u hu)⟩
      (fun y hy => hf y (mem y hy)) (fun y hy => hl y (mem y hy))
    obtain ⟨D,hd,hzD,_,hk,hD,hC⟩ := boundary_repair hw (hs.1 z hz').1 (hs.1 z hz').2 hc
      (hcb.preserves hw sep (hf z hz'))
    have hcd : ChangedOnly w {z} C D := fun e he hn => ⟨z,by simp,hC e he hn⟩
    have hdc : ChangedOnly w {z} D C := fun e he hn => ⟨z,by simp,hD e he hn⟩
    obtain ⟨he,hdist⟩ := boundary_cost hc hd hw hC hD (hl z hz')
    refine ⟨D,hd,?_,?_,hdc.chain hcb,?_,?_,?_⟩
    · intro y hy e hem
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact hzD e hem
      by_cases h : e ∈ C
      · exact hcut y hy e h
      obtain ⟨h1,h2⟩ := hD e hem h
      rcases le_abs.mp (sep y hy) with h'|h'
      · right; linarith
      · left; linarith
    · intro e hem hn
      by_cases h : e ∈ C
      · exact ⟨z,hz',hC e h hn⟩
      obtain ⟨y,hy,ht⟩ := hbc e hem h
      exact ⟨y,mem y hy,ht⟩
    · rw [Finset.card_insert_of_notMem hz,Nat.cast_add,Nat.cast_one]
      have hkc : ((D \ C).card : ℝ) ≤ 2 := by exact_mod_cast hk
      linarith [weight_change hw hM hc hd,mul_le_mul_of_nonneg_right hkc hm]
    · rw [Finset.sum_insert hz]
      linarith
    · rw [Finset.sum_insert hz,fitDistSq_add hbc hcd sep hb.1 hc.1 hd.1]
      change fitDistSq X C D ≤ _ at hdist
      linarith

end OracleCount.Penalised
