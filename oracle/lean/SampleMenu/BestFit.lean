module

public import SampleMenu.Random
public import SharpRisk.KnotPilot

/-! # The best histogram on a menu, chosen measurably

A menu with G cells has finitely many partitions, given by sets of pairs of indices (`Good`). The
best one for a function that is measurable in the sample and the point can be chosen measurably
(`menu_fit`), also if the placement depends on the sample. So the least loss is measurable. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral
variable {G n : ℕ} {p : ℕ → ℝ} {c : ℝ}

/-- Pairs of indices that cut the cells 0, …, G-1 into runs. -/
structure Good (G : ℕ) (C : Finset (Fin (G+1) × Fin (G+1))) : Prop where
  lt : ∀ e ∈ C, e.1 < e.2
  sep : ∀ e ∈ C, ∀ d ∈ C, e = d ∨ e.2 ≤ d.1 ∨ d.2 ≤ e.1
  covers : ∀ k < G, ∃ e ∈ C, (e.1:ℕ) ≤ k ∧ k < e.2

/-- The bins of the runs. -/
def runBins (p : ℕ → ℝ) (C : Finset (Fin (G+1) × Fin (G+1))) : Bins :=
  C.image fun e => (p e.1, p e.2)

theorem mesh_lt (h : Mesh p G) (i j : Fin (G+1)) : p i < p j ↔ i < j := by
  refine ⟨fun h1 => ?_, fun h1 => h.lt i j h1 (Nat.lt_succ_iff.1 j.2)⟩
  by_contra h2
  exact absurd h1 (not_lt.2 (h.win_all.le (not_lt.1 h2) (Nat.lt_succ_iff.1 i.2)))

theorem mesh_le (h : Mesh p G) (i j : Fin (G+1)) : p i ≤ p j ↔ i ≤ j := by
  simpa only [not_lt] using (mesh_lt h j i).not

theorem mesh_inj (h : Mesh p G) :
    Function.Injective fun e : Fin (G+1) × Fin (G+1) => (p e.1, p e.2) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ he
  simp only [Prod.mk.injEq] at he
  exact Prod.ext (le_antisymm ((mesh_le h _ _).1 he.1.le) ((mesh_le h _ _).1 he.1.ge))
    (le_antisymm ((mesh_le h _ _).1 he.2.le) ((mesh_le h _ _).1 he.2.ge))

theorem mesh_cell (h : Mesh p G) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    ∃ k < G, p k ≤ t ∧ t < p (k+1) := by
  classical
  have hex : ∃ j, t < p j := ⟨G, h.last ▸ ht.2⟩
  have h1 := Nat.find_spec hex
  have h0 : Nat.find hex ≠ 0 := fun h0 => by
    rw [h0, h.first] at h1; exact absurd ht.1 (not_le.2 h1)
  have h2 : Nat.find hex ≤ G := Nat.find_min' hex (h.last ▸ ht.2)
  refine ⟨Nat.find hex - 1, by omega, not_lt.1 (Nat.find_min hex (by omega)), ?_⟩
  rwa [Nat.sub_add_cancel (by omega)]

theorem Good.partition {C : Finset (Fin (G+1) × Fin (G+1))} (hC : Good G C) (h : Mesh p G) :
    PartitionOn (· ∈ meshSet p G) (runBins p C) := by
  refine ⟨fun e he => ?_, fun e he => ?_, fun e he d hd => ?_, fun t ht => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
    exact ⟨(h.win_all.mem (Nat.lt_succ_iff.1 a.1.2)).1, (mesh_lt h _ _).2 (hC.lt a ha),
      (h.win_all.mem (Nat.lt_succ_iff.1 a.2.2)).2⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
    exact ⟨⟨a.1, Nat.lt_succ_iff.1 a.1.2, rfl⟩, ⟨a.2, Nat.lt_succ_iff.1 a.2.2, rfl⟩⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hd
    rcases hC.sep a ha b hb with rfl | h1 | h1
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ((mesh_le h _ _).2 h1))
    · exact Or.inr (Or.inr ((mesh_le h _ _).2 h1))
  · obtain ⟨k, hk, h1, h2⟩ := mesh_cell h ht
    obtain ⟨e, he, h3, h4⟩ := hC.covers k hk
    exact ⟨_, Finset.mem_image_of_mem _ he, (h.win_all.le h3 hk.le).trans h1,
      h2.trans_le (h.win_all.le h4 (Nat.lt_succ_iff.1 e.2.2))⟩

theorem exists_good (h : Mesh p G) {B : Bins} (hB : PartitionOn (· ∈ meshSet p G) B) :
    ∃ C : Finset (Fin (G+1) × Fin (G+1)), Good G C ∧ runBins p C = B := by
  classical
  let C : Finset (Fin (G+1) × Fin (G+1)) := Finset.univ.filter fun e => (p e.1, p e.2) ∈ B
  have hm (e) : e ∈ C ↔ (p e.1, p e.2) ∈ B := by simp [C]
  have hs (e : ℝ × ℝ) (he : e ∈ B) : ∃ a ∈ C, (p a.1, p a.2) = e := by
    obtain ⟨⟨i, hi, h1⟩, ⟨j, hj, h2⟩⟩ := hB.knots e he
    have h3 : (p i, p j) = e := Prod.ext h1.symm h2.symm
    exact ⟨(⟨i, Nat.lt_succ_iff.2 hi⟩, ⟨j, Nat.lt_succ_iff.2 hj⟩), (hm _).2 (h3 ▸ he), h3⟩
  refine ⟨C, ⟨fun e he => (mesh_lt h _ _).1 (hB.proper _ ((hm e).1 he)).2.1, fun e he d hd => ?_,
    fun k hk => ?_⟩, ?_⟩
  · rcases hB.sep _ ((hm e).1 he) _ ((hm d).1 hd) with h1 | h1 | h1
    · exact Or.inl (mesh_inj h h1)
    · exact Or.inr (Or.inl ((mesh_le h _ _).1 h1))
    · exact Or.inr (Or.inr ((mesh_le h _ _).1 h1))
  · obtain ⟨e, he, h1⟩ := hB.covers (p k) ⟨(h.win_all.mem hk.le).1, h.last ▸ h.lt k G hk le_rfl⟩
    obtain ⟨a, ha, rfl⟩ := hs e he
    exact ⟨a, ha, (mesh_le h a.1 ⟨k, by omega⟩).1 h1.1, (mesh_lt h ⟨k, by omega⟩ a.2).1 h1.2⟩
  · ext e
    refine ⟨fun he => ?_, fun he => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 he
      exact (hm a).1 ha
    · obtain ⟨a, ha, h1⟩ := hs e he
      exact Finset.mem_image.2 ⟨a, ha, h1⟩

/-! ### Measurability -/

theorem histLoss_meas {q : (Fin n → ℝ) → ℕ → ℝ} (hq : ∀ i ≤ G, Measurable fun X => q X i)
    (hM : ∀ X, Mesh (q X) G) {u : (Fin n → ℝ) → ℝ → ℝ} (hu : Measurable (Function.uncurry u))
    (C : Finset (Fin (G+1) × Fin (G+1))) :
    Measurable fun X => histLoss (u X) X (runBins (q X) C) := by
  have h1 : (fun X => histLoss (u X) X (runBins (q X) C)) = fun X => ∫ x, ((∑ e ∈ C,
      (Ico (q X e.1) (q X e.2)).indicator (fun _ => sampleHeight X (q X e.1) (q X e.2)) x) -
        u X x) ^ 2 ∂unitVol := by
    funext X
    rw [histLoss, intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [histogram, runBins]
    rw [Finset.sum_image fun a _ b _ h => mesh_inj (hM X) h]
  rw [h1]
  have hq' (i : Fin (G+1)) : Measurable fun X => q X i := hq i (Nat.lt_succ_iff.1 i.2)
  have hX (i : Fin n) : Measurable fun X : Fin n → ℝ => X i := measurable_pi_apply i
  have hH (i j : Fin (G+1)) : Measurable fun X => sampleHeight X (q X i) (q X j) := by
    unfold sampleHeight sampleMass
    refine ((Finset.measurable_sum _ fun k _ => Measurable.ite ?_ measurable_const
      measurable_const).div_const _).div ((hq' j).sub (hq' i))
    exact (measurableSet_le (hq' i) (hX k)).inter (measurableSet_lt (hX k) (hq' j))
  have h2 : Measurable (Function.uncurry fun (X : Fin n → ℝ) (x : ℝ) => ((∑ e ∈ C,
      (Ico (q X e.1) (q X e.2)).indicator (fun _ => sampleHeight X (q X e.1) (q X e.2)) x) -
        u X x) ^ 2) := by
    refine ((Finset.measurable_sum _ fun e _ => ?_).sub hu).pow_const 2
    simp only [indicator_apply]
    refine Measurable.ite ?_ ((hH e.1 e.2).comp measurable_fst) measurable_const
    exact (measurableSet_le ((hq' e.1).comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd ((hq' e.2).comp measurable_fst))
  exact h2.stronglyMeasurable.integral_prod_right.measurable

/-- The knots of a placement that depends on the sample. -/
theorem exists_quantiles {R : (Fin n → ℝ) → ℝ → ℝ} (hR : Measurable (Function.uncurry R))
    (hP : ∀ X, Placement (R X) c) (hc : 0 < c) (hG : 0 < G) :
    ∃ q : (Fin n → ℝ) → ℕ → ℝ, (∀ i ≤ G, Measurable fun X => q X i) ∧ (∀ X, Mesh (q X) G) ∧
      ∀ X, placed (R X) G = meshSet (q X) G := by
  choose q h1 h2 h3 using fun X => (hP X).exists_mesh hc hG
  refine ⟨q, fun i hi => measurable_of_Iic fun x => ?_, h1, h3⟩
  rcases lt_or_ge x 0 with hx | hx
  · convert MeasurableSet.empty
    ext X
    simpa using hx.trans_le ((h1 X).win_all.mem hi).1
  rcases lt_or_ge 1 x with hx1 | hx1
  · convert MeasurableSet.univ
    ext X
    simpa using ((h1 X).win_all.mem hi).2.trans hx1.le
  have e : (fun X => q X i) ⁻¹' Iic x = {X | (i:ℝ)/G ≤ prim (R X) x} := by
    ext X
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
    rw [← h2 X i hi, (hP X).le_iff hc ((h1 X).win_all.mem hi) ⟨hx, hx1⟩]
  rw [e]
  refine measurableSet_le measurable_const ?_
  simp only [prim, intervalIntegral.integral_of_le hx]
  exact hR.stronglyMeasurable.integral_prod_right.measurable

/-- **The best histogram on the menu can be chosen measurably.** -/
theorem menu_fit {R u : (Fin n → ℝ) → ℝ → ℝ} (hR : Measurable (Function.uncurry R))
    (hP : ∀ X, Placement (R X) c) (hc : 0 < c) (hG : 0 < G)
    (hu : Measurable (Function.uncurry u)) :
    ∃ B : (Fin n → ℝ) → Bins, (∀ X, KnotFit (u X) X (placed (R X) G) 0 (B X)) ∧
      ∀ v : (Fin n → ℝ) → ℝ → ℝ, Measurable (Function.uncurry v) →
        Measurable fun X => histLoss (v X) X (B X) := by
  classical
  obtain ⟨q, h1, h2, h3⟩ := exists_quantiles hR hP hc hG
  let ι := {C : Finset (Fin (G+1) × Fin (G+1)) // Good G C}
  have hne : Nonempty ι := by
    obtain ⟨C, hC, -⟩ := exists_good (h2 fun _ => 0) (mesh_unit (h2 fun _ => 0))
    exact ⟨⟨C, hC⟩⟩
  obtain ⟨s, hs, hmin⟩ := exists_argmin (ι := ι)
    (S := fun C X => histLoss (u X) X (runBins (q X) C.1)) fun C => histLoss_meas h1 h2 hu C.1
  refine ⟨fun X => runBins (q X) (s X).1, fun X => ?_, fun v hv => ?_⟩
  · rw [h3]
    refine ⟨(s X).2.partition (h2 X), fun B hB => ?_⟩
    obtain ⟨C, hC, rfl⟩ := exists_good (h2 X) hB
    rw [add_zero]
    exact hmin X ⟨C, hC⟩
  · exact measurable_select hs (φ := fun (C : ι) X => histLoss (v X) X (runBins (q X) C.1))
      fun C => histLoss_meas h1 h2 hv C.1

theorem fit_eq {f : ℝ → ℝ} {X : Fin n → ℝ} {S : Set ℝ} {B : Bins} (h : KnotFit f X S 0 B) :
    knotLoss f X S = histLoss f X B := by
  refine le_antisymm (knotLoss_le f X h.1) ?_
  have : Nonempty {C : Bins // PartitionOn (· ∈ S) C} := ⟨⟨B, h.1⟩⟩
  exact le_ciInf fun C => by simpa using h.2 C.1 C.2

theorem knotLoss_meas {R : (Fin n → ℝ) → ℝ → ℝ} (hR : Measurable (Function.uncurry R))
    (hP : ∀ X, Placement (R X) c) (hc : 0 < c) (hG : 0 < G) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable fun X => knotLoss f X (placed (R X) G) := by
  have hf' : Measurable (Function.uncurry fun (_ : Fin n → ℝ) x => f x) := hf.comp measurable_snd
  obtain ⟨B, h1, h2⟩ := menu_fit hR hP hc hG hf'
  have e : (fun X => knotLoss f X (placed (R X) G)) = fun X => histLoss f X (B X) :=
    funext fun X => fit_eq (h1 X)
  rw [e]
  exact h2 _ hf'

end OracleCount.SampleMenu
