module
public import GridCounts.PriceUnitLaw
public import GridCounts.GMomentDrift
public import GridCounts.TieDiscrepancy
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic

/-! # Maximum bin count over all subintervals of a finite Gaussian grid

For oracle/notes/ratio-one-general.md §3, (3.2). A boundary cell of the
comparison can start and end at knots chosen after seeing the path. One
measurable maximum covers all pairs of endpoints and all optimal choices.
-/

open Real Set MeasureTheory ProbabilityTheory Filter OracleCount.Penalised.Local
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


variable {k j : ℕ} {Λ p : ℝ} {z : Fin (k+1) → ℝ} {x : ℕ → ℝ}

theorem unit_site_idx (hΛ : 0 < Λ) {y : ℝ}
    (hy : y ∈ latticeSites 0 (1/Λ)) (hb : y ∈ Icc 0 ((k:ℝ)/Λ)) :
    ∃ i : Fin (k+1), (i.val:ℝ)/Λ = y := by
  obtain ⟨j,rfl⟩ := hy
  dsimp only at hb ⊢
  rw [zero_add,one_div,inv_mul_eq_div] at hb
  have h₁ : 0 ≤ (j:ℝ) := by simpa using (le_div_iff₀ hΛ).mp hb.1
  have h₂ : (j:ℝ) ≤ k := (div_le_div_iff_of_pos_right hΛ).mp hb.2
  have hj : 0 ≤ j := by exact_mod_cast h₁
  have hk : j ≤ (k:ℤ) := by exact_mod_cast h₂
  refine ⟨⟨j.toNat,by omega⟩,?_⟩
  rw [zero_add,one_div,inv_mul_eq_div]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg hj

def unitCounts (Λ p : ℝ) (z : Fin (k+1) → ℝ) : Set ℕ :=
  insert 0 {j | ∃ x, BestPath (latticeSites 0 (1/Λ)) (fee (readGrid Λ z) id p) x j ∧
    0 ≤ x 0 ∧ x j ≤ (k:ℝ)/Λ}

def unitMax (Λ p : ℝ) (z : Fin (k+1) → ℝ) :=
  (↑(sSup (unitCounts Λ p z)) : ℝ) / Λ^((1:ℝ)/5)

private theorem unitCounts_bound (hΛ : 0 < Λ) (hj : j ∈ unitCounts Λ p z) : j ≤ k := by
  rcases hj with rfl|⟨x,hx,hl,hr⟩
  · exact Nat.zero_le _
  have hs : x '' Iic j ⊆ range (fun i : Fin (k+1) => (i.val:ℝ)/Λ) := by
    rintro _ ⟨i,hi,rfl⟩
    exact unit_site_idx hΛ (hx.mem _ hi)
      ⟨hl.trans (hx.ordered (Nat.zero_le i) hi),(hx.ordered hi le_rfl).trans hr⟩
  have hm : StrictMonoOn x (Iic j) := fun _ _ _ hj hij => hx.mono hij hj
  rw [← image_univ] at hs
  have he := (ncard_le_ncard hs (toFinite _)).trans (ncard_image_le (toFinite _))
  simpa only [hm.injOn.ncard_image,ncard_Iic_nat,ncard_univ,Nat.card_fin,Nat.add_le_add_iff_right] using he

private theorem unitCounts_bdd (hΛ : 0 < Λ) (p : ℝ) (z : Fin (k+1) → ℝ) :
    BddAbove (unitCounts Λ p z) := ⟨k,fun _ hj => unitCounts_bound hΛ hj⟩

theorem unitMax_nonneg (hΛ : 0 < Λ) (p : ℝ) (z : Fin (k+1) → ℝ) : 0 ≤ unitMax Λ p z := by
  unfold unitMax
  positivity

theorem unitMax_bound (hΛ : 1 ≤ Λ) (p : ℝ) (z : Fin (k+1) → ℝ) : unitMax Λ p z ≤ k := by
  have h₀ := zero_lt_one.trans_le hΛ
  exact (div_le_self (Nat.cast_nonneg _) (one_le_rpow hΛ (by norm_num : (0:ℝ) ≤ 1/5))).trans
    (Nat.cast_le.mpr (unitCounts_bound h₀ (Nat.sSup_mem ⟨0,Or.inl rfl⟩ (unitCounts_bdd h₀ p z))))

theorem unitMax_le (hΛ : 0 < Λ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ {x : ℕ → ℝ} {j : ℕ},
      BestPath (latticeSites 0 (1/Λ)) (fee (readGrid Λ z) id p) x j →
      0 ≤ x 0 → x j ≤ (k:ℝ)/Λ → 0 < j → (j:ℝ)/Λ^((1:ℝ)/5) ≤ b) :
    unitMax Λ p z ≤ b := by
  unfold unitMax
  generalize he : sSup (unitCounts Λ p z) = m
  by_cases hm : m = 0
  · simpa [hm] using hb
  have hu : m ∈ unitCounts Λ p z := he ▸ Nat.sSup_mem ⟨0,Or.inl rfl⟩ (unitCounts_bdd hΛ p z)
  rcases hu with hzero | ⟨x,hx,hl,hr⟩
  · exact (hm hzero).elim
  exact h hx hl hr (Nat.pos_of_ne_zero hm)

theorem BestPath.le_unitMax (hΛ : 0 < Λ)
    (hx : BestPath (latticeSites 0 (1/Λ)) (fee (readGrid Λ z) id p) x j)
    (hl : 0 ≤ x 0) (hr : x j ≤ (k:ℝ)/Λ) : (j:ℝ)/Λ^((1:ℝ)/5) ≤ unitMax Λ p z :=
  div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (le_csSup (unitCounts_bdd hΛ p z) (Or.inr ⟨x,hx,hl,hr⟩))) (by positivity)

theorem measurable_unitMax (hΛ : 0 < Λ) (p : ℝ) :
    Measurable (unitMax (k := k) Λ p) := by
  let S := latticeSites 0 (1/Λ)
  let U := fun z : Fin (k+1) → ℝ => fee (readGrid Λ z) id p
  have hs : S.Countable := countable_range _
  have : Countable S := hs.to_subtype
  refine Measurable.div_const ?_ _
  refine measurable_of_Ioi fun b => ?_
  have he : {z : Fin (k+1) → ℝ | b < (↑(sSup (unitCounts Λ p z)) : ℝ)} =
      {z | b < 0} ∪ ⋃ l : S, ⋃ r : S, ⋃ j : ℕ,
        {z | j ∈ optimalBins S l r (U z)} ∩ {z | 0 ≤ l.val ∧ r.val ≤ (k:ℝ)/Λ ∧ b < j} := by
    ext z
    simp only [mem_union,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
    constructor
    · intro h
      have hu := Nat.sSup_mem ⟨0,Or.inl rfl⟩ (unitCounts_bdd hΛ p z)
      rcases hu with hzero|⟨x,hx,hl,hr⟩
      · left
        simpa only [hzero,Nat.cast_zero] using h
      exact Or.inr ⟨⟨_,hx.mem 0 (Nat.zero_le _)⟩,⟨_,hx.mem _ le_rfl⟩,_,⟨x,hx,rfl,rfl⟩,hl,hr,h⟩
    · rintro (h|⟨l,r,j,⟨x,hx,hxl,hxr⟩,hl,hr,h⟩)
      · exact h.trans_le (Nat.cast_nonneg _)
      exact h.trans_le (Nat.cast_le.mpr (le_csSup (unitCounts_bdd hΛ p z)
        (Or.inr ⟨x,hx,hl.trans hxl.ge,hxr.le.trans hr⟩)))
  rw [show (fun z : Fin (k+1) → ℝ => (↑(sSup (unitCounts Λ p z)) : ℝ)) ⁻¹' Ioi b =
      {z | b < (↑(sSup (unitCounts Λ p z)) : ℝ)} from rfl,he]
  refine (MeasurableSet.const _).union (MeasurableSet.iUnion fun l =>
    MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun j =>
      (measurableSet_optimalBins (sampleSites_finite 0 _ _ (one_div_pos.mpr hΛ)) ?_ j).inter
        (MeasurableSet.const _))
  intro a _ b _ _
  unfold U fee energy readGrid
  fun_prop

theorem unitMax_integrable (hΛ : 1 ≤ Λ) (p : ℝ) (P : Measure (Fin (k+1) → ℝ))
    [IsFiniteMeasure P] : Integrable (fun z => unitMax Λ p z ^ 2) P := by
  have h₀ := zero_lt_one.trans_le hΛ
  refine (integrable_const ((k:ℝ)^2)).mono'
    ((measurable_unitMax h₀ p).pow_const 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (unitMax_nonneg h₀ p z) (unitMax_bound hΛ p z) _

end OracleCount.GridCone
