module

public import PseudoRegular.TrialProbability
import Mathlib.Tactic

open MeasureTheory Filter Finset Real
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem event_stats {α : Type*} (T : Finset α) (A : α → Set Ω)
    [∀ ω, DecidablePred (fun x => ω ∈ A x)]
    (hm : ∀ x ∈ T, MeasurableSet (A x)) :
    let Y := fun ω => ((T.filter fun x => ω ∈ A x).card:ℝ)
    Measurable Y ∧ Integrable Y P ∧ (∫ ω, Y ω ∂P) = ∑ x ∈ T, P.real (A x) := by
  intro Y
  have he : Y = fun ω => ∑ x ∈ T, (A x).indicator (1 : Ω → ℝ) ω := by
    funext ω
    simp only [Set.indicator_apply,Pi.one_apply, sum_boole]
    rfl
  rw [he]
  have hi (x) (hx : x ∈ T) : Integrable ((A x).indicator (1 : Ω → ℝ)) P :=
    (integrable_const _).indicator (hm x hx)
  refine ⟨?_, integrable_finsetSum _ hi,?_⟩
  · exact Finset.measurable_fun_sum _ fun x hx => measurable_one.indicator (hm x hx)
  rw [integral_finsetSum _ hi]
  exact sum_congr rfl fun x hx => integral_indicator_one (hm x hx)

variable {ι β : Type*} [Nonempty ι] [Fintype ι] [DecidableEq β]
local notation "Tup" => (ι → β)

omit [Nonempty ι] in
private theorem count_conflict (T : Finset Tup) :
    (((T ×ˢ T).filter fun p => ∃ i, p.1 i = p.2 i).card : ℝ) =
    ∑ x ∈ T, ((T.filter fun y => ∃ i, x i = y i).card:ℝ) := by
  rw [← sum_boole, sum_product]
  exact sum_congr rfl fun x _ => sum_boole _ _

/-- The disjoint trial bound in terms of sums of single and joint probabilities. -/
theorem trial_events {c K : ℝ} (hc : 0 < c) (hk : 0 < K) (m : ℕ) :
    ∀ᶠ M : ℝ in atTop, ∀ (T : Finset Tup) (A : Tup → Set Ω),
      (∀ x ∈ T, MeasurableSet (A x)) →
      c * √M ≤ (∑ x ∈ T, P.real (A x)) →
      (∑ x ∈ T, ∑ y ∈ T, P.real (A x ∩ A y)) ≤ K * M →
      (∑ x ∈ T, ∑ y ∈ T with ∃ i, x i = y i, P.real (A x ∩ A y)) ≤
        K * √M * (1 + log M)^m →
      ∃ E, MeasurableSet E ∧ 1/(4*(K+K/c^2)) ≤ P.real E ∧
        ∀ ω ∈ E, ∃ S ⊆ T, (∀ x ∈ S, ω ∈ A x) ∧
          (∀ i, Set.InjOn (fun x : Tup => x i) S) ∧ M^(1/3:ℝ) ≤ S.card := by
  classical
  filter_upwards [disjoint_probability (P := P) (ι := ι) (β := β) hc
    (show 0 < K + K/c^2 by positivity) m, eventually_gt_atTop 1] with M hh hM
  intro T A hm h1 h2 h3
  have h0 : 0 < M := by linarith
  have hl := Real.log_pos hM
  let U := fun ω => T.filter fun x => ω ∈ A x
  let Y := fun ω => ((U ω).card:ℝ)
  let D := fun ω => ∑ x ∈ U ω, (((U ω).filter fun y => ∃ i, x i = y i).card:ℝ)
  let B := fun p : Tup × Tup => A p.1 ∩ A p.2
  have hb (p) (hp : p ∈ T ×ˢ T) : MeasurableSet (B p) :=
    (hm _ (mem_product.mp hp).1).inter (hm _ (mem_product.mp hp).2)
  obtain ⟨my,iy,ey⟩ := event_stats (P := P) T A hm
  obtain ⟨_,iy2,ey2⟩ := event_stats (P := P) _ B hb
  have hr (ω) : ((T ×ˢ T).filter fun p => ω ∈ B p) = U ω ×ˢ U ω := by
    ext p
    simp only [mem_filter,mem_product,U,B,Set.mem_inter_iff]
    tauto
  have hy2 : (fun ω => (((T ×ˢ T).filter fun p => ω ∈ B p).card:ℝ)) =
      fun ω => Y ω ^ 2 := by
    funext ω
    rw [hr,card_product,Nat.cast_mul,sq]
  rw [hy2] at iy2 ey2
  rw [sum_product] at ey2
  let R := fun p : Tup × Tup => ∃ i, p.1 i = p.2 i
  obtain ⟨md,id',ed⟩ := event_stats (P := P) ((T ×ˢ T).filter R) B
    (fun p hp => hb p (mem_filter.mp hp).1)
  have hd : (fun ω => ((((T ×ˢ T).filter R).filter fun p => ω ∈ B p).card:ℝ)) = D := by
    funext ω
    rw [filter_comm,hr]
    exact count_conflict (U ω)
  rw [hd] at md id' ed
  rw [sum_filter,sum_product] at ed
  simp_rw [sum_filter] at h3
  have i2 : Integrable (fun ω => (Y ω / (c * √M)) ^ 2) P := by
    simp_rw [div_pow]
    exact iy2.div_const _
  have mi : MeasurableSet {ω | 1/4 ≤ Y ω / (c * √M) ∧
      D ω / (√M * (1 + log M)^m) ≤ 4*(K+K/c^2)^2} :=
    (measurableSet_le measurable_const (my.div_const _)).inter
      (measurableSet_le (md.div_const _) measurable_const)
  have e1 : 1 ≤ ∫ ω, Y ω / (c * √M) ∂P := by
    rw [integral_div]
    exact (one_le_div (by positivity)).mpr (h1.trans_eq ey.symm)
  have e2 : (∫ ω, (Y ω / (c * √M)) ^ 2 ∂P) ≤ K+K/c^2 := by
    simp_rw [div_pow]
    rw [integral_div, ey2, mul_pow, sq_sqrt h0.le]
    refine le_trans (div_le_div_of_nonneg_right h2 (by positivity)) ?_
    rw [mul_div_mul_right _ _ h0.ne']
    exact le_add_of_nonneg_left hk.le
  have e3 : (∫ ω, D ω / (√M * (1 + log M)^m) ∂P) ≤ K+K/c^2 := by
    rw [integral_div, ed]
    apply le_trans _ (le_add_of_nonneg_right (by positivity))
    rw [div_le_iff₀ (by positivity),← mul_assoc]
    exact h3
  obtain ⟨E,hE,hp,hs⟩ := hh U (iy.div_const _) i2 (id'.div_const _) mi e1 e2 e3
  refine ⟨E,hE,hp,fun ω hω => ?_⟩
  obtain ⟨S,hS,ht,hu⟩ := hs ω hω
  exact ⟨S,fun _ hx => (mem_filter.mp (hS hx)).1,fun _ hx => (mem_filter.mp (hS hx)).2,ht,hu⟩

end OracleCount.PseudoRegular
