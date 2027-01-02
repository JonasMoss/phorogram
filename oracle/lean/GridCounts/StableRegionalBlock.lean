module
public import GridCounts.StableRegionalRare
import Mathlib.Tactic

/-! # A measurable local visit factor for each block

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Combine the tube and quiet-cell estimates before conditioning on the
sample size. The visit conclusion applies on the fixed-size sample.
-/

open MeasureTheory ProbabilityTheory Set Real Filter OracleCount.Dyadic
open scoped NNReal ENNReal Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem regional_tubes :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n d k m : ℕ, 0 < n → 1 ≤ d → k < 2^d →
      1 ≤ (n:ℝ)*width (d+m) →
      ∃ U : Batch → ℝ, Measurable[regionField (Ioc (left d k) (right d k))] U ∧ (∀ X, 0 ≤ U X) ∧
        Integrable (fun X => U X ^ 4) (poissonSample uniformTime n) ∧
        (∫ X, U X ^ 4 ∂poissonSample uniformTime n) ≤ A ∧
        ∀ᵐ X ∂iidLaw linearLaw n, ∀ j ≤ m, ∀ i ∈ descendants k j,
          1 ≤ (4/3:ℝ)^j * U (sampleTimes n X) ∧ VisitTube (sampleTimes n X) (d+j) i ((4/3:ℝ)^j * U (sampleTimes n X)) := by
  let M := |Tube.momentBound 12 tubeFactor 4|
  have hM : 0 ≤ M := abs_nonneg _
  refine ⟨3*M,by positivity,?_⟩
  intro n d k m _ _ hk hm
  have hex (j i : ℕ) : ∃ K : Batch → ℝ, j ≤ m → i ∈ descendants k j →
      Measurable[regionField (Ioc (left d k) (right d k))] K ∧ (∀ x, 1 ≤ K x) ∧ Integrable (fun x => K x ^ 4) (poissonSample uniformTime n) ∧
      (∫ x, K x ^ 4 ∂poissonSample uniformTime n) ≤ M ∧
      ∀ᵐ x ∂iidLaw linearLaw n, VisitTube (sampleTimes n x) (d+j) i (K (sampleTimes n x)) := by
    by_cases h : j ≤ m ∧ i ∈ descendants k j
    · have h1 : 1 ≤ (n:ℝ)*width (d+j) :=
        hm.trans (mul_le_mul_of_nonneg_left (width_anti.antitone (by omega)) (by positivity))
      obtain ⟨K,hK,h₁,hi,h4,hae⟩ := regional_tube (descendant_lt hk h.2) h1
      have hsub : Ioc (left (d+j) i) (right (d+j) i) ⊆ Ioc (left d k) (right d k) :=
        fun _ hx => ancestor_mem hx h.2
      exact ⟨K,fun _ _ => ⟨hK.mono (region_mono measurableSet_Ioc measurableSet_Ioc hsub)
        le_rfl,h₁,hi,h4.trans (le_abs_self _),hae⟩⟩
    · exact ⟨fun _ => 0,fun hj hi => (h ⟨hj,hi⟩).elim⟩
  choose K hK using hex
  obtain ⟨U,hu,h₀,hi,h4,hbound⟩ := regional_fourth (m := m)
    (A:=Ioc (left d k) (right d k)) (P:=poissonSample uniformTime n) measurableSet_Ioc
    (descendants k) K hM
    (fun j _ => (descendants_card k j).le) (fun j hj i h => (hK j i hj h).1)
    (fun j hj i h => (hK j i hj h).2.2.1) (fun j hj i h => (hK j i hj h).2.2.2.1)
  refine ⟨U,hu,h₀,hi,h4,?_⟩
  refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj =>
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun h => ?_
  filter_upwards [(hK j i hj h).2.2.2.2] with X hx
  have hb := hbound j hj i h (sampleTimes n X)
  refine ⟨((hK j i hj h).2.1 (sampleTimes n X)).trans hb,?_⟩
  unfold VisitTube
  intro ε u huv r hr
  exact (hx u huv r hr).trans (mul_le_mul_of_nonneg_right hb
    ((show 0 ≤ ε by unfold ε; positivity).trans hr.1))

theorem regional_block :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n d k m : ℕ) (T : ℝ), 0 < T → (n:ℝ) = T^3 →
      1 ≤ d → k < 2^d → 1 ≤ (n:ℝ)*width (d+m) →
      ∃ U : Batch → ℝ, Measurable[regionField (Ioc (left d k) (right d k))] U ∧ (∀ X, 0 ≤ U X) ∧
        Integrable (fun X => U X ^ 4) (poissonSample uniformTime n) ∧
        (∫ X, U X ^ 4 ∂poissonSample uniformTime n) ≤ A ∧
        ∀ᵐ X ∂iidLaw linearLaw n, BlockVisits (sampleTimes n X) d k m (U (sampleTimes n X)) := by
  obtain ⟨A,hA,hq⟩ := regional_tubes
  obtain ⟨D,hD,hr⟩ := regional_quiet
  refine ⟨40000^4*(A+D),by positivity,?_⟩
  intro n d k m T ht hn hd hk hm
  have hn' : 0 < n := Nat.cast_pos.mp (by rw [hn]; positivity : 0 < (n:ℝ))
  obtain ⟨U,hUm,hU,hUi,hUb,hUa⟩ := hq n d k m hn' hd hk hm
  obtain ⟨Z,hZm,hZ,hZi,hZb,hZa⟩ := hr n d m k T ht hn hd hk hm
  let V := fun X => 40000 * max (U X) (Z X)
  have hVm : Measurable[regionField (Ioc (left d k) (right d k))] V := measurable_const.mul (hUm.max hZm)
  have hV (X) : 0 ≤ V X := mul_nonneg (by norm_num) ((hU X).trans (le_max_left _ _))
  have hb (X) : V X ^ 4 ≤ 40000^4*(U X^4 + Z X^4) := by
    unfold V
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rcases le_total (U X) (Z X) with h|h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  have hi := (hUi.add hZi).const_mul ((40000:ℝ)^4)
  have hVi := hi.mono' ((hVm.mono (region_le measurableSet_Ioc) le_rfl).pow_const 4).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (by positivity)]; exact hb x)
  refine ⟨V,hVm,hV,hVi,?_,?_⟩
  · refine (integral_mono hVi hi hb).trans ?_
    simp only [Pi.add_apply,integral_const_mul,integral_add hUi hZi]
    exact mul_le_mul_of_nonneg_left (add_le_add hUb hZb) (by positivity)
  filter_upwards [hUa,hZa,sampleTimes_injective n] with X hK hrare hinj
  intro P v E hv hp hhit
  have hE := hv.nonneg
  have hux := hU (sampleTimes n X)
  let B := 900*(1+2*E)*U (sampleTimes n X)
  have hB : 0 ≤ B := by unfold B; positivity
  refine (hrare P hp B hB ?_).trans (mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _))
  · intro j hj
    have hj' : 1 ≤ (n:ℝ)*width (d+j) :=
      hm.trans (mul_le_mul_of_nonneg_left (width_anti.antitone (by omega)) (by positivity))
    refine visit_quiet hinj ht hn hk hj' hux (fun t ht => hK t (ht.trans hj)) hv _ ?_
    intro i hi
    obtain ⟨hi,hq⟩ := Finset.mem_filter.mp hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
    have hpy := hp y hy
    have hy₀ := (left_nonneg _ _).trans_lt hpy.1
    refine ⟨mem_descendants.mpr ?_,hq,y,cellOf_mem hy₀,hhit y hy⟩
    rw [cellOf_div (by omega) hy₀,Nat.add_sub_cancel,cellOf_eq hpy]
  · let M := max (U (sampleTimes n X)) (Z (sampleTimes n X))
    have h1 : U (sampleTimes n X) ≤ M := le_max_left _ _
    have h2 : Z (sampleTimes n X) ≤ M := le_max_right _ _
    change 20*(Z (sampleTimes n X) + 900*(1+2*E)*U (sampleTimes n X)) ≤ (1+E)*(40000*M)
    nlinarith [mul_le_mul_of_nonneg_left h1 hE,mul_nonneg hE (hux.trans h1)]

end OracleCount.GridCone
