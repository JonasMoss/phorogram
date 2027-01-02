module
public import GridCounts.VisitQuiet
import Mathlib.Tactic

/-! # Simultaneous tube bounds on all descendants

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Use the uniform
fourth moment of the fixed-sample tube potential on every node, then
charge a relative depth j only a factor (4/3)^j.
-/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visit_tubes :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n d k m : ℕ, 0 < n → 1 ≤ d → k < 2^d →
      1 ≤ (n:ℝ)*width (d+m) →
      ∃ U : (Fin n → ℝ) → ℝ, Measurable U ∧ (∀ X, 0 ≤ U X) ∧
        Integrable (fun X => U X ^ 4) (iidLaw linearLaw n) ∧
        (∫ X, U X ^ 4 ∂iidLaw linearLaw n) ≤ A ∧
        ∀ᵐ X ∂iidLaw linearLaw n, ∀ j ≤ m, ∀ i ∈ descendants k j,
          1 ≤ (4/3:ℝ)^j * U X ∧ VisitTube (sampleTimes n X) (d+j) i ((4/3:ℝ)^j * U X) := by
  obtain ⟨M,hM,hpot⟩ := fixed_sample_potential
  refine ⟨3*M,by positivity,?_⟩
  intro n d k m hn hd hk hm
  have hex (j i : ℕ) : ∃ K : (Fin n → ℝ) → ℝ, j ≤ m → i ∈ descendants k j →
      Measurable K ∧ (∀ x, 1 ≤ K x) ∧ Integrable (fun x => K x ^ 4) (iidLaw linearLaw n) ∧
      (∫ x, K x ^ 4 ∂iidLaw linearLaw n) ≤ M ∧
      ∀ᵐ x ∂iidLaw linearLaw n, VisitTube (sampleTimes n x) (d+j) i (K x) := by
    by_cases h : j ≤ m ∧ i ∈ descendants k j
    · have hw := width_pos (d+j)
      have h1 : 1 ≤ (n:ℝ)*width (d+j) :=
        hm.trans (mul_le_mul_of_nonneg_left (width_anti.antitone (by omega)) (by positivity))
      have h2 : left (d+j) i + width (d+j) ≤ 1 := by
        rw [← right_sub_left (d+j) i,add_sub_cancel]
        exact right_le (descendant_lt hk h.2)
      have hh : width (d+j) ≤ 1/2 := (width_anti.antitone (by omega : 1 ≤ d+j)).trans_eq
        (by norm_num [width])
      obtain ⟨K,hk',h₁,hi,h4,_,hae⟩ := hpot n hn (left (d+j) i) (width (d+j))
        (1/√((n:ℝ)*width (d+j))) (left_nonneg _ _) hw h2 hh (by positivity)
        ((div_le_one (by positivity)).mpr (one_le_sqrt.mpr h1))
        (by rw [div_pow,sq_sqrt (by positivity)]; field_simp)
      refine ⟨K,fun _ _ => ⟨hk',h₁,hi,h4,?_⟩⟩
      filter_upwards [hae] with x hx
      unfold VisitTube
      intro ε u hu r hr
      have h₀ : 0 ≤ r := (show 0 ≤ ε by unfold ε; positivity).trans hr.1
      exact le_trans (time_le_tubeMass ε (windowJumps (left (d+j) i)
        (width (d+j)) (sampleTimes n x)) u r)
        ((le_add_of_nonneg_right (show 0 ≤ 2*r by positivity)).trans (hx u hu r hr))
    · exact ⟨fun _ => 0,fun hj hi => (h ⟨hj,hi⟩).elim⟩
  choose K hK using hex
  obtain ⟨U,hu,h₀,hi,h4,hbound⟩ := visit_fourth (m := m) (descendants k) K hM
    (fun j _ => (descendants_card k j).le) (fun j hj i h => (hK j i hj h).1)
    (fun j hj i h => (hK j i hj h).2.2.1) (fun j hj i h => (hK j i hj h).2.2.2.1)
  refine ⟨U,hu,h₀,hi,h4,?_⟩
  refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj =>
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun h => ?_
  filter_upwards [(hK j i hj h).2.2.2.2] with X hx
  have hb := hbound j hj i h X
  refine ⟨((hK j i hj h).2.1 X).trans hb,?_⟩
  unfold VisitTube
  intro ε u huv r hr
  exact (hx u huv r hr).trans (mul_le_mul_of_nonneg_right hb
    ((show 0 ≤ ε by unfold ε; positivity).trans hr.1))

end OracleCount.GridCone
