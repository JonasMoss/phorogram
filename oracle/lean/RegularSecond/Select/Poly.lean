module

public import RegularSecond.LineFormula.UpperRate

/-! # Polynomial bounds on the outer probability of failure -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f : ℝ → ℝ}

/-- Polynomial control of the outer probability of failure. -/
def PolyLikely (f : ℝ → ℝ) (P : ∀ n : ℕ, (Fin n → ℝ) → Prop) : Prop :=
  ∃ α > (0:ℝ), ∀ᶠ n : ℕ in atTop, sampleLaw f n {X | ¬ P n X} ≤ ENNReal.ofReal ((n:ℝ)^(-α))

variable {P Q : ∀ n : ℕ, (Fin n → ℝ) → Prop}

theorem PolyLikely.mono (h : PolyLikely f P)
    (hsub : ∀ᶠ n : ℕ in atTop, ∀ X, P n X → Q n X) : PolyLikely f Q := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a,ha,?_⟩
  filter_upwards [h,hsub] with n hn hs
  refine (measure_mono ?_).trans hn
  exact fun X hX hP => hX (hs X hP)

theorem PolyLikely.and (h : PolyLikely f P) (g : PolyLikely f Q) :
    PolyLikely f fun n X => P n X ∧ Q n X := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,g⟩ := g
  have hd : 0 < min a b := by positivity
  refine ⟨_,half_pos hd,?_⟩
  filter_upwards [h,g,LineH1.absorb_power 2 hd,eventually_ge_atTop 1] with n hp hq ht hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add hp hq).trans ?_))
  · intro X hX
    by_cases hx : P n X
    · exact .inr fun hy => hX ⟨hx,hy⟩
    · exact .inl hx
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ ht
    rw [two_mul]
    exact add_le_add (rpow_le_rpow_of_exponent_le h1 (neg_le_neg (min_le_left _ _)))
      (rpow_le_rpow_of_exponent_le h1 (neg_le_neg (min_le_right _ _)))

theorem poly_finset {ι : Type} (s : Finset ι) (P : ι → ∀ n : ℕ, (Fin n → ℝ) → Prop)
    (h : ∀ i ∈ s, PolyLikely f (P i)) : PolyLikely f fun n X => ∀ i ∈ s, P i n X := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,.of_forall fun n => by simp⟩
  | @insert i s hi ih =>
    refine ((h i (Finset.mem_insert_self _ _)).and
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))).mono ?_
    exact .of_forall fun n X hx j hj => by
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hx.1
      · exact hx.2 _ hj

theorem poly_of_power {f : ℝ → ℝ} {P : ∀ n : ℕ, (Fin n → ℝ) → Prop} {L α : ℝ}
    (ha : 0 < α) (h : ∀ᶠ n : ℕ in atTop, sampleLaw f n {X | ¬ P n X} ≤
      ENNReal.ofReal (L * (n:ℝ)^(-α))) : PolyLikely f P := by
  refine ⟨_,half_pos ha,?_⟩
  filter_upwards [h,LineH1.absorb_power L ha] with n hn ht
  exact hn.trans (ENNReal.ofReal_le_ofReal ht)

end OracleCount.RegularSecond
