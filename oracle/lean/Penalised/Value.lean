module
public import Penalised.Minimum
public import Penalised.Join
public import Penalised.Identity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Tactic

/-! Minimum on the full real-cut class. No random argmin is selected in the
integrals below. Strict sublevel sets are unions of open sets. -/
open MeasureTheory Set
@[expose] public section
noncomputable section
namespace OracleCount.Penalised.Local

def value (θ p q : ℝ) (n : ℕ) (W : Path) : ℝ :=
  total (cost W θ p q) (exists_min W θ p q n).choose

theorem value_le (θ p q : ℝ) {n : ℕ} (W : Path) {l : List Bin} (h : Tiles 0 n l) :
    value θ p q n W ≤ total (cost W θ p q) l :=
  (exists_min W θ p q n).choose_spec.2 l h

theorem attained (θ p q : ℝ) (n : ℕ) (W : Path) :
    ∃ l, Tiles 0 n l ∧ value θ p q n W = total (cost W θ p q) l :=
  ⟨_,(exists_min W θ p q n).choose_spec.1,rfl⟩

theorem value_measurable (θ p q : ℝ) (n : ℕ) : Measurable (value θ p q n) := by
  apply measurable_of_Iio
  intro a
  have he : value θ p q n ⁻¹' Iio a =
      ⋃ l : {k // Tiles 0 n k}, {W : Path | total (cost W θ p q) l.val < a} := by
    ext W
    rw [mem_iUnion]
    constructor
    · intro h
      obtain ⟨l,hl,he⟩ := attained θ p q n W
      exact ⟨⟨l,hl⟩,he.symm.trans_lt h⟩
    · rintro ⟨l,h⟩
      exact (value_le θ p q W l.property).trans_lt h
  rw [he]
  exact (isOpen_iUnion fun l => isOpen_lt (l.property.continuous_cost θ p q)
    continuous_const).measurableSet

theorem value_join (θ p q : ℝ) (m n : ℕ) (W : Path) :
    value θ p q (m+n) W ≤ value θ p q m W + value θ p q n (shift m W) := by
  obtain ⟨l,hl,he⟩ := attained θ p q m W
  obtain ⟨k,hk,he'⟩ := attained θ p q n (shift m W)
  obtain ⟨j,hj,hj'⟩ := join_cost hl hk W θ p q
  rw [he,he',← hj']
  exact value_le _ _ _ W hj

theorem value_concave (θ p₁ p₂ q₁ q₂ : ℝ) (n : ℕ) (W : Path)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1) :
    s * value θ p₁ q₁ n W + t * value θ p₂ q₂ n W ≤
      value θ (s*p₁+t*p₂) (s*q₁+t*q₂) n W := by
  obtain ⟨l,hl,he⟩ := attained θ (s*p₁+t*p₂) (s*q₁+t*q₂) n W
  rw [he]
  refine (add_le_add (mul_le_mul_of_nonneg_left (value_le θ p₁ q₁ W hl) hs)
    (mul_le_mul_of_nonneg_left (value_le θ p₂ q₂ W hl) ht)).trans (le_of_eq ?_)
  clear hl he
  induction l with
  | nil => simp [total]
  | cons e l ih =>
    simp only [total,List.map_cons,List.sum_cons,cost] at ih ⊢
    linear_combination ih + (bias θ e - noise W e + 2 * cross W θ e) * hst

end OracleCount.Penalised.Local
