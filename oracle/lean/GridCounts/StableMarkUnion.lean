module
public import GridCounts.StableMarkMass
public import GridCounts.JumpTieSlice
import Mathlib.Tactic

/-! # A union bound over marked lattice routes

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
Encode each route by positive integer widths. Dropping the constraint
that the widths sum to k leaves a product of one-bin sums. Each bin
costs at most 16 for its width and at most 2 for its mark.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

open OracleCount.Penalised.Local

variable {k j : ℕ} {u t a A : ℝ}

private def decodeWidth (u : ℝ) (f : Fin j → Fin k) (i : ℕ) :=
  ∑ m ∈ Finset.range i, if h : m < j then u*((f ⟨m,h⟩).val+1) else 0

private theorem decodeWidth_step (f : Fin j → Fin k) (i : Fin j) :
    decodeWidth u f (i.val+1) - decodeWidth u f i.val = u*((f i).val+1) := by
  simp [decodeWidth,Finset.sum_range_succ,i.isLt]

private theorem encodeWidth (hu : 0 < u) {x : ℕ → ℝ}
    (hx : Route (latticeSites 0 u) 0 (u*k) x j) :
    ∃ f : Fin j → Fin k, ∀ i ≤ j, x i = decodeWidth u f i := by
  have hs (i : Fin j) : ∃ w : Fin k, x (i.val+1) - x i.val = u*(w.val+1) := by
    obtain ⟨m,hm⟩ := jump_site_index hu (hx.site i.isLt.le)
    obtain ⟨n,hn⟩ := jump_site_index hu (hx.site (Nat.succ_le_of_lt i.isLt))
    have hmn : m.val < n.val := by
      have hi := hx.inc i.val i.isLt
      rw [← hm,← hn] at hi
      exact_mod_cast (mul_lt_mul_iff_right₀ hu).mp hi
    refine ⟨⟨n.val-(m.val+1),by omega⟩,?_⟩
    rw [← hm,← hn]
    simp only [Nat.cast_sub (show m.val+1 ≤ n.val from hmn),Nat.cast_add,Nat.cast_one]
    ring
  choose f hf using hs
  refine ⟨f,?_⟩
  intro i hi
  induction i with
  | zero => simp [hx.left,decodeWidth]
  | succ i ih =>
    have he := hf ⟨i,hi⟩
    rw [← decodeWidth_step] at he
    rw [ih (by omega)] at he
    exact sub_left_inj.mp he

private def boostCell (t a : ℝ) (m : Fin k) :=
  markBoost t a (((m.val:ℝ)+1)/t^3)

private theorem decodeWidth_prod (ht : 0 < t) (hut : u*t^5 = 1) (f : Fin j → Fin k) :
    (∏ i ∈ Finset.range j, markBoost t a (markWidth t (decodeWidth u f) i)) =
      ∏ i, boostCell t a (f i) := by
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold markWidth boostCell
  rw [decodeWidth_step]
  congr 1
  rw [eq_div_iff (by positivity)]
  linear_combination ((f i).val+1:ℝ)*hut

theorem mark_union {E : (ℕ → ℝ) → Finset ℕ → Path × Path → Prop}
    (hu : 0 < u) (ht : 0 < t) (hut : u*t^5 = 1) (ha : 0 < a) (hA : 0 ≤ A)
    (hc : ∀ x y : ℕ → ℝ, (∀ i ≤ j, x i = y i) → ∀ P ⊆ Finset.range (j-1),
      ∀ p, E x P p → E y P p)
    (h : ∀ x : ℕ → ℝ, x 0 = 0 → (∀ i < j, x i < x (i+1)) → ∀ P ⊆ Finset.range (j-1),
      lineLaw.real {p | E x P p} ≤ A * ∏ i ∈ Finset.range j, markBoost t a (markWidth t x i)) :
    lineLaw.real {p | ∃ x, Route (latticeSites 0 u) 0 (u*k) x j ∧
      ∃ P ⊆ Finset.range (j-1), E x P p} ≤ A * 32^j := by
  let S := (Finset.range (j-1)).powerset
  let F (f : Fin j → Fin k) (P : Finset ℕ) := {p | E (decodeWidth u f) P p}
  have hp (m : Fin k) : 0 ≤ boostCell t a m := (markBoost_pos ht ha (by positivity)).le
  have hF (f : Fin j → Fin k) :
      lineLaw.real (⋃ P ∈ S, F f P) ≤ 2^j * (A * ∏ i, boostCell t a (f i)) := by
    have hi (i : ℕ) (hij : i < j) : decodeWidth u f i < decodeWidth u f (i+1) := by
      apply sub_pos.mp
      rw [decodeWidth_step f ⟨i,hij⟩]
      positivity
    have hP (P) (hPs : P ∈ S) :
        lineLaw.real (F f P) ≤ A * ∏ i, boostCell t a (f i) := by
      rw [← decodeWidth_prod ht hut]
      exact h _ (by simp [decodeWidth]) hi P (Finset.mem_powerset.mp hPs)
    refine (measureReal_biUnion_finset_le S (F f)).trans ((Finset.sum_le_sum hP).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hA (Finset.prod_nonneg fun i _ => hp _))
    simp only [S,Finset.card_powerset,Finset.card_range,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine (measureReal_mono (μ := lineLaw) (s₂ := ⋃ f, ⋃ P ∈ S, F f P) ?_).trans ?_
  · rintro p ⟨x,hx,P,hP,he⟩
    obtain ⟨f,hf⟩ := encodeWidth hu hx
    exact mem_iUnion.mpr ⟨f,mem_iUnion₂.mpr ⟨P,Finset.mem_powerset.mpr hP,hc _ _ hf P hP p he⟩⟩
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun f _ => hF f).trans ?_)
  rw [← Finset.mul_sum,← Finset.mul_sum,← Fintype.sum_pow]
  have hsum : ∑ m : Fin k, boostCell t a m ≤ 16 := by
    have hv := markBoost_sum ht ha k
    rw [← Fin.sum_univ_eq_sum_range] at hv
    exact hv
  calc
    _ ≤ 2^j * (A * (16:ℝ)^j) := by
      have : 0 ≤ ∑ m : Fin k, boostCell t a m := Finset.sum_nonneg fun m _ => hp m
      gcongr
    _ = _ := by rw [show (32:ℝ) = 2*16 by norm_num,mul_pow]; ring

end OracleCount.GridCone
