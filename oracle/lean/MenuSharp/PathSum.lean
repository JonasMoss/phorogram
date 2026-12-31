module

public import MenuSharp.WindowReal
public import PhiFinite.SumsBelowPath
import Mathlib.Tactic

/-! # All windows on one path

`path_sum`: the cost of a partition with allowed knots is at least the least cost plus
2(1-x)√δ times the sum over all windows and both signs of the set of the passed u times what the
allowed points miss, up to terms that are small in the mean. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite
open SharpCount.Mesh (best tot cst)

/-- The number of windows with a mild knot. -/
theorem mild_count {δ e ρ Y : ℝ} {N M : ℕ} {g : ℕ → ℝ} (hδ : 0 < δ) (hN : 0 < N) (hρ : 0 < ρ)
    {C : Finset ℕ} (hC : ∀ c ∈ C, HasMild δ e ρ Y ∅ (c*N) N M g) : (C.card:ℝ) ≤ δ*M/ρ := by
  have h1 : ∀ c ∈ C, 2*ρ ≤ winSpan δ e ∅ N M c g := by
    intro c hc
    obtain ⟨i, p, j, hm⟩ := hC c hc
    refine le_trans ?_ (winSpan_ge hδ hN hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1)
    have h2 := hm.2.2.2.2.1; have h3 := hm.2.2.2.2.2.1
    nlinarith
  have h2 := (Finset.card_nsmul_le_sum _ _ _ h1).trans (winSpan_sum hδ C)
  rw [nsmul_eq_mul] at h2
  rw [le_div_iff₀ hρ]; linarith

open scoped Classical in
/-- The small terms of one window. -/
def winErr (d e ρ s U Y h η η₁ Λ T A Kw : ℝ) (k N M H R J₁ L n : ℕ) (K : Finset ℕ) (c : ℕ)
    (f : ℕ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal T * (nearVol (k*d) e ρ s U Y h ∅ N M c (groupSum k f) +
      missVol (k*d) e ρ s U Y h N M c (groupSum k f)) +
    ENNReal.ofReal T * ENNReal.ofReal U * ((if Quiet (k*d) Y (c*N) (groupSum k f) then 0 else 1) +
      (if BadCalm d e ρ Y η η₁ Λ k N M H R K c f then 1 else 0) +
      (if BadFar d T A Kw k N J₁ L n c f then 1 else 0))

/-- **All windows on one path.** -/
theorem path_sum {d e ρ s s' U Y h x x' η η₁ Λ w T A Λ' Kw : ℝ} {k N M m H R z J₁ L n : ℕ}
    {K : Finset ℕ} {f : ℕ → ℝ} {B : ℤ → Prop} {σ : ℤ}
    (S : Sizes d e ρ Y x' η η₁ Λ w T A Λ' s' k N H R z J₁ L n) (hKw : 0 ≤ Kw) (hM : M = N*m) (hM0 : 0 < M)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hs : 0 ≤ s) (hh : 0 ≤ h) (hs' : s' ≤ (1-x)*s) (hN : 0 < N)
    (hKp : Part K (k*M)) (hKB : ∀ q ∈ K, q = 0 ∨ k*M ≤ q ∨ B (σ+q))
    (hO : ∀ b, ∀ c < m, OnePeak (c*N) N (groupSum k (sgn b f)))
    (hK : ∀ b, ∀ c < m, Quiet (k*d) Y (c*N) (groupSum k (sgn b f)) →
      LevelKnot (k*d) e ρ s U Y h x ∅ (c*N) N M (groupSum k (sgn b f)) ∧
      LevelUnder (k*d) e ρ s U Y h Kw w ∅ (c*N) N M (groupSum k (sgn b f)))
    (h0 : 0 ≤ best (cst d (SharpCount.Mesh.path d f)) 0 (k*M)) :
    ENNReal.ofReal (best (cst d (SharpCount.Mesh.path d f)) 0 (k*M)) +
      ENNReal.ofReal (2*(1-x)*√(k*d)) * ∑ y ∈ Finset.range m ×ˢ (Finset.univ : Finset Bool),
        passVol (k*d) e ρ s U Y ∅ N M y.1 (groupSum k (sgn y.2 f)) *
          winLoss k (2*J₁+6) T B σ (y.1*N) N (groupSum k (sgn y.2 f)) (noise k (sgn y.2 f)) ≤
    ENNReal.ofReal (tot (cst d (SharpCount.Mesh.path d f)) K 0 (k*M)) +
      ENNReal.ofReal (2*√(k*d)) * ∑ y ∈ Finset.range m ×ˢ (Finset.univ : Finset Bool),
        winErr d e ρ s U Y h η η₁ Λ T A Kw k N M H R J₁ L n K y.1 (sgn y.2 f) +
      ENNReal.ofReal ((2*x'*√(k*d)*T + Λ'*((2*J₁+6:ℕ)*(k*d)))*(2*(k*d*M/ρ))) := by
  classical
  have hk0 : (0:ℝ) < k := by exact_mod_cast S.hk
  have hδ : 0 < k*d := mul_pos hk0 S.hd
  set Y' := Finset.range m ×ˢ (Finset.univ : Finset Bool)
  set P : ℕ × Bool → ℝ≥0∞ := fun y => passVol (k*d) e ρ s U Y ∅ N M y.1 (groupSum k (sgn y.2 f))
  set W : ℕ × Bool → ℝ≥0∞ := fun y =>
    winLoss k (2*J₁+6) T B σ (y.1*N) N (groupSum k (sgn y.2 f)) (noise k (sgn y.2 f))
  set E : ℕ × Bool → ℝ≥0∞ := fun y => winErr d e ρ s U Y h η η₁ Λ T A Kw k N M H R J₁ L n K y.1 (sgn y.2 f)
  let G (y : ℕ × Bool) (i p j τ : ℕ) : Prop :=
    GoodAt d e ρ Y η η₁ Λ w T A s' Kw k N M H R J₁ L n (sgn y.2 f) K y.1 i p j τ ∧ W y ≠ 0 ∧
      (∀ q ∈ K, q ≤ k*τ + k*(2*J₁+6) → k*τ ≤ q + k*(2*J₁+6) →
        W y ≤ ENNReal.ofReal (fineX k (sgn y.2 f) (k*τ) - fineX k (sgn y.2 f) q)) ∧
      P y * W y ≤ E y +
        ENNReal.ofReal (1/(1-x)) * ENNReal.ofReal (kink (k*d) (groupSum k (sgn y.2 f)) i p j) * W y
  have hW (y) (hy : y ∈ Y') : W y ≤ ENNReal.ofReal T :=
    winLoss_le (hO y.2 y.1 (Finset.mem_range.1 (Finset.mem_product.1 hy).1)) _
  have split (y) (hy : y ∈ Y') : P y * W y ≤ E y ∨ ∃ i p j τ, G y i p j τ := by
    have hc := Finset.mem_range.1 (Finset.mem_product.1 hy).1
    have hcM : y.1*N + N ≤ M := by
      rw [hM, mul_comm N m, ← Nat.succ_mul]; exact Nat.mul_le_mul_right N hc
    rcases window_split (T := T) (B := B) (σ := σ) (η := η) (η₁ := η₁) (Λ := Λ) (A := A) (H := H) (R := R)
      (L := L) (n := n) (J₁ := J₁) (K := K) S.hk hx1 hs hh hs' hN S.hd S.hL hcM hKB (hO y.2 y.1 hc) (fun hq => (hK y.2 y.1 hc hq).1)
      (fun hq => (hK y.2 y.1 hc hq).2) with h1 | ⟨i, p, j, τ, h1, h2, h3, h4⟩
    · exact Or.inl h1
    · refine Or.inr ⟨i, p, j, τ, h1, h2, h3, h4.trans (add_le_add ?_ le_rfl)⟩
      exact (mul_le_mul' le_rfl le_self_add).trans le_self_add
  set I := Y'.filter fun y => ∃ i p j τ, G y i p j τ with hI
  have hdata : ∀ y : ℕ × Bool, ∃ i p j τ, y ∈ I → G y i p j τ := by
    intro y
    by_cases hy : y ∈ I
    · obtain ⟨i, p, j, τ, h⟩ := (Finset.mem_filter.1 hy).2
      exact ⟨i, p, j, τ, fun _ => h⟩
    · exact ⟨0, 0, 0, 0, fun h => absurd h hy⟩
  choose i p j τ hG using hdata
  have hIY : I ⊆ Y' := Finset.filter_subset _ _
  have fin (y) (hy : y ∈ Y') : W y ≠ ∞ := ((hW y hy).trans_lt ENNReal.ofReal_lt_top).ne
  set μ : ℕ × Bool → ℝ := fun y => (W y).toReal
  set κ : ℕ × Bool → ℝ := fun y => kink (k*d) (groupSum k (sgn y.2 f)) (i y) (p y) (j y)
  have hμ0 (y) : 0 ≤ μ y := ENNReal.toReal_nonneg
  have hμT (y) (hy : y ∈ Y') : μ y ≤ T := ENNReal.toReal_le_of_le_ofReal S.hT (hW y hy)
  have hκ (y) (hy : y ∈ I) : 0 < κ y := (hG y hy).1.mild.2.2.2.2.2.2.2.2.2
  have hd (y) (hy : y ∈ I) (q) (hq : q ∈ K) (h1 : q ≤ k*τ y + k*(2*J₁+6))
      (h2 : k*τ y ≤ q + k*(2*J₁+6)) :
      0 < fineX k (sgn y.2 f) (k*τ y) - fineX k (sgn y.2 f) q ∧
        μ y ≤ fineX k (sgn y.2 f) (k*τ y) - fineX k (sgn y.2 f) q := by
    have h3 := (hG y hy).2.2.1 q hq h1 h2
    have h4 : 0 < fineX k (sgn y.2 f) (k*τ y) - fineX k (sgn y.2 f) q :=
      ENNReal.ofReal_pos.1 ((pos_iff_ne_zero.2 (hG y hy).2.1).trans_le h3)
    exact ⟨h4, ENNReal.toReal_le_of_le_ofReal h4.le h3⟩
  have gain := path_gain S hKw hM0 hKp I i p j τ μ (fun y hy => (hG y hy).1)
    (fun y hy q hq h1 h2 => by have := (hd y hy q hq h1 h2).1; linarith)
    (fun y hy => hμT y (hIY hy)) (fun y hy q hq h1 h2 => (hd y hy q hq h1 h2).2)
  -- the number of good windows
  have card : (I.card:ℝ) ≤ 2*(k*d*M/ρ) := by
    have h1 (b : Bool) : (((I.filter fun y => y.2 = b).card : ℕ):ℝ) ≤ k*d*M/ρ := by
      have h2 : ((I.filter fun y => y.2 = b).image Prod.fst).card = (I.filter fun y => y.2 = b).card :=
        Finset.card_image_of_injOn fun y hy y' hy' h => Prod.ext h
          ((Finset.mem_filter.1 hy).2.trans (Finset.mem_filter.1 hy').2.symm)
      rw [← h2]
      refine mild_count (e := e) (Y := Y) (g := groupSum k (sgn b f)) hδ hN S.hρ fun c hc => ?_
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨hyI, rfl⟩ := Finset.mem_filter.1 hy
      exact ⟨_, _, _, (hG y hyI).1.mild⟩
    have h2 : I.card = (I.filter fun y => y.2 = true).card + (I.filter fun y => y.2 = false).card := by
      rw [← Finset.card_filter_add_card_filter_not (s := I) fun y => y.2 = true]
      simp only [Bool.not_eq_true]
    rw [h2]; push_cast
    linarith [h1 true, h1 false]
  have hB : 0 ≤ Λ' := by rw [S.hB]; positivity
  have hsq : 0 ≤ √(k*d) := Real.sqrt_nonneg _
  have hx0' := S.hx
  have hT := S.hT
  have gain' : best (cst d (SharpCount.Mesh.path d f)) 0 (k*M) + 2*√(k*d)*∑ y ∈ I, κ y*μ y ≤
      tot (cst d (SharpCount.Mesh.path d f)) K 0 (k*M) +
        (2*x'*√(k*d)*T + Λ'*((2*J₁+6:ℕ)*(k*d)))*(2*(k*d*M/ρ)) := by
    have h1 : 2*√(k*d)*∑ y ∈ I, κ y*μ y ≤ ∑ y ∈ I, (2*(κ y - x')*√(k*d)*μ y -
        Λ'*((2*J₁+6:ℕ)*(k*d))) + I.card*(2*x'*√(k*d)*T + Λ'*((2*J₁+6:ℕ)*(k*d))) := by
      have h5 (v : ℝ) : (I.card:ℝ)*v = ∑ _y ∈ I, v := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [h5, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      have h2 : 2*x'*√(k*d)*μ y ≤ 2*x'*√(k*d)*T := by
        gcongr; exact hμT y (hIY hy)
      linarith
    have h3 : (I.card:ℝ)*(2*x'*√(k*d)*T + Λ'*((2*J₁+6:ℕ)*(k*d))) ≤
        2*(k*d*M/ρ)*(2*x'*√(k*d)*T + Λ'*((2*J₁+6:ℕ)*(k*d))) := by gcongr
    have h4 := gain
    simp only [κ] at h1 ⊢
    linarith
  -- one window
  have one (y) (hy : y ∈ Y') : ENNReal.ofReal (1-x) * (P y * W y) ≤
      E y + if y ∈ I then ENNReal.ofReal (κ y*μ y) else 0 := by
    have h1x : ENNReal.ofReal (1-x) ≤ 1 := ENNReal.ofReal_le_one.2 (by linarith)
    by_cases h : y ∈ I
    · rw [ite_eq_left h]
      refine (mul_le_mul' le_rfl (hG y h).2.2.2).trans ?_
      rw [mul_add]
      refine add_le_add (mul_le_of_le_one_left' h1x) (le_of_eq ?_)
      rw [ENNReal.ofReal_mul (hκ y h).le, ENNReal.ofReal_toReal (fin y hy), ← mul_assoc, ← mul_assoc,
        ← ENNReal.ofReal_mul (by linarith), mul_one_div_cancel (by linarith), ENNReal.ofReal_one, one_mul]
    · rw [ite_eq_right h, add_zero]
      refine (mul_le_of_le_one_left' h1x).trans ((split y hy).resolve_right fun h' => h ?_)
      exact Finset.mem_filter.2 ⟨hy, h'⟩
  have sum1 : ENNReal.ofReal (2*(1-x)*√(k*d)) * ∑ y ∈ Y', P y * W y ≤
      ENNReal.ofReal (2*√(k*d)) * ∑ y ∈ Y', E y +
        ENNReal.ofReal (2*√(k*d)*∑ y ∈ I, κ y*μ y) := by
    have h1 : 2*(1-x)*√(k*d) = 2*√(k*d)*(1-x) := by ring
    rw [h1, ENNReal.ofReal_mul (by positivity), mul_assoc, Finset.mul_sum,
      ENNReal.ofReal_mul (p := 2*√(k*d)) (by positivity), ← mul_add]
    refine mul_le_mul' le_rfl ((Finset.sum_le_sum one).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 hIY, ENNReal.ofReal_sum_of_nonneg fun y hy =>
        mul_nonneg (hκ y hy).le (hμ0 y)]
  have hsum0 : 0 ≤ 2*√(k*d)*∑ y ∈ I, κ y*μ y :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun y hy => mul_nonneg (hκ y hy).le (hμ0 y))
  have hd0 := S.hd.le
  have hρ0 := S.hρ.le
  calc _ ≤ ENNReal.ofReal (best (cst d (SharpCount.Mesh.path d f)) 0 (k*M)) +
        (ENNReal.ofReal (2*√(k*d)) * ∑ y ∈ Y', E y +
          ENNReal.ofReal (2*√(k*d)*∑ y ∈ I, κ y*μ y)) := add_le_add le_rfl sum1
    _ = ENNReal.ofReal (best (cst d (SharpCount.Mesh.path d f)) 0 (k*M) +
          2*√(k*d)*∑ y ∈ I, κ y*μ y) + ENNReal.ofReal (2*√(k*d)) * ∑ y ∈ Y', E y := by
        rw [ENNReal.ofReal_add h0 hsum0]; ring
    _ ≤ _ := by
        refine (add_le_add ((ENNReal.ofReal_le_ofReal gain').trans ENNReal.ofReal_add_le) le_rfl).trans
          (le_of_eq ?_)
        ring

end OracleCount.MenuSharp
