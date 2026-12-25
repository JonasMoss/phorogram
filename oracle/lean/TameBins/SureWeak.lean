module

public import TameBins.SureCount
public import TameBins.FiniteSample
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Few bins in a flat piece, off a very rare event

`Weak κ`: a flat piece with `ν` observations in mean meets at most `C ν ^ κ` bins, off an event with
probability `exp (-ν ^ c)`. The bound in the mean improves such a statement: cut the piece into blocks
with `ν ^ a` observations. In each block the bound in the mean is a function of the observations in
the block, and it may be cut off at `C (ν ^ a) ^ κ`. So Hoeffding's inequality for the sum over the
blocks gives the exponent `1 - a / 3` if `a (2 κ - 1 / 3) < 1` (`weak_step`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount
open OracleCount.LineCount (Win FlatOn unitFun)

variable {f : ℝ → ℝ} {D : Set ℝ} {n K : ℕ} {u w u' w' κ a : ℝ}

/-! ### Flat pieces -/

/-- An interval inside an open interval where `f` is smooth and positive. On it `f` is monotone, and
the values differ by a factor of at most two. -/
structure Good (f : ℝ → ℝ) (u w : ℝ) : Prop where
  pos : 0 < w
  open' : ∃ α β, α < u ∧ u + w < β ∧ ContDiffOn ℝ 1 f (Ioo α β) ∧ ∀ x ∈ Ioo α β, 0 < f x
  flat : FlatOn f u (u + w)

/-- The number of observations in a piece, in mean. -/
def size (f : ℝ → ℝ) (n : ℕ) (u w : ℝ) : ℝ := n * ∫ x in u..u + w, f x

theorem Good.win (h : Good f u w) (hf : Density f) : Win f u w (∫ x in u..u + w, f x) := by
  obtain ⟨α, β, h1, h2, h3, h4⟩ := h.open'
  exact Few.win_of_smooth hf h3 h4 h.pos h1 h2

theorem Good.sub (h : Good f u w) (hw : 0 < w') (h1 : u ≤ u') (h2 : u' + w' ≤ u + w) :
    Good f u' w' := by
  obtain ⟨α, β, h3, h4, h5, h6⟩ := h.open'
  have hs : Icc u' (u' + w') ⊆ Icc u (u + w) := Icc_subset_Icc h1 h2
  exact ⟨hw, ⟨α, β, by linarith, by linarith, h5, h6⟩, h.flat.mono.imp (·.mono hs) (·.mono hs),
    fun x hx y hy => h.flat.ratio x (hs hx) y (hs hy)⟩

theorem Good.at_pos (h : Good f u w) : 0 < f u := by
  obtain ⟨α, β, h1, h2, -, h4⟩ := h.open'
  exact h4 u ⟨h1, by linarith [h.pos]⟩

/-- The mass of a part of the piece. -/
theorem Good.mass (h : Good f u w) (hf : Density f) (hw : 0 < w') (h1 : u ≤ u')
    (h2 : u' + w' ≤ u + w) : w' * f u / 2 ≤ ∫ x in u'..u' + w', f x ∧
      ∫ x in u'..u' + w', f x ≤ 2 * (w' * f u) := by
  have hle : u' ≤ u' + w' := by linarith
  have hu : u ∈ Icc u (u + w) := ⟨le_rfl, by linarith [h.pos]⟩
  have hi : IntervalIntegrable f volume u' (u' + w') := hf.integrable.intervalIntegrable
  have hs : ∀ x ∈ Icc u' (u' + w'), x ∈ Icc u (u + w) := fun x hx =>
    ⟨h1.trans hx.1, hx.2.trans h2⟩
  have g1 := intervalIntegral.integral_mono_on (f := fun _ => f u / 2) hle
    intervalIntegrable_const hi fun x hx => by linarith [h.flat.ratio u hu x (hs x hx)]
  have g2 := intervalIntegral.integral_mono_on (g := fun _ => 2 * f u) hle hi
    intervalIntegrable_const fun x hx => h.flat.ratio x (hs x hx) u hu
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at g1 g2
  exact ⟨by linarith, by linarith⟩

/-- The blocks of a piece have about the same size. -/
theorem Good.block (h : Good f u w) (hf : Density f) (hK : 0 < K) (i : Fin K) :
    Good f (u + i * (w / K)) (w / K) ∧ size f n u w / (4 * K) ≤ size f n (u + i * (w / K)) (w / K) ∧
      size f n (u + i * (w / K)) (w / K) ≤ 4 * size f n u w / K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hw := h.pos
  have hd : 0 < w / K := by positivity
  have h0 : ((i : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast i.2
  have h1 : u ≤ u + i * (w / K) := le_add_of_nonneg_right (by positivity)
  have h2 : u + i * (w / K) + w / K ≤ u + w := by
    have h3 := mul_le_mul_of_nonneg_right h0 hd.le
    rw [mul_div_cancel₀ _ hK'.ne'] at h3
    linarith
  obtain ⟨g1, g2⟩ := h.mass hf hd h1 h2
  obtain ⟨g3, g4⟩ := h.mass hf hw le_rfl le_rfl
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨h.sub hd h1 h2, ?_, ?_⟩
  · rw [size, size, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ g1) hn
    rw [div_le_iff₀ (by positivity)]
    refine g4.trans (le_of_eq ?_)
    field_simp; ring
  · rw [size, size, mul_left_comm, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (g2.trans ?_) hn
    rw [le_div_iff₀ hK']
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left g3 zero_le_four)
    field_simp; ring

theorem blocks_cover (hw : 0 < w) (hK : 0 < K) :
    Ico u (u + w) ⊆ ⋃ i : Fin K, Ico (u + i * (w / K)) (u + i * (w / K) + w / K) := by
  intro x hx
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hd : 0 < w / K := by positivity
  have h0 : 0 ≤ (x - u) / (w / K) := div_nonneg (by linarith [hx.1]) hd.le
  have h1 : (x - u) / (w / K) < K := by
    rw [div_lt_iff₀ hd, mul_div_cancel₀ _ hK'.ne']; linarith [hx.2]
  refine mem_iUnion.2 ⟨⟨⌊(x - u) / (w / K)⌋₊, (Nat.floor_lt h0).2 h1⟩, ?_, ?_⟩
  · have := (le_div_iff₀ hd).1 (Nat.floor_le h0)
    simp only; linarith
  · have := (div_lt_iff₀ hd).1 (Nat.lt_floor_add_one ((x - u) / (w / K)))
    simp only; linarith

theorem blocks_disjoint (hw : 0 < w) :
    Pairwise fun i j : Fin K => Disjoint (Ico (u + i * (w / K)) (u + i * (w / K) + w / K))
      (Ico (u + j * (w / K)) (u + j * (w / K) + w / K)) := by
  have key : ∀ i j : Fin K, i < j → Disjoint (Ico (u + i * (w / K)) (u + i * (w / K) + w / K))
      (Ico (u + j * (w / K)) (u + j * (w / K) + w / K)) := fun i j hij => by
    refine disjoint_left.2 fun x hx hy => ?_
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ w / K by positivity)
    linarith [hx.2, hy.1]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  exacts [key i j h, (key j i h).symm]

theorem meets_iUnion (X : Fin n → ℝ) (B : Bins) (S : Fin K → Set ℝ) :
    meets X B (⋃ i, S i) ≤ ∑ i, meets X B (S i) := by
  classical
  have key : ∀ s : Finset (Fin K), meets X B (⋃ i ∈ s, S i) ≤ ∑ i ∈ s, meets X B (S i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [meets, meetBins]
    | insert i s hi ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
      exact (meets_union X B _ _).trans (Nat.add_le_add_left ih _)
  simpa using key Finset.univ

/-! ### The statement -/

/-- At most `c` bins meet `S`, for all fits close enough to the least loss. -/
def AtMost (D : Set ℝ) (f : ℝ → ℝ) (S : Set ℝ) (c : ℝ) (X : Fin n → ℝ) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B → (meets X B S : ℝ) ≤ c

theorem AtMost.mono {S S' : Set ℝ} {c c' : ℝ} {X : Fin n → ℝ} (h : AtMost D f S' c X) (hS : S ⊆ S')
    (hc : c ≤ c') : AtMost D f S c' X := by
  obtain ⟨τ, hτ, h⟩ := h
  exact ⟨τ, hτ, fun B hB => (Nat.cast_le.2 (meets_mono hS)).trans ((h B hB).trans hc)⟩

def Weak (κ : ℝ) : Prop := ∃ C c ν₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ ν₀ ∧ ∀ (D : Set ℝ) (f : ℝ → ℝ),
  Density f → D.OrdConnected → ∀ u w, Good f u w → ∀ n : ℕ, ν₀ ≤ size f n u w →
    (samples f n).real {X | ¬AtMost D f (Ico u (u + w)) (C * size f n u w ^ κ) X} ≤
      Real.exp (-(size f n u w ^ c))

theorem Weak.mono (h : Weak κ) {κ' : ℝ} (hκ : κ ≤ κ') : Weak κ' := by
  obtain ⟨C, c, ν₀, hC, hc, hν, h⟩ := h
  refine ⟨C, c, ν₀, hC, hc, hν, fun D f hf hD u w hg n hn => ?_⟩
  have := hf.prob_samples n
  have h2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hν.trans hn) hκ) hC.le
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (h D f hf hD u w hg n hn)
  exact fun X (hX : ¬_) h1 => hX (AtMost.mono h1 subset_rfl h2)

theorem Good.real (h : Good f u w) (hf : Density f) (n : ℕ) :
    n * (tailLaw f).real (Ico u (u + w)) = size f n u w := by
  rw [(h.win hf).real, size]

/-- The number of observations is a bound. -/
theorem weak_one : Weak 1 := by
  refine ⟨2, 1 / 2, 256, two_pos, by norm_num, by norm_num, fun D f hf hD u w hg n hn => ?_⟩
  have := hf.prob_samples n
  have := hf.tail
  have h1 := tally_many (n := n) (P := tailLaw f) (S := Ico u (u + w)) measurableSet_Ico
    zero_le_one le_rfl
  rw [hg.real hf] at h1
  set ν := size f n u w
  have hν : 0 < ν := by linarith
  refine (measureReal_mono (fun X hX => ?_) (measure_ne_top _ _)).trans (h1.trans ?_)
  · by_contra h2
    refine hX ⟨1, one_pos, fun B hB => ?_⟩
    have h2 : ¬(1 + 1) * ν ≤ (tally X (Ico u (u + w)) : ℝ) := h2
    have h3 : (meets X B (Ico u (u + w)) : ℝ) ≤ tally X (Ico u (u + w)) := by
      exact_mod_cast meets_le_tally hB.1.1 _
    rw [Real.rpow_one]; linarith
  · refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by positivity)]
    nlinarith

end TameBins.Sure
