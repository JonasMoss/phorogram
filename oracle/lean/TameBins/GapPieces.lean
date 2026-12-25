module

public import TameBins.RestCuts
public import TameBins.RestFlat
public import TameBins.RestMain
import Mathlib.Tactic

/-!
# The gap from the pieces, for one sample

The line is cut into arms, windows and flat intervals as in `RestCuts.lean`. Let the numbers of bins
of any two best histograms differ by at most `ε` in each arm and each window, and let the comparison
on each flat interval hold with the error `ε` (`FlatOk`). Then the greatest count minus the least one
is the sum of the greatest counts of the problems on the flat intervals, up to a number of errors `ε`
and a constant (`gap_pieces`). For the lower bound, all flat intervals are filled one after the other
(`fill_all`). This does not change the knots outside of them.
-/

open Set
noncomputable section
@[expose] public section
namespace TameBins.Agree
open FreeCuts (Knot below)
open OracleCount (draw)
open OracleCount.CLT (winHi)
open Rest (inside cl lo hi Ix curvedGaps allCuts)
open Gap (IsBest)
open _root_.TameBins.Normal

variable {f : ℝ → ℝ} {n : ℕ} {D : Set ℝ} {X : Fin n → ℝ} {K : ℕ} {J : Fin K → Set ℝ} {Z : Finset ℝ}
  {c d : EReal × EReal → ℝ} {s t : List Knot} {ε : ℝ}

/-- The comparison on the flat interval `J` for one sample, as in `Rest.FlatCompare`. -/
def FlatOk (f : ℝ → ℝ) (D J : Set ℝ) (X : Fin n → ℝ) (ε : ℝ) : Prop := ∀ s, IsBest f D X s →
  (inside (Icc (sInf J) (sSup J)) s : ℝ) ≤ onFlat winHi f J n (draw n X) + ε ∧
  (∃ s', IsBest f D X s' ∧ (∀ z ∈ s, z ∈ s') ∧ (∀ z ∈ s', z ∉ s → z.1 ∈ J) ∧
    onFlat winHi f J n (draw n X) - ε ≤ inside (Icc (sInf J) (sSup J)) s') ∧
  ∃ s', IsBest f D X s' ∧ (∀ z, z.1 ∉ Icc (sInf J) (sSup J) → (z ∈ s' ↔ z ∈ s)) ∧
    inside (Icc (sInf J) (sSup J)) s' ≤ 1

/-- A flat interval has no point in the closure of another one. -/
theorem flat_apart (hf : Density f) (hJ : Flats f J) {j k : Fin K} (h : j ≠ k) :
    Disjoint (J j) (Icc (sInf (J k)) (sSup (J k))) := by
  obtain ⟨-, -, hab, eJ, -⟩ := (hJ.flat k).shape hf
  have h1 := (flats_disjoint hJ h).closure_right (hJ.flat j).isOpen
  rw [eJ, closure_Ioo hab.ne] at h1
  exact h1

/-- **All flat intervals are filled.** -/
theorem fill_all (hf : Density f) (hJ : Flats f J) (hF : ∀ k, FlatOk f D (J k) X ε)
    (hs : IsBest f D X s) (S : Finset (Fin K)) : ∃ s', IsBest f D X s' ∧ ∀ k ∈ S,
      onFlat winHi f (J k) n (draw n X) - ε ≤ inside (Icc (sInf (J k)) (sSup (J k))) s' := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨s, hs, by simp⟩
  | insert j S hj ih =>
    obtain ⟨s₁, h1, h2⟩ := ih
    obtain ⟨-, ⟨s₂, h3, h4, h5, h6⟩, -⟩ := hF j s₁ h1
    refine ⟨s₂, h3, fun k hk => ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact h6
    · have hne : j ≠ k := fun e => hj (e ▸ hk)
      have : inside (Icc (sInf (J k)) (sSup (J k))) s₁ = inside (Icc (sInf (J k)) (sSup (J k))) s₂ :=
        Rest.inside_congr ordConnected_Icc (Rest.core_steps h1.1) (Rest.core_steps h3.1) fun z hz =>
          ⟨h4 z, fun hz' => by
            by_contra h7
            exact disjoint_left.1 (flat_apart hf hJ hne) (h5 z hz' h7) hz⟩
      rw [← this]
      exact h2 k hk

/-- A best histogram with the least count has at most 7 bins in each flat interval. -/
theorem least_flat (hf : Density f) (hJ : Flats f J) {k : Fin K} (hF : FlatOk f D (J k) X ε)
    (hs : IsBest f D X s) (h : (Gap.cells n s).length = least f D X) :
    inside (Icc (sInf (J k)) (sSup (J k))) s ≤ 7 := by
  obtain ⟨-, -, hab, -, -⟩ := (hJ.flat k).shape hf
  obtain ⟨-, -, s', hs', h4, h5⟩ := hF s hs
  have c1 := Rest.core_steps hs.1
  have c2 := Rest.core_steps hs'.1
  have k1 := Rest.three_parts (n := n) c1 hab
  have k2 := Rest.three_parts (n := n) c2 hab
  have k3 := Rest.inside_congr (I := Iio (sInf (J k))) ordConnected_Iio c2 c1 fun z hz =>
    h4 z fun h => not_lt.2 h.1 hz
  have k4 := Rest.inside_congr (I := Ioi (sSup (J k))) ordConnected_Ioi c2 c1 fun z hz =>
    h4 z fun h => not_lt.2 h.2 hz
  have k5 := least_le (hs'.mem_best hf)
  omega

/-- **The gap from the pieces.** -/
theorem gap_pieces (h : Rest.Cuts f J Z c d) (hX : ∀ i, f (X i) ≠ 0 ∧ X i ∉ Z)
    (hs : IsBest f D X s) (hs' : (Gap.cells n s).length = least f D X)
    (ht : IsBest f D X t) (ht' : (Gap.cells n t).length = greatest f D X)
    (hP : ∀ i : curvedGaps f Z × Fin 3, ∀ u u', IsBest f D X u → IsBest f D X u' →
      |(inside (cl (lo (f := f) (Z := Z) J c d (.inl i)) (hi (f := f) (Z := Z) J c d (.inl i))) u : ℝ) -
        inside (cl (lo (f := f) (Z := Z) J c d (.inl i)) (hi (f := f) (Z := Z) J c d (.inl i))) u'| ≤ ε)
    (hF : ∀ k, FlatOk f D (J k) X ε) :
    |(greatest f D X : ℝ) - least f D X - ∑ k, onFlat winHi f (J k) n (draw n X)| ≤
      Fintype.card (Ix f Z K) * ε + (2 * ((allCuts f Z c d).card + 2) + 7 * K) := by
  classical
  have hf := h.density
  have hJ := h.flats
  have count {u} (hu : IsBest f D X u) := abs_le.1 (h.count hX hu.1)
  simp only [Fintype.sum_sum_type] at count
  have fl (k : Fin K) : cl (lo (f := f) (Z := Z) J c d (.inr k)) (hi (f := f) (Z := Z) J c d (.inr k)) =
      Icc (sInf (J k)) (sSup (J k)) := Rest.cl_coe _ _
  simp only [fl] at count
  set W : List Knot → ℝ := fun u => ∑ i : curvedGaps f Z × Fin 3,
    (inside (cl (lo (f := f) (Z := Z) J c d (.inl i)) (hi (f := f) (Z := Z) J c d (.inl i))) u : ℝ)
  set F : List Knot → ℝ := fun u => ∑ k, (inside (Icc (sInf (J k)) (sSup (J k))) u : ℝ)
  set M := ∑ k, onFlat winHi f (J k) n (draw n X)
  set B : ℝ := (allCuts f Z c d).card + 2
  have hcard : (Fintype.card (Ix f Z K) : ℝ) = Fintype.card (curvedGaps f Z × Fin 3) + K := by
    rw [Fintype.card_sum, Fintype.card_fin]; push_cast; rfl
  have hW {u u'} (hu : IsBest f D X u) (hu' : IsBest f D X u') :
      W u - W u' ≤ Fintype.card (curvedGaps f Z × Fin 3) * ε := by
    simp only [W]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun i _ => (le_abs_self _).trans (hP i u u' hu hu')).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  obtain ⟨t', ht1, ht2⟩ := fill_all hf hJ hF hs Finset.univ
  have f1 : F t ≤ M + K * ε := by
    refine (Finset.sum_le_sum fun k _ => (hF k t ht).1).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have f2 : M - K * ε ≤ F t' := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun k _ => ht2 k (Finset.mem_univ k))
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have f3 : F s ≤ 7 * K := by
    refine (Finset.sum_le_sum (g := fun _ => (7 : ℝ)) fun k _ => ?_).trans (le_of_eq ?_)
    · exact_mod_cast least_flat hf hJ (hF k) hs hs'
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_comm]
  have f4 : 0 ≤ F s := Finset.sum_nonneg fun k _ => Nat.cast_nonneg _
  have g1 : ((Gap.cells n t').length : ℝ) ≤ greatest f D X := by
    exact_mod_cast le_greatest (ht1.mem_best hf)
  obtain ⟨a1, a2⟩ := count hs
  obtain ⟨b1, b2⟩ := count ht
  obtain ⟨c1, c2⟩ := count ht1
  rw [hs'] at a1 a2
  rw [ht'] at b1 b2
  have w1 := hW ht hs
  have w2 := hW hs ht1
  rw [hcard, abs_le]
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  change -B ≤ _ - (W s + F s) at a1
  change _ - (W s + F s) ≤ B at a2
  change _ - (W t + F t) ≤ B at b2
  change -B ≤ _ - (W t' + F t') at c1
  constructor <;> linarith

end TameBins.Agree
