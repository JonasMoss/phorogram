module

public import BorelCounts.Gaps
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! Deterministic comparison on a block where the fitted curve is nearly level. Time runs
over `[0,n]`, with observations `z i`. The knot ranks agree with the renewal ranks of the
constant level, except for ranks near an observation and at most two ranks at the edges. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount
variable {n : ℕ} {z : Fin n → ℝ} {B : ℝ → ℝ} {S : Finset ℤ} {y : ℤ → ℝ}

def countLt (z : Fin n → ℝ) (t : ℝ) : ℕ := (Finset.univ.filter fun i => z i < t).card

def countLe (z : Fin n → ℝ) (t : ℝ) : ℕ := (Finset.univ.filter fun i => z i ≤ t).card

theorem count_const {a c s t : ℝ} (h : ∀ i, z i ∉ Icc a c) (hs : s ∈ Icc a c) (ht : t ∈ Icc a c) :
    countLt z s = countLe z t := by
  unfold countLt countLe
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hi := h i
  simp only [mem_Icc, not_and, not_le] at hi
  constructor
  · intro h'
    by_contra! h''
    linarith [hi (by linarith [ht.1]), hs.2]
  · intro h'
    by_contra! h''
    linarith [hi (by linarith [hs.1]), ht.2]

/-- What the block argument uses of a fit. `B` is the fitted count, `S` the set of knot
ranks and `y r` the leftmost knot of rank `r`. -/
structure FitData (z : Fin n → ℝ) (B : ℝ → ℝ) (S : Finset ℤ) (y : ℤ → ℝ) : Prop where
  cont : ContinuousOn B (Icc 0 n)
  mono : MonotoneOn B (Icc 0 n)
  range : ∀ r ∈ S, y r ∈ Icc (0 : ℝ) n
  value : ∀ r ∈ S, B (y r) = r
  lower : ∀ r ∈ S, (countLt z (y r) : ℤ) ≤ r
  upper : ∀ r ∈ S, r ≤ countLe z (y r)
  contact : ∀ t ∈ Ico (0 : ℝ) n, B t = countLe z t → ∃ r ∈ S, (r : ℝ) = B t ∧ y r ≤ t

theorem FitData.order (h : FitData z B S y) {r s : ℤ} (hr : r ∈ S) (hs : s ∈ S) (hrs : r ≤ s) :
    y r ≤ y s := by
  rcases hrs.eq_or_lt with rfl | hlt
  · rfl
  by_contra! hgt
  have := h.mono (h.range s hs) (h.range r hr) hgt.le
  rw [h.value r hr, h.value s hs] at this
  have : s ≤ r := by exact_mod_cast this
  omega

/-- Lattice time of index `i` in the block after `z₀`, with phase `φ`. -/
def latticeTime (z₀ φ : ℝ) (i : ℤ) : ℝ := z₀ + i - φ

/-- Ranks attained at their lattice times. -/
def hits (z : Fin n → ℝ) (b : ℕ) (z₀ φ : ℝ) (r₀ : ℤ) : Finset ℤ :=
  (Finset.Icc (r₀ + 1) (r₀ + b)).filter fun r =>
    (countLe z (latticeTime z₀ φ (r - r₀)) : ℤ) = r

/-- Observations close to a lattice time of the block. -/
def closeObs (z : Fin n → ℝ) (b : ℕ) (z₀ φ d : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ j ∈ Finset.Icc (1 : ℤ) b,
    z i ∈ Icc (latticeTime z₀ φ j - d) (latticeTime z₀ φ j + d)

theorem exceptional_card (b : ℕ) (z₀ φ d : ℝ) (r₀ : ℤ) (hd : 2 * d < 1) :
    ((Finset.Icc (r₀ + 1) (r₀ + b)).filter fun r => ∃ i,
      z i ∈ Icc (latticeTime z₀ φ (r - r₀) - d) (latticeTime z₀ φ (r - r₀) + d)).card ≤
      (closeObs z b z₀ φ d).card := by
  classical
  let E := (Finset.Icc (r₀ + 1) (r₀ + b)).filter fun r => ∃ i,
    z i ∈ Icc (latticeTime z₀ φ (r - r₀) - d) (latticeTime z₀ φ (r - r₀) + d)
  have hex : ∀ r : E, ∃ i, z i ∈ Icc (latticeTime z₀ φ (r - r₀) - d)
      (latticeTime z₀ φ (r - r₀) + d) := fun r => (Finset.mem_filter.mp r.2).2
  choose g hg using hex
  change E.card ≤ _
  rw [← Finset.card_attach]
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · intro r _
    have hr := Finset.mem_Icc.mp (Finset.mem_filter.mp r.2).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r - r₀,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hg r⟩
  · intro r _ s _ hrs
    have h₁ := hg r
    have h₂ := hg s
    rw [hrs] at h₁
    unfold latticeTime at h₁ h₂
    push_cast at h₁ h₂
    have h₃ : ((r : ℤ) : ℝ) - (s : ℤ) < 1 := by linarith [h₁.1, h₂.2]
    have h₄ : ((s : ℤ) : ℝ) - (r : ℤ) < 1 := by linarith [h₂.1, h₁.2]
    have h₅ : (r : ℤ) - s < 1 := by exact_mod_cast h₃
    have h₆ : (s : ℤ) - r < 1 := by exact_mod_cast h₄
    exact Subtype.ext (by omega)

theorem edge_card (c d : ℝ) (hd : 2 * d < 1) (E : Finset ℤ) (h : ∀ r ∈ E, |(r : ℝ) - c| ≤ d) :
    E.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun r hr s hs => ?_
  have h₁ := abs_le.mp (h r hr)
  have h₂ := abs_le.mp (h s hs)
  have h₃ : (r : ℝ) - s < 1 := by linarith
  have h₄ : (s : ℝ) - r < 1 := by linarith
  have h₅ : r - s < 1 := by exact_mod_cast h₃
  have h₆ : s - r < 1 := by exact_mod_cast h₄
  omega

/-- **Block comparison.** Where the fitted curve stays within `2d` of one level, the knot
ranks and the ranks attained at lattice times differ by the observations close to a lattice
time and at most two edge ranks. -/
theorem FitData.block_compare (h : FitData z B S y) {b : ℕ} {z₀ φ d : ℝ} {r₀ : ℤ}
    (hφ : φ ∈ Ico (0 : ℝ) 1) (hd : 0 < d) (hd' : 6 * d < 1) (h0 : 0 ≤ z₀) (h1 : z₀ + b ≤ n)
    (hlev : ∀ t ∈ Ioc z₀ (z₀ + b), |B t - t - (r₀ + φ - z₀)| ≤ 2 * d) :
    (symmDiff (S.filter fun r => y r ∈ Ioc z₀ (z₀ + b)) (hits z b z₀ φ r₀)).card ≤
      (closeObs z b z₀ φ (3 * d)).card + 2 := by
  classical
  let τ : ℤ → ℝ := fun r => latticeTime z₀ φ (r - r₀)
  have hτ (r : ℤ) : τ r = r - (r₀ + φ - z₀) := by simp only [τ, latticeTime]; push_cast; ring
  let E := (Finset.Icc (r₀ + 1) (r₀ + b)).filter fun r => ∃ i,
    z i ∈ Icc (latticeTime z₀ φ (r - r₀) - 3 * d) (latticeTime z₀ φ (r - r₀) + 3 * d)
  let D := symmDiff (S.filter fun r => y r ∈ Ioc z₀ (z₀ + b)) (hits z b z₀ φ r₀)
  let L := D.filter fun r => |τ r - z₀| ≤ 3 * d
  let U := D.filter fun r => |τ r - (z₀ + b)| ≤ 3 * d
  have hE : E.card ≤ (closeObs z b z₀ φ (3 * d)).card :=
    exceptional_card b z₀ φ (3 * d) r₀ (by linarith)
  have hL : L.card ≤ 1 := edge_card (z₀ + (r₀ + φ - z₀)) (3 * d) (by linarith) L fun r hr => by
    have := (Finset.mem_filter.mp hr).2
    rw [hτ] at this
    convert this using 2; ring
  have hU : U.card ≤ 1 := edge_card (z₀ + b + (r₀ + φ - z₀)) (3 * d) (by linarith) U fun r hr => by
    have := (Finset.mem_filter.mp hr).2
    rw [hτ] at this
    convert this using 2; ring
  -- Outside the exceptional windows the count is constant near the lattice time.
  have hfree {r : ℤ} (hr : r ∈ Finset.Icc (r₀ + 1) (r₀ + b)) (hrE : r ∉ E) :
      ∀ i, z i ∉ Icc (τ r - 3 * d) (τ r + 3 * d) := fun i hi =>
    hrE (Finset.mem_filter.mpr ⟨hr, i, hi⟩)
  have hsub : D ⊆ E ∪ (L ∪ U) := by
    intro r hrD
    by_contra hnot
    simp only [Finset.mem_union, not_or] at hnot
    obtain ⟨hrE, hrL, hrU⟩ := hnot
    have hL' : 3 * d < |τ r - z₀| := not_le.mp fun h' => hrL (Finset.mem_filter.mpr ⟨hrD, h'⟩)
    have hU' : 3 * d < |τ r - (z₀ + b)| := not_le.mp fun h' =>
      hrU (Finset.mem_filter.mpr ⟨hrD, h'⟩)
    rcases Finset.mem_symmDiff.mp hrD with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · obtain ⟨hrS, hy⟩ := Finset.mem_filter.mp h₁
      have hclose : |y r - τ r| ≤ 2 * d := by
        have := hlev _ hy
        rw [h.value r hrS] at this
        rw [hτ, abs_sub_comm]
        convert this using 2; ring
      have hc := abs_le.mp hclose
      have hr : r ∈ Finset.Icc (r₀ + 1) (r₀ + b) := by
        rw [Finset.mem_Icc]
        constructor
        · by_contra! hlt
          have : (r : ℝ) ≤ r₀ := by exact_mod_cast (show r ≤ r₀ by omega)
          have h₃ : τ r ≤ z₀ := by rw [hτ]; linarith [hφ.1]
          rw [abs_of_nonpos (by linarith)] at hL'
          linarith [hy.1]
        · by_contra! hlt
          have : (r₀ : ℝ) + b + 1 ≤ r := by exact_mod_cast (show r₀ + b + 1 ≤ r by omega)
          have h₃ : z₀ + b ≤ τ r := by rw [hτ]; linarith [hφ.2]
          rw [abs_of_nonneg (by linarith)] at hU'
          linarith [hy.2]
      have hf := hfree hr hrE
      have hyI : y r ∈ Icc (τ r - 3 * d) (τ r + 3 * d) := ⟨by linarith, by linarith⟩
      have hτI : τ r ∈ Icc (τ r - 3 * d) (τ r + 3 * d) := ⟨by linarith, by linarith⟩
      refine h₂ (Finset.mem_filter.mpr ⟨hr, ?_⟩)
      have e₁ := count_const hf hyI hyI
      have e₂ := count_const hf hyI hτI
      have l₁ := h.lower r hrS
      have l₂ := h.upper r hrS
      change (countLe z (τ r) : ℤ) = r
      omega
    · obtain ⟨hr, hcount⟩ := Finset.mem_filter.mp h₁
      change (countLe z (τ r) : ℤ) = r at hcount
      have hr' := Finset.mem_Icc.mp hr
      have hlo : z₀ - φ + 1 ≤ τ r := by
        have : (r₀ : ℝ) + 1 ≤ r := by exact_mod_cast hr'.1
        rw [hτ]; linarith
      have hhi : τ r ≤ z₀ + b := by
        have : (r : ℝ) ≤ r₀ + b := by exact_mod_cast hr'.2
        rw [hτ]; linarith [hφ.1]
      rw [abs_of_nonneg (by linarith [hφ.2])] at hL'
      rw [abs_of_nonpos (by linarith)] at hU'
      have ha : τ r - 3 * d ∈ Ioc z₀ (z₀ + b) := ⟨by linarith, by linarith⟩
      have hc : τ r + 3 * d ∈ Ioc z₀ (z₀ + b) := ⟨by linarith, by linarith⟩
      have hBa : B (τ r - 3 * d) < r := by
        have := (abs_le.mp (hlev _ ha)).2
        rw [hτ] at this ⊢; linarith
      have hBc : (r : ℝ) < B (τ r + 3 * d) := by
        have := (abs_le.mp (hlev _ hc)).1
        rw [hτ] at this ⊢; linarith
      have hsubI : Icc (τ r - 3 * d) (τ r + 3 * d) ⊆ Icc (0 : ℝ) n :=
        Icc_subset_Icc (by linarith [ha.1]) (by linarith [hc.2])
      obtain ⟨t, ht, hBt⟩ := intermediate_value_Icc (by linarith : τ r - 3 * d ≤ τ r + 3 * d)
        (h.cont.mono hsubI) ⟨hBa.le, hBc.le⟩
      have hτI : τ r ∈ Icc (τ r - 3 * d) (τ r + 3 * d) := ⟨by linarith, by linarith⟩
      have hf := hfree hr hrE
      have e₁ := count_const hf ht ht
      have e₂ := count_const hf ht hτI
      have htn : t < n := by
        refine lt_of_lt_of_le ?_ (hc.2.trans h1)
        refine lt_of_le_of_ne ht.2 fun h' => ?_
        rw [← h', hBt] at hBc
        exact lt_irrefl _ hBc
      obtain ⟨s, hs, hsv, hys⟩ := h.contact t ⟨(hsubI ht).1, htn⟩ (by
        rw [hBt, ← e₁, e₂]; exact_mod_cast hcount.symm)
      have hsr : s = r := by rw [hBt] at hsv; exact_mod_cast hsv
      subst hsr
      refine h₂ (Finset.mem_filter.mpr ⟨hs, ?_, by linarith [ht.2, hc.2]⟩)
      by_contra! hle
      have := h.mono (h.range s hs) (hsubI ⟨le_rfl, by linarith⟩)
        (show y s ≤ τ s - 3 * d by linarith [ha.1])
      rw [h.value s hs] at this
      linarith
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.card_union_le E (L ∪ U)
  have h₃ := Finset.card_union_le L U
  change D.card ≤ _
  omega

/-- The ranks of knots in a block are at most the observations in it plus one. -/
theorem FitData.block_card (h : FitData z B S y) (a c : ℝ) :
    (S.filter fun r => y r ∈ Ioc a c).card ≤
      (Finset.univ.filter fun i => z i ∈ Ioc a c).card + 1 := by
  classical
  have hsub : (S.filter fun r => y r ∈ Ioc a c) ⊆
      Finset.Icc (countLe z a : ℤ) (countLe z c) := by
    intro r hr
    obtain ⟨hrS, hy⟩ := Finset.mem_filter.mp hr
    have h₁ := h.lower r hrS
    have h₂ := h.upper r hrS
    have h₃ : countLe z a ≤ countLt z (y r) :=
      Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h' => lt_of_le_of_lt h' hy.1)
    have h₄ : countLe z (y r) ≤ countLe z c :=
      Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ h' => le_trans h' hy.2)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hc : countLe z c ≤ countLe z a + (Finset.univ.filter fun i => z i ∈ Ioc a c).card := by
    unfold countLe
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, mem_Ioc] at hi ⊢
    rcases le_or_gt (z i) a with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', hi⟩
  have := Finset.card_le_card hsub
  rw [Int.card_Icc] at this
  omega

end OracleCount
