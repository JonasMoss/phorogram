module

public import PseudoRegular.ThinCut
import Mathlib.Tactic

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {A D Z : Set ℝ} {B X Y : Bins} {a b s : ℝ} {r : Bool}

open scoped Classical

/-- The indicator that this tile is visited. Real valued for direct integration. -/
def thinVisit (Z : Set ℝ) : ℝ := if Z.Nonempty then 1 else 0

theorem thinVisit_nonneg (Z : Set ℝ) : 0 ≤ thinVisit Z := by
  unfold thinVisit
  split <;> norm_num

theorem thinVisit_le_one (Z : Set ℝ) : thinVisit Z ≤ 1 := by
  unfold thinVisit
  split <;> norm_num

theorem thinCost_cut_visit (r : Bool) (hs : 0 ≤ s) (hA : IsCompact A) (hD : IsCompact D)
    (hsep : ∀ x ∈ A, ∀ y ∈ D, x ≤ y) :
    thinCost r s A + thinCost r s D - 7*s*thinVisit D ≤ thinCost r s (A ∪ D) ∧
    thinCost r s (A ∪ D) ≤ thinCost r s A + thinCost r s D + s*thinVisit D := by
  rcases D.eq_empty_or_nonempty with rfl|hn
  · simp [thinVisit,thinCost_subsingleton r hs subsingleton_empty]
  simpa [thinVisit, hn] using thinCost_cut' r hs hA hD hsep

theorem thin_compact_restrict (h : IsCompact (Z ∩ Icc a b)) {x y : ℝ} (hx : a ≤ x)
    (hy : y ≤ b) : IsCompact (Z ∩ Icc x y) := by
  simpa only [inter_assoc,inter_eq_self_of_subset_right (Icc_subset_Icc hx hy)] using
    h.inter_right (isClosed_Icc (a := x) (b := y))

/-- Sum over arbitrary consecutive closed intervals. A meeting point can occur
in both pieces. Empty pieces add no penalty. -/
theorem thinCost_chain (r : Bool) (hs : 0 ≤ s) {u : ℕ → ℝ} (hu : Monotone u) (m : ℕ)
    (hZ : IsCompact (Z ∩ Icc (u 0) (u m))) :
    (∑ i ∈ Finset.range m, thinCost r s (Z ∩ Icc (u i) (u (i+1)))) -
        7*s*(∑ i ∈ Finset.range m, thinVisit (Z ∩ Icc (u i) (u (i+1))))
      ≤ thinCost r s (Z ∩ Icc (u 0) (u m)) ∧
    thinCost r s (Z ∩ Icc (u 0) (u m)) ≤
      (∑ i ∈ Finset.range m, thinCost r s (Z ∩ Icc (u i) (u (i+1)))) +
        s*(∑ i ∈ Finset.range m, thinVisit (Z ∩ Icc (u i) (u (i+1)))) := by
  induction m with
  | zero =>
    have h0 : (Z ∩ Icc (u 0) (u 0)).Subsingleton := by
      intro x hx y hy
      exact (le_antisymm hx.2.2 hx.2.1).trans (le_antisymm hy.2.2 hy.2.1).symm
    rw [thinCost_subsingleton r hs h0]
    simp
  | succ m ih =>
    have h0 := hu (Nat.zero_le m)
    have h1 := hu (Nat.le_succ m)
    have hA := thin_compact_restrict hZ le_rfl h1
    have hD := thin_compact_restrict hZ h0 le_rfl
    obtain ⟨hl,hr⟩ := ih hA
    obtain ⟨hl',hr'⟩ := thinCost_cut_visit r hs hA hD (fun _ hx _ hy => hx.2.2.trans hy.2.1)
    rw [← inter_union_distrib_left, Icc_union_Icc_eq_Icc h0 h1] at hl' hr'
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    constructor
    · linarith only [hl,hl']
    linarith only [hr,hr']

/-- Closed tile with index i, left endpoint t+i*d and length d. -/
def thinTile (Z : Set ℝ) (t d : ℝ) (i : ℕ) : Set ℝ :=
  Z ∩ Icc (t+i*d) (t+i*d+d)

variable {d : ℝ}

theorem thinCost_tile (r : Bool) (hs : 0 ≤ s) (t : ℝ) (hd : 0 ≤ d) (m : ℕ)
    (hZ : IsCompact (Z ∩ Icc t (t+m*d))) :
    (∑ i ∈ Finset.range m, thinCost r s (thinTile Z t d i)) -
        7*s*(∑ i ∈ Finset.range m, thinVisit (thinTile Z t d i))
      ≤ thinCost r s (Z ∩ Icc t (t+m*d)) ∧
    thinCost r s (Z ∩ Icc t (t+m*d)) ≤
      (∑ i ∈ Finset.range m, thinCost r s (thinTile Z t d i)) +
        s*(∑ i ∈ Finset.range m, thinVisit (thinTile Z t d i)) := by
  have hu : Monotone (fun i : ℕ => t+i*d) := by
    intro i j hij
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hd) t
  simpa only [thinTile, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero,
    add_mul, one_mul, ← add_assoc] using thinCost_chain r hs hu m (Z := Z) (by simpa using hZ)

theorem thinCost_tile_abs (r : Bool) (hs : 0 ≤ s) (t : ℝ) (hd : 0 ≤ d) (m : ℕ)
    (hZ : IsCompact (Z ∩ Icc t (t+m*d))) :
    |thinCost r s (Z ∩ Icc t (t+m*d)) -
      (∑ i ∈ Finset.range m, thinCost r s (thinTile Z t d i))|
      ≤ 7*s*(∑ i ∈ Finset.range m, thinVisit (thinTile Z t d i)) := by
  obtain ⟨hl,hr⟩ := thinCost_tile r hs t hd m hZ
  have hp := mul_nonneg hs (Finset.sum_nonneg (s := Finset.range m)
    (fun i _ => thinVisit_nonneg (thinTile Z t d i)))
  rw [abs_le]
  constructor <;> linarith

/-- One-bin estimate, including the visit indicator and the degenerate cases. -/
theorem thinCost_le_visit (r : Bool) (hs : 0 ≤ s) {t : ℝ} (hZ : IsCompact Z)
    (hi : Z ⊆ Icc t (t+d)) :
    thinCost r s Z ≤ (d^3/12 + s) * thinVisit Z := by
  rcases Z.eq_empty_or_nonempty with rfl|hn
  · simp [thinVisit,thinCost_subsingleton r hs subsingleton_empty]
  rw [thinVisit,ite_eq_left hn,mul_one]
  have hl := (hi (hZ.sInf_mem hn)).1
  have hu := (hi (hZ.sSup_mem hn)).2
  have hx := csInf_le hZ.bddBelow (hZ.sSup_mem hn)
  rcases hx.eq_or_lt with he|hlt
  · have hsub : Z.Subsingleton := by
      intro x hx y hy
      have h (z : ℝ) (hz : z ∈ Z) : z = sInf Z :=
        le_antisymm ((le_csSup hZ.bddAbove hz).trans he.ge) (csInf_le hZ.bddBelow hz)
      exact (h x hx).trans (h y hy).symm
    rw [thinCost_subsingleton r hs hsub]
    have hd : 0 ≤ d := by linarith
    positivity
  have hc := thinRaw_le (r := r) hs (ThinCover.one hZ hn hlt)
  have hcount : thinCount r {(sInf Z,sSup Z)} ≤ 1 := by
    cases r
    · exact le_rfl
    simpa [thinCount] using runs_le_card {(sInf Z,sSup Z)}
  have hcount' : (thinCount r {(sInf Z,sSup Z)} : ℝ) ≤ 1 := by exact_mod_cast hcount
  have hp : (sSup Z-sInf Z)^3 ≤ d^3 := pow_le_pow_left₀ (sub_nonneg.mpr hx) (by linarith) _
  simp only [thinCubes,Finset.sum_singleton] at hc
  rw [thinCost]
  linarith only [hc,hp,thinRaw_nonneg (r := false) (le_refl 0) hZ,
    mul_le_mul_of_nonneg_left hcount' hs]

theorem thinTile_compact (t : ℝ) (hd : 0 ≤ d) (m : ℕ)
    (hZ : IsCompact (Z ∩ Icc t (t+m*d))) {i : ℕ} (hi : i < m) :
    IsCompact (thinTile Z t d i) := by
  refine thin_compact_restrict hZ (le_add_of_nonneg_right (by positivity)) ?_
  have hx := mul_le_mul_of_nonneg_right
    (show (i:ℝ) + 1 ≤ m by exact_mod_cast hi) hd
  linarith

theorem thinCost_tile_visit (r : Bool) (hs : 0 ≤ s) (t : ℝ) (hd : 0 ≤ d) (m : ℕ)
    (hZ : IsCompact (Z ∩ Icc t (t+m*d))) :
    thinCost r s (Z ∩ Icc t (t+m*d)) ≤
      (d^3/12 + 2*s)*(∑ i ∈ Finset.range m, thinVisit (thinTile Z t d i)) := by
  refine (thinCost_tile r hs t hd m hZ).2.trans ?_
  rw [show d^3/12 + 2*s = d^3/12 + s + s by ring,add_mul]
  refine add_le_add_left ?_ _
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  exact thinCost_le_visit r hs (thinTile_compact t hd m hZ (Finset.mem_range.mp hi))
    (t := t+i*d) inter_subset_right

end OracleCount.PseudoRegular
