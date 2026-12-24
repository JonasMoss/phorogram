module

public import HaarRisk.TreeBias
public import HaarRisk.FiniteTrees
import Mathlib.Tactic

/-! A uniform perturbation of the noise primitive moves the square root
of every minimum-width tree cost by at most twice that perturbation divided
by the minimum width. Weighted Cauchy–Schwarz permits zero costs. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open SharpRisk
variable {T : Tree} {η l r a ε : ℝ} {B C : ℝ → ℝ}

private theorem weighted_change (f : ℝ → ℝ) (m : ℝ) (hv : T.Valid η l r)
    (E : ℝ → ℝ → ℝ) (hadd : ∀ x t y, E x t + E t y = E x y)
    (h : ∀ e ∈ T.bins l r, ((B e.2-B e.1)-(C e.2-C e.1))^2/(e.2-e.1) ≤ E e.1 e.2)
    {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    y*z * T.fold (fun _ _ _ => 0) (treeCost f B m) l r ≤
      (y+z) * (z * T.fold (fun _ _ _ => 0) (treeCost f C m) l r +
        y * (E l r)) := by
  induction T generalizing l r with
  | leaf =>
    have h₀ := sub_pos.mpr hv.lt
    have hd' : ((B r-B l)-(C r-C l))^2/(r-l) ≤ E l r := h (l,r) (by simp [Tree.bins])
    have hi (u v : ℝ) : y*z * (u^2/(r-l)) ≤
        (y+z)*(z*(v^2/(r-l))+y*((u-v)^2/(r-l))) := by
      field_simp
      nlinarith only [sq_nonneg (z*v-y*(u-v))]
    have hb : 0 ≤ m^2 * bias f l r := mul_nonneg (sq_nonneg _) (bias_nonneg hv.lt.le)
    rw [Tree.fold,Tree.fold,treeCost,treeCost]
    linarith only [hi (B r-B l) (C r-C l),
      mul_le_mul_of_nonneg_left hd' (show 0 ≤ (y+z)*y by positivity),
      mul_nonneg (sq_nonneg z) hb]
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    rw [Tree.bins] at h
    obtain ⟨_,_,_,_,hL,hR⟩ := hv
    have left := ih hL (fun e he => h e (Finset.mem_union_left _ he))
    have right := jh hR (fun e he => h e (Finset.mem_union_right _ he))
    rw [Tree.fold,Tree.fold,zero_add,zero_add,← hadd l t r]
    linarith only [left,right]

theorem tree_sqrt_bound {u v K : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hk : 0 ≤ K)
    (h : ∀ y z : ℝ, 0 < y → 0 < z → y*z*u ≤ (y+z)*(z*v+y*K^2)) :
    Real.sqrt u - Real.sqrt v ≤ K := by
  by_contra! bad
  let δ := (Real.sqrt u - Real.sqrt v - K)/3
  let y := Real.sqrt v + δ
  let z := K + δ
  have hd : 0 < δ := by unfold δ; linarith
  have hy : 0 < y := by unfold y; positivity
  have hz : 0 < z := by unfold z; positivity
  have hv' : v ≤ y^2 := (Real.sq_sqrt hv).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right hd.le) 2)
  have hk' : K^2 ≤ z^2 := pow_le_pow_left₀ hk (le_add_of_nonneg_right hd.le) 2
  have h1 : y*z*u ≤ y*z*(y+z)^2 := by
    refine (h y z hy hz).trans ?_
    calc
      _ ≤ (y+z)*(z*y^2+y*z^2) := by gcongr
      _ = _ := by ring
  have h2 := le_of_mul_le_mul_left h1 (mul_pos hy hz)
  have h3 : y+z < Real.sqrt u := by unfold y z δ; linarith
  exact (not_lt_of_ge h2) ((pow_lt_pow_left₀ h3 (by positivity) two_ne_zero).trans_eq
    (Real.sq_sqrt hu))

/-- A common additive budget for squared increments controls the root cost. -/
theorem tree_energy_perturb (f : ℝ → ℝ) (m : ℝ) (hv : T.Valid η 0 1)
    (E : ℝ → ℝ → ℝ) (hadd : ∀ x t y, E x t + E t y = E x y)
    (h : ∀ e ∈ T.bins 0 1, ((B e.2-B e.1)-(C e.2-C e.1))^2/(e.2-e.1) ≤ E e.1 e.2) :
    |Real.sqrt (T.fold (fun _ _ _ => 0) (treeCost f B m) 0 1) -
      Real.sqrt (T.fold (fun _ _ _ => 0) (treeCost f C m) 0 1)| ≤ √(E 0 1) := by
  have pos (V : ℝ → ℝ) : 0 ≤ T.fold (fun _ _ _ => 0) (treeCost f V m) 0 1 :=
    (div_nonneg (sq_nonneg _) (sub_nonneg.mpr hv.lt.le)).trans (increment_le_fold V hv)
  have one (P Q : ℝ → ℝ) (hh : ∀ e ∈ T.bins 0 1,
      ((P e.2-P e.1)-(Q e.2-Q e.1))^2/(e.2-e.1) ≤ E e.1 e.2) :
      √(T.fold (fun _ _ _ => 0) (treeCost f P m) 0 1) -
      √(T.fold (fun _ _ _ => 0) (treeCost f Q m) 0 1) ≤ √(E 0 1) := by
    refine tree_sqrt_bound (pos P) (pos Q) (Real.sqrt_nonneg _) fun y z hy hz => ?_
    refine (weighted_change f m hv E hadd hh hy hz).trans ?_
    have he : E 0 1 ≤ (√(E 0 1))^2 := by
      rcases le_total 0 (E 0 1) with h₁|h₁
      · exact (Real.sq_sqrt h₁).symm.le
      · exact h₁.trans (sq_nonneg _)
    gcongr
  exact abs_sub_le_iff.mpr ⟨one B C h,one C B fun e he => by
    rw [sub_sq_comm]; exact h e he⟩

/-- The bound holds pathwise and does not require any regularity of the
primitives beyond the uniform difference bound on the unit interval. -/
theorem tree_perturb (f : ℝ → ℝ) (m : ℝ) (hv : T.Valid η 0 1)
    (ha : 0 < a) (hw : ∀ e ∈ T.bins 0 1, a ≤ e.2-e.1)
    (h : ∀ x ∈ Icc (0:ℝ) 1, |B x-C x| ≤ ε) :
    |Real.sqrt (T.fold (fun _ _ _ => 0) (treeCost f B m) 0 1) -
      Real.sqrt (T.fold (fun _ _ _ => 0) (treeCost f C m) 0 1)| ≤ 2*ε/a := by
  have he : 0 ≤ ε := (abs_nonneg _).trans (h 0 ⟨le_rfl,zero_le_one⟩)
  have hh : 0 ≤ 2*ε/a := by positivity
  refine (tree_energy_perturb (B := B) (C := C) f m hv
    (fun x y => (2*ε/a)^2*(y-x)) (fun _ _ _ => by ring) ?_).trans ?_
  swap
  · simp only [sub_zero,mul_one,Real.sqrt_sq hh,le_refl]
  · rintro ⟨l,r⟩ hlr
    obtain ⟨hl,hlt,hr⟩ := hv.bins_free.proper _ hlr
    have hw' : a ≤ r-l := hw (l,r) hlr
    have hd : |(B r-B l)-(C r-C l)| ≤ 2*ε := by
      rw [show (B r-B l)-(C r-C l) = (B r-C r)-(B l-C l) by ring,two_mul]
      exact (abs_sub _ _).trans (add_le_add (h r ⟨hl.trans hlt.le,hr⟩) (h l ⟨hl,hlt.le.trans hr⟩))
    dsimp only
    rw [div_le_iff₀ (sub_pos.mpr hlt),mul_assoc,← sq,← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hd.trans (by
      rw [div_mul_eq_mul_div,le_div_iff₀ ha]; gcongr)) _

end OracleCount.HaarRisk
