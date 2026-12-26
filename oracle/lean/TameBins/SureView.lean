module

public import TameBins.SureFam
public import TameBins.SureZone
import Mathlib.Tactic

/-!
# From the coordinate `t` to the line

`x = z + σ t` with `σ = 1` or `σ = -1`. A translation is two reflections, so `Edge.Move` gives all of
this: the law, common knots (`Cut.view`) and blocks (`Blk.view`). `far_block` is `cut_link` in the
coordinate `t`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount (Batch draw)
open Edge (mass)
open Edge.Move (fD density_flip domain_flip law_flip samples_flip)
open Zone (IsZone units)

variable {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {X : Fin n → ℝ} {z σ a b lo hi φ s ρ : ℝ}

/-- `f` in the coordinate `t`. -/
def vf (f : ℝ → ℝ) (z σ : ℝ) (t : ℝ) : ℝ := f (z + σ * t)

/-- The domain in the coordinate `t`. -/
def vD (D : Set ℝ) (z σ : ℝ) : Set ℝ := {t | z + σ * t ∈ D}

/-- The sample in the coordinate `t`. -/
def vX (X : Fin n → ℝ) (z σ : ℝ) (i : Fin n) : ℝ := σ * (X i - z)

/-- The left end of the image of `[a,b]`. -/
def lft (z σ a b : ℝ) : ℝ := min (z + σ * a) (z + σ * b)

/-- The right end of the image of `[a,b]`. -/
def rgt (z σ a b : ℝ) : ℝ := max (z + σ * a) (z + σ * b)

theorem lft_one (h : a ≤ b) : lft z 1 a b = z + a := by rw [lft, min_eq_left] <;> linarith
theorem rgt_one (h : a ≤ b) : rgt z 1 a b = z + b := by rw [rgt, max_eq_right] <;> linarith
theorem lft_neg (h : a ≤ b) : lft z (-1) a b = z - b := by rw [lft, min_eq_right] <;> linarith
theorem rgt_neg (h : a ≤ b) : rgt z (-1) a b = z - a := by rw [rgt, max_eq_left] <;> linarith

theorem vf_one : vf f z 1 = fun t => (fun s => f (0 - s)) (-z - t) := funext fun t => by
  simp only [vf]; congr 1; ring

theorem vf_neg : vf f z (-1) = fun t => f (z - t) := funext fun t => by
  simp only [vf]; congr 1; ring

theorem vD_one : vD D z 1 = fD (-z) (fD 0 D) := by
  ext t; simp only [vD, fD, mem_ofPred_eq]; rw [show 0 - (-z - t) = z + 1 * t by ring]

theorem vD_neg : vD D z (-1) = fD z D := by
  ext t; simp only [vD, fD, mem_ofPred_eq]; rw [show z - t = z + -1 * t by ring]

theorem vX_one : vX X z 1 = fun i => -z - (0 - X i) := funext fun i => by simp only [vX]; ring

theorem vX_neg : vX X z (-1) = fun i => z - X i := funext fun i => by simp only [vX]; ring

theorem view_density (hσ : σ = 1 ∨ σ = -1) (hf : Density f) : Density (vf f z σ) := by
  rcases hσ with rfl | rfl
  · rw [vf_one]; exact density_flip (density_flip hf 0) (-z)
  · rw [vf_neg]; exact density_flip hf z

theorem view_domain (hσ : σ = 1 ∨ σ = -1) (hD : IsDomain f D) : IsDomain (vf f z σ) (vD D z σ) := by
  rcases hσ with rfl | rfl
  · rw [vf_one, vD_one]; exact domain_flip (domain_flip hD 0) (-z)
  · rw [vf_neg, vD_neg]; exact domain_flip hD z

theorem view_law (hσ : σ = 1 ∨ σ = -1) :
    MeasurePreserving (fun x => σ * (x - z)) (law f) (law (vf f z σ)) := by
  rcases hσ with rfl | rfl
  · have h := (law_flip (fun s => f (0 - s)) (-z)).comp (law_flip f 0)
    rw [vf_one]
    convert h using 1
    ext x; simp only [Function.comp]; ring
  · have h := law_flip f z
    rw [vf_neg]
    convert h using 1
    ext x; ring

theorem view_samples (hσ : σ = 1 ∨ σ = -1) (hf : Density f) (z : ℝ) :
    MeasurePreserving (fun X : Fin n → ℝ => vX X z σ) (samples f n) (samples (vf f z σ) n) := by
  have := hf.prob
  have := (view_density (z := z) hσ hf).prob
  exact measurePreserving_pi _ _ fun _ => view_law hσ

/-- The image of an interval. -/
theorem view_Icc (hσ : σ = 1 ∨ σ = -1) (h : a ≤ b) :
    (fun x => σ * (x - z)) ⁻¹' Icc a b = Icc (lft z σ a b) (rgt z σ a b) := by
  ext x
  rcases hσ with rfl | rfl
  · rw [lft_one h, rgt_one h]
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · rw [lft_neg h, rgt_neg h]
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem view_len (hσ : σ = 1 ∨ σ = -1) (h : a ≤ b) : rgt z σ a b - lft z σ a b = b - a := by
  rcases hσ with rfl | rfl
  · rw [lft_one h, rgt_one h]; ring
  · rw [lft_neg h, rgt_neg h]; ring

theorem view_real (hσ : σ = 1 ∨ σ = -1) (hf : Density f) (h : a ≤ b) :
    n * (law f).real (Icc (lft z σ a b) (rgt z σ a b)) =
      mass (vf f z σ) n b - mass (vf f z σ) n a := by
  have hg := view_density (z := z) hσ hf
  rw [← view_Icc hσ h, (view_law hσ).measureReal_preimage measurableSet_Icc.nullMeasurableSet,
    Edge.mass_sub hg, intervalIntegral.integral_of_le h, ← integral_Icc_eq_integral_Ioc]
  congr 1
  exact hg.real_eq measurableSet_Icc

/-- **Common knots.** -/
theorem Cut.view (hσ : σ = 1 ∨ σ = -1) (hab : a ≤ b) (hl : lo ≤ hi) (ha : ∀ k, X k ≠ z + σ * a)
    (hb : ∀ k, X k ≠ z + σ * b) (h : Cut (vf f z σ) (vD D z σ) (vX X z σ) a b lo hi) :
    Cut f D X (lft z σ a b) (rgt z σ a b) (lft z σ lo hi) (rgt z σ lo hi) := by
  rcases hσ with rfl | rfl
  · rw [lft_one hab, rgt_one hab, lft_one hl, rgt_one hl]
    refine Cut.flip 0 (fun k => by have := ha k; rwa [one_mul] at this)
      (fun k => by have := hb k; rwa [one_mul] at this) (Cut.flip (-z)
        (fun k h => hb k (by linarith)) (fun k h => ha k (by linarith)) ?_)
    rw [vf_one, vD_one, vX_one] at h
    convert h using 1 <;> ring
  · rw [lft_neg hab, rgt_neg hab, lft_neg hl, rgt_neg hl]
    refine Cut.flip z (fun k h => hb k (by linarith)) (fun k h => ha k (by linarith)) ?_
    rw [vf_neg, vD_neg, vX_neg] at h
    convert h using 1 <;> ring

/-- **Zones.** -/
theorem zone_view (hσ : σ = 1 ∨ σ = -1) (h : IsZone (vf f z σ) φ s a b) :
    IsZone f φ s (lft z σ a b) (rgt z σ a b) := by
  have hab := h.lt.le
  have hl := h.lt
  rcases hσ with rfl | rfl
  · rw [lft_one hab, rgt_one hab]
    have e (x : ℝ) : vf f z 1 (x - z) = f x := by simp only [vf]; congr 1; ring
    have m {x : ℝ} (hx : x ∈ Icc (z + a) (z + b)) : x - z ∈ Icc a b :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    refine ⟨by linarith, h.slope_pos, fun x hx => e x ▸ h.low _ (m hx), fun x hx => e x ▸ h.top _ (m hx),
      h.slope.imp (fun h x hx y hy hxy => ?_) fun h x hx y hy hxy => ?_⟩ <;>
    · have := h _ (m hx) _ (m hy) (by linarith)
      rwa [e, e, sub_sub_sub_cancel_right] at this
  · rw [lft_neg hab, rgt_neg hab]
    have e (x : ℝ) : vf f z (-1) (z - x) = f x := by simp only [vf]; congr 1; ring
    have m {x : ℝ} (hx : x ∈ Icc (z - b) (z - a)) : z - x ∈ Icc a b :=
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    refine ⟨by linarith, h.slope_pos, fun x hx => e x ▸ h.low _ (m hx), fun x hx => e x ▸ h.top _ (m hx),
      h.slope.symm.imp (fun h x hx y hy hxy => ?_) fun h x hx y hy hxy => ?_⟩ <;>
    · have := h _ (m hy) _ (m hx) (by linarith)
      rwa [e, e, sub_sub_sub_cancel_left] at this

/-- **Blocks.** -/
theorem Blk.view (hσ : σ = 1 ∨ σ = -1) (h : Blk (vf f z σ) n ρ φ s a b) :
    Blk f n ρ φ s (lft z σ a b) (rgt z σ a b) ∧
      esize n φ (8 * s) (lft z σ a b) (rgt z σ a b) = esize n φ (8 * s) a b := by
  have hab := h.zone.lt.le
  have hl := view_len (z := z) hσ hab
  refine ⟨⟨zone_view hσ h.zone, ?_, by rw [units, hl]; exact h.many, h.log⟩, ?_⟩
  · rw [← view_Icc hσ hab, (view_law hσ).measureReal_preimage measurableSet_Icc.nullMeasurableSet]
    exact h.mass
  · rw [esize, esize, units, units, hl]

/-- **A block with common knots in its end strips**, in the coordinate `t`. -/
theorem far_block (hσ : σ = 1 ∨ σ = -1) (hf : Density f) (hn : 0 < n) {a' b' r r' : ℝ} (h1 : a < a')
    (h2 : a' ≤ b') (h3 : b' < b) (hD : Icc a b ⊆ vD D z σ) (hc : ContinuousOn (vf f z σ) (Icc a b))
    (hr : 1 ≤ r) (hr' : 1 ≤ r') (m : mass (vf f z σ) n b - mass (vf f z σ) n a ≤ r)
    (m₁ : mass (vf f z σ) n a' - mass (vf f z σ) n a ≤ r')
    (m₂ : mass (vf f z σ) n b - mass (vf f z σ) n b' ≤ r') {A : Set (Fin n → ℝ)}
    (hA : ∀ X ∈ A, (∃ l h, a ≤ l ∧ l ≤ h ∧ h ≤ a' ∧
        Cut (vf f z σ) (vD D z σ) (vX X z σ) a b l h) ∧
      ∃ l h, b' ≤ l ∧ l ≤ h ∧ h ≤ b ∧ Cut (vf f z σ) (vD D z σ) (vX X z σ) a b l h) :
    ∃ Z Y, Block f D n cutMom A (lft z σ a b, rgt z σ a b) r (2 * r') Z Y ∅ := by
  have := hf.prob
  have hab : a ≤ b := by linarith
  have hsub : Icc (lft z σ a b) (rgt z σ a b) ⊆ D := by
    rw [← view_Icc hσ hab]
    intro x hx
    have h4 : z + σ * (σ * (x - z)) ∈ D := hD hx
    rwa [show z + σ * (σ * (x - z)) = x by rcases hσ with rfl | rfl <;> ring] at h4
  have hcont : ContinuousOn f (Icc (lft z σ a b) (rgt z σ a b)) := by
    have h4 : ContinuousOn (vf f z σ ∘ fun x => σ * (x - z)) (Icc (lft z σ a b) (rgt z σ a b)) :=
      hc.comp (by fun_prop) fun x hx => by rw [← view_Icc hσ hab] at hx; exact hx
    refine h4.congr fun x _ => ?_
    simp only [vf, Function.comp]; congr 1; rcases hσ with rfl | rfl <;> ring
  have M {u v w : ℝ} (huv : u ≤ v) (h : mass (vf f z σ) n v - mass (vf f z σ) n u ≤ w) :
      n * (law f).real (Icc (lft z σ u v) (rgt z σ u v)) ≤ w := by rwa [view_real hσ hf huv]
  have M' {u v w : ℝ} (huv : u ≤ v) (h : mass (vf f z σ) n v - mass (vf f z σ) n u ≤ w) :
      n * (law f).real (Ico (lft z σ u v) (rgt z σ u v)) ≤ w :=
    (mul_le_mul_of_nonneg_left (measureReal_mono Ico_subset_Icc_self (measure_ne_top _ _))
      (Nat.cast_nonneg n)).trans (M huv h)
  have k0 := M' hab m
  have k1 := M h1.le m₁
  have k1' := M' h1.le m₁
  have k2 := M h3.le m₂
  have k2' := M' h3.le m₂
  have ae : ∀ᵐ X ∂samples f n, (∀ k, X k ≠ z + σ * a) ∧ ∀ k, X k ≠ z + σ * b :=
    (Envelope.ae_ne hf n _).and (Envelope.ae_ne hf n _)
  rcases hσ with hσ | hσ
  · subst hσ
    rw [lft_one hab, rgt_one hab] at k0 hsub hcont
    rw [lft_one h1.le, rgt_one h1.le] at k1
    rw [lft_one h3.le, rgt_one h3.le] at k2'
    obtain ⟨Z, Y, l1, l2, l3⟩ := cut_link hf hn (hi := z + a') (lo := z + b') (by linarith)
      (by linarith) (by linarith) hsub hcont hr hr' k0 k1 k2'
    refine ⟨Z, Y, by rwa [lft_one hab, rgt_one hab], by rwa [lft_one hab, rgt_one hab], ?_⟩
    filter_upwards [l3, ae] with X h4 ⟨a1, a2⟩ hX _
    obtain ⟨⟨l, h, c1, c2, c3, c4⟩, l', h', c5, c6, c7, c8⟩ := hA X hX
    have c4 := Cut.view (.inl rfl) hab c2 a1 a2 c4
    have c8 := Cut.view (.inl rfl) hab c6 a1 a2 c8
    rw [lft_one hab, rgt_one hab] at c4 c8 ⊢
    rw [lft_one c2, rgt_one c2] at c4
    rw [lft_one c6, rgt_one c6] at c8
    exact h4 ⟨_, _, by linarith, by linarith, c4⟩ ⟨_, _, by linarith, by linarith, c8⟩
  · subst hσ
    rw [lft_neg hab, rgt_neg hab] at k0 hsub hcont
    rw [lft_neg h1.le, rgt_neg h1.le] at k1'
    rw [lft_neg h3.le, rgt_neg h3.le] at k2
    obtain ⟨Z, Y, l1, l2, l3⟩ := cut_link hf hn (hi := z - b') (lo := z - a') (by linarith)
      (by linarith) (by linarith) hsub hcont hr hr' k0 k2 k1'
    refine ⟨Z, Y, by rwa [lft_neg hab, rgt_neg hab], by rwa [lft_neg hab, rgt_neg hab], ?_⟩
    filter_upwards [l3, ae] with X h4 ⟨a1, a2⟩ hX _
    obtain ⟨⟨l, h, c1, c2, c3, c4⟩, l', h', c5, c6, c7, c8⟩ := hA X hX
    have c4 := Cut.view (.inr rfl) hab c2 a1 a2 c4
    have c8 := Cut.view (.inr rfl) hab c6 a1 a2 c8
    rw [lft_neg hab, rgt_neg hab] at c4 c8 ⊢
    rw [lft_neg c2, rgt_neg c2] at c4
    rw [lft_neg c6, rgt_neg c6] at c8
    exact h4 ⟨_, _, by linarith, by linarith, c8⟩ ⟨_, _, by linarith, by linarith, c4⟩

end TameBins.Sure
