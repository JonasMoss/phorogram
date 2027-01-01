module

public import TameBins.CriticalInterface
import Mathlib.Tactic

/-!
# The law in a far cell, from cheap cuts at its ends

Lemma U in section 8 of `oracle/notes/contents-proof.md`. `cell_of` proves `CellGoal` from the window law
(`WindowCut`), the cuts on an arm (`CutArm`), the bins at a pole (`NoCross`) and the limit shape of
a cell (`CellShape`). The number of observations in a cell is compared with `ψ` by `CellShape` alone:
the scaled density is close to the limit shape at the two ends of the cell.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails
open OracleCount OracleCount.LineCount OracleCount.SharpCount TameBins.Sparse.Ends

namespace Cells

variable {f : ℝ → ℝ} {D : Set ℝ} {e : End} {p : ℝ}

/-! ### The limit shapes -/

/-- The density on [0,1] that is proportional to `1 / (1 + c s)`. -/
theorem smooth_shape {c : ℝ} (hc : 0 < 1 + c) (h0 : c ≠ 0) :
    Smooth01 fun s => c / Real.log (1 + c) / (1 + c * s) := by
  have hlog : Real.log (1 + c) ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one hc (by simpa using h0)
  have hA : 0 < c / Real.log (1 + c) := by
    rcases h0.lt_or_gt with h | h
    · exact div_pos_of_neg_of_neg h (Real.log_neg hc (by linarith))
    · exact div_pos h (Real.log_pos (by linarith))
  have hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < 1 + c * x := fun x hx => by
    nlinarith [hx.1, hx.2, mul_nonneg hx.1 hc.le]
  set A := c / Real.log (1 + c) with hAd
  have hd : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => A / (1 + c * s)) (-(A * c) / (1 + c * x) ^ 2) x := fun x hx => by
    have h1 : HasDerivAt (fun s => 1 + c * s) c x := by
      simpa using ((hasDerivAt_id x).const_mul c).const_add 1
    exact ((hasDerivAt_const x A).div h1 (hpos x hx).ne').congr_deriv (by ring)
  have hsm : ContDiffOn ℝ 1 (fun s => A / (1 + c * s)) (Icc 0 1) :=
    contDiffOn_const.div (by fun_prop) fun x hx => (hpos x hx).ne'
  refine ⟨⟨?_, ?_, fun x hx => (div_pos hA (hpos x hx)).le, ?_⟩, hsm,
    fun x hx => div_pos hA (hpos x hx), fun x hx => ?_⟩
  · exact ContDiffOn.absolutelyContinuousOnInterval (by rwa [uIcc_of_le zero_le_one])
  · have h1 : ContinuousOn (fun x => (-(A * c) / (1 + c * x) ^ 2) ^ 2) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (continuousOn_const.div (by fun_prop) fun x hx => (pow_pos (hpos x hx) 2).ne').pow 2
    refine h1.intervalIntegrable.congr fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    simp only [(hd x (Ioc_subset_Icc_self hx)).deriv]
  · have h1 : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => Real.log (1 + c * s) / Real.log (1 + c))
        (A / (1 + c * x)) x := fun x hx => by
      rw [uIcc_of_le zero_le_one] at hx
      have h2 : HasDerivAt (fun s => 1 + c * s) c x := by
        simpa using ((hasDerivAt_id x).const_mul c).const_add 1
      exact ((h2.log (hpos x hx).ne').div_const _).congr_deriv (by rw [hAd]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hsm.continuousOn))]
    simp [hlog]
  · rw [(hd x hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
    exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero hA.ne' h0)) (pow_pos (hpos x hx) 2).ne'

theorem smooth_limit (e : End) : Smooth01 (cellLimit e) := by
  have h1 : 1 < √2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  have h2 : 1 / √2 < 1 := (div_lt_one (by linarith)).2 h1
  have h3 : 0 < 1 / √2 := by positivity
  exact smooth_shape (c := if e.σ = 1 then √2 - 1 else 1 / √2 - 1) (by split_ifs <;> linarith)
    (by split_ifs <;> linarith)

/-! ### Cuts at a point of an arm -/

/-- **Lemma E, part 2.** Cuts at a point of an arm are cheap for all intervals inside a bin of a
near fit. At a pole such a bin does not reach the pole. -/
theorem cutIn_arm (hc : CutArm) (hx : NoCross) (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D)
    (he : Live f e) (hp : HasLim f e (p : EReal)) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ Λ v₀ : ℝ, ∀ (n : ℕ) (v : ℝ), v₀ ≤ v → Λ ≤ n * e.psi f v →
      samples f n {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B → CutIn f X B (e.pt v)
        (κ * (n * e.psi f v) ^ (4 / 3 : ℝ) / (n ^ 2 * Real.exp (e.ρ * v)))} ≤
      ENNReal.ofReal δ := by
  obtain ⟨Λ, v₀, h1⟩ := hc f hf hl e p he hp κ (δ / 2) hκ (half_pos hδ)
  rcases e.rho with h | h
  · refine ⟨Λ, v₀, fun n v hv hn => (measure_mono fun X hX => ?_).trans
      ((h1 n v hv hn).trans (ENNReal.ofReal_le_ofReal (half_le_self hδ.le)))⟩
    exact fun h2 => hX ⟨1, one_pos, fun B _ b _ l r _ hl hr _ => h2 l r hl hr (.inl h)⟩
  · obtain ⟨Λ', v₀', h2⟩ := hx f D hf hl hD e p h he hp (δ / 2) (half_pos hδ)
    refine ⟨max Λ Λ', max v₀ v₀', fun n v hv hn => ?_⟩
    have h3 := add_le_add (h1 n v (le_of_max_le_left hv) (le_of_max_le_left hn))
      (h2 n v (le_of_max_le_right hv) (le_of_max_le_right hn))
    rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves] at h3
    refine (measure_mono fun X hX => ?_).trans ((measure_union_le _ _).trans h3)
    by_contra h4
    rw [mem_union, not_or] at h4
    obtain ⟨τ, hτ, h5⟩ := not_not.1 h4.2
    refine hX ⟨τ, hτ, fun B hB b hb l r hbl hl hr hrb => not_not.1 h4.1 l r hl hr (.inr ?_)⟩
    exact fun h6 => h5 B hB b hb (hbl.trans_lt hl) (hr.trans_le hrb)
      ⟨hbl.trans h6.1, h6.2.trans hrb⟩

/-- The same in terms of a cell with length `w` and mass `q`. -/
theorem cutIn_cell (hc : CutArm) (hx : NoCross) (hf : Shape f) (hl : LogShape f)
    (hD : IsDomain f D) (he : Live f e) (hp : HasLim f e (p : EReal)) {κ δ r c C : ℝ} (hκ : 0 < κ)
    (hδ : 0 < δ) (hr : 0 < r) (hc0 : 0 < c) (hC : 0 < C) :
    ∃ Λ v₀ : ℝ, ∀ (n : ℕ) (v w q : ℝ), v₀ ≤ v → 0 < w → 0 < q → Real.exp (e.ρ * v) = r * w →
      c * q ≤ e.psi f v → e.psi f v ≤ C * q → Λ ≤ n * q →
      samples f n {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B → CutIn f X B (e.pt v)
        (κ * (n * q) ^ (4 / 3 : ℝ) / (n ^ 2 * w))} ≤ ENNReal.ofReal δ := by
  have hC' : 0 < C ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hC _
  obtain ⟨Λ, v₀, h⟩ := cutIn_arm hc hx hf hl hD he hp (κ := κ * r / C ^ (4 / 3 : ℝ))
    (by positivity) hδ
  refine ⟨Λ / c, v₀, fun n v w q hv hw hq hexp h1 h2 hn => ?_⟩
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have h3 : Λ ≤ n * e.psi f v := by
    rw [div_le_iff₀ hc0] at hn
    calc _ ≤ n * q * c := hn
      _ = n * (c * q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hn0
  refine (measure_mono fun X hX => ?_).trans (h n v hv h3)
  by_contra hX'
  obtain ⟨τ, hτ, h4⟩ := not_not.1 hX'
  refine hX ⟨τ, hτ, fun B hB b hb l s h5 h6 h7 h8 => (h4 B hB b hb l s h5 h6 h7 h8).trans ?_⟩
  have h9 : (n * e.psi f v) ^ (4 / 3 : ℝ) ≤ C ^ (4 / 3 : ℝ) * (n * q) ^ (4 / 3 : ℝ) := by
    rw [← Real.mul_rpow hC.le (by positivity)]
    refine Real.rpow_le_rpow (mul_nonneg hn0 ((mul_pos hc0 hq).le.trans h1)) ?_ (by norm_num)
    calc _ ≤ n * (C * q) := mul_le_mul_of_nonneg_left h2 hn0
      _ = _ := by ring
  rw [hexp]
  calc _ ≤ κ * r / C ^ (4 / 3 : ℝ) * (C ^ (4 / 3 : ℝ) * (n * q) ^ (4 / 3 : ℝ)) /
        (n ^ 2 * (r * w)) := by gcongr
    _ = _ := by field_simp

/-! ### The two ends of a cell -/

theorem step_pos : 0 < step := half_pos (Real.log_pos one_lt_two)

theorem cellLen_eq (e : End) (v : ℝ) :
    cellLen e v = Real.exp (e.ρ * v) * |Real.exp (e.ρ * step) - 1| := by
  rw [cellLen, End.pt, End.pt, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, e.abs_dir, one_mul,
    mul_add, Real.exp_add, ← abs_of_pos (Real.exp_pos (e.ρ * v)), ← abs_mul,
    abs_of_pos (Real.exp_pos (e.ρ * v))]
  ring_nf

/-- The points at `v` and `v + step` are the two ends of the cell. -/
theorem cell_ends (e : End) (v : ℝ) :
    (cellLeft e v = e.pt v ∧ cellLeft e v + cellLen e v = e.pt (v + step)) ∨
      (cellLeft e v = e.pt (v + step) ∧ cellLeft e v + cellLen e v = e.pt v) := by
  unfold cellLeft cellLen
  rcases le_total (e.pt v) (e.pt (v + step)) with h | h
  · left; rw [min_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; simp
  · right; rw [min_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; simp

/-- Bounds for `ψ` at a point of the cell from bounds for the scaled density. -/
theorem psi_bounds {a s u w q r m M : ℝ} (hw : 0 < w) (hq : 0 < q) (hr : 0 < r)
    (ha : e.pt a = u + w * s) (he : Real.exp (e.ρ * a) = r * w) (h1 : m ≤ unitFun f u w q s)
    (h2 : unitFun f u w q s ≤ M) : r * m * q ≤ e.psi f a ∧ e.psi f a ≤ r * M * q := by
  have h3 : e.psi f a = r * unitFun f u w q s * q := by
    rw [End.psi, he, ha, unitFun]; field_simp
  rw [h3]
  constructor <;> gcongr

end Cells

open Cells in
/-- **Lemma U for all arms.** The law of the bins in a far cell with many observations. -/
theorem cell_of (h : WindowCut) (hc : CutArm) (hx : NoCross) (hs : CellShape) : CellGoal := by
  intro f D hf hl hD e p he hp ε δ hε hδ K
  have hφ := smooth_limit e
  obtain ⟨κ, σ, Λ₁, hκ, hσ, hwin⟩ := h _ hφ ε (δ / 2) hε (half_pos hδ) K
  -- the limit shape lies between two positive constants
  obtain ⟨m, hm, hφm⟩ : ∃ m, 0 < m ∧ ∀ x ∈ Icc (0 : ℝ) 1, m ≤ cellLimit e x := by
    obtain ⟨x, hx, h1⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
      hφ.smooth.continuousOn
    exact ⟨_, hφ.pos x hx, fun y hy => h1 hy⟩
  obtain ⟨M, hφM⟩ : ∃ M, ∀ x ∈ Icc (0 : ℝ) 1, cellLimit e x ≤ M := by
    obtain ⟨x, hx, h1⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
      hφ.smooth.continuousOn
    exact ⟨_, fun y hy => h1 hy⟩
  have hM : 0 < M := hm.trans_le ((hφm 0 (by simp)).trans (hφM 0 (by simp)))
  obtain ⟨v₁, hshape⟩ := hs f hf hl e p he hp (min σ (m / 2)) (lt_min hσ (half_pos hm))
  -- `r₁` and `r₂` are the distances to the end, divided by the length of the cell
  set g := |Real.exp (e.ρ * step) - 1| with hg
  have hg0 : 0 < g := abs_pos.2 (sub_ne_zero.2 fun h1 =>
    mul_ne_zero e.rho_ne step_pos.ne' (Real.exp_eq_one_iff _ |>.1 h1))
  set r₁ := 1 / g
  set r₂ := Real.exp (e.ρ * step) / g
  have hr₁ : 0 < r₁ := by positivity
  have hr₂ : 0 < r₂ := by positivity
  obtain ⟨Λ₂, v₂, hcut₁⟩ := cutIn_cell hc hx hf hl hD he hp (r := r₁) (c := r₁ * (m / 2))
    (C := r₁ * (M + m / 2)) hκ (by positivity : 0 < δ / 4) hr₁ (by positivity) (by positivity)
  obtain ⟨Λ₃, v₃, hcut₂⟩ := cutIn_cell hc hx hf hl hD he hp (r := r₂) (c := r₂ * (m / 2))
    (C := r₂ * (M + m / 2)) hκ (by positivity : 0 < δ / 4) hr₂ (by positivity) (by positivity)
  refine ⟨r₁ * (M + m / 2) * max Λ₁ (max Λ₂ Λ₃), max v₁ (max v₂ v₃), fun n v hv hn => ?_⟩
  obtain ⟨hv1, hv2, hv3⟩ : v₁ ≤ v ∧ v₂ ≤ v ∧ v₃ ≤ v := by simpa using hv
  obtain ⟨q, hq, hint, hsm, hnear⟩ := hshape v hv1
  have hlen := cellLen_eq e v
  have hw : 0 < cellLen e v := by rw [hlen]; positivity
  have he₁ : Real.exp (e.ρ * v) = r₁ * cellLen e v := by
    rw [hlen, ← hg]; simp only [r₁]; field_simp
  have he₂ : Real.exp (e.ρ * (v + step)) = r₂ * cellLen e v := by
    rw [hlen, ← hg, mul_add, Real.exp_add]; simp only [r₂]; field_simp
  have hends := cell_ends e v
  set u := cellLeft e v
  set w := cellLen e v
  have hval : ∀ s ∈ Icc (0 : ℝ) 1, m / 2 ≤ unitFun f u w q s ∧
      unitFun f u w q s ≤ M + m / 2 := fun s hs => by
    obtain ⟨h1, h2⟩ := abs_le.1 ((hnear s hs).1.trans (min_le_right _ _))
    constructor <;> linarith [hφm s hs, hφM s hs]
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, u + w * s ∈ D := fun s hs => by
    by_contra h1
    have h2 := (hval s hs).1
    rw [unitFun, hD.support _ h1, mul_zero] at h2
    linarith
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨s, s', hs, hs', hp₁, hp₂⟩ : ∃ s s' : ℝ, s ∈ Icc (0 : ℝ) 1 ∧ s' ∈ Icc (0 : ℝ) 1 ∧
      e.pt v = u + w * s ∧ e.pt (v + step) = u + w * s' := by
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨0, 1, m0, m1, by simp [h1], by simp [h2]⟩
    · exact ⟨1, 0, m1, m0, by simp [h2], by simp [h1]⟩
  obtain ⟨a1, a2⟩ := psi_bounds hw hq hr₁ hp₁ he₁ (hval s hs).1 (hval s hs).2
  obtain ⟨b1, b2⟩ := psi_bounds hw hq hr₂ hp₂ he₂ (hval s' hs').1 (hval s' hs').2
  have hnq : max Λ₁ (max Λ₂ Λ₃) ≤ n * q := by
    refine le_of_mul_le_mul_left (hn.trans ?_) (by positivity : 0 < r₁ * (M + m / 2))
    calc _ ≤ n * (r₁ * (M + m / 2) * q) := mul_le_mul_of_nonneg_left a2 n.cast_nonneg
      _ = _ := by ring
  obtain ⟨hn1, hn2, hn3⟩ : Λ₁ ≤ n * q ∧ Λ₂ ≤ n * q ∧ Λ₃ ≤ n * q := by simpa using hnq
  have key := hwin f D hf.density hD n u w q hw (by simpa using hin 0 m0) (by simpa using hin 1 m1)
    hint hq hsm (fun x hx => ⟨(hnear x hx).1.trans (min_le_left _ _),
      (hnear x hx).2.trans (min_le_left _ _)⟩) hn1 ?_
  · rwa [mul_div_cancel₀ δ two_ne_zero] at key
  have h1 := add_le_add (hcut₁ n v w q hv2 hw hq he₁ a1 a2 hn2)
    (hcut₂ n (v + step) w q (hv3.trans (by linarith [step_pos])) hw hq he₂ b1 b2 hn3)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show δ / 4 + δ / 4 = δ / 2 by ring] at h1
  refine (measure_mono fun X hX => ?_).trans ((measure_union_le _ _).trans h1)
  by_contra h2
  rw [mem_union, not_or] at h2
  obtain ⟨τ₁, t1, h3⟩ := not_not.1 h2.1
  obtain ⟨τ₂, t2, h4⟩ := not_not.1 h2.2
  refine hX ⟨min τ₁ τ₂, lt_min t1 t2, fun B hB => ?_⟩
  have h5 := h3 B (hB.mono (min_le_left _ _))
  have h6 := h4 B (hB.mono (min_le_right _ _))
  rcases hends with ⟨h7, h8⟩ | ⟨h7, h8⟩
  · rw [h8, h7]; exact ⟨h5, h6⟩
  · rw [h8, h7]; exact ⟨h6, h5⟩

end TameBins.Profile.Tails
