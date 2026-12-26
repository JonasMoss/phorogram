module

public import TwoNormal.TowerMove
import Mathlib.Tactic

/-!
# The next stage exists

`exists_move`: first choose the cells and the width of the steps, then their height `δ`, then the
sample size with its harmless change, and last the new radius.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
@[expose] public section
namespace TwoNormal
open TameBins CantorBins
open CantorBins.Bumps (dens dens_eq dens_zero dens_integral)

variable {U V b : ℝ → ℝ} {K : ℕ} {J : Fin K → Set ℝ} {η r : ℝ}

/-- A change on the flat intervals keeps the mean, if the result is a density. -/
theorem Mild.add_change (h : Mild V) (hJ : Flats (dens V) J) (h0 : ∀ x, (∀ k, x ∉ J k) → b x = 0)
    (hb : ContDiff ℝ ∞ b) (hs : Shape fun x => dens V x + b x)
    (hz : ∀ x, |V x + b x| ≤ 1 / 2) :
    (fun x => dens V x + b x) = dens (fun x => V x + b x) ∧ Mild fun x => V x + b x := by
  have e : (fun x => dens V x + b x) = dens (fun x => V x + b x) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [dens_eq hx, dens_eq hx, add_assoc]
    · rw [dens_zero hx, dens_zero hx, zero_add]
      exact h0 x fun k hk => hx (Ioo_subset_Icc_self ((h.flat_const (hJ.flat k)).1 hk))
  have hc : ContDiff ℝ ∞ fun x => V x + b x := h.smooth.add hb
  refine ⟨e, hc, ?_, hz⟩
  have h1 := hs.density.total
  rw [e] at h1
  have k := dens_integral hc.continuous zero_le_one le_rfl
  rw [Bumps.prim, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x => dens_zero, h1] at k
  linarith

theorem active_add {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    volume.real (active fun x => f x + g x) ≤ volume.real (active f) + volume.real (active g) := by
  have fin {f : ℝ → ℝ} : volume (active f) ≠ ⊤ :=
    ((measure_mono (sep_subset _ _)).trans_lt (by simp : volume (Ioo (0 : ℝ) 1) < ⊤)).ne
  refine (measureReal_mono (fun x hx => ?_) (measure_union_lt_top fin.lt_top fin.lt_top).ne).trans
    (measureReal_union_le _ _)
  by_contra h
  simp only [mem_union, not_or] at h
  have h1 : deriv f x = 0 := by_contra fun k => h.1 ⟨hx.1, k⟩
  have h2 : deriv g x = 0 := by_contra fun k => h.2 ⟨hx.1, k⟩
  refine hx.2 ?_
  rw [deriv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x), h1, h2,
    add_zero]

/-- **One move.** -/
theorem exists_move {β : Change} {N : ℕ → ℕ} {w : ℝ → ℝ≥0} (hβ : Harmless β) (hR : Req β N w)
    (hN : Tendsto N atTop atTop) (η0 : 0 < η) (η1 : η ≤ 1 / 2) {k : ℕ} (hs : State η k U r) :
    ∃ φ r', Move η w k U r φ r' ∧ State η (k + 1) (fun x => U x + φ x) r' := by
  have hU := hs.mild η0 η1
  have r0 := hs.pos
  have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨ϖ, w0, hϖ⟩ := hR _ hk0
  -- the cells
  obtain ⟨M, hM⟩ := exists_nat_gt (max (16 / r) (max (2 / (1 / ((k : ℝ) + 1))) (4 / ϖ)))
  obtain ⟨m1, m2⟩ := max_lt_iff.1 hM
  obtain ⟨m2, m3⟩ := max_lt_iff.1 m2
  have hM' : (0 : ℝ) < M := (by positivity : 0 < 16 / r).trans m1
  have hM0 : 0 < M := by exact_mod_cast hM'
  have m1' : 4 / (M : ℝ) ≤ r / 4 := by
    rw [div_lt_iff₀ r0] at m1; rw [div_le_iff₀ hM']; linarith
  have m2' : 2 / (M : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hk0] at m2; rw [div_le_iff₀ hM']; linarith
  have m3' : 2 * (2 / (M : ℝ)) ≤ ϖ := by
    rw [div_lt_iff₀ w0] at m3; rw [← mul_div_assoc, div_le_iff₀ hM']; linarith
  -- the width and the height
  have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have hp1 : ((1 : ℝ) / 2) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set τ : ℝ := η * (1 / 2) ^ (k + 4) with hτd
  have hτ : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := by rw [hτd, pow_add]; nlinarith
  set e := min (η * (1 / 2) ^ (k + 2)) (r / 8)
  have e0 : 0 < e := by positivity
  have e1 : e ≤ η * (1 / 2) ^ (k + 2) := min_le_left _ _
  have e2 : e ≤ r / 8 := min_le_right _ _
  obtain ⟨δ, d0, hδ⟩ := steps_small (U := U) hM0 hτ e0 (k + 1)
  have hδ := hδ δ d0 le_rfl
  set φ₀ := steps U M τ δ
  have s0 (x : ℝ) : |φ₀ x| ≤ e := by
    have := hδ 0 (Nat.zero_le _) x
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hV : Mild fun x => U x + φ₀ x := by
    refine ⟨hs.smooth.add steps_smooth, ?_, fun x => (abs_add_le _ _).trans ?_⟩
    · rw [intervalIntegral.integral_add (hs.smooth.continuous.intervalIntegrable _ _)
        (steps_smooth.continuous.intervalIntegrable _ _), hs.mean, steps_mean, add_zero]
    · have := hs.size x
      have := s0 x
      rw [pow_add] at e1; nlinarith
  set V : ℝ → ℝ := fun x => U x + φ₀ x
  have shV : Shape (dens V) := hU.steps_shape hs.shape hV hM0 hτ hτ1 d0
  have short : ∀ S, IsFlat (dens V) S → ∀ x ∈ S, ∀ y ∈ S, y - x ≤ 2 / M := fun S hS x hx y hy =>
    hU.steps_short hV hM0 hτ hτ1 d0 hS hx hy
  obtain ⟨K, J, hJ⟩ := exists_flats shV
  -- the harmless change
  obtain ⟨b1, b2, b3, b4⟩ := hβ _ K J (hV.level shV) hJ
  set e' := min e (r / 4 * δ)
  have e0' : 0 < e' := by positivity
  obtain ⟨j, hj1, hj2, ⟨hj3, hj4⟩, ⟨ρ, ρ0, hj5⟩, hj6⟩ := (((eventually_all_finite
    (Finset.range (k + 2)).finite_toSet).2 fun i _ => b2 i e' e0').and ((b3 τ hτ).and (b4.and
      ((hϖ _ K J (hV.level shV) hJ fun i => (hV.flat_law (hJ.flat i) (by positivity)
        (short _ (hJ.flat i))).trans m3').and (hN.eventually_ge_atTop k))))).exists
  set b := β (dens V) K J j
  have hb : ContDiff ℝ ∞ b := b1 j
  have hj1 (i : ℕ) (hi : i ≤ k + 1) (x : ℝ) : ‖iteratedFDeriv ℝ i b x‖ ≤ e' :=
    hj1 i (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hi))) x
  have t0 (x : ℝ) : |b x| ≤ e' := by
    have := hj1 0 (Nat.zero_le _) x
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have t1 (x : ℝ) : |b x| ≤ e := (t0 x).trans (min_le_left _ _)
  have ass (x : ℝ) : U x + (φ₀ x + b x) = V x + b x := (add_assoc _ _ _).symm
  have size (x : ℝ) : |V x + b x| ≤ η * (1 - (1 / 2) ^ (k + 1)) := by
    have h1 := abs_add_le (U x) (φ₀ x)
    have h2 := abs_add_le (V x) (b x)
    have h3 := hs.size x
    have h4 := s0 x
    have h5 := t1 x
    have h6 : |V x| ≤ |U x| + |φ₀ x| := h1
    rw [pow_add] at e1 ⊢
    nlinarith
  obtain ⟨eq, hW⟩ := hV.add_change hJ hj4 hb hj3 fun x => (size x).trans (by
    have : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
    nlinarith)
  have shW : Shape (dens fun x => V x + b x) := eq ▸ hj3
  rw [eq] at hj5
  obtain ⟨r₁, r1, hr₁⟩ := hW.exists_long shW
  -- the new radius
  set r' := min (min (r / 2) (r / 2 * δ)) (min ρ r₁)
  have hr' : 0 < r' := by positivity
  refine ⟨fun x => φ₀ x + b x, r', ?_, ?_⟩
  · refine ⟨steps_smooth.add hb, fun i hi x => ?_, fun x => ?_,
      (min_le_left _ _).trans (min_le_left _ _), fun a c h0 hac h1 hf => ?_,
      ⟨δ, d0, (min_le_left _ _).trans (min_le_right _ _), fun S hS => ?_⟩, ?_, ?_,
      V, N j, hV, hj6, fun x => ?_, ?_, fun f hf => ?_⟩
    · have h2 : iteratedFDeriv ℝ i (fun x => φ₀ x + b x) x =
          iteratedFDeriv ℝ i φ₀ x + iteratedFDeriv ℝ i b x :=
        fun_iteratedFDeriv_add_apply (steps_smooth.of_le (by exact_mod_cast le_top)).contDiffAt
          (hb.of_le (by exact_mod_cast le_top)).contDiffAt
      rw [h2]
      refine (norm_add_le _ _).trans ((add_le_add (hδ i hi x)
        ((hj1 i hi x).trans (min_le_left _ _))).trans ?_)
      rw [pow_add] at e1 ⊢; nlinarith
    · exact (abs_add_le _ _).trans (by linarith [s0 x, t1 x])
    · obtain ⟨c₀, hc⟩ := hU.steps_free (δ := δ) hM0 hτ hτ1 hf
      have h2 : Free V a c := hU.free hV hf fun x hx => by
        change U x + φ₀ x = U x + c₀; rw [show φ₀ x = c₀ from hc x hx]
      refine ⟨c₀, fun x hx => ?_⟩
      rw [show φ₀ x = c₀ from hc x hx, hj4 x fun i hi => disjoint_left.1 (h2 _ (hJ.flat i)) hi hx,
        add_zero]
    · obtain ⟨κ, hκ⟩ := hU.steps_tilt hM0 hτ hτ1 d0 hS
      refine ⟨κ, fun x hx => ?_⟩
      have h2 : |φ₀ x - (κ + δ * x)| ≤ δ * (4 / M) := hκ x hx
      have h3 : |b x| ≤ r / 4 * δ := (t0 x).trans (min_le_right _ _)
      have h4 : δ * (4 / M) ≤ δ * (r / 4) := by gcongr
      calc |φ₀ x + b x - (κ + δ * x)| = |(φ₀ x - (κ + δ * x)) + b x| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    · refine (active_add steps_smooth hb).trans ((add_le_add (steps_active hM0 hτ) hj2).trans
        (le_of_eq ?_))
      rw [hτd]; ring
    · intro S hS x hx y hy
      simp only [ass] at hS
      exact (hV.short_add hW hJ hj4 short hS hx hy (by positivity)).trans m2'
    · rw [ass, add_sub_cancel_left]
      refine (t1 x).trans (e1.trans ?_)
      rw [pow_add]; nlinarith
    · simp only [ass, add_sub_cancel_left]
      refine hj2.trans ?_
      rw [hτd, show k + 4 = k + 3 + 1 by ring, pow_succ _ (k + 3)]
      have : (0 : ℝ) < (1 / 2) ^ (k + 3) := by positivity
      nlinarith
    · simp only [ass] at hf
      exact hj5 f (hf.mono ((min_le_right _ _).trans (min_le_left _ _)))
  · simp only [ass]
    refine ⟨hW.smooth, hW.mean, size, shW, hr', fun S hS => ?_⟩
    obtain ⟨S', h1, h2, x, hx, y, hy, h3⟩ := hr₁ S hS
    have : r' ≤ r₁ := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨S', h1, h2, x, hx, y, hy, by linarith⟩

end TwoNormal
