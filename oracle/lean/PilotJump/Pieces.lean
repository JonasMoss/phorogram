import PilotJump.Order

/-! # Densities that are piecewise H¹

`PieceH1`: a density on [0,1] with a square integrable derivative away from finitely many points.
It is bounded and measurable, so it meets the internal conditions `Nice` after it is set to 0
outside [0,1] (`PieceH1.nice`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.PilotJump
open KernelSlope GeneralPilot

variable {n : ℕ} {θ u v x y : ℝ} {f f' : ℝ → ℝ} {Θ : Finset ℝ}

/-- f is a density on [0,1]. Away from the finite set Θ of inner points it is the integral of f',
and f' is square integrable. So f is H¹ between neighbouring points of Θ, and may jump at Θ. -/
structure PieceH1 (f f' : ℝ → ℝ) (Θ : Finset ℝ) : Prop where
  nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x
  mass : ∫ x in (0:ℝ)..1, f x = 1
  inner : ∀ θ ∈ Θ, θ ∈ Ioo (0:ℝ) 1
  slope : MemLp f' 2 (volume.restrict (Ioc 0 1))
  move : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → (∀ θ ∈ Θ, θ ∉ Icc x y) → f y - f x = ∫ t in x..y, f' t

/-- f on [0,1], and 0 elsewhere. -/
def cut (f : ℝ → ℝ) : ℝ → ℝ := (Icc 0 1).indicator f

/-- The size of the slope on [0,1], and 0 elsewhere. -/
def slopeCut (f' : ℝ → ℝ) : ℝ → ℝ := (Ioc 0 1).indicator fun x => |f' x|

theorem cut_of (hx : x ∈ Icc (0:ℝ) 1) : cut f x = f x := indicator_of_mem hx _

theorem PieceH1.slope_int (h : PieceH1 f f' Θ) : Integrable (slopeCut f') := by
  have := unitVol_isProb
  have h1 : Integrable f' unitVol := MemLp.integrable (q := 2) one_le_two h.slope
  exact (integrable_indicator_iff measurableSet_Ioc).2 h1.abs

theorem PieceH1.move_le (h : PieceH1 f f' Θ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1)
    (hθ : ∀ θ ∈ Θ, θ ∉ Icc x y) : |f y - f x| ≤ ∫ t in Ioc x y, slopeCut f' t := by
  rw [h.move x y hx hxy hy hθ, intervalIntegral.integral_of_le hxy]
  refine abs_integral_le_integral_abs.trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have h1 : t ∈ Ioc (0:ℝ) 1 := ⟨hx.trans_lt ht.1, ht.2.trans hy⟩
  exact (indicator_of_mem h1 fun x => |f' x|).symm

theorem slopeCut_nonneg (x : ℝ) : 0 ≤ slopeCut f' x := indicator_nonneg (fun _ _ => abs_nonneg _) _

/-- One value for each piece bounds f. -/
theorem PieceH1.bounded (h : PieceH1 f f' Θ) : ∃ M, ∀ x, cut f x ≤ M := by
  classical
  let sig (x : ℝ) : Finset ℝ := Θ.filter (· < x)
  let rep (S : Finset ℝ) : ℝ := if hS : ∃ y, y ∈ Icc (0:ℝ) 1 ∧ y ∉ Θ ∧ sig y = S then f hS.choose else 0
  have n1 : 0 ≤ ∑ S ∈ Θ.powerset, |rep S| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have n2 : 0 ≤ ∑ θ ∈ Θ, |f θ| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have n3 : 0 ≤ ∫ t, slopeCut f' t := integral_nonneg slopeCut_nonneg
  refine ⟨∑ S ∈ Θ.powerset, |rep S| + ∑ θ ∈ Θ, |f θ| + ∫ t, slopeCut f' t, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · rw [cut_of hx]
    by_cases hxθ : x ∈ Θ
    · have h1 : |f x| ≤ ∑ θ ∈ Θ, |f θ| := Finset.single_le_sum (f := fun θ => |f θ|) (fun _ _ => abs_nonneg _) hxθ
      linarith [le_abs_self (f x)]
    · have hS : ∃ y, y ∈ Icc (0:ℝ) 1 ∧ y ∉ Θ ∧ sig y = sig x := ⟨x, hx, hxθ, rfl⟩
      have e : rep (sig x) = f hS.choose := dite_eq_left hS
      obtain ⟨y0, y1, y2⟩ := hS.choose_spec
      set y := hS.choose
      have h1 := Finset.single_le_sum (f := fun S => |rep S|) (fun _ _ => abs_nonneg _)
        (Finset.mem_powerset.2 (Finset.filter_subset (· < x) Θ))
      have h2 : |f x - f y| ≤ ∫ t, slopeCut f' t := by
        have hb (p q : ℝ) (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) (hqθ : q ∉ Θ) (hs : sig p = sig q)
            (hpq : p ≤ q) (hpθ : p ∉ Θ) : |f q - f p| ≤ ∫ t, slopeCut f' t := by
          refine (h.move_le hp.1 hpq hq.2 fun θ hθ h3 => ?_).trans
            (setIntegral_le_integral h.slope_int (ae_of_all _ slopeCut_nonneg))
          have h4 : θ < q := lt_of_le_of_ne h3.2 fun e => hqθ (e ▸ hθ)
          have h5 : θ ∈ sig p := hs ▸ Finset.mem_filter.2 ⟨hθ, h4⟩
          exact absurd (Finset.mem_filter.1 h5).2 (not_lt.2 h3.1)
        rcases le_total y x with hyx | hyx
        · exact hb y x y0 hx hxθ y2 hyx y1
        · rw [abs_sub_comm]; exact hb x y hx y0 y1 y2.symm hyx hxθ
      have h3 := le_abs_self (f x - f y)
      have h4 := le_abs_self (f y)
      change |rep (sig x)| ≤ _ at h1
      rw [e] at h1
      linarith
  · rw [cut, indicator_of_notMem hx]; positivity

theorem PieceH1.meas (h : PieceH1 f f' Θ) : Measurable (cut f) := by
  classical
  have hs : ((insert 0 (insert 1 Θ) : Finset ℝ) : Set ℝ).Finite := Finset.finite_toSet _
  refine measurable_of_measurable_on_compl_finite _ hs (Continuous.measurable ?_)
  rw [← continuousOn_iff_continuous_domRestrict]
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  have hx' : x ≠ 0 ∧ x ≠ 1 ∧ x ∉ Θ := by simpa using hx
  by_cases hm : x ∈ Icc (0:ℝ) 1
  · have h0 : x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne hm.1 (Ne.symm hx'.1), lt_of_le_of_ne hm.2 hx'.2.1⟩
    have hU : ((Θ : Set ℝ)ᶜ ∩ Ioo 0 1) ∈ 𝓝 x :=
      inter_mem ((Finset.finite_toSet Θ).isClosed.isOpen_compl.mem_nhds (by simpa using hx'.2.2)) (Ioo_mem_nhds h0.1 h0.2)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    have hii : Integrable ((Ioc (0:ℝ) 1).indicator f') := by
      have := unitVol_isProb
      exact (integrable_indicator_iff measurableSet_Ioc).2 (MemLp.integrable (q := 2) one_le_two h.slope)
    have hc : Continuous fun y => ∫ t in x..y, (Ioc (0:ℝ) 1).indicator f' t :=
      intervalIntegral.continuous_primitive (fun _ _ => hii.intervalIntegrable) x
    have hc2 : ContinuousAt (fun y => f x + ∫ t in x..y, (Ioc (0:ℝ) 1).indicator f' t) x :=
      (continuous_const.add hc).continuousAt
    refine hc2.congr ?_
    filter_upwards [Metric.ball_mem_nhds x hε] with y hy
    have sub : uIcc x y ⊆ (Θ : Set ℝ)ᶜ ∩ Ioo 0 1 := by
      refine Subset.trans ?_ hball
      rw [← segment_eq_uIcc]
      exact (convex_ball x ε).segment_subset (Metric.mem_ball_self hε) hy
    have hy1 : y ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self (sub right_mem_uIcc).2
    have e1 : ∫ t in x..y, (Ioc (0:ℝ) 1).indicator f' t = ∫ t in x..y, f' t :=
      intervalIntegral.integral_congr fun t ht => indicator_of_mem (Ioo_subset_Ioc_self (sub ht).2) _
    rw [cut_of hy1, e1]
    rcases le_total x y with hxy | hxy
    · rw [← h.move x y hm.1 hxy hy1.2 fun θ hθ h3 => (sub (Icc_subset_uIcc h3)).1 hθ]; ring
    · rw [intervalIntegral.integral_symm, ← h.move y x hy1.1 hxy hm.2 fun θ hθ h3 => (sub (Icc_subset_uIcc' h3)).1 hθ]; ring
  · refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hm] with y hy
    exact (indicator_of_notMem hy _).symm

theorem PieceH1.nice (h : PieceH1 f f' Θ) : ∃ M, Nice (cut f) (slopeCut f') Θ M := by
  obtain ⟨M, hM⟩ := h.bounded
  refine ⟨M, h.meas, fun x => indicator_nonneg h.nonneg x, hM, ?_, slopeCut_nonneg, h.slope_int, ?_, ?_⟩
  · refine Eq.trans ?_ h.mass
    refine intervalIntegral.integral_congr fun x hx => cut_of ?_
    rwa [uIcc_of_le zero_le_one] at hx
  · have h1 : Integrable (fun x => f' x ^ 2) unitVol := h.slope.integrable_sq
    refine ((integrable_indicator_iff measurableSet_Ioc).2 h1).congr (ae_of_all _ fun x => ?_)
    simp only [slopeCut, indicator_apply]; split_ifs <;> simp
  · intro x y hx hxy hy hθ
    rw [cut_of ⟨hx.trans hxy, hy⟩, cut_of ⟨hx, hxy.trans hy⟩]
    exact h.move_le hx hxy hy hθ

/-! ### Nothing changes on [0,1] -/

theorem histLoss_cut (X : Fin n → ℝ) (B : Bins) : histLoss (cut f) X B = histLoss f X B := by
  unfold histLoss
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  simp only [cut_of hx]

theorem law_cut (f : ℝ → ℝ) : densLaw (cut f) = densLaw f := by
  unfold densLaw
  refine withDensity_congr_ae ?_
  have h : ∀ᵐ x ∂unitVol, x ∈ Ioc (0:ℝ) 1 := unit_ae
  filter_upwards [h] with x hx
  rw [cut_of (Ioc_subset_Icc_self hx)]

/-- One-sided limits give the two levels near the jump. -/
theorem step_of (hθ : θ ∈ Ioo (0:ℝ) 1) (hu : Tendsto f (𝓝[<] θ) (𝓝 u)) (hv : Tendsto f (𝓝[>] θ) (𝓝 v))
    {η : ℝ} (hη : 0 < η) : ∃ ρ : ℝ, 0 < ρ ∧ Step (cut f) θ ρ η u v := by
  have h1 : ∀ᶠ y in 𝓝[<] θ, |f y - u| ≤ η := by
    filter_upwards [hu (Metric.ball_mem_nhds u hη)] with y hy
    exact (Real.dist_eq _ _ ▸ Metric.mem_ball.1 hy).le
  have h2 : ∀ᶠ y in 𝓝[>] θ, |f y - v| ≤ η := by
    filter_upwards [hv (Metric.ball_mem_nhds v hη)] with y hy
    exact (Real.dist_eq _ _ ▸ Metric.mem_ball.1 hy).le
  obtain ⟨l, hl, hl2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hθ.1).1 h1
  obtain ⟨r, hr, hr2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hθ.2).1 h2
  have hl' : l < θ := hl
  have hr' : θ < r := hr
  refine ⟨min (min (θ-l) (r-θ)) (min θ (1-θ)), ?_, ?_⟩
  · exact lt_min (lt_min (by linarith) (by linarith)) (lt_min hθ.1 (by linarith [hθ.2]))
  set ρ := min (min (θ-l) (r-θ)) (min θ (1-θ))
  have a1 : ρ ≤ θ - l := (min_le_left _ _).trans (min_le_left _ _)
  have a2 : ρ ≤ r - θ := (min_le_left _ _).trans (min_le_right _ _)
  have a3 : ρ ≤ θ := (min_le_right _ _).trans (min_le_left _ _)
  have a4 : ρ ≤ 1 - θ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨fun y hy => ?_, fun y hy => ?_, by linarith, by linarith⟩
  · rw [cut_of ⟨by linarith [hy.1], by linarith [hy.2, hθ.2]⟩]
    exact hl2 ⟨by linarith [hy.1], hy.2⟩
  · rw [cut_of ⟨by linarith [hy.1, hθ.1], by linarith [hy.2]⟩]
    exact hr2 ⟨hy.1, by linarith [hy.2]⟩

end OracleCount.PilotJump
