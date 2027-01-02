import TameRate.Order

/-! # Which sides are fine

Let f² and its derivative be monotone on one side of p, and compare |x-p| |f'| with f there.

* If it is at most f/5, then f ≤ C |x-p|^(-1/5) and the rate is integrable.
* If it is between f/5 and f, the side is steady.
* If it is more than f, then f increases with the distance, since otherwise f ≥ c/|x-p| and f is not integrable. So f is
  bounded near p, and the rate is integrable.

One of these holds near p if f is definable in an o-minimal structure (`fine_tame`). -/

open MeasureTheory Set Filter FirstOrder TameBins
open scoped Topology
noncomputable section
namespace OracleCount.TameRate
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk.Lower TameRisk Fixed

variable {f : ℝ → ℝ} {s : Bool} {p R r y : ℝ}

/-- The pieces of f on one side of p. -/
structure Piece (f : ℝ → ℝ) (s : Bool) (p R : ℝ) : Prop where
  pos : 0 < R
  left : 0 ≤ lft s p 0 R
  right : rgt s p 0 R ≤ 1
  diff : DifferentiableOn ℝ f (Ioo (lft s p 0 R) (rgt s p 0 R))
  mono : Mono (SquareRisk.sq f) (Ioo (lft s p 0 R) (rgt s p 0 R))
  mono' : Mono (deriv (SquareRisk.sq f)) (Ioo (lft s p 0 R) (rgt s p 0 R))

theorem side_measurable {G : ℝ → ℝ} (h : Measurable G) : Measurable fun y => G (pt s p y) := by
  cases s
  · exact h.comp (measurable_const.sub measurable_id)
  · exact h.comp (measurable_const.add measurable_id)

theorem side_integrable {G : ℝ → ℝ} (h : IntervalIntegrable (fun y => G (pt s p y)) volume 0 R) :
    IntervalIntegrable G volume (lft s p 0 R) (rgt s p 0 R) := by
  cases s
  · simpa [pt, lft, rgt] using (h.comp_sub_left p).symm
  · simpa [pt, lft, rgt, add_comm] using h.comp_sub_right p

theorem side_integrable' {G : ℝ → ℝ} (h : ∀ a b, IntervalIntegrable G volume a b) :
    IntervalIntegrable (fun y => G (pt s p y)) volume 0 R := by
  cases s
  · simpa [pt] using (h (p-0) (p-R)).comp_sub_left p
  · simpa [pt] using (h (p+0) (p+R)).comp_add_left p

namespace Piece

theorem diffAt (h : Piece f s p R) (hy : y ∈ Ioo 0 R) : DifferentiableAt ℝ f (pt s p y) :=
  (h.diff _ (pt_mem.mpr hy)).differentiableAt (isOpen_Ioo.mem_nhds (pt_mem.mpr hy))

theorem mono_f (h : Piece f s p R) (hf : ∀ x, 0 ≤ f x) : Mono f (Ioo (lft s p 0 R) (rgt s p 0 R)) :=
  h.mono.imp (fun h _ hx _ hy hxy => (pow_le_pow_iff_left₀ (hf _) (hf _) two_ne_zero).mp (h hx hy hxy))
    fun h _ hx _ hy hxy => (pow_le_pow_iff_left₀ (hf _) (hf _) two_ne_zero).mp (h hx hy hxy)

/-- Monotone in the distance. -/
theorem mono_dist (h : Piece f s p R) (hf : ∀ x, 0 ≤ f x) : Mono (fun y => f (pt s p y)) (Ioo 0 R) := by
  have hm := h.mono_f hf
  cases s
  · rcases hm with hm | hm
    · exact Or.inr fun x hx y hy hxy => hm (pt_mem.mpr hy) (pt_mem.mpr hx) (by simp [pt]; linarith)
    · exact Or.inl fun x hx y hy hxy => hm (pt_mem.mpr hy) (pt_mem.mpr hx) (by simp [pt]; linarith)
  · rcases hm with hm | hm
    · exact Or.inl fun x hx y hy hxy => hm (pt_mem.mpr hx) (pt_mem.mpr hy) (by simp only [pt]; simpa using hxy)
    · exact Or.inr fun x hx y hy hxy => hm (pt_mem.mpr hx) (pt_mem.mpr hy) (by simp only [pt]; simpa using hxy)

/-- A bound for the rate by an integrable function of the distance. -/
theorem flat (h : Piece f s p R) (hS : SDens f) (hr : 0 < r) (hrR : r ≤ R) {H : ℝ → ℝ}
    (hi : IntervalIntegrable H volume 0 r) (hb : ∀ y ∈ Ioo 0 r, TameRisk.rate f (pt s p y) ≤ H y) : Fine f s p := by
  have hj := side_in (s := s) (p := p) le_rfl hrR
  have hs : Ioo (lft s p 0 r) (rgt s p 0 r) ⊆ Ioo (lft s p 0 R) (rgt s p 0 R) := Ioo_subset_Ioo hj.1 hj.2
  refine ⟨r, Or.inl ⟨hr, h.diff.mono hs, h.mono.imp (·.mono hs) (·.mono hs), h.mono'.imp (·.mono hs) (·.mono hs),
    side_integrable ?_⟩⟩
  have hm : Measurable (TameRisk.rate f) := (hS.meas.mul (measurable_deriv f).abs).pow_const _
  refine hi.mono_fun' (side_measurable hm).aestronglyMeasurable ?_
  rw [uIoc_of_le hr.le, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [Real.norm_of_nonneg (rate_nonneg' hS.nonneg _)]
  exact hb y hy

/-- If f changes slowly, f(x) |x-p|^(1/5) increases with the distance. -/
theorem slow_up (h : Piece f s p R) (hc : ∀ y ∈ Ioo 0 R, y*|deriv f (pt s p y)| ≤ f (pt s p y)/5) :
    MonotoneOn (fun y => y^(1/5:ℝ) * f (pt s p y)) (Ioo 0 R) := by
  have hd (y) (hy : y ∈ Ioo 0 R) := pt_deriv (h.diffAt hy)
  have hE (y D : ℝ) (hy : 0 < y) (h1 : HasDerivAt (fun y => f (pt s p y)) D y) :
      HasDerivAt (fun y => y^(1/5:ℝ) * f (pt s p y)) (1/5*y^(1/5-1:ℝ) * f (pt s p y) + y^(1/5:ℝ)*D) y :=
    (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).mul h1
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_
  · obtain ⟨D, h1, -⟩ := hd y hy
    exact (hE y D hy.1 h1).continuousAt.continuousWithinAt
  · have hy := interior_subset hy
    obtain ⟨D, h1, -⟩ := hd y hy
    exact (hE y D hy.1 h1).differentiableAt.differentiableWithinAt
  · have hy := interior_subset hy
    obtain ⟨D, h1, h2⟩ := hd y hy
    have hy0 := hy.1
    rw [(hE y D hy.1 h1).deriv]
    have e : y^(1/5:ℝ) = y^(1/5-1:ℝ)*y := by
      nth_rewrite 3 [← Real.rpow_one y]; rw [← Real.rpow_add hy0]; norm_num
    have h3 := hc y hy
    have h4 := mul_le_mul_of_nonneg_left (neg_abs_le D) hy0.le
    rw [h2] at h4
    have h5 : 0 ≤ y^(1/5-1:ℝ)*(f (pt s p y)/5 + y*D) := mul_nonneg (by positivity) (by linarith)
    refine h5.trans_eq ?_
    rw [e]; ring

/-- The case of a slow change. -/
theorem fine_slow (h : Piece f s p R) (hS : SDens f)
    (hc : ∀ y ∈ Ioo 0 R, y*|deriv f (pt s p y)| ≤ f (pt s p y)/5) : Fine f s p := by
  have hup := h.slow_up hc
  have hr := half_pos h.pos
  have hrR : R/2 < R := by linarith [h.pos]
  set C := (R/2)^(1/5:ℝ) * f (pt s p (R/2)) with hC
  have hC0 : 0 ≤ C := mul_nonneg (by positivity) (hS.nonneg _)
  have hi : IntervalIntegrable (fun y : ℝ => (C^2)^(2/3:ℝ) * y^(-(14/15):ℝ)) volume 0 (R/2) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  refine h.flat hS hr hrR.le hi fun y hy => ?_
  have hy0 := hy.1
  have my : y ∈ Ioo 0 R := ⟨hy.1, hy.2.trans hrR⟩
  have h1 : y^(1/5:ℝ) * f (pt s p y) ≤ C := hup my ⟨hr, hrR⟩ hy.2.le
  have h2 : f (pt s p y) ≤ C*y^(-(1/5):ℝ) := by
    rw [Real.rpow_neg hy0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
  have hf := hS.nonneg (pt s p y)
  have h3 : |deriv f (pt s p y)| ≤ C*y^(-(1/5):ℝ)/y := by
    rw [le_div_iff₀ hy0]
    have := hc y my
    linarith
  have h4 : f (pt s p y)*|deriv f (pt s p y)| ≤ C^2*y^(-(7/5):ℝ) := by
    have e : C^2*y^(-(7/5):ℝ) = C*y^(-(1/5):ℝ)*(C*y^(-(1/5):ℝ)/y) := by
      have e1 : y^(-(7/5):ℝ) = y^(-(1/5):ℝ)*y^(-(1/5):ℝ)*y^(-1:ℝ) := by
        rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]; norm_num
      rw [e1, Real.rpow_neg_one]; ring
    rw [e]; gcongr
  refine (Real.rpow_le_rpow (mul_nonneg hf (abs_nonneg _)) h4 (by norm_num)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hy0.le]; norm_num

/-- If f changes fast, it does not fall with the distance, since it would be at least c/|x-p|. -/
theorem fast_up (h : Piece f s p R) (hS : SDens f) (hp : ∀ y ∈ Ioo 0 R, 0 < f (pt s p y))
    (hc : ∀ y ∈ Ioo 0 R, f (pt s p y) < y*|deriv f (pt s p y)|) :
    ¬ AntitoneOn (fun y => f (pt s p y)) (Ioo 0 R) := by
  intro hm
  have hd (y) (hy : y ∈ Ioo 0 R) := pt_deriv (h.diffAt hy)
  have hr := half_pos h.pos
  have hrR : R/2 < R := by linarith [h.pos]
  have hdown : AntitoneOn (fun y => y * f (pt s p y)) (Ioo 0 R) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _) (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨D, h1, -⟩ := hd y hy
      exact ((hasDerivAt_id y).mul h1).continuousAt.continuousWithinAt
    · obtain ⟨D, h1, -⟩ := hd y (interior_subset hy)
      exact ((hasDerivAt_id y).mul h1).differentiableAt.differentiableWithinAt
    · have hy := interior_subset hy
      obtain ⟨D, h1, h2⟩ := hd y hy
      have e : deriv (fun y => y * f (pt s p y)) y = 1 * f (pt s p y) + y*D := ((hasDerivAt_id y).mul h1).deriv
      have h0 : D ≤ 0 := by
        rw [← h1.deriv, ← derivWithin_of_isOpen isOpen_Ioo hy]; exact hm.derivWithin_nonpos
      have h3 := hc y hy
      rw [← h2, abs_of_nonpos h0] at h3
      rw [e]; linarith
  set c := R/2 * f (pt s p (R/2)) with hc'
  have hc0 : 0 < c := mul_pos hr (hp _ ⟨hr, hrR⟩)
  have hi : IntervalIntegrable (fun y => f (pt s p y)) volume 0 (R/2) := side_integrable' hS.int
  have hi2 := (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le).mp (hi.const_mul c⁻¹)
  have h1 : IntegrableOn (fun y : ℝ => y^(-1:ℝ)) (Ioo 0 (R/2)) := by
    refine hi2.mono' (measurable_id.pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hy0 := hy.1
    have h2 : c ≤ y * f (pt s p y) := hdown ⟨hy.1, hy.2.trans hrR⟩ ⟨hr, hrR⟩ hy.2.le
    rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg_one, inv_le_iff_one_le_mul₀ hy0, mul_assoc,
      le_inv_mul_iff₀ hc0]
    linarith
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hr).mp h1
  linarith

/-- The case of a fast change. -/
theorem fine_fast (h : Piece f s p R) (hS : SDens f) (hp : ∀ y ∈ Ioo 0 R, 0 < f (pt s p y))
    (hc : ∀ y ∈ Ioo 0 R, f (pt s p y) < y*|deriv f (pt s p y)|) : Fine f s p := by
  have hd (y) (hy : y ∈ Ioo 0 R) := pt_deriv (h.diffAt hy)
  have hr := half_pos h.pos
  have hrR : R/2 < R := by linarith [h.pos]
  rcases h.mono_dist hS.nonneg with hm | hm
  · set F : ℝ → ℝ := (Ioi 0).indicator fun y => f (pt s p y) with hF
    have hF' {y} (hy : 0 < y) : F y = f (pt s p y) := indicator_of_mem hy _
    have hFm : MonotoneOn F (uIcc 0 (R/2)) := fun x hx y hy hxy => by
      rw [uIcc_of_le hr.le] at hx hy
      rcases hx.1.eq_or_lt with h0 | h0
      · rw [← h0, hF, indicator_of_notMem (by simp)]
        exact indicator_nonneg (fun _ _ => hS.nonneg _) _
      · rw [hF' h0, hF' (h0.trans_le hxy)]
        exact hm ⟨h0, hx.2.trans_lt hrR⟩ ⟨h0.trans_le hxy, hy.2.trans_lt hrR⟩ hxy
    have hi := (intervalIntegrable_const (c := (1:ℝ))).add ((hFm.intervalIntegrable_deriv.norm).const_mul (f (pt s p (R/2))))
    refine h.flat hS hr hrR.le hi fun y hy => ?_
    have my : y ∈ Ioo 0 R := ⟨hy.1, hy.2.trans hrR⟩
    obtain ⟨D, h1, h2⟩ := hd y my
    have e : deriv F y = D := by
      refine (h1.congr_of_eventuallyEq ?_).deriv
      filter_upwards [Ioi_mem_nhds hy.1] with z hz using hF' hz
    have h3 : f (pt s p y) ≤ f (pt s p (R/2)) := hm my ⟨hr, hrR⟩ hy.2.le
    rw [e, Real.norm_eq_abs, h2, TameRisk.rate]
    have h4 : 0 ≤ f (pt s p y)*|deriv f (pt s p y)| := mul_nonneg (hS.nonneg _) (abs_nonneg _)
    have h5 : f (pt s p y)*|deriv f (pt s p y)| ≤ f (pt s p (R/2))*|deriv f (pt s p y)| :=
      mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    calc _ ≤ (1 + f (pt s p y)*|deriv f (pt s p y)|)^(2/3:ℝ) := Real.rpow_le_rpow h4 (by linarith) (by norm_num)
      _ ≤ (1 + f (pt s p y)*|deriv f (pt s p y)|)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ _ := by rw [Real.rpow_one]; linarith
  · exact absurd hm (h.fast_up hS hp hc)

/-- The case of a power. -/
theorem fine_steady (h : Piece f s p R) (hS : SDens f) {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1)
    (hp : ∀ y ∈ Ioo 0 R, 0 < f (pt s p y)) (hc : ∀ y ∈ Ioo 0 R, k*f (pt s p y) ≤ y*|deriv f (pt s p y)| ∧
      y*|deriv f (pt s p y)| ≤ f (pt s p y)) : Fine f s p :=
  ⟨R, Or.inr ⟨k, h.pos, h.left, h.right, hk, hk1, h.mono_f hS.nonneg, fun _ hy => h.diffAt hy, hp, hc⟩⟩

theorem shrink (h : Piece f s p R) (hr : 0 < r) (hrR : r ≤ R) : Piece f s p r := by
  have hj := side_in (s := s) (p := p) le_rfl hrR
  have hs : Ioo (lft s p 0 r) (rgt s p 0 r) ⊆ Ioo (lft s p 0 R) (rgt s p 0 R) := Ioo_subset_Ioo hj.1 hj.2
  exact ⟨hr, h.left.trans hj.1, hj.2.trans h.right, h.diff.mono hs, h.mono.imp (·.mono hs) (·.mono hs),
    h.mono'.imp (·.mono hs) (·.mono hs)⟩

end Piece
end OracleCount.TameRate
