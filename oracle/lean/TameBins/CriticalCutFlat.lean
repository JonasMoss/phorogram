module

public import TameBins.CriticalCutSup
import Mathlib.Tactic

/-!
# Masses near an end

`Flat f e b`: beyond `b` the function `ψ` changes by a factor of at most `exp (|u - w| / 250)`. All
live ends with a finite limit have this property. It gives upper and lower bounds for the mass `gapOf`
between two places, for ends of the line and for poles at once.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails.Cut
open TameBins.Sparse.Ends OracleCount

variable {f : ℝ → ℝ} {e : End} {a b c u v w x y z p C : ℝ}

/-- `ψ` is positive and nearly constant beyond `b`. -/
structure Flat (f : ℝ → ℝ) (e : End) (b : ℝ) : Prop where
  pos : ∀ u ∈ Ici b, 0 < e.psi f u
  le : ∀ u ∈ Ici b, ∀ w ∈ Ici b, e.psi f u ≤ Real.exp (|u - w| / 250) * e.psi f w

theorem Flat.mono (h : Flat f e b) (hc : b ≤ c) : Flat f e c :=
  ⟨fun u hu => h.pos u (hc.trans hu), fun u hu w hw => h.le u (hc.trans hu) w (hc.trans hw)⟩

theorem exists_flat (hi : Integrable f) (h : Live f e) (hL : HasLim f e (p : EReal)) :
    ∃ b, 1 ≤ b ∧ Flat f e b := by
  obtain ⟨-, a, ha, h1, h2⟩ := h
  have hp1 : (1 : EReal) ≤ p := one_le_lim hi h1 h2 hL
  set s := p + 1
  have hs : 0 < s := by have : 1 ≤ p := by exact_mod_cast hp1
                        positivity
  have hp : (p : EReal) < (s : EReal) := by exact_mod_cast lt_add_one p
  have h0 : ((0 : ℝ) : EReal) < (p : EReal) := lt_of_lt_of_le (by exact_mod_cast zero_lt_one) hp1
  obtain ⟨b, h3, h4, h5, h6, h7⟩ := ((rpow_monotone h1 h2 hL hp).and
    ((rpow_antitone h1 h2 hL h0).and ((eventually_gt_atTop a).and
    ((eventually_ge_atTop (250 * s)).and (eventually_ge_atTop 1))))).exists
  have hpos : ∀ u ∈ Ici b, 0 < e.psi f u := fun u hu =>
    mul_pos (Real.exp_pos _) (h1.pos _ (mem_image_of_mem _ (h5.trans_le hu)))
  refine ⟨b, h7, hpos, fun u hu w hw => ?_⟩
  have hu0 : 0 < u := by linarith [mem_Ici.1 hu]
  have hw0 : 0 < w := by linarith [mem_Ici.1 hw]
  have hpw := (hpos w hw).le
  rcases le_total w u with h9 | h9
  · have h10 : u ^ (0:ℝ) * e.psi f u ≤ w ^ (0:ℝ) * e.psi f w := h4 hw hu h9
    rw [Real.rpow_zero, Real.rpow_zero, one_mul, one_mul] at h10
    exact h10.trans (le_mul_of_one_le_left hpw (Real.one_le_exp (by positivity)))
  have h10 : u ^ s * e.psi f u ≤ w ^ s * e.psi f w := h3 hu hw h9
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h9)]
  calc e.psi f u ≤ (w / u) ^ s * e.psi f w := by
        rw [Real.div_rpow hw0.le hu0.le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right ?_ hpw
  rw [Real.rpow_def_of_pos (by positivity)]
  refine Real.exp_le_exp.2 ?_
  have h11 := Real.log_le_sub_one_of_pos (show 0 < w / u by positivity)
  calc Real.log (w / u) * s ≤ (w / u - 1) * s := by gcongr
    _ = (w - u) * (s / u) := by field_simp
    _ ≤ (w - u) * (1 / 250) := by
        refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 h9)
        rw [div_le_div_iff₀ hu0 (by norm_num)]; linarith [mem_Ici.1 hu]
    _ = _ := by ring

/-! ### The mass between two places -/

/-- The mass between two places, in any order. -/
def gapOf (f : ℝ → ℝ) (x y : ℝ) : ℝ := |dist f y - dist f x|

theorem gapOf_nonneg : 0 ≤ gapOf f x y := abs_nonneg _

theorem gapOf_comm (f : ℝ → ℝ) (x y : ℝ) : gapOf f x y = gapOf f y x := abs_sub_comm _ _

theorem gapOf_le_one (f : ℝ → ℝ) (x y : ℝ) : gapOf f x y ≤ 1 := by
  rw [gapOf, abs_le]
  constructor <;> linarith [cdf_nonneg (tailLaw f) x, cdf_nonneg (tailLaw f) y,
    cdf_le_one (tailLaw f) x, cdf_le_one (tailLaw f) y, show dist f x = cdf (tailLaw f) x from rfl,
    show dist f y = cdf (tailLaw f) y from rfl]

theorem gapOf_eq (hf : Density f) (x y : ℝ) : gapOf f x y = |∫ t in x..y, f t| := by
  rw [gapOf, dist, dist, hf.cdf_diff]

theorem gapOf_add (f : ℝ → ℝ) (h : y ∈ uIcc x z) : gapOf f x z = gapOf f x y + gapOf f y z := by
  unfold gapOf
  rcases mem_uIcc.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := dist_mono f h1
    have := dist_mono f h2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring
  · have := dist_mono f h1
    have := dist_mono f h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring

theorem gapOf_mono (f : ℝ → ℝ) (h : y ∈ uIcc x z) : gapOf f x y ≤ gapOf f x z := by
  rw [gapOf_add f h]; linarith [gapOf_nonneg (f := f) (x := y) (y := z)]

theorem gapOf_le (hf : Density f) (h : ∀ t ∈ uIcc x y, f t ≤ C) : gapOf f x y ≤ C * |y - x| := by
  rw [gapOf_eq hf, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  rw [Real.norm_of_nonneg (hf.nonneg t)]
  exact h t (uIoc_subset_uIcc ht)

theorem le_gapOf (hf : Density f) (h : ∀ t ∈ uIcc x y, C ≤ f t) : C * |y - x| ≤ gapOf f x y := by
  wlog hxy : x ≤ y generalizing x y
  · rw [gapOf_comm, abs_sub_comm]
    exact this (fun t ht => h t (uIcc_comm x y ▸ ht)) (le_of_not_ge hxy)
  rw [gapOf_eq hf, abs_of_nonneg (sub_nonneg.2 hxy)]
  refine le_trans ?_ (le_abs_self _)
  have h1 := intervalIntegral.integral_mono_on hxy (intervalIntegrable_const (c := C))
    hf.integrable.intervalIntegrable fun t ht => h t (by rwa [uIcc_of_le hxy])
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

/-- The mass between two places near an end is an integral of `ψ`. -/
theorem gapOf_pt (hf : Density f) (e : End) (h : u ≤ w) :
    gapOf f (e.pt u) (e.pt w) = ∫ s in u..w, e.psi f s := by
  obtain ⟨b, c, hbc, h1, h2, h3⟩ := e.slice_Ioo h
  have hu : e.pt u ∈ Icc b c := h3 ▸ mem_image_of_mem _ ⟨le_rfl, h⟩
  have hw : e.pt w ∈ Icc b c := h3 ▸ mem_image_of_mem _ ⟨h, le_rfl⟩
  have hd : |e.pt w - e.pt u| = c - b := by
    rw [h2, End.pt, End.pt, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, e.abs_dir, one_mul]
  have h4 : gapOf f (e.pt u) (e.pt w) = gapOf f b c := by
    rcases le_total (e.pt u) (e.pt w) with h5 | h5
    · rw [abs_of_nonneg (sub_nonneg.2 h5)] at hd
      rw [show e.pt u = b by linarith [hu.1, hw.2], show e.pt w = c by linarith [hu.1, hw.2]]
    · rw [abs_of_nonpos (sub_nonpos.2 h5)] at hd
      rw [show e.pt u = c by linarith [hw.1, hu.2], show e.pt w = b by linarith [hw.1, hu.2],
        gapOf_comm]
  rw [h4, gapOf_eq hf, intervalIntegral.integral_of_le hbc, integral_Ioc_eq_integral_Ioo, ← h1,
    e.setIntegral_slice measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le h]
  exact abs_of_nonneg (intervalIntegral.integral_nonneg h fun s _ => psi_nonneg hf e s)

/-- Upper and lower bounds for the mass between two places near an end. -/
theorem Flat.gap (hf : Density f) (h : Flat f e b) (hv : v ∈ Ici b) (hu : u ∈ Ici b) :
    gapOf f (e.pt v) (e.pt u) ≤ |u - v| * (Real.exp (|u - v| / 250) * e.psi f v) ∧
      |u - v| * (Real.exp (-(|u - v| / 250)) * e.psi f v) ≤ gapOf f (e.pt v) (e.pt u) := by
  -- the statement for places in order, with bounds that hold between them
  have key : ∀ x y m M : ℝ, x ≤ y → (∀ s ∈ Icc x y, m ≤ e.psi f s ∧ e.psi f s ≤ M) →
      gapOf f (e.pt x) (e.pt y) ≤ (y - x) * M ∧ (y - x) * m ≤ gapOf f (e.pt x) (e.pt y) := by
    intro x y m M hxy hs
    have hi : IntervalIntegrable (e.psi f) volume x y :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).2
        (integrableOn_psi hf.integrable e measurableSet_Ioc)
    rw [gapOf_pt hf e hxy]
    constructor
    · have := intervalIntegral.integral_mono_on hxy hi (intervalIntegrable_const (c := M))
        fun s h1 => (hs s h1).2
      rwa [intervalIntegral.integral_const, smul_eq_mul] at this
    · have := intervalIntegral.integral_mono_on hxy (intervalIntegrable_const (c := m)) hi
        fun s h1 => (hs s h1).1
      rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  have bd : ∀ s ∈ Ici b, |s - v| ≤ |u - v| →
      Real.exp (-(|u - v| / 250)) * e.psi f v ≤ e.psi f s ∧
        e.psi f s ≤ Real.exp (|u - v| / 250) * e.psi f v := by
    intro s hs hsv
    have hp := h.pos v hv
    have hp' := h.pos s hs
    constructor
    · rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      refine (h.le v hv s hs).trans ?_
      rw [abs_sub_comm v s]; gcongr
    · exact (h.le s hs v hv).trans (by gcongr)
  rcases le_total v u with h1 | h1
  · have := key v u _ _ h1 fun s hs => bd s (le_trans hv hs.1) (by
      rw [abs_of_nonneg (sub_nonneg.2 hs.1), abs_of_nonneg (sub_nonneg.2 h1)]; linarith [hs.2])
    have e1 : |u - v| = u - v := abs_of_nonneg (sub_nonneg.2 h1)
    rw [e1] at this ⊢; exact this
  · have := key u v _ _ h1 fun s hs => bd s (le_trans hu hs.1) (by
      rw [abs_of_nonpos (sub_nonpos.2 hs.2), abs_of_nonpos (sub_nonpos.2 h1)]; linarith [hs.1])
    have e1 : |u - v| = v - u := by rw [abs_of_nonpos (sub_nonpos.2 h1)]; ring
    rw [gapOf_comm, e1] at this; rw [e1]; exact this

/-! ### The distance to the end -/

/-- The distance to the end, with a sign. -/
def far (e : End) (x : ℝ) : ℝ := e.σ * (x - e.z)

theorem far_pt (e : End) (u : ℝ) : far e (e.pt u) = Real.exp (e.ρ * u) := e.mul_pt u

theorem far_sub (e : End) (x y : ℝ) : far e x - far e y = e.σ * (x - y) := by unfold far; ring

theorem abs_far (e : End) (x y : ℝ) : |far e x - far e y| = |x - y| := by
  rw [far_sub, abs_mul, e.abs_dir, one_mul]

theorem far_inj (e : End) (h : far e x = far e y) : x = y := by
  have := abs_far e x y
  rw [h, sub_self, abs_zero] at this
  exact sub_eq_zero.1 (abs_eq_zero.1 this.symm)

theorem far_mem (e : End) (h : x ∈ uIcc y z) : far e x ∈ uIcc (far e y) (far e z) := by
  unfold far
  rcases e.dir with h1 | h1 <;> rcases mem_uIcc.1 h with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h1, mem_uIcc]
  · left; constructor <;> linarith
  · right; constructor <;> linarith
  · right; constructor <;> linarith
  · left; constructor <;> linarith

theorem mem_far (e : End) (h : far e x ∈ uIcc (far e y) (far e z)) : x ∈ uIcc y z := by
  unfold far at h
  rcases e.dir with h1 | h1 <;> rcases mem_uIcc.1 h with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
    rw [h1] at h2 h3 <;> rw [mem_uIcc]
  · left; constructor <;> linarith
  · right; constructor <;> linarith
  · right; constructor <;> linarith
  · left; constructor <;> linarith

/-- The coordinate of a place. -/
def loc (e : End) (x : ℝ) : ℝ := e.ρ * Real.log (far e x)

theorem pt_loc (e : End) (h : 0 < far e x) : e.pt (loc e x) = x := by
  refine far_inj e ?_
  rw [far_pt, loc, ← mul_assoc, e.sq_rho, one_mul, Real.exp_log h]

/-- Closer places have a larger density. -/
theorem Flat.anti (h : Flat f e b) (hx : 0 < far e x) (hxy : far e x ≤ far e y)
    (hbx : b ≤ loc e x) (hby : b ≤ loc e y) : f y ≤ f x := by
  have hy := hx.trans_le hxy
  conv_lhs => rw [← pt_loc e hy]
  conv_rhs => rw [← pt_loc e hx]
  rw [e.f_pt f, e.f_pt f]
  have h1 := h.le _ hby _ hbx
  have h2 : |loc e y - loc e x| = Real.log (far e y) - Real.log (far e x) := by
    rw [loc, loc, ← mul_sub, abs_mul, e.abs_rho, one_mul,
      abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hx hxy))]
  have h3 : ∀ x, e.ρ * loc e x = Real.log (far e x) := fun x => by
    rw [loc, ← mul_assoc, e.sq_rho, one_mul]
  have h4 : 0 ≤ |loc e y - loc e x| := abs_nonneg _
  rw [h3, h3]
  calc Real.exp (-Real.log (far e y)) * e.psi f (loc e y)
      ≤ Real.exp (-Real.log (far e y)) * (Real.exp (|loc e y - loc e x|) * e.psi f (loc e x)) := by
        have := (h.pos _ hbx).le
        gcongr
        refine h1.trans ?_
        gcongr; linarith
    _ = _ := by rw [h2, ← mul_assoc, ← Real.exp_add]; ring_nf

end TameBins.Profile.Tails.Cut
