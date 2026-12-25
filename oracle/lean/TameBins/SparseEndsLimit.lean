module

public import TameBins.SparseEndsSize
public import TameBins.ExampleSlope
import Mathlib.Tactic

/-!
# The order of an end

`f` is constant or nice near each end (`near_end`). If it is nice and falls with the distance, then
`- u ψ' / ψ` has a limit `L ≥ 1`. The end is `Slow` if `L = 1`, and `Light` if `L > 1`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Ends
open TameBins.Exhaust (seg Nice)

variable {f ψ : ℝ → ℝ} {e : End} {u v w a b α : ℝ} {L : EReal}

/-- Near each end `f` is constant, or positive and smooth with a slope that is not zero. -/
theorem near_end (hf : Shape f) (e : End) : ∃ a, 1 ≤ a ∧
    ((∃ c, 0 ≤ c ∧ ∀ x ∈ e.arm a, f x = c) ∨ Nice f (e.arm a)) := by
  obtain ⟨Z, hZ⟩ := hf.pieces
  obtain ⟨a₀, ha₀⟩ := (Z.finite_toSet.preimage (e.injective_pt.injOn (s := _))).bddAbove
  set a := max 1 a₀
  have free : ∀ u, a < u → e.pt u ∉ Z := fun u hu h =>
    absurd (ha₀ h) (not_le.2 ((le_max_right _ _).trans_lt hu))
  refine ⟨a, le_max_left _ _, ?_⟩
  have key : ∀ w x, a < w → a < x → ∃ b c, e.pt w ∈ Ioo b c ∧ e.pt x ∈ Ioo b c ∧
      ((∀ y ∈ Ioo b c, f y = 0) ∨ (∃ k, 0 < k ∧ ∀ y ∈ Ioo b c, f y = k) ∨ Curved f b c) := by
    intro w x hw hx
    have h0 := lt_min hw hx
    set u := (a + min w x) / 2 with hu
    set v := max w x + 1 with hv
    have h1 := min_le_left w x
    have h2 := min_le_right w x
    have h3 := le_max_left w x
    have h4 := le_max_right w x
    obtain ⟨b, c, -, h5, -⟩ := e.slice_Ioo (v := u) (w := v) (by linarith)
    have hw' : e.pt w ∈ Ioo b c := h5 ▸ mem_image_of_mem _ ⟨by linarith, by linarith⟩
    have hx' : e.pt x ∈ Ioo b c := h5 ▸ mem_image_of_mem _ ⟨by linarith, by linarith⟩
    refine ⟨b, c, hw', hx', hZ b c (hw'.1.trans hw'.2) fun z hz h => ?_⟩
    rw [← h5] at h
    obtain ⟨y, hy, rfl⟩ := h
    exact free y (by linarith [hy.1]) hz
  have flat {b c k y : ℝ} (h : ∀ y ∈ Ioo b c, f y = k) (hy : y ∈ Ioo b c) : deriv f y = 0 := by
    have : f =ᶠ[𝓝 y] fun _ => k := by
      filter_upwards [isOpen_Ioo.mem_nhds hy] with x hx using h x hx
    rw [this.deriv_eq, deriv_const]
  by_cases hc : ∃ x, a < x ∧ deriv f (e.pt x) ≠ 0
  · obtain ⟨x, hx, h0⟩ := hc
    right
    have key2 : ∀ w, a < w → 0 < f (e.pt w) ∧ ContDiffAt ℝ 1 f (e.pt w) ∧ deriv f (e.pt w) ≠ 0 := by
      intro w hw
      obtain ⟨b, c, h1, h2, h3 | ⟨k, -, h3⟩ | h3⟩ := key w x hw hx
      · exact (h0 (flat h3 h2)).elim
      · exact (h0 (flat h3 h2)).elim
      · exact ⟨h3.pos _ h1, (h3.smooth.contDiffAt (isOpen_Ioo.mem_nhds h1)).of_le (by norm_num),
          h3.slope _ h1⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩; exact (key2 w hw).1
    · rintro _ ⟨w, hw, rfl⟩; exact (key2 w hw).2.1.contDiffWithinAt
    · rintro _ ⟨w, hw, rfl⟩; exact (key2 w hw).2.2
  · push Not at hc
    left
    have ha : a < a + 1 := lt_add_one a
    refine ⟨f (e.pt (a + 1)), hf.density.nonneg _, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨b, c, h1, h2, h3 | ⟨k, -, h3⟩ | h3⟩ := key w (a + 1) hw ha
    · rw [h3 _ h1, h3 _ h2]
    · rw [h3 _ h1, h3 _ h2]
    · exact (h3.slope _ h1 (hc w hw)).elim

/-! ## The limit -/

/-- The filter at the end. -/
theorem End.exists_isEnd (e : End) : ∃ l, IsEnd l (fun x => |x - e.z|) ∧ Tendsto e.pt atTop l := by
  have h0 : Tendsto (fun u : ℝ => Real.exp (-1 * u)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero
  rcases e.kind with ⟨h1, h2⟩ | h1 <;> rcases e.dir with h3 | h3
  · exact ⟨atTop, .inl ⟨.inl rfl, by simp [h2]⟩,
      Real.tendsto_exp_atTop.congr fun u => by simp [End.pt, h1, h2, h3]⟩
  · refine ⟨atBot, .inl ⟨.inr rfl, by simp [h2]⟩, ?_⟩
    have := tendsto_neg_atTop_atBot.comp Real.tendsto_exp_atTop
    refine this.congr fun u => ?_
    simp [End.pt, h1, h2, h3]
  · refine ⟨𝓝[>] e.z, .inr ⟨e.z, .inl rfl, rfl⟩,
      tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun u => ?_⟩⟩
    · have := (h0.const_mul 1).const_add e.z
      rw [mul_zero, add_zero] at this
      refine this.congr fun u => ?_
      simp [End.pt, h1, h3]
    · simp [End.pt, h3, Real.exp_pos]
  · refine ⟨𝓝[<] e.z, .inr ⟨e.z, .inr rfl, rfl⟩,
      tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun u => ?_⟩⟩
    · have := (h0.const_mul (-1)).const_add e.z
      rw [mul_zero, add_zero] at this
      refine this.congr fun u => ?_
      simp [End.pt, h1, h3]
    · simp [End.pt, h3, Real.exp_pos]

/-- The function `- u ψ' / ψ`. -/
def drop (f : ℝ → ℝ) (e : End) (u : ℝ) : ℝ :=
  e.ρ * ((order f (fun x => |x - e.z|) (e.pt u) - 1) * u)

theorem exists_drop_lim (hl : LogShape f) (e : End) :
    ∃ L : EReal, Tendsto (fun u => (drop f e u : EReal)) atTop (𝓝 L) := by
  obtain ⟨l, h1, h2⟩ := e.exists_isEnd
  obtain ⟨L, hL⟩ := hl l _ h1
  have h3 : Tendsto (fun u => (((order f (fun x => |x - e.z|) (e.pt u) - 1) * u : ℝ) : EReal))
      atTop (𝓝 L) := by
    refine (hL.comp h2).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with u hu
    simp only [Function.comp, e.dist_pt, Real.log_exp, abs_mul, e.abs_rho, one_mul,
      abs_of_nonneg hu]
  rcases e.rho with h | h
  · exact ⟨L, by simpa only [drop, h, one_mul] using h3⟩
  · refine ⟨-L, ?_⟩
    have := (continuous_neg.tendsto L).comp h3
    refine this.congr fun u => ?_
    simp only [drop, h, neg_one_mul, Function.comp, EReal.coe_neg]

/-- `f` falls with the distance to the end. -/
def Falls (f : ℝ → ℝ) (e : End) (a : ℝ) : Prop := ∀ x ∈ e.arm a, e.σ * deriv f x < 0

theorem hasDerivAt_psi (h : Nice f (e.arm a)) (hs : Falls f e a) (h0 : 0 < u) (hu : a < u) :
    HasDerivAt (e.psi f) (-(e.psi f u * drop f e u / u)) u := by
  have hx : e.pt u ∈ e.arm a := mem_image_of_mem _ hu
  have h1 : HasDerivAt (fun u => e.ρ * u) e.ρ u := by simpa using (hasDerivAt_id u).const_mul e.ρ
  have h2 : HasDerivAt (fun u => f (e.pt u)) _ u :=
    (h.differentiableAt (e.isOpen_arm a) hx).hasDerivAt.comp u (e.hasDerivAt_pt u)
  refine (h1.exp.mul h2).congr_deriv ?_
  have hp := h.pos _ hx
  have h3 : |deriv f (e.pt u)| = -(e.σ * deriv f (e.pt u)) := by
    rw [← abs_of_neg (hs _ hx), abs_mul, e.abs_dir, one_mul]
  simp only [drop, order, e.dist_pt, h3, End.psi]
  field_simp
  ring

/-- **Comparison with powers.** -/
theorem rpow_antitone (h : Nice f (e.arm a)) (hs : Falls f e a)
    (hL : Tendsto (fun u => (drop f e u : EReal)) atTop (𝓝 L)) (hα : (α : EReal) < L) :
    ∀ᶠ b in atTop, AntitoneOn (fun u => u ^ α * e.psi f u) (Ici b) := by
  obtain ⟨c, hc⟩ := eventually_atTop.1 (hL.eventually_const_lt hα)
  filter_upwards [eventually_ge_atTop c, eventually_gt_atTop 0, eventually_gt_atTop a]
    with b h1 h2 h3
  have hd : ∀ u ∈ Ici b, HasDerivAt (fun u => u ^ α * e.psi f u)
      (u ^ α * e.psi f u / u * (α - drop f e u)) u := fun u hu => by
    have hu0 := h2.trans_le hu
    refine ((Real.hasDerivAt_rpow_const (p := α) (.inl hu0.ne')).mul
      (hasDerivAt_psi h hs hu0 (h3.trans_le hu))).congr_deriv ?_
    rw [Real.rpow_sub_one hu0.ne']; field_simp; ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici b)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt) fun u hu => ?_
  have hu := interior_subset hu
  have hu0 := h2.trans_le hu
  have hp := h.pos _ (mem_image_of_mem e.pt (h3.trans_le hu : a < u))
  rw [(hd u hu).deriv]
  refine mul_nonpos_of_nonneg_of_nonpos ?_ ?_
  · unfold End.psi; positivity
  · have := EReal.coe_lt_coe_iff.1 (hc u (h1.trans hu)); linarith

theorem rpow_monotone (h : Nice f (e.arm a)) (hs : Falls f e a)
    (hL : Tendsto (fun u => (drop f e u : EReal)) atTop (𝓝 L)) (hα : L < (α : EReal)) :
    ∀ᶠ b in atTop, MonotoneOn (fun u => u ^ α * e.psi f u) (Ici b) := by
  obtain ⟨c, hc⟩ := eventually_atTop.1 (hL.eventually_lt_const hα)
  filter_upwards [eventually_ge_atTop c, eventually_gt_atTop 0, eventually_gt_atTop a]
    with b h1 h2 h3
  have hd : ∀ u ∈ Ici b, HasDerivAt (fun u => u ^ α * e.psi f u)
      (u ^ α * e.psi f u / u * (α - drop f e u)) u := fun u hu => by
    have hu0 := h2.trans_le hu
    refine ((Real.hasDerivAt_rpow_const (p := α) (.inl hu0.ne')).mul
      (hasDerivAt_psi h hs hu0 (h3.trans_le hu))).congr_deriv ?_
    rw [Real.rpow_sub_one hu0.ne']; field_simp; ring
  refine monotoneOn_of_deriv_nonneg (convex_Ici b)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt) fun u hu => ?_
  have hu := interior_subset hu
  have hu0 := h2.trans_le hu
  have hp := h.pos _ (mem_image_of_mem e.pt (h3.trans_le hu : a < u))
  rw [(hd u hu).deriv]
  refine mul_nonneg ?_ ?_
  · unfold End.psi; positivity
  · have := EReal.coe_lt_coe_iff.1 (hc u (h1.trans hu)); linarith

/-- **Lemma A1.** The limit is at least one, since `ψ` is integrable. -/
theorem one_le_lim (hi : Integrable f) (h : Nice f (e.arm a)) (hs : Falls f e a)
    (hL : Tendsto (fun u => (drop f e u : EReal)) atTop (𝓝 L)) : 1 ≤ L := by
  by_contra! h1
  obtain ⟨α, h2, h3⟩ := EReal.lt_iff_exists_real_btwn.1
    (max_lt h1 (show (0 : EReal) < 1 from zero_lt_one))
  have h4 := (le_max_left _ _).trans_lt h2
  have h5 : α < 1 := by exact_mod_cast h3
  obtain ⟨b, h6, h7, h8⟩ := ((rpow_monotone h hs hL h4).and
    ((eventually_gt_atTop 0).and (eventually_gt_atTop a))).exists
  have hp := h.pos _ (mem_image_of_mem e.pt (h8 : a < b))
  set c := b ^ α * e.psi f b
  have hc : 0 < c := by simp only [c, End.psi]; positivity
  have h9 : IntegrableOn (fun u : ℝ => u ^ (-α)) (Ioi b) := by
    refine ((integrableOn_psi hi e measurableSet_Ioi).const_mul c⁻¹).mono'
      (measurable_id.pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := h7.trans hu
    have h10 : c ≤ u ^ α * e.psi f u := h6 self_mem_Ici (le_of_lt hu) (le_of_lt hu)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _), Real.rpow_neg hu0.le,
      inv_mul_eq_div, le_div_iff₀ hc, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hu0 _)]
    exact h10
  rw [integrableOn_Ioi_rpow_iff h7] at h9
  linarith

/-- `ψ` is at most a power with exponent less than minus one. -/
def Light (ψ : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ α C : ℝ, 1 < α ∧ 0 ≤ C ∧ ∀ u ∈ Ici a, ψ u ≤ C * u ^ (-α)

theorem slow_or_light (hi : Integrable f) (hl : LogShape f) (h : Nice f (e.arm a))
    (hs : Falls f e a) : ∀ᶠ b in atTop, AntitoneOn (fun u => u ^ (1 / 2 : ℝ) * e.psi f u) (Ici b) ∧
      ((∀ᶠ b in atTop, Slow (e.psi f) b) ∨ ∀ᶠ b in atTop, Light (e.psi f) b) := by
  obtain ⟨L, hL⟩ := exists_drop_lim hl e
  have h1 := one_le_lim hi h hs hL
  have h2 : ((1 / 2 : ℝ) : EReal) < L :=
    lt_of_lt_of_le (by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1)) h1
  have ha := rpow_antitone h hs hL h2
  refine ha.mono fun b hb => ⟨hb, ?_⟩
  rcases h1.eq_or_lt with h3 | h3
  · left
    have hβ : ∀ β : ℝ, 1 < β → L < (β : EReal) := fun β hβ => by
      rw [← h3]; exact_mod_cast hβ
    filter_upwards [ha, rpow_monotone h hs hL (hβ (5 / 4) (by norm_num)), eventually_gt_atTop a,
      eventually_ge_atTop 1] with b h4 h5 h6 h7
    refine ⟨h7, fun u hu => mul_pos (Real.exp_pos _)
      (h.pos _ (mem_image_of_mem _ (h6.trans_le hu))),
      fun u hu => ?_, integrableOn_psi hi e measurableSet_Ioi, h4, h5,
      fun β h8 => (rpow_monotone h hs hL (hβ β h8)).exists⟩
    exact (hasDerivAt_psi h hs (one_pos.trans_le (h7.trans hu))
      (h6.trans_le hu)).continuousAt.continuousWithinAt
  · right
    obtain ⟨α, h4, h5⟩ := EReal.lt_iff_exists_real_btwn.1 h3
    filter_upwards [rpow_antitone h hs hL h5, eventually_gt_atTop a, eventually_gt_atTop 0]
      with b h6 h7 h8
    have hp := h.pos _ (mem_image_of_mem e.pt (h7 : a < b))
    refine ⟨α, b ^ α * e.psi f b, by exact_mod_cast h4, by unfold End.psi; positivity,
      fun u hu => ?_⟩
    have hu0 := h8.trans_le hu
    rw [Real.rpow_neg hu0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hu0 _), mul_comm]
    exact h6 self_mem_Ici hu hu

end TameBins.Sparse.Ends
