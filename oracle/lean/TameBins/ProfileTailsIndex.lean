module

public import TameBins.ProfileTailsPower
public import TameBins.SparseEndsCover
import Mathlib.Tactic

/-!
# The leading ends

The ends that are not dead are `Live`. Finitely many live arms and a mild set cover the line
(`exists_cover`). The index of `f` is the least limit of `drop` over the live ends, if it is less
than 3/2 (`exists_leading`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Tails
open TameBins.Sparse.Ends
open TameBins.Exhaust (Nice)

variable {f : ℝ → ℝ} {e : End} {D Q : Set ℝ} {a b p q r C R : ℝ} {L : EReal}

/-- `f` is nice near the end and falls with the distance, and the end counts for `ell f`. -/
def Live (f : ℝ → ℝ) (e : End) : Prop :=
  (e.ρ = 1 ∨ e.z ∈ poles f) ∧ ∃ a, 1 ≤ a ∧ Nice f (e.arm a) ∧ Falls f e a

/-- The limit of `- u ψ' / ψ` at the end. -/
def HasLim (f : ℝ → ℝ) (e : End) (L : EReal) : Prop :=
  Tendsto (fun u => (drop f e u : EReal)) atTop (𝓝 L)

theorem Live.arm (hf : Shape f) (hl : LogShape f) (h : Live f e) : ∀ᶠ b in atTop, Arm f e b := by
  obtain ⟨he, a, ha, h1, h2⟩ := h
  obtain ⟨a₁, h4⟩ := eventually_atTop.1 (gap_ge hf e)
  filter_upwards [slow_or_light hf.density.integrable hl h1 h2, eventually_ge_atTop a₁,
    eventually_gt_atTop a] with b h5 h6 h7
  have h8 : ∀ u ∈ Ici b, e.pt u ∈ e.arm a := fun u hu => mem_image_of_mem _ (h7.trans_le hu)
  exact ⟨ha.trans h7.le, fun u hu => h1.pos _ (h8 u hu),
    fun u hu => h1.contDiffAt (e.isOpen_arm a) (h8 u hu), fun u hu => h1.slope _ (h8 u hu), h5.1,
    fun u _ => gap_le he u, fun u hu => h4 u (h6.trans hu)⟩

/-- **The cover.** `G` are the live ends. -/
theorem exists_cover (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D) :
    ∃ G : Finset End, (∀ e ∈ G, Live f e) ∧ ∀ᶠ a in atTop, (∀ e ∈ G, Arm f e a) ∧
      (∀ e ∈ G, ∀ e' ∈ G, e ≠ e' → Disjoint (e.arm a) (e'.arm a)) ∧
      Mild D f (⋃ e ∈ G, e.arm a)ᶜ ∧
      ∃ R, ∀ x ∈ (⋃ e ∈ G, e.arm a)ᶜ, x ∉ Icc (-R) R → f x = 0 := by
  classical
  set A := (finite_ends hf).toFinset
  have hA : ∀ e, e ∈ A ↔ e.ρ = 1 ∨ e.z ∈ poles f := fun e => (finite_ends hf).mem_toFinset
  set G := A.filter fun e => Live f e
  have hG : ∀ e ∈ G, Live f e := fun e he => (Finset.mem_filter.1 he).2
  refine ⟨G, hG, ?_⟩
  have h1 : ∀ᶠ b in atTop, ∀ e ∈ G, Arm f e b :=
    (Finset.eventually_all G).2 fun e he => (hG e he).arm hf hl
  have h3 : ∀ᶠ b in atTop, ∀ e ∈ G, ∀ e' ∈ G, e ≠ e' → Disjoint (e.arm b) (e'.arm b) :=
    (Finset.eventually_all G).2 fun e _ => (Finset.eventually_all G).2 fun e' _ => by
      by_cases h : e = e'
      · exact .of_forall fun b h' => (h' h).elim
      · exact (arms_disjoint h).mono fun b hb _ => hb
  filter_upwards [h1, h3] with a h4 h5
  refine ⟨h4, h5, ?_⟩
  set Q := (⋃ e ∈ G, e.arm a)ᶜ
  refine mild_rest hf.density fun e => ?_
  have dead : Dead D f e → ∃ b, Mild D f (e.arm b ∩ Q) ∧
      (e.ρ = 1 → ∀ x ∈ e.arm b ∩ Q, f x = 0) := fun ⟨b, h4, h5⟩ =>
    ⟨b, h4.mono inter_subset_left, fun h x hx => h5 h x hx.1⟩
  by_cases he : e.ρ = 1 ∨ e.z ∈ poles f
  · rcases dead_or_falls hf hD e with h6 | h6
    · exact dead h6
    have h7 : e ∈ G := Finset.mem_filter.2 ⟨(hA e).2 he, he, h6⟩
    have h8 : e.arm a ∩ Q = ∅ := by
      rw [← disjoint_iff_inter_eq_empty]
      exact disjoint_compl_right_iff_subset.2 (subset_biUnion_of_mem (u := fun e => e.arm a) h7)
    refine ⟨a, ?_, fun _ x hx => ?_⟩
    · rw [h8]; exact mild_null (M := 0) hf.density (by simp) (by simp)
    · rw [h8] at hx; exact hx.elim
  · push Not at he
    exact dead (dead_point hf hD (e.rho.resolve_left he.1) he.2)

/-! ## The index -/

/-- On an arm `ell f` is at least `u`. -/
theorem le_ell (hf : Shape f) (he : e.ρ = 1 ∨ e.z ∈ poles f) (u : ℝ) : u ≤ ell f (e.pt u) := by
  have h1 : Real.log (e.pt u - e.z) = e.ρ * u := by
    rw [← Real.log_abs, e.dist_pt, Real.log_exp]
  have h0 : ∀ s ∈ (poles_finite hf).toFinset, 0 ≤ Real.posLog (e.pt u - s)⁻¹ := fun s _ =>
    Real.posLog_nonneg
  rw [ell_eq_sum hf]
  rcases e.kind with h2 | h2
  · rw [h2.1, h2.2, one_mul, sub_zero] at h1
    have h3 : Real.log (e.pt u) ≤ Real.posLog (e.pt u) := le_max_right _ _
    linarith [Finset.sum_nonneg h0]
  · have hz : e.z ∈ poles f := he.resolve_left (by rw [h2]; norm_num)
    have h3 := Finset.single_le_sum h0 ((poles_finite hf).mem_toFinset.2 hz)
    have h4 : Real.log (e.pt u - e.z)⁻¹ ≤ Real.posLog (e.pt u - e.z)⁻¹ := le_max_right _ _
    rw [Real.log_inv, h1, h2] at h4
    have h5 : 0 ≤ Real.posLog (e.pt u) := Real.posLog_nonneg
    linarith

/-- The index is at most the limit of `drop` at each live end. -/
theorem index_le (hf : Shape f) (h : Live f e) (hL : HasLim f e L) (hr : L < (r : EReal)) :
    index f ≤ ENNReal.ofReal r := by
  obtain ⟨he, a, ha, h1, h2⟩ := h
  have hr1 : 1 < r := by
    have := (one_le_lim hf.density.integrable h1 h2 hL).trans_lt hr
    exact_mod_cast this
  have h3 : ENNReal.ofReal r = 1 + ENNReal.ofReal (r - 1) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add one_pos.le (by linarith)]; ring_nf
  rw [h3, index]
  refine add_le_add_right (iSup₂_le fun q hq => ?_) 1
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (not_lt.1 fun h4 => ?_)
  have hint : Integrable fun x => ell f x ^ (q : ℝ) * f x := by
    refine ⟨(((measurable_ell hf).pow_const _).mul hf.density.meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x =>
      mul_nonneg (Real.rpow_nonneg (ell_nonneg f x) _) (hf.density.nonneg x))]
    exact lt_top_iff_ne_top.2 hq
  obtain ⟨b, h6, h7⟩ := ((rpow_monotone h1 h2 hL hr).and (eventually_gt_atTop a)).exists
  have hb0 : 0 < b := by linarith
  have hp := h1.pos _ (mem_image_of_mem e.pt (h7 : a < b))
  set c := b ^ r * e.psi f b
  have hc : 0 < c := by simp only [c, End.psi]; positivity
  have h8 : IntegrableOn (fun u : ℝ => u ^ ((q : ℝ) - r)) (Ioi b) := by
    refine ((integrableOn_psi hint e measurableSet_Ioi).const_mul c⁻¹).mono'
      (measurable_id.pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hb0.trans hu
    have h10 : c ≤ u ^ r * e.psi f u := h6 self_mem_Ici (le_of_lt hu) (le_of_lt hu)
    have h5 : e.psi (fun x => ell f x ^ (q : ℝ) * f x) u =
        ell f (e.pt u) ^ (q : ℝ) * e.psi f u := by simp only [End.psi]; ring
    have h11 : u ^ (q : ℝ) ≤ ell f (e.pt u) ^ (q : ℝ) :=
      Real.rpow_le_rpow hu0.le (le_ell hf he u) q.2
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _), h5, Real.rpow_sub hu0,
      inv_mul_eq_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hu0 _) hc]
    calc u ^ (q : ℝ) * c ≤ ell f (e.pt u) ^ (q : ℝ) * (u ^ r * e.psi f u) :=
          mul_le_mul h11 h10 hc.le (Real.rpow_nonneg (ell_nonneg f _) _)
      _ = _ := by ring
  rw [integrableOn_Ioi_rpow_iff hb0] at h8
  linarith

theorem arm_moment (hf : Shape f) (h : Arm f e a)
    (h1 : ∀ u ∈ Ici a, e.psi f u ≤ C * u ^ (-r)) (h0 : 0 < q) (hq : q - r < -1) :
    IntegrableOn (fun x => ell f x ^ q * f x) (e.arm a) := by
  obtain ⟨K, hK, h2⟩ := ell_le hf h
  have ha0 : 0 < a := one_pos.trans_le h.one_le
  rw [End.arm, e.integrableOn_slice measurableSet_Ioi]
  refine ((integrableOn_Ioi_rpow_of_lt hq ha0).const_mul (K ^ q * C)).mono' ?_ ?_
  · have hm := (((measurable_ell hf).pow_const q).mul hf.density.meas).comp
      e.continuous_pt.measurable
    have hm' : Measurable fun u => Real.exp (e.ρ * u) := by fun_prop
    exact (hm'.mul hm).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := ha0.trans hu
    have h3 := ell_nonneg f (e.pt u)
    have h4 := psi_nonneg hf.density e u
    have h5 : e.psi (fun x => ell f x ^ q * f x) u = ell f (e.pt u) ^ q * e.psi f u := by
      simp only [End.psi]; ring
    rw [h5, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h3 _) h4)]
    calc _ ≤ (K * u) ^ q * (C * u ^ (-r)) :=
          mul_le_mul (Real.rpow_le_rpow h3 (h2 u (le_of_lt hu)) h0.le) (h1 u (le_of_lt hu)) h4
            (Real.rpow_nonneg (mul_nonneg hK hu0.le) _)
      _ = _ := by
        rw [Real.mul_rpow hK hu0.le, sub_eq_add_neg, Real.rpow_add hu0]; ring

/-- A power bound for `ψ` below the limit. -/
theorem exists_bound (h : Live f e) (hL : HasLim f e L) (hr : (r : EReal) < L) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ a in atTop, ∀ u ∈ Ici a, e.psi f u ≤ C * u ^ (-r) := by
  obtain ⟨-, a, ha, h1, h2⟩ := h
  obtain ⟨b, h6, h7⟩ := ((rpow_antitone h1 h2 hL hr).and (eventually_gt_atTop a)).exists
  have hb0 : 0 < b := by linarith
  have hp := h1.pos _ (mem_image_of_mem e.pt (h7 : a < b))
  refine ⟨b ^ r * e.psi f b, by unfold End.psi; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop b] with c hc u hu
  have hbu : b ≤ u := hc.trans hu
  have hu0 := hb0.trans_le hbu
  rw [Real.rpow_neg hu0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hu0 _), mul_comm]
  exact h6 self_mem_Ici hbu hbu

theorem index_real (h1 : 1 < index f) (h2 : index f < 3 / 2) :
    1 < (index f).toReal ∧ (index f).toReal < 3 / 2 := by
  have htop : index f ≠ ∞ := h2.ne_top
  constructor
  · rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal (by simp) htop).2 h1
  · have := (ENNReal.toReal_lt_toReal htop (ENNReal.div_ne_top (by simp) (by simp))).2 h2
    simpa using this

/-- **Lemma 17.** The index is the least limit. -/
theorem exists_leading (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D) (h1 : 1 < index f)
    (h2 : index f < 3 / 2) : ∃ G : Finset End, (∀ e ∈ G, Live f e ∧ ∃ L, HasLim f e L ∧
      (((index f).toReal : ℝ) : EReal) ≤ L) ∧ (∃ e ∈ G, HasLim f e ((index f).toReal : ℝ)) ∧
      ∀ᶠ a in atTop, (∀ e ∈ G, Arm f e a) ∧
        (∀ e ∈ G, ∀ e' ∈ G, e ≠ e' → Disjoint (e.arm a) (e'.arm a)) ∧
        Mild D f (⋃ e ∈ G, e.arm a)ᶜ := by
  obtain ⟨G, hG, hcov⟩ := exists_cover hf hl hD
  have hp : ENNReal.ofReal (index f).toReal = index f := ENNReal.ofReal_toReal h2.ne_top
  obtain ⟨hp1, hp2⟩ := index_real h1 h2
  set p := (index f).toReal
  choose! L hL using fun e (_ : e ∈ G) => exists_drop_lim hl e
  have hge : ∀ e ∈ G, (p : EReal) ≤ L e := fun e he => by
    by_contra! h3
    obtain ⟨r, h4, h5⟩ := EReal.lt_iff_exists_real_btwn.1 h3
    have h6 := index_le hf (hG e he) (hL e he) h4
    have h7 : r < p := by exact_mod_cast h5
    rw [← hp] at h6
    exact absurd h6 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 h7))
  refine ⟨G, fun e he => ⟨hG e he, L e, hL e he, hge e he⟩, ?_, hcov.mono fun a h =>
    ⟨h.1, h.2.1, h.2.2.1⟩⟩
  by_contra! hno
  have hgt : ∀ e ∈ G, (p : EReal) < L e := fun e he => (hge e he).lt_of_ne fun h3 =>
    hno e he (by have := hL e he; rw [← h3] at this; exact this)
  -- a number between `p` and all limits
  have h3 : ∀ᶠ r : ℝ in 𝓝[>] p, r < 2 ∧ ∀ e ∈ G, (r : EReal) < L e := by
    refine ((eventually_lt_nhds (by linarith)).filter_mono nhdsWithin_le_nhds).and
      ((Finset.eventually_all G).2 fun e he => ?_)
    exact ((continuous_coe_real_ereal.tendsto p).eventually_lt_const (hgt e he)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨r, ⟨h4, h5⟩, h6⟩ := (h3.and self_mem_nhdsWithin).exists
  replace h6 : p < r := h6
  obtain ⟨r', h7, h8⟩ : ∃ r' : ℝ, p < r' ∧ r' < r := exists_between h6
  choose! C hC hC' using fun e he => exists_bound (hG e he) (hL e he) (h5 e he)
  obtain ⟨a, ⟨h9, -, ⟨M, -, hM, -⟩, R, hR⟩, h10⟩ :=
    (hcov.and ((Finset.eventually_all G).2 hC')).exists
  have hQ : MeasurableSet (⋃ e ∈ G, e.arm a)ᶜ := (Finset.measurableSet_biUnion _ fun e _ =>
    (e.isOpen_arm a).measurableSet).compl
  have hq0 : 0 < r' - 1 := by linarith
  have h11 : Integrable fun x => ell f x ^ (r' - 1) * f x := by
    rw [← integrableOn_univ]
    refine ((rest_moment hf hQ hM hR hq0 (by linarith)).union
      (integrableOn_finset_iUnion.2 fun e he => arm_moment hf (h9 e he) (h10 e he) hq0
        (by linarith))).mono_set fun x _ => ?_
    rw [compl_union_self]; trivial
  have h12 : ((r' - 1).toNNReal : ℝ≥0∞) ≤ ⨆ (q : ℝ≥0)
      (_ : ∫⁻ x, ENNReal.ofReal (ell f x ^ (q : ℝ) * f x) ≠ ∞), (q : ℝ≥0∞) := by
    refine le_iSup₂_of_le (r' - 1).toNNReal ?_ le_rfl
    rw [Real.coe_toNNReal _ hq0.le]
    exact h11.lintegral_lt_top.ne
  have h13 : ENNReal.ofReal r' ≤ index f := by
    rw [index, show r' = 1 + (r' - 1) by ring, ENNReal.ofReal_add one_pos.le hq0.le,
      ENNReal.ofReal_one]
    exact add_le_add_right h12 1
  rw [← hp] at h13
  exact absurd h13 (not_le.2 ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 h7))

/-- A leading end is a `Power`. -/
theorem Live.power (hf : Shape f) (h : Live f e) (hL : HasLim f e (p : ℝ)) (h1 : 1 < p)
    (h2 : p < 3 / 2) : ∀ᶠ a in atTop, Power (e.psi f) p a := by
  obtain ⟨-, a, ha, h3, h4⟩ := h
  have lo : ∀ r < p, ((r : ℝ) : EReal) < p := fun r hr => EReal.coe_lt_coe_iff.2 hr
  have hi : ∀ q, p < q → ((p : ℝ) : EReal) < q := fun r hr => EReal.coe_lt_coe_iff.2 hr
  filter_upwards [eventually_gt_atTop a, rpow_antitone h3 h4 hL (lo ((p + 1) / 2) (by linarith)),
    rpow_monotone h3 h4 hL (hi (p / 2 + 3 / 4) (by linarith))] with b h5 h6 h7
  refine ⟨h1, h2, ha.trans h5.le, fun u hu => mul_pos (Real.exp_pos _)
    (h3.pos _ (mem_image_of_mem _ (h5.trans_le hu))), fun u hu => ?_,
    integrableOn_psi hf.density.integrable e measurableSet_Ioi, h6, h7,
    fun r hr => (rpow_antitone h3 h4 hL (lo r hr)).exists,
    fun q hq => (rpow_monotone h3 h4 hL (hi q hq)).exists⟩
  have h8 : a < u := h5.trans_le hu
  exact (hasDerivAt_psi h3 h4 (by linarith) h8).continuousAt.continuousWithinAt

end TameBins.Profile.Tails
