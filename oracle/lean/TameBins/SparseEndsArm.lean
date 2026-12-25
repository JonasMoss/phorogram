module

public import TameBins.SparseEndsLimit
public import TameBins.FewMain
import Mathlib.Tactic

/-!
# Two kinds of ends

An end is `Dead` if it has a neighbourhood where `f` is bounded and holds few bins. All other ends
have an `Arm`: a neighbourhood where `f` is smooth with a slope that is not zero, `ψ` decreases, and
the distance to `0` and the poles is between `t / 2` and `t`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Ends
open TameBins.Exhaust (seg Nice)

variable {f ψ : ℝ → ℝ} {e : End} {D S T : Set ℝ} {u v w a b c M : ℝ}

/-- The distance to `0` and the poles. -/
def gap (f : ℝ → ℝ) (x : ℝ) : ℝ := Metric.infDist x (insert 0 (poles f))

structure Arm (f : ℝ → ℝ) (e : End) (a : ℝ) : Prop where
  one_le : 1 ≤ a
  pos : ∀ u ∈ Ici a, 0 < f (e.pt u)
  smooth : ∀ u ∈ Ici a, ContDiffAt ℝ 1 f (e.pt u)
  slope : ∀ u ∈ Ici a, deriv f (e.pt u) ≠ 0
  anti : AntitoneOn (fun u => u ^ (1 / 2 : ℝ) * e.psi f u) (Ici a)
  upper : ∀ u ∈ Ici a, gap f (e.pt u) ≤ Real.exp (e.ρ * u)
  lower : ∀ u ∈ Ici a, Real.exp (e.ρ * u) / 2 ≤ gap f (e.pt u)

theorem Arm.antitone (h : Arm f e a) : AntitoneOn (e.psi f) (Ici a) :=
  antitone_of_rpow (by norm_num) (one_pos.trans_le h.one_le)
    (fun u hu => mul_nonneg (Real.exp_pos _).le (h.pos u hu).le) h.anti

/-! ## Mild sets -/

/-- On `S` the function is bounded, and `S` meets at most `C n^(2/3)` bins. -/
def Mild (D : Set ℝ) (f : ℝ → ℝ) (S : Set ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ (∀ x ∈ S, f x ≤ C) ∧
  ∀ n : ℕ, MeetD D f n S (C * (n : ℝ) ^ (2 / 3 : ℝ))

theorem Mild.mono (h : Mild D f T) (hS : S ⊆ T) : Mild D f S := by
  obtain ⟨C, h0, h1, h2⟩ := h
  exact ⟨C, h0, fun x hx => h1 x (hS hx), fun n => (h2 n).mono hS le_rfl⟩

theorem Mild.union (h : Mild D f S) (h' : Mild D f T) : Mild D f (S ∪ T) := by
  obtain ⟨C, h0, h1, h2⟩ := h
  obtain ⟨C', h0', h1', h2'⟩ := h'
  refine ⟨C + C', add_nonneg h0 h0', fun x hx => ?_, fun n =>
    ((h2 n).union (h2' n)).mono subset_rfl (by rw [add_mul])⟩
  rcases hx with hx | hx
  · linarith [h1 x hx]
  · linarith [h1' x hx]

theorem mild_null (hf : Density f) (hM : ∀ x ∈ S, f x ≤ M) (h0 : ∀ᵐ x, x ∈ S → f x = 0) :
    Mild D f S := by
  refine ⟨|M|, abs_nonneg _, fun x hx => (hM x hx).trans (le_abs_self _), fun n => ?_⟩
  exact (((MeetD.tally hf D n MeasurableSet.empty).mono subset_rfl (by simp; positivity)).union_null
    h0 hf).mono subset_union_right le_rfl

theorem arm_zero (h : e.ρ = -1) : ∃ b c, b ≤ c ∧ e.arm a = Ioo b c := by
  have h0 := Real.exp_pos (-a)
  rcases e.dir with h1 | h1
  · refine ⟨e.z, e.z + Real.exp (-a), by linarith, ?_⟩
    ext x
    rw [e.mem_arm_zero h, h1]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
  · refine ⟨e.z - Real.exp (-a), e.z, by linarith, ?_⟩
    ext x
    rw [e.mem_arm_zero h, h1]
    constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith

theorem mild_piece (hf : Density f) (hD : IsDomain f D) (hbc : b ≤ c) (h : MonoPiece f b c)
    (hM : ∀ x ∈ Ioo b c, f x ≤ M) (h0 : 0 ≤ M) : Mild D f (Ioo b c) := by
  obtain ⟨C, hC, h1⟩ := few_goal
  have h2 : 0 ≤ (c - b) * M := mul_nonneg (sub_nonneg.2 hbc) h0
  have h3 : 0 ≤ C * ((c - b) * M) ^ (2 / 3 : ℝ) := by positivity
  refine ⟨M + C * ((c - b) * M) ^ (2 / 3 : ℝ), by positivity, fun x hx => by linarith [hM x hx],
    fun n => (h1 f D hf hD b c M hbc h hM n).mono subset_rfl ?_⟩
  rw [Real.mul_rpow (Nat.cast_nonneg _) h2]
  have h4 : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
  nlinarith [mul_nonneg h0 h4]

/-- A side of a point where `f` is bounded, and constant or nice. -/
theorem mild_arm (hf : Density f) (hD : IsDomain f D) (hρ : e.ρ = -1)
    (h : (∃ c, 0 ≤ c ∧ ∀ x ∈ e.arm a, f x = c) ∨ Nice f (e.arm a))
    (hM : ∀ x ∈ e.arm a, f x ≤ M) : Mild D f (e.arm a) := by
  obtain ⟨b, c, hbc, h1⟩ := arm_zero (e := e) (a := a) hρ
  have hM' : ∀ x ∈ Ioo b c, f x ≤ |M| := fun x hx =>
    (hM x (h1 ▸ hx)).trans (le_abs_self _)
  rcases h with ⟨k, hk, h2⟩ | h2
  · rcases hk.eq_or_lt with h3 | h3
    · exact mild_null hf hM (.of_forall fun x hx => by rw [h2 x hx, h3])
    · rw [h1] at h2 ⊢
      refine mild_piece hf hD hbc ⟨fun x hx => by rw [h2 x hx]; exact h3,
        contDiffOn_const.congr h2, .inl fun x hx y hy _ => by rw [h2 x hx, h2 y hy]⟩ hM'
        (abs_nonneg _)
  · have h3 := h2.monotone (e.isOpen_arm a) (e.ordConnected_arm a)
    rw [h1] at h2 h3 ⊢
    exact mild_piece hf hD hbc ⟨h2.pos, h2.smooth, h3⟩ hM' (abs_nonneg _)

/-! ## The slope -/

theorem falls_or (h : Nice f (e.arm a)) :
    Falls f e a ∨ ∀ x ∈ e.arm a, 0 < e.σ * deriv f x := by
  rcases h.sign (e.isOpen_arm a) (e.ordConnected_arm a) with h1 | h1 <;>
    rcases e.dir with h2 | h2
  · exact .inr fun x hx => by rw [h2]; linarith [h1 x hx]
  · exact .inl fun x hx => by rw [h2]; linarith [h1 x hx]
  · exact .inl fun x hx => by rw [h2]; linarith [h1 x hx]
  · exact .inr fun x hx => by rw [h2]; linarith [h1 x hx]

/-- If `f` rises with the distance, it is monotone in `u`. -/
theorem rises (h : Nice f (e.arm a)) (hs : ∀ x ∈ e.arm a, 0 < e.σ * deriv f x) :
    MonotoneOn (fun u => e.ρ * f (e.pt u)) (Ioi a) := by
  have hd : ∀ u ∈ Ioi a, HasDerivAt (fun u => e.ρ * f (e.pt u))
      (e.σ * deriv f (e.pt u) * Real.exp (e.ρ * u)) u := fun u hu => by
    refine (((h.differentiableAt (e.isOpen_arm a) (mem_image_of_mem _ hu)).hasDerivAt.comp u
      (e.hasDerivAt_pt u)).const_mul e.ρ).congr_deriv ?_
    linear_combination (deriv f (e.pt u) * e.σ * Real.exp (e.ρ * u)) * e.sq_rho
  refine monotoneOn_of_deriv_nonneg (convex_Ioi a)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt) fun u hu => ?_
  have hu := interior_subset hu
  rw [(hd u hu).deriv]
  exact mul_nonneg (hs _ (mem_image_of_mem _ hu)).le (Real.exp_pos _).le

theorem not_integrable_of_ge (hc : 0 < c) (h : ∀ u ∈ Ioi a, c ≤ ψ u)
    (hi : IntegrableOn ψ (Ioi a)) : False := by
  have h1 : IntegrableOn (fun _ => c) (Ioi a) := by
    refine hi.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg hc.le]
    exact h x hx
  rw [integrableOn_const_iff] at h1
  simp [hc.ne'] at h1

/-! ## The distance -/

theorem finite_places (hf : Shape f) : (insert 0 (poles f)).Finite := (poles_finite hf).insert 0

theorem gap_le (he : e.ρ = 1 ∨ e.z ∈ poles f) (u : ℝ) : gap f (e.pt u) ≤ Real.exp (e.ρ * u) := by
  have hz : e.z ∈ insert 0 (poles f) := by
    rcases he with h | h
    · rcases e.kind with h1 | h1
      · exact .inl h1.2
      · rw [h] at h1; norm_num at h1
    · exact .inr h
  refine (Metric.infDist_le_dist_of_mem hz).trans (le_of_eq ?_)
  rw [Real.dist_eq, e.dist_pt]

theorem gap_ge (hf : Shape f) (e : End) :
    ∀ᶠ u in atTop, Real.exp (e.ρ * u) / 2 ≤ gap f (e.pt u) := by
  have key : ∀ s ∈ insert 0 (poles f), ∀ᶠ u in atTop, Real.exp (e.ρ * u) / 2 ≤ dist (e.pt u) s := by
    intro s _
    by_cases hs : s = e.z
    · refine .of_forall fun u => ?_
      rw [hs, Real.dist_eq, e.dist_pt]
      linarith [Real.exp_pos (e.ρ * u)]
    rcases e.kind with ⟨h, hz⟩ | h
    · filter_upwards [Real.tendsto_exp_atTop.eventually_ge_atTop (2 * |s|)] with u hu
      have h1 := e.dist_pt u
      have h2 := abs_sub_abs_le_abs_sub (e.pt u) s
      rw [hz, sub_zero] at h1
      rw [Real.dist_eq]
      rw [h, one_mul] at h1 ⊢
      linarith
    · have h0 : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero
      have h3 : 0 < |e.z - s| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hs))
      filter_upwards [h0.eventually_lt_const (half_pos h3)] with u hu
      have h1 := e.dist_pt u
      have h2 := abs_sub_le e.z (e.pt u) s
      rw [abs_sub_comm e.z (e.pt u)] at h2
      rw [Real.dist_eq]
      rw [h, neg_one_mul] at h1 ⊢
      linarith
  filter_upwards [(finite_places hf).eventually_all.2 key] with u hu
  exact (Metric.le_infDist (insert_nonempty _ _)).2 hu

/-! ## Dead ends and arms -/

def Dead (D : Set ℝ) (f : ℝ → ℝ) (e : End) : Prop :=
  ∃ a, Mild D f (e.arm a) ∧ (e.ρ = 1 → ∀ x ∈ e.arm a, f x = 0)

/-- If `f` does not fall towards larger distances, the end is dead. -/
theorem dead_or_falls (hf : Shape f) (hD : IsDomain f D) (e : End) :
    Dead D f e ∨ ∃ a, 1 ≤ a ∧ Nice f (e.arm a) ∧ Falls f e a := by
  obtain ⟨a, ha, h⟩ := near_end hf e
  have hint := integrableOn_psi hf.density.integrable e (measurableSet_Ioi (a := a))
  have neg {h1 : e.ρ = -1} {P : Prop} : e.ρ = 1 → P := fun h2 => by rw [h1] at h2; norm_num at h2
  rcases h with ⟨c, hc, h⟩ | h
  · left
    rcases e.rho with h1 | h1
    · have hc0 : c = 0 := by
        by_contra h2
        refine not_integrable_of_ge (hc.lt_of_ne' h2) (fun u hu => ?_) hint
        rw [End.psi, h _ (mem_image_of_mem _ hu), h1, one_mul]
        exact le_mul_of_one_le_left hc (Real.one_le_exp (by linarith [mem_Ioi.1 hu]))
      have h2 : ∀ x ∈ e.arm a, f x = 0 := fun x hx => by rw [h x hx, hc0]
      exact ⟨a, mild_null hf.density (fun x hx => (h x hx).le) (.of_forall h2), fun _ => h2⟩
    · exact ⟨a, mild_arm hf.density hD h1 (.inl ⟨c, hc, h⟩) fun x hx => (h x hx).le,
        neg (h1 := h1)⟩
  · rcases falls_or h with h2 | h2
    · exact .inr ⟨a, ha, h, h2⟩
    left
    have h3 := rises h h2
    have h4 : a + 1 ∈ Ioi a := lt_add_one a
    have hsub := e.arm_mono (le_of_lt h4)
    rcases e.rho with h1 | h1
    · refine (not_integrable_of_ge (h.pos _ (mem_image_of_mem _ h4)) (a := a + 1) (fun u hu => ?_)
        (hint.mono_set (Ioi_subset_Ioi (le_of_lt h4)))).elim
      have h5 := h3 h4 (lt_trans h4 hu) (le_of_lt hu)
      simp only [h1, one_mul] at h5
      refine h5.trans ?_
      rw [End.psi, h1, one_mul]
      exact le_mul_of_one_le_left (hf.density.nonneg _)
        (Real.one_le_exp (by linarith [mem_Ioi.1 hu]))
    · refine ⟨a + 1, mild_arm (M := f (e.pt (a + 1))) hf.density hD h1 (.inr (h.mono hsub)) ?_,
        neg (h1 := h1)⟩
      rintro _ ⟨u, hu, rfl⟩
      have h5 := h3 h4 (lt_trans h4 hu) (le_of_lt hu)
      simp only [h1, neg_one_mul] at h5
      linarith

/-- **The two kinds of ends.** -/
theorem dead_or_arm (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D)
    (he : e.ρ = 1 ∨ e.z ∈ poles f) : Dead D f e ∨ ((∀ᶠ b in atTop, Arm f e b) ∧
      ((∀ᶠ b in atTop, Slow (e.psi f) b) ∨ ∀ᶠ b in atTop, Light (e.psi f) b)) := by
  refine (dead_or_falls hf hD e).imp id ?_
  rintro ⟨a, ha, h1, h2⟩
  have h3 := slow_or_light hf.density.integrable hl h1 h2
  obtain ⟨a₁, h4⟩ := eventually_atTop.1 (gap_ge hf e)
  refine ⟨?_, h3.exists.choose_spec.2⟩
  filter_upwards [h3, eventually_ge_atTop a₁, eventually_gt_atTop a] with b h5 h6 h7
  have h8 : ∀ u ∈ Ici b, e.pt u ∈ e.arm a := fun u hu => mem_image_of_mem _ (h7.trans_le hu)
  exact ⟨ha.trans h7.le, fun u hu => h1.pos _ (h8 u hu),
    fun u hu => h1.contDiffAt (e.isOpen_arm a) (h8 u hu), fun u hu => h1.slope _ (h8 u hu), h5.1,
    fun u _ => gap_le he u, fun u hu => h4 u (h6.trans hu)⟩

/-- Both sides of a point that is not a pole are dead. -/
theorem dead_point (hf : Shape f) (hD : IsDomain f D) (hρ : e.ρ = -1) (hz : e.z ∉ poles f) :
    Dead D f e := by
  obtain ⟨a, ha, h⟩ := near_end hf e
  obtain ⟨M, hM⟩ : ∃ M, ∀ᶠ x in 𝓝 e.z, f x ≤ M := not_not.1 hz
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.1 hM
  obtain ⟨b, h2, h3⟩ := ((Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const hr).and
    (eventually_ge_atTop a)).exists
  have hsub := e.arm_mono h3
  refine ⟨b, mild_arm (M := M) hf.density hD hρ (h.imp (fun ⟨c, hc, h4⟩ =>
    ⟨c, hc, fun x hx => h4 x (hsub hx)⟩) fun h4 => h4.mono hsub) ?_,
    fun h2 => by rw [hρ] at h2; norm_num at h2⟩
  rintro _ ⟨u, hu, rfl⟩
  refine h1 ?_
  rw [Real.dist_eq, e.dist_pt, hρ, neg_one_mul]
  exact (Real.exp_lt_exp.2 (neg_lt_neg hu)).trans h2

end TameBins.Sparse.Ends
