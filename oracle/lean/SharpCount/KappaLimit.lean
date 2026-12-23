module

public import SharpCount.KappaTube
public import SharpCount.TubeDensity
public import SharpCount.Deficit
import Mathlib.Tactic

/-! # Tube mass and up-crossings on an interval

The Proposition of section 5 with the tube density of the model, and its form for up-crossings. The
order of the constants is: the accuracy ϑ, the failure probability δ, the width a, the excess e, and
then n. The mean bound for the flat pieces is the reason why e depends on δ. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {a l r : ℝ}

theorem tubeDensity_spec : IsTubeDensity tubeDensity := fun a ha => by
  rw [tubeDensity, dite_eq_left ha]
  exact (exists_tubeDensity ha).choose_spec

theorem tilt_scale : TiltScale := fun _ _ _ _ hb ht h1 ha₁ δ η m =>
  tiltRisk_scale hb ht h1 ha₁ δ η m

theorem Excess.mono {n : ℕ} {X : Fin n → ℝ} {B : Bins} {e e' : ℝ} (h : Excess f X B e)
    (he : e ≤ e') : Excess f X B e' :=
  ⟨h.1, h.2.trans (by
    have := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (n:ℝ)^(1/3:ℝ)); linarith)⟩

/-- **The Proposition of section 5.** For each accuracy and each failure probability, all partitions
of small enough excess have nearly the same tube mass on [l,r]. -/
theorem tube_limit (h : H1Density f) (ha : 0 < a) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hp : ∀ x ∈ Icc l r, 0 < f x) {ϑ δ : ℝ} (hϑ : 0 < ϑ) (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ Mostly f δ fun n X => ∀ B, Excess f X B e →
      |histTube a f X B l r / (n:ℝ)^(1/3:ℝ) - ∫ x in l..r, (f x * |deriv f x|)^(1/3:ℝ) *
        tubeDensity (a * (|deriv f x| / f x^2)^(1/3:ℝ))| ≤ ϑ := by
  obtain ⟨D, hD, hev⟩ := tube_limit_mean h tubeDensity_spec tilt_scale ha hl hlr hr hp
    (show 0 < δ*(ϑ/2) by positivity)
  let e := min 1 (ϑ/(2*(D+1)))
  have he : 0 < e := by positivity
  have hDe : D*e ≤ ϑ/2 := by
    have h1 : e ≤ ϑ/(2*(D+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  refine ⟨e, he, ?_⟩
  filter_upwards [hev] with n ⟨W, hW0, hWi, hWm, hW⟩
  have := sampleLaw_prob h n
  refine event_of_mean hW0 hWi hWm (half_pos hϑ) le_rfl ?_
  filter_upwards [hW] with X hX hWX B hB
  refine (hX B e he.le (min_le_left _ _) hB).trans ?_
  linarith

/-- The same for an excess that tends to zero, with probability tending to one. -/
theorem tube_limit_seq (h : H1Density f) (ha : 0 < a) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hp : ∀ x ∈ Icc l r, 0 < f x) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    WHP f fun n X => ∀ B, Excess f X B (e n) →
      |histTube a f X B l r / (n:ℝ)^(1/3:ℝ) - ∫ x in l..r, (f x * |deriv f x|)^(1/3:ℝ) *
        tubeDensity (a * (|deriv f x| / f x^2)^(1/3:ℝ))| ≤ ϑ := by
  intro δ hδ
  obtain ⟨e₀, he₀, hev⟩ := tube_limit h ha hl hlr hr hp hϑ hδ
  exact Mostly.transfer hev le_rfl ((he.eventually_le_const he₀).mono fun n hn X hX B hB =>
    hX B (hB.mono hn))

/-- **Up-crossings on an interval**, for all small widths a. -/
theorem ups_rate (h : H1Density f) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hp : ∀ x ∈ Icc l r, 0 < f x) {ϑ δ : ℝ} (hϑ : 0 < ϑ) (hδ : 0 < δ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a, 0 < a → a ≤ a₀ → ∃ e : ℝ, 0 < e ∧ Mostly f δ fun n X =>
      ∀ B, Excess f X B e → |(ups X B (Icc l r) : ℝ) / (n:ℝ)^(2/3:ℝ) -
        ∫ x in l..r, tubeRate tubeDensity a |deriv f x| (f x)| ≤ ϑ := by
  have hsub : Icc l r ⊆ Icc 0 1 := Icc_subset_Icc hl hr
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlr.le)
    h.dens.cont.continuousOn
  have hlo : 0 < ext f x₀ := by rw [ext_eq (hsub hx₀)]; exact hp x₀ hx₀
  have hlo' : ∀ x ∈ Icc l r, ext f x₀ ≤ f x := fun x hx => by
    rw [← ext_eq (f := f) (hsub hx)]; exact hmin hx
  obtain ⟨M, hM, hbud⟩ := budget_tight h (show 0 < δ/3 by positivity)
  obtain ⟨a₀, ha₀, hs⟩ := sample_tube (Λ := M+1) (δ := δ/3*(ϑ/2)) (by positivity)
    (by positivity) hlo
  refine ⟨a₀, ha₀, fun a ha haa => ?_⟩
  obtain ⟨e₀, he₀, htube⟩ := tube_limit h ha hl hlr hr hp (half_pos hϑ) (show 0 < δ/3 by positivity)
  let e := min 1 e₀
  have he : 0 < e := by positivity
  have hsam : Mostly f (δ/3) fun n X => ∀ B, FreePartition B →
      (n:ℝ)*(∫ x in l..r, (histogram X B x - f x)^2) ≤ (M+1)*(n:ℝ)^(1/3:ℝ) →
        |(ups X B (Icc l r) : ℝ) - (n:ℝ)^(1/3:ℝ)*histTube a f X B l r| ≤ ϑ/2*(n:ℝ)^(2/3:ℝ) := by
    filter_upwards [hs f h l r hl hlr hr hlo' a ha haa {(l,r)} (by simp [hlr.le]),
      eventually_gt_atTop 0] with n ⟨R, hR0, hRi, hRm, hR⟩ hn
    have := sampleLaw_prob h n
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    refine event_of_mean hR0 hRi hRm (M := ϑ/2*(n:ℝ)^(2/3:ℝ)) (by positivity)
      (le_of_eq (by ring)) ?_
    filter_upwards [hR] with X hX hRX B hB hloss
    exact (hX B hB hloss (l,r) (by simp) _ Ioo_subset_Icc_self subset_rfl).trans hRX
  refine ⟨e, he, ((Mostly.of_bad hbud).and (hsam.and htube)).transfer (le_of_eq (by ring)) ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn X ⟨h1, h2, h3⟩ B hB
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  have hB1 := hB.mono (min_le_left 1 e₀)
  have h4 := h2 B hB.1 (((mul_le_mul_of_nonneg_left (loss_interval h X hB.1 hl hlr.le hr)
    hn'.le).trans hB1.2).trans (by rw [add_mul]; exact add_le_add h1.1 le_rfl))
  have h5 := h3 B (hB.mono (min_le_right _ _))
  have e2 : (n:ℝ)^(2/3:ℝ) = (n:ℝ)^(1/3:ℝ)*(n:ℝ)^(1/3:ℝ) := by
    rw [← Real.rpow_add hn']; norm_num
  set T := (n:ℝ)^(1/3:ℝ)
  change |_ - ∫ x in l..r, tubeRate tubeDensity a |deriv f x| (f x)| ≤ _ at h5
  have h6 : |(ups X B (Icc l r) : ℝ)/(n:ℝ)^(2/3:ℝ) - histTube a f X B l r/T| ≤ ϑ/2 := by
    have : (ups X B (Icc l r) : ℝ)/(n:ℝ)^(2/3:ℝ) - histTube a f X B l r/T =
        ((ups X B (Icc l r) : ℝ) - T*histTube a f X B l r)/(n:ℝ)^(2/3:ℝ) := by
      rw [e2]; field_simp
    have hT2 : 0 < (n:ℝ)^(2/3:ℝ) := by positivity
    rw [this, abs_div, abs_of_pos hT2, div_le_iff₀ hT2]
    exact h4
  exact (abs_sub_le _ _ _).trans ((add_le_add h6 h5).trans_eq (add_halves ϑ))

end OracleCount.SharpCount
