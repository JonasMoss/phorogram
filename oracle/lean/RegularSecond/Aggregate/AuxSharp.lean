module

public import RegularSecond.Aggregate.Sharp

public import RegularSecond.Aggregate.Center
public import RegularSecond.Aggregate.FeatureMoment

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate

variable {f f' : ℝ → ℝ}

open Spline

variable {h : ℝ → ℝ} {w : Draw → ℝ}

private theorem pair_remainder (hf : UnitDensity f f') (hh : Feature h) (hw : Admissible h w) :
    ∃ Y, Remainder f Y ∧ ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, Inside X →
      let d := Draw.mk n X
      let g := model h (emp d h) - f
      ∀ m k, m ∈ menu n → k ∈ menu n →
        w d * (2 * pairing d m g - 2 * pairing d k g) ≤ (W d + w d) * Y d := by
  rcases le_or_gt (energy f - 1) (pop f h ^ 2) with he | he
  · obtain ⟨Y, hy, hY⟩ := residual_moment hf.toUnitH1 hh
    have hb := (mean_remainder hf.toUnitH1 hh).add hy
    refine ⟨_, hb.scale (by norm_num : (0:ℝ) ≤ 2), ?_⟩
    filter_upwards [hY, menu_pos] with n h1 hp X hx _ _ m k hm hk
    let d := Draw.mk n X
    rw [pairing_true hf.toUnitH1 hh he hx (hp m hm), pairing_true hf.toUnitH1 hh he hx (hp k hk)]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (wpos d).le)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hb.1 d)))
    apply mul_le_mul_of_nonneg_left _ (hw.pos d)
    dsimp only [d]
    linarith only [h1 X hx m hm, h1 X hx k hk,
      sq_nonneg ((emp ⟨n,X⟩ h - pop f h) + emp ⟨n,X⟩ (dev m h)),
      sq_nonneg ((emp ⟨n,X⟩ h - pop f h) - emp ⟨n,X⟩ (dev k h))]
  obtain ⟨K,hk,hK⟩ := centered_pair hf hh
  have hin : ∀ᶠ d in reliable f, Inside d.X :=
    ⟨_, Budget.zero, .of_forall fun _ _ hx _ => hx⟩
  have hs := suppressed_on (reliable_sizes f)
    (fun _ => reference_on (reliable_sizes f) hin (fun _ he =>
      ((spline_budget hf one_pos).small he).mono fun _ ht => ht.le) hf)
    (rate_limit_on (reliable_grows f) (reliable_mean hf.toUnitH1 hh)) hw he zero_le_one one_pos
  obtain ⟨Z, hz, hgood⟩ := hs
  have hb := ((inv_budget hf.toUnitH1).add hz).damp
  refine ⟨_, hb.scale (by positivity : 0 ≤ 4*K), ?_⟩
  filter_upwards [hgood, hK, eventually_gt_atTop 0] with n h1 h2 hn X hx _ _ m k hm hkm
  let d := Draw.mk n X
  have hn0 : 0 < N d := by unfold N d; exact_mod_cast hn
  have h0 := hw.pos d
  have hW := wpos d
  have hz0 := hz.1 d
  have h3 : w d ≤ (W d + w d) * (1 / N d + Z d) := by
    by_cases small : Z d < 1
    · have hu : w d * 1 ≤ 1 / N d * W d := h1 X hx small
      rw [mul_one] at hu
      refine hu.trans ?_
      rw [mul_comm (W d + w d)]
      gcongr <;> linarith
    · exact (le_mul_of_one_le_right h0 (show 1 ≤ 1/N d + Z d by
        linarith [show 0 ≤ 1/N d by positivity])).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hW.le) (by positivity))
  have h4 := mul_le_mul_of_nonneg_right h3
    (by positivity : 0 ≤ 4*K*N d ^ (-(1/8):ℝ))
  refine le_trans ?_ (h4.trans_eq (by ring))
  apply mul_le_mul_of_nonneg_left _ h0
  linarith only [(abs_le.mp (h2 X hx m hm)).2, (abs_le.mp (h2 X hx k hkm)).1]

theorem feature_sharp (hf : UnitDensity f f') {η : ℝ} (he : 0 < η)
    (hh : Feature h) (hw : Admissible h w) : Sharp f f' η (component h w) (fun _ => 0) := by
  obtain ⟨Y,hy,hY⟩ := pair_remainder hf hh hw
  refine ⟨Y,hy,?_⟩
  filter_upwards [hY, menu_pos, eventually_ge_atTop 1] with n h1 hp hn
  filter_upwards [hf.toUnitH1.ae_mem n] with X hx
  let d := Draw.mk n X
  refine ⟨w d, hw.pos d, hw.pos d, fun m k hm hk => ?_⟩
  have hg (j) (hj : j ∈ menu n) := gap_nonneg hf.nonuniform hn
    (Nat.cast_pos.mpr (hp j hj) : (0:ℝ) < j)
  have h0 := mul_nonneg (hw.pos d) (mul_nonneg he.le (add_nonneg (hg m hm) (hg k hk)))
  have eq {j : ℕ} (hj : 0 < j) := expand (d := d) hf.toUnitH1 (model_mem hh (emp d h)) hx hj
  unfold component marginLoss
  rw [eq (hp m hm), eq (hp k hk)]
  linarith only [h1 X hx m k hm hk,h0]

private theorem aux_sharp (hf : UnitDensity f f') {η : ℝ} (he : 0 < η) :
    Sharp f f' η (fun d m => auxiliary d.n m d.X) (fun _ => 0) := by
  have hw : Admissible (fun _ => 0) (fun _ => exp (1/2)) := by
    exact ⟨fun _ => (exp_pos _).le, fun d _ => by simp [rate, emp]⟩
  have hu := feature_sharp hf he zero_feature hw
  unfold component model at hu
  simp only [mul_zero, add_zero] at hu
  let center := fun w : ℕ => Finset.range (64 / max 1 (w/4) + 1)
  let hat := fun w j : ℕ => triangle w (j * max 1 (w/4))
  let Q := fun w j : ℕ => component (hat w j) (localWeight (hat w j) (center w).card)
  have each (w : ℕ) : Sharp f f' η (fun d m => ∑ j ∈ center w, Q w j d m) (fun _ => 0) := by
    have hk : 1 ≤ (center w).card := by unfold center; rw [Finset.card_range]; exact Nat.le_add_left 1 _
    simpa using sharp_sum (center w) (Q w) (fun _ _ => 0) (fun j _ =>
      feature_sharp hf he (hat_feature w (j * max 1 (w/4))) (screened _ hk))
  let s : Finset ℕ := {2,4,6,8,10}
  have hd := sharp_sum s (fun w d m => ∑ j ∈ center w, Q w j d m)
    (fun _ _ => 0) (fun i _ => each i)
  have hr := hu.add hd
  simp only [Finset.sum_const_zero, add_zero, Q, component, localWeight, ite_mul, zero_mul,
    emp, N, hat, center, s] at hr
  exact hr

theorem tracks_of_splines (hf : UnitDensity f f')
    (hs : ∀ η, 0 < η → ∀ c ∈ resolutions, Sharp f f' η
      (fun d m => globalWeight d.n d.X c * splineCrit (cells d.n c) m d.X)
      (fun d => globalWeight d.n d.X c)) :
    Tracks f f' := by
  apply tracks_of_sharp hf
  intro η he
  have hg := sharp_sum resolutions
    (fun c d m => globalWeight d.n d.X c * splineCrit (cells d.n c) m d.X)
    (fun c d => globalWeight d.n d.X c) (fun c hc => hs η he c hc)
  have h := hg.add (aux_sharp hf he)
  simp only [add_zero] at h
  exact h

end OracleCount.RegularSecond.Aggregate
