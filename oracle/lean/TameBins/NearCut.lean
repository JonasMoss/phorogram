module

public import TameBins.NearGlobal
import Mathlib.Tactic

/-!
# The cost of one more knot at a point near which `f` is smooth

`win_of_smooth`: intervals inside an open interval on which `f` is positive and smooth are windows.
`cut_cheap`: at a point near which `f` is positive and smooth, with a probability that tends to one,
one more knot costs at most `κ n^(-2/3)` for every bin around the point. The proof is that of
`LineCount.Cut`, with `global_err` for long bins.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins
open OracleCount OracleCount.LineCount
open SharpCount (cube cube_atTop cube_pow cube_nonneg cube_sq)
variable {f : ℝ → ℝ} {D : Set ℝ} {u w q v p : ℝ} {n : ℕ}

theorem win_of_smooth (hs : ContDiffOn ℝ 1 f (Ioo p q)) (hf : ∀ x ∈ Ioo p q, 0 < f x)
    (hu : p < u) (hw : 0 < w) (hv : u + w < q) : Win f u w (∫ x in u..u+w, f x) := by
  have hsub : Icc u (u+w) ⊆ Ioo p q := fun x hx => ⟨hu.trans_le hx.1, hx.2.trans_lt hv⟩
  have hle : u ≤ u+w := by linarith
  have hc := hs.continuousOn.mono hsub
  refine ⟨hw, ?_, fun x hx => (hf x (hsub hx)).le, ?_, ?_, rfl⟩
  · exact intervalIntegral.integral_pos (by linarith) hc
      (fun x hx => (hf x (hsub (Ioc_subset_Icc_self hx))).le)
      ⟨u, ⟨le_rfl, hle⟩, hf u (hsub ⟨le_rfl, hle⟩)⟩
  · refine ContDiffOn.absolutelyContinuousOnInterval ?_
    rw [uIcc_of_le hle]; exact hs.mono hsub
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hle]
    exact (((hs.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl)).mono hsub).pow 2

/-- Intervals lo s, hi s of length s that grow with s from a fixed point. The scaled squared count
errors are small at all lengths at once. -/
theorem side_err (h : Density f) {lo hi : ℝ → ℝ} (hlo : Antitone lo) (hhi : Monotone hi)
    (hlen : ∀ s, hi s - lo s = s) {ρ M : ℝ} (hρ : 0 < ρ)
    (hM0 : 0 < M) (hM : ∀ x ∈ Icc (lo ρ) (hi ρ), f x ≤ M)
    (hW : ∀ s, 0 < s → s ≤ ρ → Win f (lo s) s (∫ x in lo s..lo s+s, f x)) {κ : ℝ} (hκ : 0 < κ) :
    LWHP f fun n X => ∀ s, 0 < s → massErr f X (lo s) (hi s)^2/s ≤ κ/cube n^2 := by
  obtain ⟨A, hA, hsup⟩ := win_sup
  have := h.tail
  have hle (s : ℝ) (hs : 0 ≤ s) : lo s ≤ hi s := by linarith [hlen s]
  have hi' (s : ℝ) : hi s = lo s + s := by linarith [hlen s]
  have hmass {s : ℝ} (hs : 0 ≤ s) (hsρ : s ≤ ρ) : (∫ x in lo s..hi s, f x) ≤ M*s := by
    have h1 := intervalIntegral.integral_mono_on (hle s hs)
      h.integrable.intervalIntegrable (intervalIntegrable_const (c := M))
      fun x hx => hM x ⟨(hlo hsρ).trans hx.1, hx.2.trans (hhi hsρ)⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at h1
    linarith
  let t (n : ℕ) := √(cube n)
  have ht : Tendsto t atTop atTop := Real.tendsto_sqrt_atTop.comp cube_atTop
  have ht2 (n : ℕ) : t n^2 = cube n := Real.sq_sqrt (cube_nonneg n)
  have ht6 (n : ℕ) : t n^6 = n := by rw [← cube_pow n, ← ht2]; ring
  -- long intervals, short intervals, twelve scales
  have e1 := global_err h (η := κ*ρ) (by positivity)
  have e2 : LWHP f fun n X => ∀ i, X i ∉ Ico (lo (ρ/t n^12)) (hi (ρ/t n^12)) := by
    refine LWHP.of_mostly fun δ hδ => mostly_empty h ?_
    filter_upwards [ht.eventually_ge_atTop (2*M*ρ/δ), ht.eventually_ge_atTop 1] with n h1 h2
    refine ⟨measurableSet_Ico, ?_⟩
    have h3 : ρ/t n^12 ≤ ρ := div_le_self hρ.le (one_le_pow₀ h2)
    have h0 : 0 < t n := by linarith
    rw [h.real_Ico (hle _ (by positivity)), ← ht6 n]
    rw [div_le_iff₀ hδ] at h1
    have h4 : t n ≤ t n^6 := le_self_pow₀ h2 (by norm_num)
    calc t n^6*(∫ x in lo (ρ/t n^12)..hi (ρ/t n^12), f x) ≤ t n^6*(M*(ρ/t n^12)) := by
          gcongr; exact hmass (by positivity) h3
      _ = M*ρ/t n^6 := by field_simp
      _ ≤ δ/2 := by
          rw [div_le_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_right h4 hδ.le
          linarith
  have e3 := LWHP.ball (f := f) (Finset.range 12) (P := fun j n X => ∀ s, ρ*t n^j/t n^12 ≤ s →
      s ≤ ρ*t n^(j+1)/t n^12 → massErr f X (lo s) (hi s)^2 ≤ κ*(ρ*t n^j/t n^12)/cube n^2)
      fun j hj => by
    refine LWHP.of_mostly fun δ hδ =>
      LMostly.of_mean (c := fun n => κ*(ρ*t n^j/t n^12)/cube n^2) ?_
    filter_upwards [ht.eventually_ge_atTop (A*M/(δ*κ)), ht.eventually_ge_atTop 1,
      eventually_gt_atTop 0] with n h1 h2 hn
    have h0 : 0 < t n := by linarith
    have hT : 0 < cube n := by rw [← ht2]; positivity
    have h3 : ρ*t n^(j+1)/t n^12 ≤ ρ := by
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2 (by
        have := Finset.mem_range.mp hj; omega)) hρ.le
    obtain ⟨Z, z0, zi, ze, hz⟩ := hsup f _ _ _ h (hW (ρ*t n^(j+1)/t n^12) (by positivity) h3) n hn
    refine ⟨by positivity, Z, z0, zi, ze.trans ?_, hz.mono fun X hX hc s h4 h5 =>
      (hX _ _ (hlo h5) (hle s (le_trans (by positivity) h4)) ((hhi h5).trans (hi' _).le)).trans hc⟩
    rw [← hi']
    have h5 := hmass (s := ρ*t n^(j+1)/t n^12) (by positivity) h3
    rw [div_le_iff₀ (by positivity)] at h1
    calc A*(∫ x in lo (ρ*t n^(j+1)/t n^12)..hi (ρ*t n^(j+1)/t n^12), f x)/n
        ≤ A*(M*(ρ*t n^(j+1)/t n^12))/n := by gcongr
      _ = A*M*(ρ*t n^(j+1)/t n^12)/t n^6 := by rw [ht6]; ring
      _ ≤ t n*(δ*κ)*(ρ*t n^(j+1)/t n^12)/t n^6 := by gcongr
      _ = δ*(κ*(ρ*t n^j/t n^12)/t n^4) := by field_simp; ring
      _ = _ := by rw [← ht2]; ring
  refine (e1.and (e2.and e3)).transfer ?_
  filter_upwards [ht.eventually_ge_atTop (M^2*ρ/κ), ht.eventually_ge_atTop 1] with n h1 h2 X
    ⟨g1, g2, g3⟩ s hs
  have h0 : 0 < t n := by linarith
  have hT : 0 < cube n := by rw [← ht2]; positivity
  rw [div_le_iff₀ hs]
  rcases le_or_gt ρ s with h3 | h3
  · refine (g1 _ _ (hle s hs.le)).trans ?_
    calc κ*ρ/cube n^2 = κ/cube n^2*ρ := by ring
      _ ≤ _ := by gcongr
  rcases le_or_gt s (ρ/t n^12) with h4 | h4
  · have h5 : sampleMass X (lo s) (hi s) = 0 := by
      have h6 : ¬ 0 < sampleMass X (lo s) (hi s) := fun h7 => by
        obtain ⟨i, hi⟩ := sampleMass_pos.mp h7
        exact g2 i ⟨(hlo h4).trans hi.1, hi.2.trans_le (hhi h4)⟩
      exact le_antisymm (not_lt.mp h6) (by rw [sampleMass_card]; positivity)
    rw [h.massErr_eq X (hle s hs.le), h5, zero_sub, neg_sq]
    have h6 : (tailLaw f).real (Ico (lo s) (hi s)) ≤ M*s := by
      rw [h.real_Ico (hle s hs.le)]; exact hmass hs.le h3.le
    have h7 : M^2*s ≤ κ/cube n^2 := by
      rw [div_le_iff₀ hκ] at h1
      have h8 : t n ≤ t n^8 := le_self_pow₀ h2 (by norm_num)
      calc M^2*s ≤ M^2*(ρ/t n^12) := by gcongr
        _ = M^2*ρ/t n^12 := by ring
        _ ≤ t n^8*κ/t n^12 := by
          gcongr ?_/_; exact h1.trans (by gcongr)
        _ = κ/t n^4 := by field_simp
        _ = _ := by rw [← ht2]; ring
    calc (tailLaw f).real (Ico (lo s) (hi s))^2 ≤ (M*s)^2 :=
          pow_le_pow_left₀ measureReal_nonneg h6 2
      _ = M^2*s*s := by ring
      _ ≤ _ := by gcongr
  · have h5 : ∃ j, s ≤ ρ*t n^(j+1)/t n^12 ∧ j < 12 := ⟨11, by
      rw [mul_div_assoc, div_self (by positivity), mul_one]; exact h3.le, by norm_num⟩
    classical
    obtain ⟨h6, h7⟩ := Nat.find_spec h5
    have h8 : ρ*t n^(Nat.find h5)/t n^12 ≤ s := by
      rcases Nat.eq_zero_or_pos (Nat.find h5) with h9 | h9
      · rw [h9, pow_zero, mul_one]; exact h4.le
      · have h10 := Nat.find_min h5 (m := Nat.find h5 - 1) (by omega)
        rw [Nat.sub_add_cancel h9] at h10
        by_contra! h11
        exact h10 ⟨h11.le, by omega⟩
    refine (g3 _ (Finset.mem_range.mpr h7) s h8 h6).trans ?_
    calc κ*(ρ*t n^(Nat.find h5)/t n^12)/cube n^2 ≤ κ*s/cube n^2 := by gcongr
      _ = _ := by ring

/-- **A knot at v costs little.** -/
theorem cut_cheap (h : Density f) (hs : ContDiffOn ℝ 1 f (Ioo p q)) (hf : ∀ x ∈ Ioo p q, 0 < f x)
    (hv : v ∈ Ioo p q) {κ : ℝ} (hκ : 0 < κ) :
    LWHP f fun n X => CutOK univ f X v (κ/cube n^2) := by
  obtain ⟨ρ, hρ, h1, h2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ p < v - ρ ∧ v + ρ < q := by
    refine ⟨min (v-p) (q-v)/2, ?_, ?_, ?_⟩
    · have := lt_min (sub_pos.2 hv.1) (sub_pos.2 hv.2); positivity
    · linarith [min_le_left (v-p) (q-v), sub_pos.2 hv.1]
    · linarith [min_le_right (v-p) (q-v), sub_pos.2 hv.2]
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Icc (v-ρ) (v+ρ), f x ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hs.continuousOn.mono
      (fun x (hx : x ∈ Icc (v-ρ) (v+ρ)) => ⟨h1.trans_le hx.1, hx.2.trans_lt h2⟩))
    exact ⟨max M 1, by positivity, fun x hx => (le_abs_self _).trans ((hM x hx).trans
      (le_max_left _ _))⟩
  have h3 := side_err h (lo := fun s => v-s) (hi := fun _ => v) (fun a b hab => by
    dsimp only; linarith) monotone_const (fun s => by ring) hρ hM0
    (fun x hx => hM x ⟨hx.1, by linarith [hx.2]⟩)
    (fun s h3 h4 => win_of_smooth hs hf (by linarith) h3 (by linarith)) (half_pos hκ)
  have h4 := side_err h (lo := fun _ => v) (hi := fun s => v+s) antitone_const (fun a b hab => by
    dsimp only; linarith) (fun s => by ring) hρ hM0
    (fun x hx => hM x ⟨by linarith [hx.1], hx.2⟩)
    (fun s h3 h4 => win_of_smooth hs hf hv.1 h3 (by linarith)) (half_pos hκ)
  refine (h3.and h4).transfer (Eventually.of_forall fun n X ⟨g1, g2⟩ l r _ hlv hvr => ?_)
  have g3 := g1 (v-l) (sub_pos.mpr hlv)
  have g4 := g2 (r-v) (sub_pos.mpr hvr)
  rw [sub_sub_cancel] at g3
  rw [add_sub_cancel] at g4
  have : κ/cube n^2 = κ/2/cube n^2 + κ/2/cube n^2 := by ring
  linarith

end TameBins
