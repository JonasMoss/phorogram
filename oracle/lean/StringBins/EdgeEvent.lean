import StringBins.PeakLocal
import TautString.SlopePoint
import Mathlib.Tactic

/-! # The slopes of the string on the two sides of a point

`Side X x d w ρ` is the event `PeakAt`, for the reflected sample if the density increases. Outside an
event of small probability it says whether the slopes of the string at x-ρ and x+ρ differ, where ρ is
of the order n^(-1/3) (`edge_event`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.StringBins
open TautString GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {x y d w ρ ρ₀ r η θ p q : ℝ} {lo hi : ℕ → ℝ} {B : Bins}
  {v : ℝ × ℝ → ℝ}

/-- The event of an edge near x, for a density with derivative d at x. -/
def Side (X : Fin n → ℝ) (x d w ρ : ℝ) : Prop :=
  if d < 0 then PeakAt (upCdf X) x w ρ else PeakAt (upCdf fun i => 1 - X i) (1-x) w ρ

theorem side_near (hρ : 0 < ρ) (hw : ρ ≤ w) : Near x w {X : Fin n → ℝ | Side X x d w ρ} := by
  unfold Side
  split_ifs
  · exact peakAt_near hρ hw
  · exact (peakAt_near (n := n) (x := 1-x) hρ hw).flip

/-- The bin around a point without an observation. -/
theorem bin_at (hs : IsString X r B v) {m : ℕ} {t : ℕ → ℝ} {L U : ℝ → ℝ} {w : ℕ → ℝ}
    (T : Taut L U (path B v) r m t w) (hB : ∀ i < m, (t i, t (i+1)) ∈ B) (hy : y ∈ Ioo (0:ℝ) 1)
    (hne : ∀ i, X i ≠ y) : ∃ k < m, y ∈ Ioo (t k) (t (k+1)) ∧ stepFn B v y = v (t k, t (k+1)) := by
  obtain ⟨i, hi, h1, h2⟩ := T.exists_bin (Ioo_subset_Icc_self hy)
  have hknot (j : ℕ) (hj : j + 1 < m) : t (j+1) ≠ y := fun h3 => by
    obtain ⟨k, hk⟩ := hs.vertex (hB j (by omega)) (hB (j+1) hj) rfl
    exact hne k (hk.trans h3)
  have h1' : t i < y := lt_of_le_of_ne h1 fun h3 => by
    rcases Nat.eq_zero_or_pos i with rfl | h4
    · rw [T.zero] at h3; exact hy.1.ne h3
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h4.ne'
      exact hknot j hi h3
  have h2' : y < t (i+1) := lt_of_le_of_ne h2 fun h3 => by
    rcases (show i + 1 ≤ m from hi).eq_or_lt with h4 | h4
    · rw [h4, T.one] at h3; exact hy.2.ne h3
    · exact hknot i h4 h3.symm
  exact ⟨i, hi, ⟨h1', h2'⟩, stepFn_eq hs.part v (hB i hi) ⟨h1, h2'⟩⟩

theorem width_eq (K : ℝ) (n : ℕ) : K/cube n = K*(n:ℝ)^(-(1/3):ℝ) := by
  rw [cube, Real.rpow_neg n.cast_nonneg, div_eq_mul_inv]

/-- On a monotone piece around x. -/
theorem edge_piece (hf : H1Density f) (hl : Radius lo) (hr : Radius hi) (hp : 0 ≤ p) (hq : q ≤ 1)
    (hx : x ∈ Ioo p q) (hJ : MonotoneOn f (Icc p q) ∨ AntitoneOn f (Icc p q))
    (hd : HasDerivAt f d x) (hd0 : d ≠ 0) (hη : 0 < η) (hρ : 0 < ρ₀) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀, ∀ᶠ n : ℕ in atTop, ∃ A : Set (Fin n → ℝ),
      (sampleLaw f n).real A ≤ η ∧ ∀ X ∉ A, (∀ i, X i ≠ x-ρ₀/cube n) → (∀ i, X i ≠ x+ρ₀/cube n) →
        ∀ r ∈ Icc (lo n) (hi n), ∀ B v, IsString X r B v →
        (stepFn B v (x-ρ₀/cube n) ≠ stepFn B v (x+ρ₀/cube n) ↔ Side X x d (K/cube n) (ρ₀/cube n)) := by
  have hxq : x ∈ Icc p q := Ioo_subset_Icc_self hx
  have hN : Icc p q ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hac : AccPt x (𝓟 (Icc p q)) := (uniqueDiffOn_Icc (hx.1.trans hx.2) x hxq).accPt
  have hθ : 0 < |d| := abs_pos.2 hd0
  -- the bend of the distribution function, up to its sign
  obtain ⟨δ, hδ, h0, h1, hB⟩ : ∃ δ > 0, 0 < x - 3*δ ∧ x + 3*δ < 1 ∧
      ((d < 0 ∧ Bend (prim f) x δ (|d|/4)) ∨ (¬ d < 0 ∧ Bend (fun z => -prim f z) x δ (|d|/4))) := by
    rcases hd0.lt_or_gt with h1 | h1
    · have hJ' : AntitoneOn f (Icc p q) := hJ.resolve_left fun h2 => by
        have := hd.hasDerivWithinAt.nonneg_of_monotoneOn hac h2
        linarith
      obtain ⟨δ, hδ, h2, h3, hsub, hlin⟩ := exists_window_near hp hq hx hθ
        (by rwa [abs_of_neg h1, neg_neg] : HasDerivAt f (-|d|) x)
      exact ⟨δ, hδ, h2, h3, .inl ⟨h1, bend_of hθ
        ((h1_contOn hf).mono (Icc_subset_Icc h2.le h3.le))
        (fun y z a1 a2 a3 => prim_diff hf (by linarith) a2 (by linarith)) (hJ'.mono hsub) hlin⟩⟩
    · have hJ' : MonotoneOn f (Icc p q) := hJ.resolve_right fun h2 => by
        have := hd.hasDerivWithinAt.nonpos_of_antitoneOn hac h2
        linarith
      obtain ⟨δ, hδ, h2, h3, hsub, hlin⟩ := exists_window_near (f := fun s => -f s) hp hq hx hθ
        (by rw [abs_of_pos h1]; exact hd.neg)
      exact ⟨δ, hδ, h2, h3, .inr ⟨h1.not_gt, bend_of (f := fun s => -f s) hθ
        ((h1_contOn hf).mono (Icc_subset_Icc h2.le h3.le)).neg
        (fun y z a1 a2 a3 => by
          rw [intervalIntegral.integral_neg, ← prim_diff hf (by linarith) a2 (by linarith)]; ring)
        (hJ'.mono hsub).neg hlin⟩⟩
  obtain ⟨K₀, hK₀, h⟩ := quiet_event hf hl hδ h0 h1 (show 0 < |d|/4 by positivity) hη
  refine ⟨max K₀ ρ₀, lt_max_of_lt_left hK₀, fun K hK => ?_⟩
  filter_upwards [h K ((le_max_left _ _).trans hK), hr.eventually_le
    (show 0 < |d|/4*δ^2/20 by positivity)] with n ⟨hn, hε0, hh, hhδ, _, A, _, hAη, hq⟩ hsm
  have hn0 : 0 < n := by omega
  have hw : ρ₀/cube n ≤ K/cube n :=
    div_le_div_of_nonneg_right ((le_max_right _ _).trans hK) (cube_nonneg n)
  have hρ' : 0 < ρ₀/cube n := div_pos hρ (cube_pos hn0)
  rw [← width_eq] at hh hhδ hq
  set h := K/cube n
  set ρ := ρ₀/cube n
  refine ⟨A, hAη, fun X hX n1 n2 r hr' B v hs => ?_⟩
  have hr0 : 0 < r := hε0.trans_le hr'.1
  have hεδ : 20*r ≤ |d|/4*δ^2 := by linarith [hr'.2]
  obtain ⟨Q, hX1, hne⟩ := hq X hX
  obtain ⟨m, t, T, hB', -⟩ := hs.taut hX1 hn0 hr0.le
  obtain ⟨i, hi, hxi, -⟩ := bin_at hs T hB' (y := x) ⟨by linarith, by linarith⟩ hne
  obtain ⟨k₁, hk₁, hx₁, e₁⟩ := bin_at hs T hB' (y := x-ρ) ⟨by linarith, by linarith⟩ n1
  obtain ⟨k₂, hk₂, hx₂, e₂⟩ := bin_at hs T hB' (y := x+ρ) ⟨by linarith, by linarith⟩ n2
  rw [e₁, e₂, Side]
  rcases hB with ⟨hd', hB⟩ | ⟨hd', hB⟩
  · rw [ite_eq_left hd']
    exact edge_iff (turns_of_quiet T (errors_sample f X) hB (Q.mono hr'.1) hr0 (by positivity) hh hhδ
      hεδ h0 h1 hi hxi) T hρ' hw (by linarith) (by linarith) hi hxi hk₁ hk₂ (Ioo_subset_Ico_self hx₁)
      (Ioo_subset_Ico_self hx₂) hx₂.1.ne
  · rw [ite_eq_right hd', ← peakAt_flip hn0 X hw]
    have := edge_iff (turns_of_quiet T.neg (errors_sample f X).neg hB (Q.mono hr'.1) hr0
      (by positivity) hh hhδ hεδ h0 h1 hi hxi) T.neg hρ' hw (by linarith) (by linarith) hi hxi hk₁ hk₂
      (Ioo_subset_Ico_self hx₁) (Ioo_subset_Ico_self hx₂) hx₂.1.ne
    rwa [ne_eq, neg_inj] at this

/-- **An edge near x is an event of the window**, away from finitely many points and where f' ≠ 0. -/
theorem edge_event (hf : H1Density f) (hp : PiecewiseMonotone f) (hl : Radius lo) (hr : Radius hi) :
    ∃ T : Finset ℝ, ∀ x ∈ Ioo (0:ℝ) 1, x ∉ T → ∀ {d : ℝ}, HasDerivAt f d x → d ≠ 0 → ∀ S,
      SlopeOf f lo hi S → ∀ ρ₀ : ℝ, 0 < ρ₀ → ∀ η : ℝ, 0 < η → ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K ≥ K₀,
      ∀ᶠ n : ℕ in atTop, (sampleLaw f n).real {X | ¬ (S n X (x-ρ₀/cube n) ≠ S n X (x+ρ₀/cube n) ↔
        Side X x d (K/cube n) (ρ₀/cube n))} ≤ η := by
  have := hf.prob
  obtain ⟨k, τ, hτ, hτ0, hτk, hpm⟩ := hp
  refine ⟨(Finset.range (k+1)).image τ, fun x hx hxτ d hd h0 S hS ρ₀ hρ η hη => ?_⟩
  obtain ⟨i, hi, hxi⟩ : ∃ i < k, x ∈ Ioo (τ i) (τ (i+1)) := by
    have hτx (i) (hi : i ≤ k) : τ i ≠ x := fun h => hxτ
      (h ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    have key (j : ℕ) (hj : j ≤ k) (h : x < τ j) : ∃ i < k, x ∈ Ioo (τ i) (τ (i+1)) := by
      induction j with
      | zero => rw [hτ0] at h; exact absurd h hx.1.not_gt
      | succ j ih =>
        rcases lt_or_ge x (τ j) with h' | h'
        · exact ih (by omega) h'
        · exact ⟨j, by omega, lt_of_le_of_ne h' (hτx j (by omega)), h⟩
    exact key k le_rfl (hτk ▸ hx.2)
  have hτi (i) (hi : i ≤ k) : τ i ∈ Icc (0:ℝ) 1 := ⟨hτ0 ▸ hτ (Nat.zero_le i), hτk ▸ hτ hi⟩
  obtain ⟨K₀, hK₀, h⟩ := edge_piece hf hl hr (hτi i hi.le).1 (hτi (i+1) hi).2 hxi (hpm i hi) hd h0 hη hρ
  refine ⟨K₀, hK₀, fun K hK => ?_⟩
  filter_upwards [h K hK, hS] with n ⟨A, hA, h1⟩ ⟨_, h2⟩
  refine le_trans ?_ hA
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  have b1 := ae_ne_point hf.dens n (x-ρ₀/cube n)
  have b2 := ae_ne_point hf.dens n (x+ρ₀/cube n)
  rw [hf.law_ext] at b1 b2
  filter_upwards [h2, b1, b2] with X ⟨r, hr', B, v, h3, h4⟩ c1 c2 h5
  by_contra h6
  refine h5 ?_
  rw [← h4, ← h4]
  exact h1 X h6 c1 c2 r hr' B v h3

end OracleCount.StringBins
