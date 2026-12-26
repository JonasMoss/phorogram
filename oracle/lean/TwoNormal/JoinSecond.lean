module

public import TwoNormal.JoinError
import Mathlib.Tactic

/-!
# The second kind of stage

`fits_guess`: for the density with bumps the nearly full best cores have about `guess` bins, by
`Outer` outside of the flat intervals and by `FlatCount` inside. `secondStage`: `guess` is nearly
normal by `LawLimit`, and `NearLaw` carries its law over to all tilted densities near by.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
@[expose] public section
namespace TwoNormal
open TameBins CantorBins
open TameBins.FlatPiece (smp num)
open FreeCuts (Knot)
open OracleCount (Batch draw iidLaw)

variable {h : ℝ → ℝ} {n K : ℕ} {J : Fin K → Set ℝ}

theorem Outer.mono {δ δ' : ℝ} {R : Batch → ℝ} (h1 : Outer h J n δ R) (hδ : δ ≤ δ') :
    Outer h J n δ' R := ⟨h1.1, h1.2.1, fun g hg => by
  obtain ⟨E, a, b, c⟩ := h1.2.2 g hg
  exact ⟨E, a, b.trans (by gcongr), c⟩⟩

/-- The constants for the error. -/
theorem small_error {e : ℝ} (he : 0 < e) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (K : ℕ) :
    ∃ T η : ℝ, 0 < T ∧ 0 < η ∧
      3 * (e / 16) + 3 * (K * η) ^ 2 + 6 * K ^ 2 * (2 * T ^ 2 * η + u / T + v / T ^ 2) ≤ e := by
  set T := 1 + 24 * K ^ 2 * (u + v) / e with hT
  have h1 : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have hT0 : 0 < T := by linarith
  set M := 3 * (K : ℝ) ^ 2 + 12 * K ^ 2 * T ^ 2 + 1
  have hM : 0 < M := by positivity
  set η := min 1 (e / (4 * M))
  have h0 : 0 < η := by positivity
  have h2 : η ≤ 1 := min_le_left _ _
  have h3 : M * η ≤ e / 4 := by
    calc M * η ≤ M * (e / (4 * M)) := by gcongr; exact min_le_right _ _
      _ = e / 4 := by field_simp
  have h4 : 6 * K ^ 2 * (u / T + v / T) ≤ e / 4 := by
    have h5 : 24 * K ^ 2 * (u + v) ≤ e * T := by
      rw [hT, mul_one_add, mul_div_cancel₀ _ he.ne']; linarith
    rw [← add_div, ← mul_div_assoc, div_le_iff₀ hT0]; linarith
  have h6 : v / T ^ 2 ≤ v / T := by gcongr; nlinarith
  have h7 : 6 * (K : ℝ) ^ 2 * (v / T ^ 2) ≤ 6 * K ^ 2 * (v / T) := by gcongr
  have h8 : (K : ℝ) ^ 2 * η ^ 2 ≤ K ^ 2 * η := by gcongr; nlinarith
  refine ⟨T, η, hT0, h0, ?_⟩
  simp only [M] at h3
  nlinarith

/-- **The nearly full best cores for the density with bumps.** -/
theorem fits_guess (hF : FlatFew) (hC : FlatCount) (hB : Bumped) {N : ℕ → ℕ} {s e₁ C : ℝ}
    (hN : StrictMono N) (hP : PinLaw N s e₁ C) (hh : Level h) (hJ : Flats h J) (c : ℕ) {e : ℝ}
    (he : 0 < e) : ∀ᶠ j in atTop, ∀ R, Outer h J (N j) (e / 16) R →
      Fits (bumped h J (N j)) (N j) c (guess h J (N j) R) e := by
  obtain ⟨⟨B, hY⟩, -⟩ := hF h K J hh hJ
  obtain ⟨T, η, T0, η0, hE⟩ := small_error he (abs_nonneg B) (abs_nonneg C) K
  obtain ⟨-, -, C', hC'⟩ := hB h K J hh hJ
  have h4 := eventually_all.2 fun k =>
    hP.fourth _ (flat_facts hh hJ k).1 (flat_facts hh hJ k).2.1
  filter_upwards [hN.tendsto_atTop.eventually hY, hN.tendsto_atTop.eventually hC',
    hN.tendsto_atTop.eventually (hC h K J hh hJ c η η0), h4,
    hN.tendsto_atTop.eventually (eventually_gt_atTop 0)]
    with j ⟨Y, y0, y1, y2, y3⟩ ⟨hS, hT, _, hR⟩ ⟨S, s1, s2, s3⟩ h5 hn R hO
  have hm := hP.meas (N j)
  generalize N j = n at *
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd := hS.density
  have := hd.prob
  have := hd.prob_samples n
  obtain ⟨E, e1, e2, e3⟩ := hO.2.2 _ hT
  let Z (k : Fin K) (X : Fin n → ℝ) : ℝ := pinNo n ((law h).real (J k)) (part (J k) X)
  have hZ k : MemLp (Z k) 4 (samples (bumped h J n) n) ∧
      ∫ X, Z k X ^ 4 ∂samples (bumped h J n) n ≤ |C| * n ^ 2 := by
    have := (hR k).1
    exact pin_fourth (hR k).2 (fun m => hm m _ (flat_facts hh hJ k).1) (h5 k)
  have y2' : ∫ X, Y X ^ 3 ∂samples (bumped h J n) n ≤ |B| * (n * √n) := by
    refine y2.trans ?_
    have : (n : ℝ) ^ (3 / 2 : ℝ) = n * √n := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn', Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [this]; gcongr; exact le_abs_self B
  obtain ⟨m1, m2⟩ := error_sq s1 e1 y1 y0 (fun k => (hZ k).1) (a := T * √n) (by positivity) y2'
    (fun k => (hZ k).2) (K * (η * √n))
  refine ⟨_, m1, m2.trans ?_, ?_⟩
  · have r : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
    have r1 : |B| * (n * √n) / (T * √n) = |B| / T * n := by field_simp
    have r2 : |C| * (n : ℝ) ^ 2 / (T * √n) ^ 2 = |C| / T ^ 2 * n := by
      rw [mul_pow, r]; field_simp
    have r3 : 2 * (T * √n) ^ 2 * (samples (bumped h J n) n).real S ≤ 2 * T ^ 2 * η * n := by
      calc _ ≤ 2 * (T * √n) ^ 2 * η := by gcongr
        _ = _ := by rw [mul_pow, r]; ring
    have r4 : 3 * ((K : ℝ) * (η * √n)) ^ 2 = 3 * (K * η) ^ 2 * n := by
      rw [← mul_assoc, mul_pow, r]; ring
    rw [r1, r2, r4]
    have r5 : 6 * (K : ℝ) ^ 2 * (2 * (T * √n) ^ 2 * (samples (bumped h J n) n).real S +
        |B| / T * n + |C| / T ^ 2 * n) ≤
        6 * K ^ 2 * (2 * T ^ 2 * η * n + |B| / T * n + |C| / T ^ 2 * n) := by gcongr
    have r6 := mul_le_mul_of_nonneg_right hE hn'.le
    nlinarith
  · filter_upwards [e3, y3] with X a1 a2 s hs hN
    have b1 := a1 s hs
    have b2 := a2 s hs
    have b3 : ((Gap.cells n s).length : ℝ) - guess h J n R X =
        (((Gap.cells n s).length : ℝ) - ∑ k, (Rest.inside (shut (J k)) s : ℝ) - R (draw n X)) +
          ∑ k, ((Rest.inside (shut (J k)) s : ℝ) - Z k X) := by
      rw [Finset.sum_sub_distrib]; unfold guess; ring
    rw [b3]
    refine (abs_add_le _ _).trans ?_
    rw [add_assoc]
    refine add_le_add b1 ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    by_cases hX : X ∈ S
    · rw [indicator_of_mem hX]
      have b4 : ∑ k, |(Rest.inside (shut (J k)) s : ℝ) - Z k X| ≤ ∑ k, (Y X + Z k X) :=
        Finset.sum_le_sum fun k _ => by
          have z0 : 0 ≤ Z k X := Nat.cast_nonneg _
          have i0 : (0 : ℝ) ≤ Rest.inside (shut (J k)) s := Nat.cast_nonneg _
          rw [abs_le]; constructor <;> linarith [b2 k, y0 X]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at b4
      have : 0 ≤ (K : ℝ) * (η * √n) := by positivity
      linarith
    · rw [indicator_of_notMem hX, add_zero]
      refine (Finset.sum_le_card_nsmul _ _ (η * √n) fun k _ => s3 X hX s hs k hN).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The second kind of stage.** -/
theorem secondStage (hO : OuterCount) (hF : FlatFew) (hC : FlatCount) (hL : LawLimit)
    (hNL : NearLaw) (hB : Bumped) (N : ℕ → ℕ) (s e₁ C : ℝ) (hN : StrictMono N) (hs : 0 < s)
    (hP : PinLaw N s e₁ C) : SecondStage N s := by
  intro ε hε
  set ε' := min (ε / 2) 1
  have h0 : 0 < ε' := by positivity
  have hε2 : ε' ≤ ε / 2 := min_le_left _ _
  obtain ⟨e, he, h1⟩ := hNL (ε / 2) (limitVar + s + 1) (by positivity) (by positivity)
  obtain ⟨ϖ, w0, h2⟩ := hL N s e₁ C hN hs hP ε' h0
  refine ⟨ϖ, w0, fun h K J hh hJ hp => ?_⟩
  obtain ⟨δ, d0, h3⟩ := h2 h K J hh hJ hp
  obtain ⟨-, b2, C', hC'⟩ := hB h K J hh hJ
  have h4 := hO h K J hh hJ (min δ (e / 16)) (by positivity)
  have hq0 : 0 ≤ slopeMass h := measureReal_nonneg
  have hq1 : slopeMass h ≤ 1 := by
    have h5 : slopeMass h + ∑ k, (law h).real (J k) = 1 := masses hh.shape hJ
    have : 0 ≤ ∑ k, (law h).real (J k) := Finset.sum_nonneg fun k _ => measureReal_nonneg
    linarith
  filter_upwards [h3, fits_guess hF hC hB hN hP hh hJ (10 * (C' + 1)) he,
    hN.tendsto_atTop.eventually h4, hN.tendsto_atTop.eventually hC',
    hN.tendsto_atTop.eventually (b2 0 (1 / 4) (by norm_num)),
    hN.tendsto_atTop.eventually (eventually_gt_atTop 0),
    hN.tendsto_atTop.eventually (eventually_ge_atTop ⌈1 / e⌉₊)]
    with j h5 h6 ⟨R, hR⟩ ⟨c1, c2, c3, _⟩ h7 hn hn'
  obtain ⟨a1, a2⟩ := h5 R (hR.mono (min_le_left _ _))
  have hB : ∫ x, x ^ 2 ∂spread (bumped h J (N j)) (N j) (guess h J (N j) R) ≤
      limitVar + s + 1 := by
    have a3 := (abs_le.1 a2.second).2
    rw [(TameBins.gauss_sq _).2] at a3
    have a4 : ε' ≤ 1 := min_le_right _ _
    have a5 : (mixedWith s (slopeMass h) : ℝ) ≤ limitVar + s := by
      rw [mixedWith, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hq0,
        Real.coe_toNNReal _ (mul_nonneg (by linarith) hs.le)]
      exact add_le_add (mul_le_of_le_one_right limitVar.2 hq1)
        (mul_le_of_le_one_left hs.le (by linarith))
    linarith
  have hb (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 1 / 4 ≤ bumped h J (N j) x ∧
      bumped h J (N j) x ≤ 2 := by
    have a6 := h7 x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_le] at a6
    unfold bumped
    constructor <;> linarith [hh.low x hx, hh.high x hx]
  obtain ⟨ρ, r0, h8⟩ := h1 _ C' (N j) _ c1 c2.domain hb c3 (Nat.ceil_le.1 hn') a1
    (var_le_of_spread hn a1.aestronglyMeasurable.aemeasurable hB)
    (h6 R (hR.mono (min_le_right _ _)))
  refine ⟨ρ, r0, fun f hf => ?_⟩
  obtain ⟨g1, g2, g3⟩ := h8 f hf
  have key {μ : Measure ℝ} (hμ : Stair.Stage (ε / 2) μ (spread (bumped h J (N j)) (N j)
      (guess h J (N j) R))) : Stair.Stage ε μ (gaussianReal 0 (mixedWith s (slopeMass h))) :=
    (hμ.trans a2 (by positivity) h0).weaken (by positivity) (by linarith)
  exact ⟨⟨key g1, key g2⟩, g3.trans (by gcongr; linarith)⟩

end TwoNormal
