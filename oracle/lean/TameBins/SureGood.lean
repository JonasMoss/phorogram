module

public import TameBins.SureRow
public import TameBins.SureZone
public import TameBins.EdgePole
public import TameBins.EdgeSlow
public import TameBins.SureSharp
import Mathlib.Tactic

/-!
# Common knots on a critical arm

`far_good`: on an arm in the coordinate `t` the shells `2^J 2^j` (a tail) or `2^J 2^(-j-1)` (a pole)
have `λ ≥ Λ` for `j < N`. Off an event with probability `3/n²` each run of `n ^ δ` shells, except the
first one, has a shell with a common knot for all best histograms. The best histograms have a knot in the
shell `0`. For a pole they have one near the pole (`Edge.PoleKnot`), and for a tail no knot is needed.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open Edge (Slow lam mass Kind)
open Edge.Dense (off)

/-- The left end of the shell `j` of the arm. -/
def place (J : ℤ) : Kind → ℕ → ℝ
  | .pole, j => 2 ^ (J - 1 - j)
  | .tail, j => 2 ^ (J + j)

theorem place_pos (J : ℤ) (k : Kind) (j : ℕ) : 0 < place J k j := by
  cases k <;> simp only [place] <;> positivity

theorem place_mem (J : ℤ) (k : Kind) (j : ℕ) : place J k j ∈ off (k.arm J) := by
  refine ⟨?_, place_pos J k j⟩
  cases k with
  | pole => exact ⟨(place_pos J .pole j).le, zpow_le_zpow_right₀ one_le_two (by omega)⟩
  | tail => exact zpow_le_zpow_right₀ one_le_two (by omega)

theorem two_place (J : ℤ) (k : Kind) (j : ℕ) : 2 * place J k j ∈ k.arm J := by
  cases k with
  | pole =>
    refine ⟨by have := place_pos J .pole j; positivity, ?_⟩
    rw [place, ← zpow_one_add₀ two_ne_zero]
    exact zpow_le_zpow_right₀ one_le_two (by omega)
  | tail =>
    have h : place J .tail j ∈ Kind.tail.arm J := (place_mem J .tail j).1
    have h1 := place_pos J .tail j
    simp only [Kind.arm, mem_Ici] at h ⊢; linarith

theorem arm_closed (J : ℤ) (k : Kind) : IsClosed (k.arm J) := by
  cases k <;> simp only [Kind.arm]
  exacts [isClosed_Icc, isClosed_Ici]

/-- **Common knots on an arm.** -/
theorem far_good : ∃ Λ B : ℝ, 2 ≤ Λ ∧ 0 < B ∧ ∀ (k : Kind) (J : ℤ) (f : ℝ → ℝ) (D : Set ℝ) (δ : ℝ),
    Density f → IsDomain f D → Slow f (k.arm J) → k.arm J ⊆ D → (law f).real (k.arm J) ≤ 1 / 2 → 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, 1 ≤ N → N ≤ n → (∀ j < N, Λ ≤ lam f n (place J k j)) →
      (k = .pole → 4 * (B * Real.log n) ^ 2 < mass f n (place J .pole (N - 1))) →
      ∃ G : Set (Fin n → ℝ), (samples f n).real Gᶜ ≤ 3 / (n : ℝ) ^ 2 ∧ ∀ X ∈ G,
        ∀ i, 1 ≤ i → i + runLen δ n ≤ N → ∃ j, i ≤ j ∧ j < i + runLen δ n ∧ ∀ a b,
          a ≤ place J k j → 2 * place J k j ≤ b → Icc a b ⊆ k.arm J →
            Cut f D X a b (place J k j) (2 * place J k j) := by
  obtain ⟨Λ, hΛ, H⟩ := row_good
  obtain ⟨M, -, hL⟩ := blk_link
  obtain ⟨B, hB, hP⟩ := Edge.poleKnot
  refine ⟨Λ, B, hΛ, hB, fun k J f D δ hf hD hs hID hI hδ => ?_⟩
  have hc := arm_closed J k
  set T := place J k 0 with hT
  have hTm : T ∈ off (k.arm J) := place_mem J k 0
  have hT2 : 2 * T ∈ k.arm J := two_place J k 0
  have hT0 : 0 < T := hTm.2
  have hφ := hs.pos T hTm.1 hT0
  have e1 : ∀ᶠ n : ℕ in atTop, 25 * (1 * (n : ℝ) ^ (1 / 12 : ℝ)) ^ 3 ≤ lam f n T := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (rpow_dom (show (1 / 4 : ℝ) < 1 by norm_num)
      25 (show 0 < T * f T by positivity))] with n h
    have h2 : (1 * (n : ℝ) ^ (1 / 12 : ℝ)) ^ 3 = (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [one_mul, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
    rw [h2, lam]; rw [Real.rpow_one] at h; linarith
  -- the end at the pole
  have e2 : ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, 1 ≤ N →
      (k = .pole → 4 * (B * Real.log n) ^ 2 < mass f n (place J .pole (N - 1))) →
      ∃ Bad : Set (Fin n → ℝ), (samples f n).real Bad ≤ 1 / (n : ℝ) ^ 2 ∧ ∀ X ∉ Bad,
        k = .pole → ∀ s, Gap.IsBest f D X s → ∃ z ∈ s, z.1 ∈ Icc 0 (place J .pole (N - 1)) := by
    cases k with
    | tail => exact .of_forall fun n N _ _ => ⟨∅, by simp, fun X _ h => by cases h⟩
    | pole =>
      filter_upwards [hP, Edge.tipExists B .pole J f hB hf hs] with n hP ⟨i, hi⟩ N hN h1
      obtain ⟨Bad, -, b2, b3⟩ := hP f i J hf hs hi
      refine ⟨Bad, b2, fun X hX _ s hs' => ?_⟩
      obtain ⟨z, hz, h3, h4⟩ := b3 X hX D hD s hs'
      refine ⟨z, hz, h3, h4.trans ?_⟩
      by_contra! h5
      have h6 := h1 rfl
      have h7 := hi.2.2
      have h8 : mass f n (place J .pole (N - 1)) ≤ mass f n (2 ^ i) :=
        Edge.mass_mono hf n h5.le
      linarith
  filter_upwards [H f _ δ hf hs hδ, hL f D hf hD (1 / 12) (by norm_num), e1, e2, eventually_ge_atTop 1]
    with n H hL e1 e2 hn N hN hNn hlam hpole
  have hn0 : 0 < n := hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have := hf.prob_samples n
  -- the knot in the shell 0
  have hBlk := (shell_part (q := 1) (ρ := 1 / 12) (α := T) hf hs hn0 hTm hT2 hI le_rfl (by norm_num) e1
    le_rfl (by linarith)).1
  obtain ⟨_, _, Bad₁, -, -, p1, hk1⟩ := hL _ _ _ _ hBlk
  rw [div_one, ← two_mul] at hk1
  obtain ⟨Bad₂, p2, hk2⟩ := e2 N hN hpole
  -- the row
  have row : ∃ G : Set (Fin n → ℝ), (samples f n).real Gᶜ ≤ 1 / (n : ℝ) ^ 2 ∧ ∀ X ∈ G,
      Function.Injective X ∧ (∀ i, X i ≠ 0) ∧ ∀ i, i + runLen δ n ≤ N → ∃ j, i ≤ j ∧
        j < i + runLen δ n ∧ Shell f (k.arm J) X (place J k j) := by
    cases k with
    | tail =>
      have hy (j : ℕ) : place J .tail (j + 1) = 2 * place J .tail j := by
        simp only [place]; rw [← zpow_one_add₀ two_ne_zero]; congr 1; push_cast; ring
      exact H N (place J .tail) hNn hy (place_mem _ _ _) (place_mem _ _ _).1 hlam
    | pole =>
      have e (j : ℕ) (hj : j < N) : (2 : ℝ) ^ (J - N + (N - 1 - j : ℕ)) = place J .pole j := by
        rw [place]; congr 1; omega
      obtain ⟨G, g1, g2⟩ := H N (fun m => 2 ^ (J - N + m)) hNn
        (fun j => by rw [← zpow_one_add₀ two_ne_zero]; congr 1; push_cast; ring)
        ⟨⟨by positivity, zpow_le_zpow_right₀ one_le_two (by omega)⟩, by
          show (0 : ℝ) < _; positivity⟩
        ⟨by positivity, zpow_le_zpow_right₀ one_le_two (by omega)⟩ fun j hj => by
          have h1 := hlam (N - 1 - j) (by omega)
          rw [← e _ (by omega)] at h1
          rwa [show N - 1 - (N - 1 - j) = j by omega] at h1
      refine ⟨G, g1, fun X hX => ⟨(g2 X hX).1, (g2 X hX).2.1, fun i hi => ?_⟩⟩
      obtain ⟨j, j1, j2, j3⟩ := (g2 X hX).2.2 (N - (i + runLen δ n)) (by omega)
      refine ⟨N - 1 - j, by omega, by omega, ?_⟩
      rw [← e _ (by omega), show N - 1 - (N - 1 - j) = j by omega]
      exact j3
  obtain ⟨G, g1, g2⟩ := row
  let K : Set (Fin n → ℝ) := {X | ∀ t, Gap.IsBest f D X t → ∃ z ∈ t, z.1 ∈ Icc T (2 * T)}
  refine ⟨G ∩ K ∩ Bad₂ᶜ, ?_, fun X ⟨⟨hX, hXK⟩, hX2⟩ i hi1 hi => ?_⟩
  · have h1 : (samples f n).real (G ∩ K ∩ Bad₂ᶜ)ᶜ ≤ (samples f n).real (Gᶜ ∪ Bad₁ ∪ Bad₂) := by
      refine real_mono_ae ?_
      filter_upwards [hk1] with X h1 h2
      by_contra h3
      simp only [mem_union, not_or, mem_compl_iff, not_not] at h3
      exact h2 ⟨⟨h3.1.1, (h1 h3.1.2).1⟩, h3.2⟩
    have h2 := measureReal_union_le (μ := samples f n) (Gᶜ ∪ Bad₁) Bad₂
    have h3 := measureReal_union_le (μ := samples f n) Gᶜ Bad₁
    have h4 : (n : ℝ) ^ (-4 : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by
      calc _ ≤ (n : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        _ = _ := by rw [Real.rpow_neg hn'.le, one_div]; norm_num
    have h5 : 3 / (n : ℝ) ^ 2 = 1 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 := by ring
    linarith
  · obtain ⟨x1, x2, x3⟩ := g2 X hX
    obtain ⟨j, j1, j2, hj⟩ := x3 i hi
    refine ⟨j, j1, j2, fun a b ha hb hab => cut_shell hf hs hc hn0 x1 x2 hj hID hab ha hb fun s hs' => ?_⟩
    obtain ⟨z, hz, z1, z2⟩ := hXK s hs'
    cases k with
    | tail =>
      refine ⟨z, hz, ?_, z2.trans ?_, .inl fun x hx => ?_⟩
      · exact le_trans hTm.1 z1
      · rw [hT, place, place, ← zpow_one_add₀ two_ne_zero]
        exact zpow_le_zpow_right₀ one_le_two (by push_cast; omega)
      · exact le_trans (le_trans hTm.1 z1) hx
    | pole =>
      obtain ⟨x, hx, k1, k2⟩ := hk2 X hX2 rfl s hs'
      have k3 : place J .pole (N - 1) ≤ place J .pole j :=
        zpow_le_zpow_right₀ one_le_two (by omega)
      refine ⟨x, hx, ⟨k1, k2.trans (place_mem J .pole _).1.2⟩, k2.trans k3, .inr
        ⟨z, hz, ⟨hT0.le.trans z1, z2.trans hT2.2⟩, le_trans ?_ z1⟩⟩
      rw [hT, place, place, ← zpow_one_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ one_le_two (by push_cast; omega)

end TameBins.Sure
