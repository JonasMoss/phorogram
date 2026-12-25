module

public import TameBins.GapZoneMain
public import TameBins.ArmPlain
import Mathlib.Tactic

/-!
# All best histograms have nearly the same number of bins in a thin arm

`armAgree`: in a thin arm the numbers of bins of any two best histograms differ by at most `E`, and the
root of the mean square of `E` is at most `C Λ √n`. The arm is divided into cells
(`Zone.Cell.division`). A cell with few units has few bins, and for a cell with many units there is
`zoneAgree`. The errors add up by the triangle inequality.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Agree
open FreeCuts (Knot below upto)
open Rest (inside End)
open Gap (IsBest)
open Zone (IsZone units Thin arm pt times)
open Zone.Parts (Err obs)
open Zone.Cell

variable {f : ℝ → ℝ} {n : ℕ} {D : Set ℝ} {a b : ℝ} {e : End} {J : ℤ} {Λ : ℝ}

/-- A function that is curved on all smaller intervals is curved. -/
theorem curved_exhaust
    (h : ∀ a' b', a < a' → a' < b' → b' < b → Curved f a' b') : Curved f a b := by
  have near (x) (hx : x ∈ Ioo a b) : Curved f ((a + x) / 2) ((x + b) / 2) ∧
      x ∈ Ioo ((a + x) / 2) ((x + b) / 2) := by
    obtain ⟨h1, h2⟩ := hx
    exact ⟨h _ _ (by linarith) (by linarith) (by linarith), by linarith, by linarith⟩
  refine ⟨fun x hx => (near x hx).1.pos x (near x hx).2, fun x hx => ?_,
    fun x hx => (near x hx).1.slope x (near x hx).2, ?_⟩
  · obtain ⟨h1, h2⟩ := near x hx
    exact (h1.smooth.contDiffAt (Ioo_mem_nhds h2.1 h2.2)).contDiffWithinAt
  -- two points lie in a smaller interval
  have two (x y) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) : ∃ a' b', a < a' ∧ a' < b' ∧ b' < b ∧
      x ∈ Ioo a' b' ∧ y ∈ Ioo a' b' := by
    obtain ⟨c, h1, h2⟩ := exists_between (lt_min hx.1 hy.1)
    obtain ⟨d, h3, h4⟩ := exists_between (max_lt hx.2 hy.2)
    have := lt_min_iff.1 h2
    have := max_lt_iff.1 h3
    exact ⟨c, d, h1, by linarith, h4, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  by_cases H : ∀ a' b', a < a' → a' < b' → b' < b → ConvexOn ℝ (Ioo a' b') f
  · refine .inl ⟨convex_Ioo a b, fun x hx y hy => ?_⟩
    obtain ⟨a', b', h1, h2, h3, h4, h5⟩ := two x y hx hy
    exact (H a' b' h1 h2 h3).2 h4 h5
  · push Not at H
    obtain ⟨a₀, b₀, h1, h2, h3, h0⟩ := H
    refine .inr ⟨convex_Ioo a b, fun x hx y hy => ?_⟩
    obtain ⟨a', b', k1, k2, k3, k4, k5⟩ := two x y hx hy
    have k6 := h (min a₀ a') (max b₀ b') (lt_min h1 k1)
      ((min_le_left _ _).trans_lt (h2.trans_le (le_max_left _ _))) (max_lt h3 k3)
    have k7 : ConcaveOn ℝ (Ioo (min a₀ a') (max b₀ b')) f := k6.convex.resolve_left fun k =>
      h0 (k.subset (Ioo_subset_Ioo (min_le_left _ _) (le_max_left _ _)) (convex_Ioo _ _))
    have sub : Ioo a' b' ⊆ Ioo (min a₀ a') (max b₀ b') :=
      Ioo_subset_Ioo (min_le_right _ _) (le_max_right _ _)
    exact k7.2 (sub k4) (sub k5)

/-- A thin arm is curved between any two of its points. -/
theorem thin_curved (h : Thin f e J Λ) (hab : a < b) (hs : Icc a b ⊆ arm e J) : Curved f a b := by
  obtain ⟨U, -, -, h1, h2⟩ := h.curved
  have key : ∀ x ∈ Ioo a b, x ∈ U := by
    intro x hx
    have k1 := hs (left_mem_Icc.2 hab.le)
    have k2 := hs (right_mem_Icc.2 hab.le)
    obtain ⟨x1, x2⟩ := hx
    cases e with
    | top =>
      have : (2 : ℝ) ^ J ≤ a := k1
      exact h2 x (show (2 : ℝ) ^ J ≤ x by linarith)
    | bot =>
      have : b ≤ -(2 : ℝ) ^ J := k2
      have := h2 (-x) (show (2 : ℝ) ^ J ≤ -x by linarith)
      simpa [pt] using this
    | right z =>
      have k3 : z ≤ a := k1.1
      have k4 : b ≤ z + 2 ^ J := k2.2
      have := h2 (x - z) ⟨by linarith, by linarith⟩
      simpa [pt] using this
    | left z =>
      have k3 : z - 2 ^ J ≤ a := k1.1
      have k4 : b ≤ z := k2.2
      have := h2 (z - x) ⟨by linarith, by linarith⟩
      simpa [pt] using this
  exact curved_exhaust fun a' b' k1 k2 k3 =>
    h1 a' (key a' ⟨k1, k2.trans k3⟩) b' (key b' ⟨k1.trans k2, k3⟩) k2

/-- In a cell the numbers of bins of all best histograms are close. The error also counts the bins
that go over an end of the cell. -/
def Near (f : ℝ → ℝ) (D : Set ℝ) (n : ℕ) (r a b : ℝ) : Prop :=
  ∃ E : (Fin n → ℝ) → ℝ, Err (samples f n) E r ∧ ∀ᵐ X ∂samples f n, ∀ s s', IsBest f D X s →
    IsBest f D X s' → |(inside (Icc a b) s : ℝ) - inside (Icc a b) s'| +
      2 * ((min 1 (obs X (Icc a b)) : ℕ) : ℝ) ≤ E X

theorem near_of_small {r : ℝ} (h : Small f D n r a b) : Near f D n r a b := by
  obtain ⟨E, h1, h2⟩ := h
  refine ⟨E, h1, h2.mono fun X hX s s' hs hs' => ?_⟩
  have k1 := hX s hs
  have k2 := hX s' hs'
  have k3 : (0 : ℝ) ≤ inside (Icc a b) s := Nat.cast_nonneg _
  have k4 : (0 : ℝ) ≤ inside (Icc a b) s' := Nat.cast_nonneg _
  rcases abs_cases ((inside (Icc a b) s : ℝ) - inside (Icc a b) s') with h | h <;> linarith

/-- **The sum of the cells.** -/
theorem sum_near {S : Finset (ℤ × ℤ × ℕ)} {a b φ T : ℤ × ℤ × ℕ → ℝ} {κ : ℤ × ℤ × ℕ → ℕ} {V : Set ℝ}
    {B C : ℝ} (h : Division f D e J Λ C n S a b φ T κ V) (hB : 0 ≤ B) (hΛ : 0 ≤ Λ)
    (hg : ∀ c ∈ S, Near f D n (B * root n (φ c) (T c) (κ c)) (a c) (b c)) :
    ∃ E : (Fin n → ℝ) → ℝ, Err (samples f n) E ((B * C + 1) * Λ * √n) ∧ ∀ᵐ X ∂samples f n,
      ∀ s s', IsBest f D X s → IsBest f D X s' →
        |(inside (arm e J) s : ℝ) - inside (arm e J) s'| ≤ E X := by
  choose! E y1 y2 using hg
  have hr {c} (hc : c ∈ S) : 0 ≤ B * root n (φ c) (T c) (κ c) :=
    mul_nonneg hB (root_nonneg (mul_pos (h.cell c hc).pos (h.cell c hc).T_pos).le)
  refine ⟨fun X => (obs X V : ℝ) + ∑ c ∈ S, E c X, ?_, ?_⟩
  · refine (h.rest.add (Err.sum S y1 fun c hc => hr hc) (by positivity)
      (Finset.sum_nonneg fun c hc => hr hc)).mono ?_
    rw [← Finset.mul_sum]
    calc _ ≤ Λ * √n + B * (C * Λ * √n) := by gcongr; exact h.sum_root
      _ = _ := by ring
  · filter_upwards [(ae_ball_iff S.countable_toSet).2 y2, h.cover, ae_injective f n]
      with X hX hcov hinj s s' hs hs'
    have one {s s'} (hs : IsBest f D X s) (hs' : IsBest f D X s') :
        (inside (arm e J) s : ℝ) - inside (arm e J) s' ≤ obs X V + ∑ c ∈ S, E c X := by
      obtain ⟨c1, c2⟩ := core_facts hs.1
      have k1 : ∑ c ∈ S, (inside (Icc (a c) (b c)) s' : ℝ) ≤ inside (arm e J) s' := by
        exact_mod_cast Zone.Parts.parts_le (core_facts hs'.1).1 h.arm h.disj
      have k2 : (inside (arm e J) s : ℝ) ≤ obs X V + ∑ c ∈ S, ((inside (Icc (a c) (b c)) s : ℝ) +
          2 * ((min 1 (obs X (Icc (a c) (b c))) : ℕ) : ℝ)) := by
        exact_mod_cast Zone.Parts.le_parts hinj c1 c2 (Zone.Cell.ordConnected_arm e J) hcov
      have k3 : ∑ c ∈ S, ((inside (Icc (a c) (b c)) s : ℝ) +
          2 * ((min 1 (obs X (Icc (a c) (b c))) : ℕ) : ℝ)) ≤
            ∑ c ∈ S, ((inside (Icc (a c) (b c)) s' : ℝ) + E c X) :=
        Finset.sum_le_sum fun c hc => by
          linarith [hX c hc s s' hs hs',
            le_abs_self ((inside (Icc (a c) (b c)) s : ℝ) - inside (Icc (a c) (b c)) s')]
      rw [Finset.sum_add_distrib (f := fun c => (inside (Icc (a c) (b c)) s' : ℝ))] at k3
      linarith
    have := one hs hs'
    have := one hs' hs
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **All best histograms have nearly the same number of bins in a thin arm.** The constant is
absolute. -/
theorem armAgree_of (hZ : ZoneAgree) (hE : Zone.ZoneEnvelope) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ (f : ℝ → ℝ) (D : Set ℝ) (e : End) (J : ℤ) (Λ : ℝ), Density f →
      IsDomain f D → Thin f e J Λ → ∃ E : (Fin n → ℝ) → ℝ, MemLp E 2 (samples f n) ∧
        ∫ X, E X ^ 2 ∂samples f n ≤ (C * Λ) ^ 2 * n ∧ ∀ᵐ X ∂samples f n, ∀ s s',
          IsBest f D X s → IsBest f D X s' →
            |(inside (arm e J) s : ℝ) - inside (arm e J) s'| ≤ E X := by
  obtain ⟨C₂, K₂, hC₂, hZ⟩ := hZ
  obtain ⟨C₁, hC₁, hE⟩ := covers_of hE
  obtain ⟨B, hB, H⟩ := cell_cases hC₁.le (K₀ := max 1 K₂) (le_max_left _ _)
  obtain ⟨C, hC, hdiv⟩ := division
  set B' := B + (√(24 * C₂) + 4)
  have hB' : 0 < B' := by positivity
  refine ⟨B' * C + 1, by positivity, ?_⟩
  filter_upwards [hZ, hE, eventually_gt_atTop 0] with n hZ hE hn f D e J Λ hf hD h
  have := hf.prob_samples n
  have hΛ := (peak_pos h).le
  obtain ⟨S, a, b, φ, T, κ, V, d⟩ := hdiv f D e J Λ n hf hD h hn
  obtain ⟨E, h1, h2⟩ := sum_near d hB'.le hΛ fun c hc => by
    have hcell := d.cell c hc
    have hr := root_nonneg (n := n) (κ := κ c) (mul_pos hcell.pos hcell.T_pos).le
    rcases H f D n hf hn (hE f hf) _ _ _ _ _ hcell (d.half c hc) (d.dom c hc) with h1 | ⟨h1, h2⟩
    · refine near_of_small (h1.mono ?_)
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    · obtain ⟨E, e1, e2, e3⟩ := hZ f D _ _ _ _ hf hD h1 (thin_curved h hcell.lt (d.arm c hc))
        (d.half c hc) ((le_max_right _ _).trans h2)
      have k0 := one_le_root hn hcell h1 ((le_max_left _ _).trans h2)
      have k1 : Err (samples f n) E (√(24 * C₂) * root n (φ c) (T c) (κ c)) :=
        .of_sq e1 (by positivity) (e2.trans (fuzz_sq hn hcell hC₂.le))
      have k2 : Err (samples f n) (fun _ => (2 : ℝ)) (4 * root n (φ c) (T c) (κ c)) := by
        refine .of_sq (memLp_const 2) (by positivity) ?_
        simp only [integral_const, probReal_univ, one_smul]
        exact pow_le_pow_left₀ two_pos.le (by linarith) 2
      refine ⟨_, (k1.add k2 (by positivity) (by positivity)).mono ?_, e3.mono fun X hX s s' hs hs' => ?_⟩
      · rw [← add_mul]
        gcongr
        exact le_add_of_nonneg_left hB.le
      · have h1 : ((min 1 (obs X (Icc (a c) (b c))) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast min_le_left _ _
        linarith [hX s s' hs hs']
  refine ⟨E, h1.1, (h1.sq (by positivity)).trans (le_of_eq ?_), h2⟩
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

end TameBins.Agree
