module

public import TameBins.GapShell
public import TameBins.GapRestMain
public import TameBins.EdgePole
import TameBins.EdgeOuter
import TameBins.EdgeSparseEvent
import Mathlib.Tactic

/-!
# A critical arm: the sum over the shells

All in the coordinate `t`. The arm is cut into the dyadic shells `[2^j,2^(j+1)]` up to the tip
(`EdgeInterface.lean`). With probability near 1 all best histograms have a knot just outside of the
arm (`Gap.shared_likely`) and, for a pole, a knot in the tip (`Edge.poleKnot`), so they are `Sided` for
all shells (`sided_likely`). Then the difference of two best histograms on the arm is at most the sum
of the errors of the shells and the number of observations in the tip (`sum_sided`). In total this is
`√n` times a multiple of `∑ √(2^j f(2^j))`, and it is small if this sum is small (`sameIn_shells`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Agree
open Gap hiding inside Rest
open FreeCuts (Knot)
open Rest (inside)
open Zone.Parts (Err obs)
open Edge (Slow Kind Tip lam mass)
open OracleCount.LineCount (LWHP LMostly)

variable {f : ℝ → ℝ} {n : ℕ} {D I A V : Set ℝ} {i j J : ℤ} {k : Kind}

/-! ## One sample size -/

theorem two_zpow_succ (j : ℤ) : 2 * (2 : ℝ) ^ j = 2 ^ (j + 1) := by
  rw [zpow_add_one₀ two_ne_zero, mul_comm]

theorem shells_disjoint {i j : ℤ} (h : i ≠ j) :
    Disjoint (Ioo ((2 : ℝ) ^ i) (2 * 2 ^ i)) (Ioo ((2 : ℝ) ^ j) (2 * 2 ^ j)) := by
  have key {i j : ℤ} (h : i < j) : Disjoint (Ioo ((2 : ℝ) ^ i) (2 * 2 ^ i))
      (Ioo ((2 : ℝ) ^ j) (2 * 2 ^ j)) := by
    refine disjoint_left.2 fun x h1 h2 => ?_
    have h3 : (2 : ℝ) ^ (i + 1) ≤ 2 ^ j := zpow_le_zpow_right₀ one_le_two h
    rw [← two_zpow_succ] at h3
    linarith [h1.2, h2.1]
  rcases lt_or_gt_of_ne h with h | h
  exacts [key h, (key h).symm]

/-- **The sum of the shells.** -/
theorem sum_sided {S : Finset ℤ} {r : ℤ → ℝ} {ρ : ℝ} (hr : ∀ j ∈ S, 0 ≤ r j) (hρ : 0 ≤ ρ)
    (h : ∀ j ∈ S, SidedNear f D I n (r j) (2 ^ j) (2 * 2 ^ j))
    (hV : Err (samples f n) (fun X => (obs X V : ℝ)) ρ) (hA : A.OrdConnected)
    (hS : ∀ j ∈ S, Icc ((2 : ℝ) ^ j) (2 * 2 ^ j) ⊆ A)
    (hcov : ∀ x ∈ A, x ∈ V ∨ ∃ j ∈ S, x ∈ Ioo ((2 : ℝ) ^ j) (2 * 2 ^ j)) :
    ∃ E : (Fin n → ℝ) → ℝ, Err (samples f n) E (ρ + ∑ j ∈ S, r j) ∧ ∀ᵐ X ∂samples f n,
      ∀ s s', IsBest f D X s → IsBest f D X s' →
        (∀ j ∈ S, Sided I D (2 ^ j) (2 * 2 ^ j) X s) →
        (∀ j ∈ S, Sided I D (2 ^ j) (2 * 2 ^ j) X s') →
          |(inside A s : ℝ) - inside A s'| ≤ E X := by
  choose! E y1 y2 using h
  refine ⟨fun X => (obs X V : ℝ) + ∑ j ∈ S, E j X,
    hV.add (Err.sum S y1 hr) hρ (Finset.sum_nonneg hr), ?_⟩
  filter_upwards [(ae_ball_iff S.countable_toSet).2 y2, ae_injective f n] with X hX hinj s s' hs hs'
    hP hP'
  have one {s s'} (hs : IsBest f D X s) (hs' : IsBest f D X s')
      (hP : ∀ j ∈ S, Sided I D (2 ^ j) (2 * 2 ^ j) X s)
      (hP' : ∀ j ∈ S, Sided I D (2 ^ j) (2 * 2 ^ j) X s') :
      (inside A s : ℝ) - inside A s' ≤ obs X V + ∑ j ∈ S, E j X := by
    obtain ⟨c1, c2⟩ := Zone.Cell.core_facts hs.1
    have k1 : ∑ j ∈ S, (inside (Icc ((2 : ℝ) ^ j) (2 * 2 ^ j)) s' : ℝ) ≤ inside A s' := by
      exact_mod_cast Zone.Parts.parts_le (Zone.Cell.core_facts hs'.1).1 hS
        fun i _ j _ hij => shells_disjoint hij
    have k2 : (inside A s : ℝ) ≤ obs X V + ∑ j ∈ S, ((inside (Icc ((2 : ℝ) ^ j) (2 * 2 ^ j)) s : ℝ) +
        2 * ((min 1 (obs X (Icc ((2 : ℝ) ^ j) (2 * 2 ^ j))) : ℕ) : ℝ)) := by
      exact_mod_cast Zone.Parts.le_parts hinj c1 c2 hA fun k hk => hcov (X k) hk
    have k3 : ∑ j ∈ S, ((inside (Icc ((2 : ℝ) ^ j) (2 * 2 ^ j)) s : ℝ) +
        2 * ((min 1 (obs X (Icc ((2 : ℝ) ^ j) (2 * 2 ^ j))) : ℕ) : ℝ)) ≤
          ∑ j ∈ S, ((inside (Icc ((2 : ℝ) ^ j) (2 * 2 ^ j)) s' : ℝ) + E j X) :=
      Finset.sum_le_sum fun j hj => by
        linarith [hX j hj s s' hs (hP j hj) hs' (hP' j hj), le_abs_self
          ((inside (Icc ((2 : ℝ) ^ j) (2 * 2 ^ j)) s : ℝ) - inside (Icc ((2 : ℝ) ^ j) (2 * 2 ^ j)) s')]
    rw [Finset.sum_add_distrib (f := fun j => (inside (Icc ((2 : ℝ) ^ j) (2 * 2 ^ j)) s' : ℝ))] at k3
    linarith
  have := one hs hs' hP hP'
  have := one hs' hs hP' hP
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## The two kinds of arms -/

/-- The next larger arm. -/
def _root_.TameBins.Edge.Kind.more (J : ℤ) : Kind → ℤ
  | .pole => J + 1
  | .tail => J - 1

/-- The shells between the tip and the outer end. -/
def _root_.TameBins.Edge.Kind.row (i J : ℤ) : Kind → Finset ℤ
  | .pole => Finset.Ico i J
  | .tail => Finset.Ico J i

/-- The tip. -/
def _root_.TameBins.Edge.Kind.tip (i : ℤ) : Kind → Set ℝ
  | .pole => Icc 0 (2 ^ i)
  | .tail => Ioi (2 ^ i)

theorem arm_more (k : Kind) (J : ℤ) : k.arm J ⊆ k.arm (k.more J) := by
  cases k
  · exact Icc_subset_Icc_right (zpow_le_zpow_right₀ one_le_two (by simp [Kind.more]))
  · exact Ici_subset_Ici.2 (zpow_le_zpow_right₀ one_le_two (by simp [Kind.more]))

theorem row_sub (hj : j ∈ k.row i J) : Icc ((2 : ℝ) ^ j) (2 * 2 ^ j) ⊆ k.arm J := by
  rw [two_zpow_succ]
  cases k <;> simp only [Kind.row, Finset.mem_Ico] at hj
  · exact Icc_subset_Icc (by positivity) (zpow_le_zpow_right₀ one_le_two (by omega))
  · exact (Icc_subset_Ici_self).trans (Ici_subset_Ici.2 (zpow_le_zpow_right₀ one_le_two hj.1))

/-- The tip, the shells and the powers of 2 cover the arm. -/
theorem row_cover {x : ℝ} (hx : x ∈ k.arm J) :
    x ∈ k.tip i ∪ range (fun j : ℤ => (2 : ℝ) ^ j) ∨
      ∃ j ∈ k.row i J, x ∈ Ioo ((2 : ℝ) ^ j) (2 * 2 ^ j) := by
  by_cases h0 : x ∈ k.tip i
  · exact .inl (.inl h0)
  by_cases h1 : x ∈ range fun j : ℤ => (2 : ℝ) ^ j
  · exact .inl (.inr h1)
  have p (J : ℤ) : (0 : ℝ) < 2 ^ J := by positivity
  have hx0 : 0 < x := by
    cases k with
    | pole => exact hx.1.lt_of_ne fun h => h0 (by rw [← h]; exact ⟨le_rfl, (p i).le⟩)
    | tail => exact (p J).trans_le hx
  obtain ⟨j, hj1, hj2⟩ := exists_mem_Ico_zpow hx0 one_lt_two
  have hj3 : (2 : ℝ) ^ j < x := hj1.lt_of_ne fun h => h1 ⟨j, h⟩
  refine .inr ⟨j, ?_, hj3, by rwa [two_zpow_succ]⟩
  have lt {a b : ℤ} (h : (2 : ℝ) ^ a < 2 ^ b) : a < b := (zpow_lt_zpow_iff_right₀ one_lt_two).1 h
  cases k <;> simp only [Kind.row, Finset.mem_Ico]
  · simp only [Kind.tip, mem_Icc, not_and, not_le] at h0
    exact ⟨by have := lt ((h0 hx0.le).trans hj2); omega, lt (hj3.trans_le hx.2)⟩
  · simp only [Kind.tip, mem_Ioi, not_lt] at h0
    exact ⟨by have := lt (lt_of_le_of_lt hx hj2); omega, lt (hj3.trans_le h0)⟩

theorem measurableSet_tip (k : Kind) (i : ℤ) : MeasurableSet (k.tip i) := by
  cases k
  exacts [measurableSet_Icc, measurableSet_Ioi]

/-- The expected number of observations in the tip. -/
theorem tip_mass (hf : Density f) {B : ℝ} (h : Tip B f n i J k) :
    n * (law f).real (k.tip i ∪ range (fun j : ℤ => (2 : ℝ) ^ j)) ≤ 4 * (B * Real.log n) ^ 2 + 4 := by
  have h0 : law f (range fun j : ℤ => (2 : ℝ) ^ j) = 0 :=
    withDensity_absolutelyContinuous _ _ ((countable_range _).measure_zero _)
  have h1 : (law f).real (k.tip i ∪ range (fun j : ℤ => (2 : ℝ) ^ j)) = (law f).real (k.tip i) := by
    refine congrArg ENNReal.toReal (le_antisymm ?_ (measure_mono subset_union_left))
    exact (measure_union_le _ _).trans (by rw [h0, add_zero])
  rw [h1]
  cases k with
  | pole =>
    have h2 := h.2.2
    have e : mass f n 0 = 0 := by simp [mass]
    rw [Kind.tip, Edge.Sparse.mass_Icc hf n (by positivity), e]
    linarith
  | tail =>
    have := h.2
    have : 0 ≤ 4 * (B * Real.log n) ^ 2 := by positivity
    rw [Kind.tip]
    linarith

/-- **Knots on both sides.** With probability near 1 all best histograms are `Sided` for all shells
of the arm. -/
theorem sided_likely (hf : Density f) (hD : IsDomain f D) (hS : Slow f (k.arm (k.more J)))
    (hc : ∀ a b, 0 < a → a < b → Icc a b ⊆ k.arm (k.more J) → Curved f a b) :
    ∃ (B : ℝ) (i : ℕ → ℤ), (∀ᶠ n in atTop, Tip B f n (i n) J k) ∧ LWHP f fun n X =>
      ∀ s, IsBest f D X s → ∀ j ∈ k.row (i n) J,
        Sided (k.arm (k.more J)) D (2 ^ j) (2 * 2 ^ j) X s := by
  obtain ⟨B, hB, hP⟩ := Edge.poleKnot
  have hS' : Slow f (k.arm J) := ⟨fun x hx => hS.nonneg x (arm_more k J hx), k.interval J,
    fun x hx => hS.pos x (arm_more k J hx),
    fun x hx y hy => hS.fall x (arm_more k J hx) y (arm_more k J hy),
    fun x hx y hy => hS.rise x (arm_more k J hx) y (arm_more k J hy)⟩
  obtain ⟨i, hi⟩ := (Edge.tipExists B k J f hB hf hS').choice
  refine ⟨B, i, hi, ?_⟩
  have hne := LWHP.of_ae (f := f) (P := fun n X => ∀ i, X i ≠ 0) fun n => Envelope.ae_ne hf n 0
  have p (J : ℤ) : (0 : ℝ) < 2 ^ J := by positivity
  have le {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := zpow_le_zpow_right₀ one_le_two h
  -- the knot at the outer end
  have out (M : ℤ) (hM : Icc ((2 : ℝ) ^ M) (2 * 2 ^ M) ⊆ k.arm (k.more J)) :
      LWHP f fun _ X => ∀ s, IsBest f D X s → ∃ q ∈ s, q.1 ∈ Ioo ((2 : ℝ) ^ M) (2 * 2 ^ M) := by
    have := p M
    refine (shared_likely hf hD (hc _ _ this (by linarith) hM) (u := 5 / 4 * 2 ^ M)
      (w := 3 / 2 * 2 ^ M) (by linarith) (by linarith) (by linarith)).transfer
      (.of_forall fun n X ⟨τ, h1, h2⟩ s hs => ⟨_, h2 s hs, ?_⟩)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  cases k with
  | pole =>
    have hin : LWHP f fun n X => ∀ s, IsBest f D X s → ∃ y ∈ s, y.1 ∈ Icc 0 ((2 : ℝ) ^ i n) := by
      refine LWHP.of_mostly fun δ hδ => ?_
      have hz : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
      filter_upwards [hP, hi, hz.eventually_le_const hδ] with n h1 h2 h3
      have := hf.prob_samples n
      obtain ⟨Bad, -, b2, b3⟩ := h1 f (i n) J hf hS' h2
      refine (measure_mono (t := Bad) fun X hX => ?_).trans ?_
      · by_contra hB
        exact hX fun s hs => b3 X hB D hD s hs
      · exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top (samples f n) _) hδ.le).2 (b2.trans h3)
    refine ((hne.and hin).and (out J (Icc_subset_Icc (p J).le (two_zpow_succ J).le))).transfer
      (.of_forall fun n X ⟨⟨h0, h1⟩, h2⟩ s hs j hj => ?_)
    simp only [Kind.row, Finset.mem_Ico] at hj
    obtain ⟨y, y1, y2, y3⟩ := h1 s hs
    obtain ⟨q, q1, q2, q3⟩ := h2 s hs
    have e1 : (2 : ℝ) ^ (j + 1) ≤ 2 ^ J := le (by omega)
    have e2 : (2 : ℝ) ^ J ≤ 2 ^ (J + 1) := le (by omega)
    rw [two_zpow_succ] at q3
    refine ⟨h0, ⟨y, y1, ⟨y2, ?_⟩, y3.trans (le hj.1)⟩, .inl ⟨q, q1, ⟨?_, q3.le⟩, ?_⟩⟩
    · exact y3.trans ((le (by omega : i n ≤ J)).trans e2)
    · exact (p J).le.trans q2.le
    · rw [two_zpow_succ]; exact e1.trans q2.le
  | tail =>
    have hID := Edge.Slow.subset hS hD
    have hbD : ¬ BddAbove D := fun h => not_bddAbove_Ici _ (h.mono hID)
    refine (hne.and (out (J - 1) Icc_subset_Ici_self)).transfer
      (.of_forall fun n X ⟨h0, h2⟩ s hs j hj => ?_)
    simp only [Kind.row, Finset.mem_Ico] at hj
    obtain ⟨q, q1, q2, q3⟩ := h2 s hs
    rw [two_zpow_succ, sub_add_cancel] at q3
    exact ⟨h0, ⟨q, q1, q2.le, q3.le.trans (le hj.1)⟩, .inr
      ⟨Ici_subset_Ici.2 (le (by simp only [Kind.more]; omega)), hbD⟩⟩

/-! ## The arm -/

theorem tip_small {B η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop,
    √((4 * (B * Real.log n) ^ 2 + 4) + (4 * (B * Real.log n) ^ 2 + 4) ^ 2) ≤ η * √n := by
  have h (m : ℕ) : Tendsto (fun n : ℕ => Real.log n ^ m / n) atTop (𝓝 0) :=
    ((Real.isLittleO_pow_log_id_atTop (n := m)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => 16 * B ^ 4 * (Real.log n ^ 4 / n) +
      36 * B ^ 2 * (Real.log n ^ 2 / n) + 20 * (Real.log n ^ 0 / n)) atTop (𝓝 0) := by
    simpa using (((h 4).const_mul (16 * B ^ 4)).add ((h 2).const_mul (36 * B ^ 2))).add
      ((h 0).const_mul 20)
  filter_upwards [h1.eventually_le_const (show 0 < η ^ 2 by positivity), eventually_gt_atTop 0]
    with n h2 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow η, Real.sq_sqrt hn'.le, ← div_le_iff₀ hn']
  refine le_trans (le_of_eq ?_) h2
  field_simp
  ring

/-- **The arm.** The constant is absolute. -/
theorem sameIn_shells : ∃ B : ℝ, 0 < B ∧ ∀ (f : ℝ → ℝ) (D : Set ℝ) (k : Kind) (J : ℤ) (Λ δ : ℝ),
    Density f → IsDomain f D → Slow f (k.arm (k.more J)) → (law f).real (k.arm J) ≤ 1 / 2 →
    (∀ a b, 0 < a → a < b → Icc a b ⊆ k.arm (k.more J) → Curved f a b) →
    (∀ i, ∑ j ∈ k.row i J, √(2 ^ j * f (2 ^ j)) ≤ Λ) → 0 < δ → B * Λ < √(δ ^ 3) →
      SameIn f D (k.arm J) (2 * δ) := by
  obtain ⟨B, hB, H⟩ := shell
  refine ⟨B, hB, fun f D k J Λ δ hf hD hS hm hc hΛ hδ hBΛ => ?_⟩
  obtain ⟨B', i, hi, hP⟩ := sided_likely hf hD hS hc
  have hID := Edge.Slow.subset hS hD
  have key : LMostly f δ fun n X => (∀ s, IsBest f D X s → ∀ j ∈ k.row (i n) J,
      Sided (k.arm (k.more J)) D (2 ^ j) (2 * 2 ^ j) X s) → ∀ s s', IsBest f D X s →
        IsBest f D X s' → |(inside (k.arm J) s : ℝ) - inside (k.arm J) s'| ≤ δ * √n := by
    refine mostly_of_sq hδ ?_
    filter_upwards [H, hi, tip_small (B := B') (sub_pos.2 hBΛ), eventually_gt_atTop 0]
      with n H hi ht hn
    have := hf.prob
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hr (j : ℤ) : B * √(lam f n (2 ^ j)) = √n * (B * √(2 ^ j * f (2 ^ j))) := by
      rw [lam, show (2 : ℝ) ^ j * (n * f (2 ^ j)) = n * (2 ^ j * f (2 ^ j)) by ring,
        Real.sqrt_mul hn'.le]; ring
    obtain ⟨E, h1, h2⟩ := sum_sided (S := k.row (i n) J) (A := k.arm J)
      (r := fun j => B * √(lam f n (2 ^ j))) (fun j _ => by positivity) (Real.sqrt_nonneg _)
      (fun j hj => H f D _ (2 ^ j) hf hD hS hID (by positivity) ((row_sub hj).trans (arm_more k J))
        ((measureReal_mono (row_sub hj)).trans hm)
        (hc _ _ (by positivity) (by have : (0 : ℝ) < 2 ^ j := by positivity
                                    linarith) ((row_sub hj).trans (arm_more k J))))
      (obs_err hf ((measurableSet_tip k (i n)).union (countable_range _).measurableSet)
        (tip_mass hf hi)) (k.interval J) (fun j hj => row_sub hj) fun x hx => row_cover hx
    have h3 : Err (samples f n) E (√(δ ^ 3) * √n) := by
      refine h1.mono ?_
      simp only [hr]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hΛ (i n)) hB.le)
        (Real.sqrt_nonneg (n : ℝ))
      linarith
    refine ⟨E, h3.1, (h3.sq (by positivity)).trans (le_of_eq ?_), h2.mono fun X hX hE hs s s' a a' =>
      (hX s s' a a' (hs s a) (hs s' a')).trans hE⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn'.le]
  refine (key.and (hP.mostly hδ) hδ.le hδ.le).transfer (by linarith)
    (.of_forall fun n X hX s s' hs hs' => (hX.1 hX.2 s s' hs hs').trans ?_)
  have : 0 ≤ δ * √n := by positivity
  linarith

end TameBins.Agree
