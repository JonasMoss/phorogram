module

public import TameBins.SparseStepSum
public import TameBins.FiniteMain
import Mathlib.Tactic

/-!
# The sparse law from its parts

`FrameGoal` treats each far region, `EndsGoal` gives the regions, and Markov's inequality treats the
bins outside of them. This is section 6 of `oracle/notes/sparse-lean.md`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Sparse
namespace Step
open OracleCount (Bins meets)

variable {n : ℕ} {f : ℝ → ℝ} {D S : Set ℝ} {c t : ℝ}

/-- **Markov's inequality** for a bound in mean. -/
theorem meet_markov (hf : Density f) (hD : IsDomain f D) (h : MeetD D f n S c) (ht : 0 < t) :
    samples f n {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B → (meets X B S : ℝ) ≤ t} ≤
      ENNReal.ofReal (c / t) := by
  obtain ⟨U, u1, u2, u3⟩ := h
  have hU0 : ∀ᵐ X ∂samples f n, 0 ≤ U X := by
    filter_upwards [Finite.ae_links hf hD n, u3] with X hX ⟨τ, hτ, h1⟩
    obtain ⟨c, hc⟩ := hX.1
    obtain ⟨B, hB, -⟩ := hX.2 c hc τ hτ
    exact (Nat.cast_nonneg _).trans (h1 B hB)
  have hsub : {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B → (meets X B S : ℝ) ≤ t} ≤ᵐ[samples f n]
      {X | ENNReal.ofReal t ≤ ENNReal.ofReal (U X)} := by
    filter_upwards [u3] with X ⟨τ, hτ, h1⟩ h2
    by_contra h3
    have h3 : ENNReal.ofReal (U X) < ENNReal.ofReal t := not_le.1 h3
    exact h2 ⟨τ, hτ, fun B hB => (h1 B hB).trans ((ENNReal.ofReal_lt_ofReal_iff ht).1 h3).le⟩
  refine (measure_mono_ae hsub).trans ((meas_ge_le_lintegral_div
    u1.aemeasurable.ennreal_ofReal (by simpa using ht) ENNReal.ofReal_ne_top).trans ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal u1 hU0, ENNReal.ofReal_div_of_pos ht]
  exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal u2) _

/-- Almost surely no observation is the left end of `D`. -/
theorem ae_not_first (hf : Density f) (hD : IsDomain f D) (n : ℕ) :
    ∀ᵐ X ∂samples f n, ∀ i, ∃ a ∈ D, a < X i := by
  refine ae_samples hf n (P := fun x => ∃ a ∈ D, a < x) ?_
  have hs : {x | x ∈ D ∧ ∀ b ∈ D, x ≤ b}.Subsingleton := fun x hx y hy =>
    le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hs.countable.measure_zero volume)] with x hx h0
  by_contra! hc
  exact hx ⟨hD.mem h0, hc⟩

end Step

open Step in
/-- **Assembly.** The sparse law follows from the law of one far region and the list of the
regions. -/
theorem sparse_step : SparseStep := by
  intro hA hE f D hf hl hD hi ε₀ hε₀
  have hd := hf.density
  obtain ⟨N, s, z, hN, hs, hE⟩ := hE f D hf hl hD hi
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le measureReal_nonneg,
    fun θ hθ => ?_⟩
  obtain ⟨ε, hε, hε0, hε1, hεθ⟩ : ∃ ε : ℝ, 0 < ε ∧ 12 * ε ≤ ε₀ ∧ ε ≤ 1 / 10 ∧
      (N + 1) * ε < θ := by
    refine ⟨min (min (ε₀ / 12) (1 / 10)) (θ / (N + 2)), by positivity, ?_,
      (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    · linarith [(min_le_left (min (ε₀ / 12) (1 / 10)) (θ / (N + 2))).trans (min_le_left _ _)]
    · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_lt ?_
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
  obtain ⟨δ, hδ, hδ1, hA⟩ := hA ε hε
  obtain ⟨r₀, r₁, Y, κ, e1, e2, e3, e4, e5, e6, e7⟩ := hE δ hδ hδ1
  have hA := fun i => hA _ _ (z i) (r₀ i) (r₁ i) (Y i) (e1 i) (e3 i) (e4 i)
  have hY : Tendsto (fun n => ∑ i, Y i n) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ ((tendsto_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num)).comp
      tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_all.2 e4] with n hn
    exact (hn ⟨0, hN⟩).trans (Finset.single_le_sum (f := fun i => Y i n)
      (fun i _ => (Real.rpow_nonneg n.cast_nonneg _).trans (hn i)) (Finset.mem_univ _))
  filter_upwards [eventually_gt_atTop 0, e2, e6, eventually_all.2 hA, hY.eventually_gt_atTop 0,
    hY.eventually_ge_atTop ((N : ℝ) * N / ε),
    e5.eventually (Metric.closedBall_mem_nhds (1 : ℝ) hε),
    e7.eventually_le_const (show (0 : ℝ) < ε * ε by positivity)]
    with n hn e2 e6 hA hY0 hYN e5 e7
  set T := ∑ i, Y i n
  have := hd.prob_samples n
  -- the exceptional samples
  let P : Fin N → Set (Fin n → ℝ) := fun i => {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ P,
    NearD {x | s i * x ∈ D} (fun x => f (s i * x)) (fun j => s i * X j) τ P →
      ∑' k, |(lastIn (r₀ i n) (r₁ i n) (fun j => s i * X j) P (k + 1) : ℝ) -
        √(Real.exp 1) / 2 * sparse (k + 1) * Y i n| ≤ ε * Y i n}
  let Q : Set (Fin n → ℝ) := {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ B, NearD D f X τ B →
    (OracleCount.meets X B (⋃ i, side (s i) (r₀ i n) (r₁ i n))ᶜ : ℝ) ≤ ε * T}
  have hP (i) : samples f n (P i) ≤ ENNReal.ofReal ε := by
    have hdi : IsProbabilityMeasure (samples (fun x => f (s i * x)) n) := by
      have h1 := samples_side hd (hs i) n univ
      constructor
      rw [← h1]
      simp
    refine le_of_eq_of_le (samples_side hd (hs i) n {X | ¬∃ τ : ℝ, 0 < τ ∧ ∀ P,
      NearD {x | s i * x ∈ D} (fun x => f (s i * x)) X τ P →
        ∑' k, |(lastIn (r₀ i n) (r₁ i n) X P (k + 1) : ℝ) -
          √(Real.exp 1) / 2 * sparse (k + 1) * Y i n| ≤ ε * Y i n}) ?_
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hA i)
  have hQ : samples f n Q ≤ ENNReal.ofReal ε := by
    refine (meet_markov hd hD e6 (mul_pos hε hY0)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ (mul_pos hε hY0), ← mul_assoc]
    exact (div_le_iff₀ hY0).1 e7
  have hsub : {X : Fin n → ℝ | ¬((best f D X).Nonempty ∧ ∀ c ∈ best f D X,
      |(c.length : ℝ) / (n * farMass f n) - √(Real.exp 1) / 2| ≤ ε₀ ∧
        ∑' k, |share c (k + 1) - sparse (k + 1)| ≤ ε₀)} ≤ᵐ[samples f n]
      ((⋃ i, P i) ∪ Q : Set (Fin n → ℝ)) := by
    filter_upwards [Finite.ae_links hd hD n, ae_not_first hd hD n, Finite.ae_not_last hd D n,
      ae_mem hd hD n] with X h1 h2 h3 h4 h5
    by_contra h6
    have h6 : X ∉ ((⋃ i, P i) ∪ Q : Set (Fin n → ℝ)) := h6
    simp only [mem_union, mem_iUnion, not_or, not_exists] at h6
    obtain ⟨k1, k2⟩ := h6
    refine h5 ⟨h1.1, fun c hc => ?_⟩
    refine good hn hs e2 hY0 hε hε1 hε0 (by simpa [Real.dist_eq] using e5) ?_ (fun i => ?_)
      (not_not.1 k2) (h1.2 c hc)
    · rwa [div_le_iff₀' hε] at hYN
    · exact region_tol hd.integrable hD.interval h2 (fun j => h3 j (h4 j)) (hs i)
        (Q := fun u => ∑' k, |(u (k + 1) : ℝ) - √(Real.exp 1) / 2 * sparse (k + 1) * Y i n| ≤
          ε * Y i n) (not_not.1 (k1 i))
  have hm := (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add
    ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => hP i)) hQ))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul N.cast_nonneg, ← ENNReal.ofReal_add (by positivity) hε.le] at hm
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hm).trans_lt (by linarith)

end TameBins.Sparse
