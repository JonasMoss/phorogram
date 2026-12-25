module

public import TameBins.EdgeErrorList
public import TameBins.EdgeErrorSum
import Mathlib.Tactic

/-!
# Best histograms and the count of the row

`edgeError`: the number of bins of a best histogram in the arm is the count of the row, up to an error
with a second moment of at most `δ n`. For one sample the error is at most `5 E + 2 N₀ + 4 T`
(`one_sample`), with `E` from the outer end, `N₀` observations beyond the tip and `T` bins next to the
tip. The last two depend only on the data in the arm, so their second moment passes from the Poisson
model to `n` observations. On a rare event the error is at most `n`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Edge.Err
open OracleCount (Batch draw poissonSample countIn iidLaw)
open OracleCount.CLT (countField countField_le winLo winHi IsWin)
open Rest (inside Close)

variable {f : ℝ → ℝ} {D : Set ℝ} {n N : ℕ} {y : ℕ → ℝ} {S : ℕ → Set Batch} {M : ℕ → Batch → ℝ}
  {B C c E : ℝ} {i J : ℤ} {k : Kind} {X : Fin n → ℝ} {s : List FreeCuts.Knot}
  {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ} {ext : Set ℕ → ℕ}

/-- What holds almost surely in the Poisson model holds almost surely for `n` observations. -/
theorem ae_draw (hn : 0 < n) {μ : Measure ℝ} {p : Batch → Prop} (h : ∀ᵐ w ∂poissonSample μ n, p w) :
    ∀ᵐ x ∂iidLaw μ n, p (draw n x) := by
  have hp : poissonMeasure (n : ℝ≥0) {n} ≠ 0 :=
    (ENNReal.toReal_pos_iff.mp (poissonMeasure_real_singleton_pos n
      (by exact_mod_cast hn : 0 < (n : ℝ≥0)))).1.ne'
  have h' := ae_restrict_of_ae (s := {w : Batch | w.1 = n}) h
  rw [OracleCount.poissonSample_restrict, Measure.ae_ennreal_smul_measure_iff hp] at h'
  exact ae_of_ae_map (OracleCount.measurable_draw n).aemeasurable h'

/-- The count of the problem is an extreme count of best lists. -/
theorem win_ext (h : win = winLo ∧ ext = sInf ∨ win = winHi ∧ ext = sSup) (hf : Density f)
    (hS : Slow f (k.arm J)) (hn : 0 < n) (hX : Function.Injective X) {a b : ℝ} (ha : a ∈ k.arm J)
    (hb : b ∈ k.arm J) (h0 : 0 < a) (hab : a < b) :
    win f n a b (draw n X) = extreme ext (mass f n) (k.arm J) X a b := by
  have hI := hS.interval.out ha hb
  have key := partsWin f (k.arm J) n n X a b hf hn hX hab hI (hS.continuousOn hI h0)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [winLo, extreme, ← key]
  · rw [winHi, extreme, ← key]

/-- The places of the tip. -/
theorem tip_places (hT : Tip B f n i J k) : 0 < k.lo i J ∧ k.lo i J < k.hi i J ∧
    k.lo i J ∈ k.arm J ∧ k.hi i J ∈ k.arm J := by
  cases k with
  | pole =>
    have h : (2 : ℝ) ^ i < 2 ^ J := zpow_lt_zpow_right₀ one_lt_two hT.1
    have h0 : (0 : ℝ) < 2 ^ i := by positivity
    exact ⟨h0, h, ⟨h0.le, h.le⟩, ⟨(h0.trans h).le, le_rfl⟩⟩
  | tail =>
    have h : (2 : ℝ) ^ J < 2 ^ i := zpow_lt_zpow_right₀ one_lt_two hT.1
    exact ⟨by simp only [Kind.lo]; positivity, h, self_mem_Ici, h.le⟩

/-- **The error for one sample.** -/
theorem one_sample (hf : Density f) (hD : IsDomain f D) (hn : 0 < n) (hX : Function.Injective X)
    (hS : Slow f (k.arm J)) (hT : Tip B f n i J k) (he : ext = sInf ∨ ext = sSup)
    (h0 : y 0 = k.lo i J) (h1 : y N = k.hi i J) (hR : Row f n (k.arm J) C c N y S M)
    (hs : ∀ j < N, Site (mass f n) (k.arm J) X (y j) (y (j + 1)) (draw n X ∈ S j) (M j (draw n X)))
    {z : FreeCuts.Knot}
    (hz : Out.Held f (k.arm J) D X (k.shell J).1 (k.shell J).2 E z (k.outside J z.1))
    (hκ : k = .pole → ∀ s, Gap.IsBest f D X s → ∃ z ∈ s, z.1 ∈ Icc 0 ((2 : ℝ) ^ i))
    (hb : Gap.IsBest f D X s) (hc : (Gap.cells n s).length = ext (List.length '' best f D X)) :
    |(inside (k.arm J) s : ℝ) - extreme ext (mass f n) (k.arm J) X (k.lo i J) (k.hi i J)| ≤
      5 * E + (2 * (countIn (beyond i k) (draw n X) : ℝ) +
        4 * tipSum S M N (tipAt N k) (draw n X)) := by
  obtain ⟨p0, p1, -, -⟩ := tip_places hT
  have hN : 0 < N := by
    refine Nat.pos_of_ne_zero fun h => ?_
    rw [h, h0] at h1; exact p1.ne h1
  have hpos : ∀ j ≤ N, 0 < y j := by
    intro j
    induction j with
    | zero => exact fun _ => hR.pos
    | succ j ih => intro hj; linarith [ih (by omega), hR.step j hj]
  have hy (j) (hj : j < N) : y j < y (j + 1) := by linarith [hpos j hj.le, hR.step j hj]
  have hcost (i) : Cells.cost {j | draw n X ∈ S j} (fun j => M j (draw n X)) i 0 N =
      tipSum S M N i (draw n X) := by
    classical
    rw [Cells.cost, tipSum, Finset.range_eq_Ico]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [indicator_apply, Cells.clear, mem_ofPred_eq]
  rw [← h0, ← h1, ← hcost]
  cases k with
  | pole =>
    have h0' : y 0 = 2 ^ i := h0
    have := pole_bound (G := {j | draw n X ∈ S j}) (M := fun j => M j (draw n X)) hf hD hn hX hS he hN
      hy hR.pos (by rw [h0']; exact zpow_le_zpow_right₀ one_le_two (by have := hT.1; omega)) h1
      (fun j hj => (hR.size j hj).nonneg _) hs hz (by rw [h0']; exact hκ rfl) hb hc
    rw [h0'] at this ⊢
    simp only [tipAt, beyond]
    linarith
  | tail =>
    have h1' : y N = 2 ^ i := h1
    have := tail_bound (G := {j | draw n X ∈ S j}) (M := fun j => M j (draw n X)) hf hD hn hX hS he hN
      hy h0 (by rw [h1']; exact zpow_le_zpow_right₀ one_le_two (by have := hT.1; omega))
      (fun j hj => (hR.size j hj).nonneg _) hs hz hb hc
    rw [h1'] at this ⊢
    simp only [tipAt, beyond]
    linarith

/-- The second moment of the error. -/
theorem error_sq {P : Measure (Fin n → ℝ)} [IsProbabilityMeasure P] {Bad : Set (Fin n → ℝ)}
    {E W : (Fin n → ℝ) → ℝ} (hB : MeasurableSet Bad) (hE : MemLp E 2 P) (hW : MemLp W 2 P) :
    MemLp (fun X => Bad.indicator (fun _ => (n : ℝ)) X + (5 * E X + W X)) 2 P ∧
      ∫ X, (Bad.indicator (fun _ => (n : ℝ)) X + (5 * E X + W X)) ^ 2 ∂P ≤
        2 * (n ^ 2 * P.real Bad) + 100 * ∫ X, E X ^ 2 ∂P + 4 * ∫ X, W X ^ 2 ∂P := by
  have h1 : MemLp (Bad.indicator fun _ => (n : ℝ)) 2 P :=
    (memLp_const _).indicator hB.nullMeasurableSet
  have h2 := h1.add ((hE.const_mul 5).add hW)
  refine ⟨h2, ?_⟩
  have i1 := h1.integrable_sq.const_mul 2
  have i2 := hE.integrable_sq.const_mul 100
  have i3 := hW.integrable_sq.const_mul 4
  have i12 : Integrable (fun X => 2 * Bad.indicator (fun _ => (n : ℝ)) X ^ 2 + 100 * E X ^ 2) P :=
    i1.add i2
  have e1 : ∫ X, Bad.indicator (fun _ => (n : ℝ)) X ^ 2 ∂P = n ^ 2 * P.real Bad := by
    have : (fun X => Bad.indicator (fun _ => (n : ℝ)) X ^ 2) = Bad.indicator fun _ => (n : ℝ) ^ 2 := by
      funext X; by_cases h : X ∈ Bad <;> simp [h]
    rw [this, integral_indicator_const _ hB, smul_eq_mul, mul_comm]
  calc _ ≤ ∫ X, (2 * Bad.indicator (fun _ => (n : ℝ)) X ^ 2 + 100 * E X ^ 2 + 4 * W X ^ 2) ∂P := by
        refine integral_mono h2.integrable_sq (i12.add i3) fun X => ?_
        change (Bad.indicator (fun _ => (n : ℝ)) X + (5 * E X + W X)) ^ 2 ≤
          2 * Bad.indicator (fun _ => (n : ℝ)) X ^ 2 + 100 * E X ^ 2 + 4 * W X ^ 2
        nlinarith [sq_nonneg (Bad.indicator (fun _ => (n : ℝ)) X - (5 * E X + W X)),
          sq_nonneg (5 * E X - W X)]
    _ = _ := by
        rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
          integral_const_mul, e1]

/-- The knots at a pole, and nothing in a tail. -/
theorem pole_event : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ (f : ℝ → ℝ) (k : Kind) (i J : ℤ),
    Density f → Slow f (k.arm J) → Tip B f n i J k → ∃ Bad : Set (Fin n → ℝ), MeasurableSet Bad ∧
      (samples f n).real Bad ≤ 1 / (n : ℝ) ^ 2 ∧ ∀ X ∉ Bad, ∀ D : Set ℝ, IsDomain f D →
        k = .pole → ∀ s, Gap.IsBest f D X s → ∃ z ∈ s, z.1 ∈ Icc 0 ((2 : ℝ) ^ i) := by
  obtain ⟨B, hB, h⟩ := poleKnot
  refine ⟨B, hB, h.mono fun n h f k i J hf hS hT => ?_⟩
  cases k with
  | pole =>
    obtain ⟨Bad, b1, b2, b3⟩ := h f i J hf hS hT
    exact ⟨Bad, b1, b2, fun X hX D hD _ => b3 X hX D hD⟩
  | tail => exact ⟨∅, .empty, by simp, fun _ _ _ _ h => by cases h⟩

/-- **Best histograms and the count of the row.** -/
theorem _root_.TameBins.Edge.edgeError : EdgeError := by
  obtain ⟨B, hB, hP⟩ := pole_event
  obtain ⟨K, hK, ht⟩ := Normal.transfer_window (δ := 1 / 2) (by norm_num)
  refine ⟨B, hB, fun C c hC hc k J f D δ hf hD hS hm hδ => ?_⟩
  have := hf.prob
  filter_upwards [hP, ht, Out.outer_held k J f D (δ / 408) hf hD hS hm (by positivity),
    tip_bound B hC hc (show 0 < δ / (16 * (K + 1)) by positivity), eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 / δ)]
    with n h1 h2 h3 h4 hn hn8 i hT N y S M y0 yN hR
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hδ] at hn8
  obtain ⟨Bad₁, a1, a2, a3⟩ := h1 f k i J hf hS hT
  obtain ⟨Bad₂, E, b1, b2, b3, b4, b5, b6⟩ := h3
  obtain ⟨w1, w2, w3, w4⟩ := h4 f k J i N y S M hf hS hT (by cases k; exacts [y0, yN]) hR _ rfl
  set W : Batch → ℝ := fun w => 2 * (countIn (beyond i k) w : ℝ) + 4 * tipSum S M N (tipAt N k) w
  obtain ⟨p0, p1, p2, p3⟩ := tip_places hT
  have : IsProbabilityMeasure (samples f n) := inferInstanceAs (IsProbabilityMeasure (iidLaw (law f) n))
  -- the moments
  have hW : MemLp (fun X => W (draw n X)) 2 (samples f n) :=
    (memLp_two_iff_integrable_sq ((w1.mono (countField_le _) le_rfl).comp
      (OracleCount.measurable_draw n)).aestronglyMeasurable).2 (OracleCount.integrable_iid w3)
  have w5 : ∫ X, W (draw n X) ^ 2 ∂samples f n ≤ δ / 16 * n := by
    refine (h2 (law f) (k.arm J) (k.closed J).measurableSet (by linarith) (fun w => W w ^ 2)
      ((measurable_id.pow_const 2).comp w1) (fun w => sq_nonneg _) w3).trans ?_
    calc _ ≤ K * (δ / (16 * (K + 1)) * n) := mul_le_mul_of_nonneg_left w4 hK
      _ = K / (K + 1) * (δ / 16 * n) := by field_simp
      _ ≤ 1 * (δ / 16 * n) := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = _ := one_mul _
  obtain ⟨e1, e2⟩ := error_sq (a1.union b1) b4 hW
  have e3 : (n : ℝ) ^ 2 * (samples f n).real (Bad₁ ∪ Bad₂) ≤ 1 + δ / 408 * n := by
    calc _ ≤ (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 2 + δ / 408 / n) := by
          gcongr; exact (measureReal_union_le _ _).trans (add_le_add a2 b2)
      _ = _ := by field_simp
  have e4 : ∫ X, ((Bad₁ ∪ Bad₂).indicator (fun _ => (n : ℝ)) X + (5 * E X + W (draw n X))) ^ 2
      ∂samples f n ≤ δ * n := by
    refine e2.trans ?_
    linarith
  have site : ∀ᵐ X ∂samples f n, ∀ j < N,
      Site (mass f n) (k.arm J) X (y j) (y (j + 1)) (draw n X ∈ S j) (M j (draw n X)) :=
    ae_draw hn (ae_all_iff.2 fun j => ae_all_iff.2 fun hj => (hR.size j hj).site)
  -- both counts
  have key {win ext} (h : win = winLo ∧ ext = sInf ∨ win = winHi ∧ ext = sSup) :
      Close f D (fun n X => ext (List.length '' best f D X)) (k.arm J) δ n
        fun X => win f n (k.lo i J) (k.hi i J) (draw n X) := by
    have he : ext = sInf ∨ ext = sSup := h.imp And.right And.right
    have hw : IsWin win := h.imp And.left And.left
    refine ⟨_, e1, e4, ?_⟩
    filter_upwards [site, b6, ae_injective f n] with X hs hX hinj s hb hcount
    have hE := b3 X
    have hWX := w2 (draw n X)
    by_cases hbad : X ∈ Bad₁ ∪ Bad₂
    · rw [indicator_of_mem hbad]
      have q1 := win_le hw f n (draw n X) (c := k.lo i J) (d := k.hi i J)
      have q2 : (countIn (Icc (k.lo i J) (k.hi i J)) (draw n X) : ℝ) ≤ n :=
        Nat.cast_le.2 (OracleCount.AlmostSure.countIn_le _ _)
      have q3 : (inside (k.arm J) s : ℝ) ≤ n := by
        obtain ⟨p, e, o1, -⟩ := core_opt hf hn hb
        exact Nat.cast_le.2 ((inside_obs o1.1 (k.interval J)).trans
          (OracleCount.AlmostSure.countIn_le _ _))
      have q4 : (0 : ℝ) ≤ inside (k.arm J) s := Nat.cast_nonneg _
      rw [abs_le]
      constructor <;> linarith [q1.1, q1.2]
    · rw [indicator_of_notMem hbad, zero_add, win_ext h hf hS hn hinj p2 p3 p0 p1]
      rw [mem_union, not_or] at hbad
      obtain ⟨z, hz⟩ := hX hbad.2
      exact one_sample hf hD hn hinj hS hT he y0 yN hR hs hz (a3 X hbad.1 D hD) hb hcount
  exact ⟨key (.inl ⟨rfl, rfl⟩), key (.inr ⟨rfl, rfl⟩)⟩

end TameBins.Edge.Err
