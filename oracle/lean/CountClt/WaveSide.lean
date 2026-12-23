module

public import CountClt.Envelope
import Mathlib.Tactic

/-! # Up-crossings in short pieces, and a window without a wave

`piece_count` bounds the up-crossings of any curve in one piece. `side_bounds` is for a window where
the law of the sample has the density f of the loss. It gives a comparison partition of each
subinterval that is not too short, and a bound for the up-crossings of any curve in which the energy
has the small factor 1/R. For this the window is cut into pieces of length n^{-1/3}/R². -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure SharpRisk

variable {f : ℝ → ℝ} {n : ℕ} {T D lo lo' hi Λ p p' x z b R : ℝ}

theorem lawTime_sub (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (h : p ≤ p') : ν.real (Ico p p') = lawTime ν p' - lawTime ν p := by
  rw [lawTime, cdf_eq_real, cdf_eq_real, measureReal_congr Ico_ae_eq_Ioc,
    ← Iic_union_Ioc_eq_Iic h, measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
    add_sub_cancel_left]

theorem Moments.bound_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {A : ℕ → ℝ} (h : Moments P X A) (k : ℕ) : 0 ≤ A k :=
  (integral_nonneg fun w => pow_nonneg (h.nonneg w) k).trans (h.le k)

theorem Moments.bound_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {A : ℕ → ℝ} (h : Moments P X A) : 1 ≤ A 0 := by
  simpa using h.le 0

theorem Moments.zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : ℕ → ℝ} (h0 : 1 ≤ A 0) (h : ∀ k, 0 ≤ A k) :
    Moments P (fun _ => 0) A := by
  refine (Moments.const le_rfl).weaken fun k => ?_
  cases k with
  | zero => simpa using h0
  | succ k => simpa using h _

/-- The observations of s in one piece, for the curve of any function g. -/
theorem piece_count (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hS : MinSlope (lawTime ν) lo') (hT : 0 ≤ T) (hD : 0 ≤ D) (hp : 0 ≤ p) (hpp : p ≤ p')
    (hp1 : p' ≤ 1) (h1 : 1 ≤ n * (lawTime ν p' - lawTime ν p))
    (h2 : n * (lawTime ν p' - lawTime ν p) ≤ (T*D)^2) :
    ∃ V : Batch → ℝ, Moments (poissonSample ν n) V windowBound ∧
      ∀ᵐ w ∂poissonSample ν n, ∀ (g : ℝ → ℝ) s k C, Integrable g → Integrable (fun x => g x ^ 2) →
        (∀ u, UpSet (lawTime ν) n C w (timeCurve (lawTime ν) g n) u s k) →
          ((s.filter fun t => t ∈ Ico p p').card:ℝ) ≤
            T*D*(V w + 30*(1/lo' * (n * ∫ x in p..p', g x ^ 2))) := by
  rw [← lawTime_sub ν hpp] at h1 h2
  obtain ⟨V, hV, hw⟩ := poisson_window_cdf ν n (x := p) (y := p') (by simpa using h1)
  refine ⟨V, hV, ?_⟩
  filter_upwards [hw] with w hw g s k C hg hg2 hU
  have hE := timeCurve_energy (n := n) hS (continuous_lawTime ν).continuousOn hg hg2 hp hpp hp1
  refine (hw _ _ k C _ hE (by simpa using (hU _).mono le_rfl (Finset.filter_subset _ _))
    fun t ht => (Finset.mem_filter.mp ht).2).trans
      (mul_le_mul_of_nonneg_right ?_ (add_nonneg (hV.nonneg w) (by linarith [hE.nonneg])))
  rw [Real.sqrt_le_left (mul_nonneg hT hD)]
  simpa using h2

/-- The observations of s in a window are at most the sum over the cells. -/
theorem filter_cells (s : Finset ℝ) {y : ℕ → ℝ} {K : ℕ} (h0 : y 0 = p) (h1 : y K = p') :
    ((s.filter fun t => t ∈ Ico p p').card:ℝ) ≤
      ∑ j ∈ Finset.range K, ((s.filter fun t => t ∈ Ico (y j) (y (j+1))).card:ℝ) := by
  classical
  rw [← Nat.cast_sum]
  refine Nat.cast_le.mpr ((Finset.card_le_card fun t ht => ?_).trans Finset.card_biUnion_le)
  obtain ⟨h2, h3⟩ := Finset.mem_filter.mp ht
  obtain ⟨j, hj, h4⟩ := exists_cell (t := y) (N := K) (y := t) (by rw [h0]; exact h3.1)
    (by rw [h1]; exact h3.2)
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨h2, h4⟩⟩

/-- Moment bound for the cost of one cell. -/
def costCell (hi Λ b : ℝ) (k : ℕ) : ℝ :=
  2^(k-1) * (cellConst Λ b^k + (16/b)^k * Tube.momentBound 2 (√(6*b*hi)+1) (2*k))

/-- Moment bounds for a window without a wave. -/
def sideBound (hi Λ b R : ℝ) (k : ℕ) : ℝ :=
  costCell hi Λ b k / b^k + (√(2*b*hi)*R/b)^k * windowBound k

theorem windowBound_nonneg (k : ℕ) : 0 ≤ windowBound k := by
  obtain ⟨V, hV, -⟩ := poisson_window_cdf uniformTime (x := 0) (y := 1) 1 (by
    rw [measureReal_congr Ico_ae_eq_Ioc]
    have := uniform_window (a := 0) (b := 1) le_rfl zero_le_one (by norm_num)
    rw [zero_add] at this; rw [this]; norm_num)
  exact hV.bound_nonneg k

theorem momentBound_nonneg {A : ℝ} (hA : 0 ≤ A) (k : ℕ) : 0 ≤ Tube.momentBound 2 A k :=
  tsum_nonneg fun j => by unfold Tube.momentTerm; positivity

theorem costCell_nonneg (hb : 0 < b) (k : ℕ) : 0 ≤ costCell hi Λ b k := by
  have h1 : 0 ≤ cellConst Λ b := by unfold cellConst; positivity
  have := momentBound_nonneg (by positivity : 0 ≤ √(6*b*hi)+1) (2*k)
  unfold costCell; positivity

theorem sideBound_nonneg (hb : 0 < b) (hR : 0 ≤ R) (k : ℕ) : 0 ≤ sideBound hi Λ b R k :=
  add_nonneg (div_nonneg (costCell_nonneg hb k) (by positivity))
    (mul_nonneg (by positivity) (windowBound_nonneg k))

/-- **A window without a wave.** -/
theorem side_bounds (h : Bounds f lo hi Λ) (hf : Continuous f) (hb : 0 < b) (hR : 1 ≤ R)
    (hT : 1 ≤ T) (hn : (n:ℝ) = T^3) (hlarge : 1 ≤ lo*(b/R^2)*T^2)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hS : MinSlope (lawTime ν) (lo/2)) (hx : 0 ≤ x) (hxz : x ≤ z) (hz : z ≤ 1)
    (hν : ∀ l r, x ≤ l → l ≤ r → r ≤ z → lawTime ν r - lawTime ν l = ∫ t in l..r, f t) :
    ∃ Yc Yn : Batch → ℝ,
      Moments (poissonSample ν n) Yc (fun k => sideBound hi Λ b R k * (T*(z-x))^k) ∧
      Moments (poissonSample ν n) Yn (fun k => sideBound hi Λ b R k * (T^2*(z-x))^k) ∧
      ∀ᵐ w ∂poissonSample ν n, ∀ a c, x ≤ a → a ≤ c → c ≤ z → (a = c ∨ b/T ≤ c-a) →
        (∃ Q, PartOn a c Q ∧ winCost f n w Q ≤ Yc w) ∧
        ∀ (g : ℝ → ℝ) s k C, Integrable g → Integrable (fun x => g x ^ 2) →
          (∀ u, UpSet (lawTime ν) n C w (timeCurve (lawTime ν) g n) u s k) →
          (∀ t ∈ s, t ∈ Ico x z → t ∈ Ico a c) →
            ((s.filter fun t => t ∈ Ico x z).card:ℝ) ≤
              Yn w + T*(60*√(2*b*hi)/lo/R)*(n * ∫ x in x..z, g x ^ 2) := by
  have hT0 : 0 < T := by linarith
  have hR0 : 0 < R := by linarith
  have hlo := h.lo_pos
  have hhi : 0 < hi := hlo.trans_le ((h.low 0 (by simp)).trans (h.high 0 (by simp)))
  have hn0 : 0 < n := by
    have : (0:ℝ) < n := by rw [hn]; positivity
    exact_mod_cast this
  have hC0 : 0 ≤ cellConst Λ b := by unfold cellConst; positivity
  have hW := windowBound_nonneg
  have hB1 (k) : 0 ≤ costCell hi Λ b k := costCell_nonneg hb k
  have hB2 (k) : 0 ≤ (√(2*b*hi)*R/b)^k * windowBound k := mul_nonneg (by positivity) (hW k)
  have hzx : 0 ≤ z-x := sub_nonneg.mpr hxz
  by_cases hsmall : z-x < b/T
  · -- a short window: only the empty problem
    have hB (k) : 0 ≤ sideBound hi Λ b R k := sideBound_nonneg hb hR0.le k
    have hB0 : 1 ≤ sideBound hi Λ b R 0 := by
      have h1 := momentBound_nonneg (by positivity : 0 ≤ √(6*b*hi)+1) 0
      have h2 := hW 0
      unfold sideBound costCell
      norm_num
      linarith
    refine ⟨fun _ => 0, fun _ => 0, .zero (by simpa using hB0) fun k =>
      mul_nonneg (hB k) (by positivity), .zero (by simpa using hB0) fun k =>
      mul_nonneg (hB k) (by positivity), ae_of_all _ fun w a c ha hac hc h1 => ?_⟩
    have h2 : a = c := h1.resolve_right (by linarith)
    subst h2
    refine ⟨⟨∅, .empty a, by simp [winCost]⟩, fun g s k C _ _ _ hs => ?_⟩
    rw [Finset.filter_eq_empty_iff.mpr fun t ht h3 => (hs t ht h3).2.not_ge (hs t ht h3).1]
    have : 0 ≤ ∫ t in x..z, g t ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall hxz fun _ => sq_nonneg _
    simp only [Finset.card_empty, Nat.cast_zero, zero_add]
    positivity
  rw [not_lt] at hsmall
  -- the grid for the cost
  obtain ⟨K, ℓ, hK, hKz, hℓ1, hℓ2⟩ := exists_grid hb hT0 hsmall
  have hu : 0 < b/T := by positivity
  have hℓ0 : 0 < ℓ := hu.trans_le hℓ1
  set δ := b/(2*T) with hδ
  have hδ2 : 2*δ = b/T := by rw [hδ]; field_simp
  have hδ0 : 0 < δ := by positivity
  let y (j : ℕ) : ℝ := x + j*ℓ
  have hy0 : y 0 = x := by simp [y]
  have hyK : y K = z := hKz
  have hys (j : ℕ) : y (j+1) = y j + ℓ := by simp only [y]; push_cast; ring
  have hym : Monotone y := monotone_nat_of_le_succ fun j => by rw [hys]; linarith
  have hyI (j : ℕ) (hj : j ≤ K) : x ≤ y j ∧ y j ≤ z := ⟨hy0 ▸ hym (Nat.zero_le j), hyK ▸ hym hj⟩
  have hnoise (j : ℕ) (hj : j < K) : ∃ U : Batch → ℝ,
      Moments (poissonSample ν n) U (Tube.momentBound 2 (√(6*b*hi)+1)) ∧
      ∀ᵐ w ∂poissonSample ν n, ∀ l r, x ≤ l → l ≤ r → r ≤ z → y j - δ ≤ l →
        r ≤ y (j+1) + δ → |(cnt w l r : ℝ) - n * ∫ x in l..r, f x| ≤ T*(2*U w + 1) := by
    have h1 := hyI j hj.le
    have h2 := hyI (j+1) hj
    have h3 := hys j
    have hp0 : x ≤ max x (y j - δ) := le_max_left _ _
    have hq1 : min z (y (j+1) + δ) ≤ z := min_le_left _ _
    have hpq : max x (y j - δ) < min z (y (j+1) + δ) :=
      max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    have h4 := h.mass hf (hx.trans hp0) hpq.le (hq1.trans hz)
    have h5 : min z (y (j+1) + δ) - max x (y j - δ) ≤ 3*(b/T) := by
      have := le_max_right x (y j - δ)
      have := min_le_right z (y (j+1) + δ)
      linarith
    have h6 : 2*(T*∫ t in max x (y j - δ)..min z (y (j+1) + δ), f t) ≤ 6*b*hi := by
      calc _ ≤ 2*(T*(hi*(3*(b/T)))) := by gcongr; exact h4.2.trans (by gcongr)
        _ = _ := by field_simp; norm_num
    obtain ⟨U, hU, hw⟩ := exists_noise ν (A := √(6*b*hi)+1) hT hn
      (hS.lt (hx.trans hp0) hpq (hq1.trans hz)) (by
        rw [hν _ _ hp0 hpq.le hq1]
        linarith [Real.sqrt_le_sqrt h6])
    refine ⟨U, hU, ?_⟩
    filter_upwards [hw] with w hw l r hl hlr hr hl' hr'
    have := hw l r (max_le hl hl') hlr (le_min hr hr')
    rwa [hν _ _ hl hlr hr] at this
  choose! U hU hUw using hnoise
  -- the pieces for the count
  have hb' : 0 < b/R^2 := by positivity
  have hR2 : b/R^2/T ≤ b/T := by
    gcongr; exact div_le_self hb.le (one_le_pow₀ hR)
  obtain ⟨N, η, hN, hNz, hη1, hη2⟩ := exists_grid hb' hT0 (hR2.trans hsmall)
  have hη0 : 0 < η := lt_of_lt_of_le (by positivity) hη1
  let v (j : ℕ) : ℝ := x + j*η
  have hv0 : v 0 = x := by simp [v]
  have hvN : v N = z := hNz
  have hvs (j : ℕ) : v (j+1) = v j + η := by simp only [v]; push_cast; ring
  have hvm : Monotone v := monotone_nat_of_le_succ fun j => by rw [hvs]; linarith
  have hvI (j : ℕ) (hj : j ≤ N) : x ≤ v j ∧ v j ≤ z := ⟨hv0 ▸ hvm (Nat.zero_le j), hvN ▸ hvm hj⟩
  let D := √(2*b*hi)/R
  have hD : 0 ≤ D := by positivity
  have hpiece (j : ℕ) (hj : j < N) := by
    have h1 := hvI j hj.le
    have h2 := hvI (j+1) hj
    have h3 : v j ≤ v (j+1) := hvm (Nat.le_succ j)
    have h4 := h.mass hf (hx.trans h1.1) h3 (h2.2.trans hz)
    rw [show v (j+1) - v j = η by rw [hvs]; ring] at h4
    refine piece_count (n := n) (T := T) (D := D) ν hS hT0.le hD (hx.trans h1.1) h3
      (h2.2.trans hz) ?_ ?_
    · rw [hν _ _ h1.1 h3 h2.2, hn]
      calc 1 ≤ lo*(b/R^2)*T^2 := hlarge
        _ = T^3*(lo*(b/R^2/T)) := by field_simp
        _ ≤ T^3*(lo*η) := by gcongr
        _ ≤ _ := by gcongr; exact h4.1
    · rw [hν _ _ h1.1 h3 h2.2, hn, mul_pow, div_pow, Real.sq_sqrt (by positivity)]
      calc _ ≤ T^3*(hi*(2*(b/R^2/T))) := by gcongr; exact h4.2.trans (by gcongr)
        _ = _ := by field_simp
  choose! V hV hVw using hpiece
  let Zc (j : ℕ) (w : Batch) : ℝ := cellConst Λ b + 16/b * U j w ^ 2
  have hZc (j : ℕ) (hj : j < K) : Moments (poissonSample ν n) (Zc j) (costCell hi Λ b) :=
    (Moments.const hC0).add ((hU j hj).sq.const_mul (by positivity))
  refine ⟨fun w => ∑ j ∈ Finset.range K, Zc j w, fun w => T*D*∑ j ∈ Finset.range N, V j w,
    (Moments.sum (hZc 0 hK).bound_zero hZc).weaken fun k => ?_,
    ((Moments.sum (hV 0 hN).bound_zero hV).const_mul (mul_nonneg hT0.le hD)).weaken fun k => ?_, ?_⟩
  · have h1 : (K:ℝ) ≤ T*(z-x)/b := by
      rw [le_div_iff₀ hb]
      have h2 : K*(b/T) ≤ z-x := by nlinarith [(Nat.cast_nonneg K : (0:ℝ) ≤ K)]
      calc K*b = T*(K*(b/T)) := by field_simp
        _ ≤ _ := by gcongr
    calc (K:ℝ)^k * costCell hi Λ b k ≤ (T*(z-x)/b)^k * costCell hi Λ b k :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg K) h1 k) (hB1 k)
      _ = costCell hi Λ b k / b^k * (T*(z-x))^k := by rw [div_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hB2 k)) (by positivity)
  · have h1 : T*D*N ≤ √(2*b*hi)*R/b*(T^2*(z-x)) := by
      have h2 : N*(b/R^2/T) ≤ z-x := by nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
      calc T*D*N = √(2*b*hi)*R/b*(T^2*(N*(b/R^2/T))) := by simp only [D]; field_simp
        _ ≤ _ := by gcongr
    rw [← mul_assoc, ← mul_pow]
    calc (T*D*N)^k * windowBound k ≤ (√(2*b*hi)*R/b*(T^2*(z-x)))^k * windowBound k :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 k) (hW k)
      _ = (√(2*b*hi)*R/b)^k * windowBound k * (T^2*(z-x))^k := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (div_nonneg (hB1 k) (by positivity))) (by positivity)
  have hVw' := (ae_ball_iff (to_countable (Iio N))).mpr hVw
  have hUw' := (ae_ball_iff (to_countable (Iio K))).mpr hUw
  filter_upwards [hVw', hUw'] with w hV1 hU1 a c hxa hac hcz hlen
  have hZ0 (j) : 0 ≤ Zc j w := by simp only [Zc]; positivity
  constructor
  · rcases hlen with rfl | hlen
    · exact ⟨∅, .empty a, by
        simp only [winCost, Finset.sum_empty]; exact Finset.sum_nonneg fun j _ => hZ0 j⟩
    obtain ⟨t1, t2, t3, t4, t5⟩ := snap_grid (K := K) (x := x) (a := a) (c := c) hδ0
      (hδ2.trans_le hℓ1) (hδ2.trans_le hlen) hxa (hcz.trans_eq hKz.symm)
    refine ⟨_, seqBins_partOn t1 t2 t3, ?_⟩
    rw [winCost, seqBins_sum t1 _ fun x => by simp [binCost]]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    rcases (t1 (Nat.le_succ j)).eq_or_lt with h1 | h1
    · have : binCost f n w (snap a c δ (x + j*ℓ), snap a c δ (x + (j+1:ℕ)*ℓ)) = 0 := by
        simp only at h1
        rw [← h1]; simp [binCost]
      rw [this]; exact hZ0 j
    · obtain ⟨h2, h3, h4⟩ := t5 j h1
      have h5 := t4 j
      have h6 := t4 (j+1)
      have h7 := hys j
      refine cell_cost h hf hb hT0 hn (by linarith [h5.1]) (by linarith [h6.2]) h2 ?_
        (hU1 j hj _ _ (by linarith [h5.1]) h1.le (by linarith [h6.2]) h3 h4)
      have : 3*b/T = 3*(b/T) := by ring
      simp only [y] at h7
      linarith
  · intro g s k C hg hg2 hs _
    refine (filter_cells s hv0 hvN).trans ((Finset.sum_le_sum fun j hj =>
      hV1 j (Finset.mem_range.mp hj) g s k C hg hg2 hs).trans (le_of_eq ?_))
    have h1 : ∑ j ∈ Finset.range N, ∫ t in v j..v (j+1), g t ^ 2 = ∫ t in x..z, g t ^ 2 := by
      rw [intervalIntegral.sum_integral_adjacent_intervals fun j _ => hg2.intervalIntegrable,
        hv0, hvN]
    rw [← h1, ← Finset.mul_sum, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    simp only [D]
    ring

end OracleCount.CLT
