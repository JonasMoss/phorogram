import RandomCuts.CartCost
import Penalised.Homogeneous

/-! # Most places of a Brownian path are good

`BadBlock`: near the block from jL to (j+1)L the path swings too much on some long distance, moves too
much inside a cell, or has a calm two-sided peak. `block_prob`: the chance of this tends to zero as
the cells get finer, uniformly in the block and in the length of the interval. `places_good`: outside
the bad blocks every place is good. -/

open MeasureTheory ProbabilityTheory Set Filter GrownNoise
open scoped ENNReal NNReal Topology
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener wiener_brownian)

variable {a c u v l L N : ℝ}

/-- Brownian motion rarely leaves a band of b standard deviations. -/
theorem moves_prob {s t b : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (hb : 0 ≤ b) :
    wiener.real {W : Path | ∃ u, s ≤ u ∧ u ≤ s+t ∧ b*√t < |W u - W s|} ≤ 4*Real.exp (-b^2/2) := by
  let U : Set Path := {W | ∃ u, s ≤ u ∧ u ≤ s+t ∧ b*√t < W u - W s}
  have hU : MeasurableSet U := by
    have : U = ⋃ u ∈ Icc s (s+t), {W : Path | b*√t < W u - W s} := by ext W; simp [U, and_assoc]
    rw [this]
    refine (isOpen_biUnion fun u _ => ?_).measurableSet
    exact isOpen_lt continuous_const (by fun_prop)
  have one : wiener.real U ≤ 2*Real.exp (-b^2/2) := by
    have h := later_max_le ⟨s, hs⟩ (t := ⟨t, ht.le⟩) ht hb
    refine (measureReal_mono (fun W hW => ?_) (measure_ne_top _ _)).trans h
    obtain ⟨u, u1, u2, hW⟩ := hW
    have := le_processRunningMax_of_mem_Icc (later_cont ⟨s, hs⟩ W) (t := ⟨u-s, by linarith⟩) (T := ⟨t, ht.le⟩)
      ⟨zero_le, by change u-s ≤ t; linarith⟩
    refine hW.le.trans (le_trans (le_of_eq ?_) this)
    change _ = W (s+(u-s)) - W s
    ring_nf
  have two : {W : Path | ∃ u, s ≤ u ∧ u ≤ s+t ∧ b*√t < |W u - W s|} ⊆ U ∪ Penalised.flip ⁻¹' U := by
    rintro W ⟨u, u1, u2, hW⟩
    rcases lt_abs.mp hW with h | h
    · exact .inl ⟨u, u1, u2, h⟩
    · refine .inr ⟨u, u1, u2, ?_⟩
      change b*√t < -(W (max u 0) - W 0) - -(W (max s 0) - W 0)
      rw [max_eq_left hs, max_eq_left (hs.trans u1)]; linarith
  refine (measureReal_mono two (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  rw [Penalised.flip_law.measureReal_preimage hU.nullMeasurableSet]; linarith

/-- A swing on some long distance, a cell with a large move, or a calm peak, near block j. -/
def BadBlock (L N l : ℝ) (j : ℕ) (w : ℝ → ℝ) : Prop :=
  (∃ s, 0 ≤ s ∧ s ≤ l ∧ L/6400*(|s-j*L|+L) < |w s - w (j*L)|) ∨
    ∃ k : ℕ, |k/N-j*L| ≤ 101*L ∧ (¬Fine N w k ∨ PeakAt N w k)

theorem places_good (hL : 0 < L) {w : ℝ → ℝ} :
    GoodAt L N l w {x | 0 ≤ x ∧ x ≤ l ∧ ¬BadBlock L N l ⌊x/L⌋₊ w} := by
  have key {x : ℝ} (hx : 0 ≤ x) : |x - ⌊x/L⌋₊*L| ≤ L := by
    have h1 := Nat.floor_le (div_nonneg hx hL.le)
    have h2 := Nat.lt_floor_add_one (x/L)
    rw [le_div_iff₀ hL] at h1
    rw [div_lt_iff₀ hL] at h2
    rw [abs_le]; constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨x0, x1, hx⟩ s s0 s1
    simp only [BadBlock, not_or, not_exists, not_and, not_lt] at hx
    have h1 := hx.1 s s0 s1
    have h2 := hx.1 x x0 x1
    set y := (⌊x/L⌋₊:ℝ)*L
    have h3 := key x0
    have h4 : |s-y| ≤ |s-x| + L := by
      have := abs_add_le (s-x) (x-y); rw [sub_add_sub_cancel] at this; linarith
    have h5 : |w s - w x| ≤ |w s - w y| + |w x - w y| := by
      have := abs_sub (w s - w y) (w x - w y); rwa [sub_sub_sub_cancel_right] at this
    have h6 : L/6400*(|s-y|+L) ≤ L/6400*(|s-x|+2*L) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h7 : L/6400*(|x-y|+L) ≤ L/6400*(2*L) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith [mul_nonneg hL.le (abs_nonneg (s-x))]
  all_goals
    rintro x ⟨x0, x1, hx⟩ k hk
    simp only [BadBlock, not_or, not_exists, not_and, not_not] at hx
    have h : |k/N - ⌊x/L⌋₊*L| ≤ 101*L := by
      have := abs_add_le ((k:ℝ)/N-x) (x-⌊x/L⌋₊*L); rw [sub_add_sub_cancel] at this
      linarith [key x0]
  exacts [(hx.2 k h).1, (hx.2 k h).2]

/-! ### The chances -/

theorem fine_prob (hN : 0 < N) (hl : 1 ≤ Real.log N) (k : ℕ) :
    wiener.real {W : Path | ¬Fine N W k} ≤ 4/(N*N) := by
  have h := moves_prob (s := k/N) (t := 1/N) (b := 4*√(Real.log N)) (by positivity) (by positivity) (by positivity)
  refine (measureReal_mono (fun W hW => ?_) (measure_ne_top _ _)).trans (h.trans ?_)
  · simp only [Fine, mem_ofPred_eq, not_forall, not_le] at hW
    obtain ⟨t, t1, t2, hW⟩ := hW
    refine ⟨t, t1, by rw [add_div] at t2; exact t2, ?_⟩
    rwa [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]
  · have e : -(4*√(Real.log N))^2/2 ≤ -(Real.log N + Real.log N) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e) (by norm_num)).trans (le_of_eq ?_)
    rw [Real.exp_neg, Real.exp_add, Real.exp_log hN]; rfl

theorem peakAt_prob {η : ℝ} (hη : 0 < η) : ∃ l₀ : ℝ, ∀ N : ℝ, l₀ ≤ Real.log N → 0 < N → 1 ≤ Real.log N → ∀ k : ℕ,
    wiener.real {W : Path | PeakAt N W k} ≤ 2*η/(N*Real.log N) := by
  obtain ⟨l₀, h⟩ := peak_rare (a₀ := 9) (C := 3) (by norm_num) (by norm_num) hη
  refine ⟨l₀, fun N hl hN hl1 k => ?_⟩
  have hl0 : 0 < Real.log N := by linarith
  by_cases hk : steps N ≤ k
  swap
  · have : {W : Path | PeakAt N W k} = ∅ := by ext W; simp [PeakAt, hk]
    rw [this, measureReal_empty]; positivity
  let d : ℝ≥0 := ⟨1/N, by positivity⟩
  have hd : d ≠ 0 := fun h0 => (one_div_pos.mpr hN).ne' (congrArg NNReal.toReal h0)
  have hZ := wiener_brownian.toIsPreBrownianReal.smul hd
  set Z : ℝ≥0 → Path → ℝ := fun t W => (√(d:ℝ))⁻¹ * W ((d*t : ℝ≥0):ℝ) with hZd
  have hZ' : IsPreBrownianReal Z wiener := hZ
  have eZ (i : ℕ) (W : Path) : Z i W = W (i/N)*√N := by
    have e1 : ((d*i : ℝ≥0):ℝ) = i/N := by
      change 1/N*(i:ℝ) = i/N; ring
    have e2 : (√(d:ℝ))⁻¹ = √N := by
      change (√(1/N))⁻¹ = √N
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, inv_inv]
    simp only [hZd]; rw [e1, e2, mul_comm]
  have p1 := h N hl hN hZ' k hk
  have p2 := h N hl hN hZ'.neg k hk
  have hsub : {W : Path | PeakAt N W k} ⊆
      {W | Peak (steps N) (first N) (blocks N) (9*√(Real.log N)) (slope N) (calm 3 N) (GrownNoise.before Z k W) (GrownNoise.after Z k W)} ∪
      {W | Peak (steps N) (first N) (blocks N) (9*√(Real.log N)) (slope N) (calm 3 N) (GrownNoise.before (-Z) k W) (GrownNoise.after (-Z) k W)} := by
    rintro W ⟨-, σ, rfl | rfl, hW⟩
    · refine .inl ?_
      simp only [mem_ofPred_eq]
      convert hW using 2 <;> simp only [GrownNoise.before, GrownNoise.after, eZ] <;> ring
    · refine .inr ?_
      simp only [mem_ofPred_eq]
      convert hW using 2 <;> simp only [GrownNoise.before, GrownNoise.after, Pi.neg_apply, eZ] <;> ring
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem swing_prob' (hL : 0 < L) (hq : 1 ≤ L^3/1310720000) (l : ℝ) (j : ℕ) :
    wiener.real {W : Path | ∃ s, 0 ≤ s ∧ s ≤ l ∧ L/6400*(|s-j*L|+L) < |W s - W (j*L)|} ≤
      16*Real.exp (-(L^3/1310720000)) := by
  set q := L^3/1310720000 with hqd
  set y := (j:ℝ)*L
  have hy : 0 ≤ y := by positivity
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((|l|+y)/L) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ hL] at hn
  let t (i : ℕ) : ℝ := 2^i*L
  have ht (i : ℕ) : 0 < t i := by positivity
  let b (i : ℕ) : ℝ := L/25600*√(t i)
  let A (s : ℝ) (i : ℕ) : Set Path := {W | ∃ u, s ≤ u ∧ u ≤ s+t i ∧ b i*√(t i) < |W u - W s|}
  have hb (i : ℕ) : b i*√(t i) = L/25600*t i := by
    simp only [b]; rw [mul_assoc, Real.mul_self_sqrt (ht i).le]
  have hA {s : ℝ} (hs : 0 ≤ s) (i : ℕ) : wiener.real (A s i) ≤ 4*(Real.exp (-q)*(1/2)^i) := by
    refine (moves_prob hs (ht i) (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have e : -(b i)^2/2 = -(q*2^i) := by
      simp only [b]; rw [mul_pow, Real.sq_sqrt (ht i).le]; simp only [t, hqd]; ring
    have h3 : (i:ℝ)+1 ≤ 2^i := by exact_mod_cast Nat.lt_two_pow_self
    have hx1 : Real.exp (-q) ≤ 1/2 := by
      have := Real.add_one_le_exp q
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num; linarith
    rw [e]
    calc Real.exp (-(q*2^i)) ≤ Real.exp (((i:ℝ)+1)*(-q)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (-q)*Real.exp (-q)^i := by rw [← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf
      _ ≤ _ := by gcongr
  have hsub : {W : Path | ∃ s, 0 ≤ s ∧ s ≤ l ∧ L/6400*(|s-y|+L) < |W s - W y|} ⊆
      ⋃ i ∈ Finset.range (n+1), (A y i ∪ A (max (y-t i) 0) i) := by
    classical
    rintro W ⟨s, s0, s1, hW⟩
    have hex : ∃ i, |s-y| ≤ t i := by
      refine ⟨n, le_trans ?_ hn.le⟩
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg s0, abs_of_nonneg hy]; linarith [le_abs_self l]
    have hin : Nat.find hex ≤ n := Nat.find_min' hex (by
      refine le_trans ?_ hn.le
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg s0, abs_of_nonneg hy]; linarith [le_abs_self l])
    have h1 := Nat.find_spec hex
    set i := Nat.find hex with hi
    have h2 : t i/2 ≤ |s-y|+L := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · rw [h0]; simp only [t, pow_zero, one_mul]; linarith [abs_nonneg (s-y)]
      · have := Nat.find_min hex (m := i-1) (by omega)
        have e : t i = 2*t (i-1) := by
          simp only [t]; rw [← mul_assoc, ← pow_succ']; congr 2; omega
        rw [e]; linarith
    have h3 : L/12800*t i < |W s - W y| := by
      refine lt_of_le_of_lt ?_ hW
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ L/6400)
      linarith
    simp only [mem_iUnion]
    refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    rw [abs_le] at h1
    have hLt : 0 < L/25600*t i := mul_pos (by positivity) (ht i)
    rcases le_total y s with hys | hys
    · refine .inl ⟨s, hys, by linarith, ?_⟩
      rw [hb]; linarith
    · set s' := max (y-t i) 0
      have k1 : s' ≤ s := max_le (by linarith) s0
      have k2 : y-t i ≤ s' := le_max_left _ _
      by_cases hs : L/25600*t i < |W s - W s'|
      · exact .inr ⟨s, k1, by linarith, by rw [hb]; exact hs⟩
      · refine .inr ⟨y, k1.trans hys, by linarith, ?_⟩
        rw [hb]
        have := abs_sub (W s - W s') (W y - W s')
        rw [sub_sub_sub_cancel_right] at this
        linarith [not_lt.mp hs]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  have h2 (i : ℕ) : wiener.real (A y i ∪ A (max (y-t i) 0) i) ≤ 8*Real.exp (-q)*(1/2)^i :=
    (measureReal_union_le _ _).trans (by linarith [hA hy i, hA (le_max_right (y-t i) 0) i])
  refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
  rw [← Finset.mul_sum]
  have h4 : ∑ i ∈ Finset.range (n+1), ((1:ℝ)/2)^i ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    have : (0:ℝ) < (1/2)^(n+1) := by positivity
    rw [div_le_iff_of_neg (by norm_num)]; linarith
  calc _ ≤ 8*Real.exp (-q)*2 := by gcongr
    _ = _ := by ring

theorem cells_card (hN : 0 < N) (hL : 0 < L) {y : ℝ} (hy : 0 ≤ y) :
    ∃ K : Finset ℕ, (∀ k : ℕ, |k/N-y| ≤ 101*L → k ∈ K) ∧ (K.card:ℝ) ≤ 202*L*N+1 := by
  refine ⟨Finset.Icc ⌈(y-101*L)*N⌉₊ ⌊(y+101*L)*N⌋₊, fun k hk => ?_, ?_⟩
  · rw [abs_le] at hk
    refine Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr ?_, Nat.le_floor ?_⟩
    · have : y-101*L ≤ k/N := by linarith
      rwa [le_div_iff₀ hN] at this
    · have : k/N ≤ y+101*L := by linarith
      rwa [div_le_iff₀ hN] at this
  · rw [Nat.card_Icc]
    have c2 : (⌊(y+101*L)*N⌋₊:ℝ) ≤ (y+101*L)*N := Nat.floor_le (by positivity)
    have c3 : (y-101*L)*N ≤ ⌈(y-101*L)*N⌉₊ := Nat.le_ceil _
    rcases le_total ⌈(y-101*L)*N⌉₊ (⌊(y+101*L)*N⌋₊+1) with h' | h'
    · rw [Nat.cast_sub h']; push_cast; linarith
    · rw [Nat.sub_eq_zero_of_le h']; push_cast; positivity

/-- **Bad blocks are rare.** -/
theorem block_prob {ε : ℝ} (hε : 0 < ε) : ∃ N₀ : ℝ, ∀ N L : ℝ, N₀ ≤ N → Big N L → ∀ (l : ℝ) (j : ℕ),
    wiener.real {W : Path | BadBlock L N l j W} ≤ ε := by
  obtain ⟨l₀, hpk⟩ := peakAt_prob (η := ε/1300) (by positivity)
  have t1 : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have t2 : Tendsto (fun N : ℝ => Real.log (Real.log N)/64/1310720000) atTop atTop :=
    ((t1.comp t1).atTop_div_const (by norm_num)).atTop_div_const (by norm_num)
  have t3 : Tendsto (fun N : ℝ => 16*Real.exp (-(Real.log (Real.log N)/64/1310720000))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp t2).const_mul 16
    simpa using this
  obtain ⟨N₀, h⟩ := eventually_atTop.mp ((t1.eventually_ge_atTop l₀).and ((t2.eventually_ge_atTop 1).and
    ((t3.eventually_le_const (show 0 < ε/3 by positivity)).and (eventually_ge_atTop (max 1 ((1/ε)^2))))))
  refine ⟨N₀, fun N L hN hB l j => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h N hN
  have hN0 := hB.N0
  have hL := hB.L0
  have hl := hB.log
  have hl0 : 0 < Real.log N := by linarith
  have hN1 : 1 ≤ N := (le_max_left _ _).trans h4
  have hN2 : (1/ε)^2 ≤ N := (le_max_right _ _).trans h4
  rw [← hB.cube] at h2 h3
  have a1 := (swing_prob' hL h2 l j).trans h3
  obtain ⟨K, hK, hcard⟩ := cells_card hN0 hL (y := j*L) (by positivity)
  have hsub : {W : Path | BadBlock L N l j W} ⊆
      {W : Path | ∃ s, 0 ≤ s ∧ s ≤ l ∧ L/6400*(|s-j*L|+L) < |W s - W (j*L)|} ∪
      ⋃ k ∈ K, ({W : Path | ¬Fine N W k} ∪ {W : Path | PeakAt N W k}) := by
    rintro W (hW | ⟨k, hk, hW⟩)
    · exact .inl hW
    · refine .inr ?_
      simp only [mem_iUnion]
      exact ⟨k, hK k hk, hW⟩
  have a2 (k : ℕ) : wiener.real ({W : Path | ¬Fine N W k} ∪ {W : Path | PeakAt N W k}) ≤
      4/(N*N) + 2*(ε/1300)/(N*Real.log N) :=
    (measureReal_union_le _ _).trans (add_le_add (fine_prob hN0 hl k) (hpk N h1 hN0 hl k))
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add a1 ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k _ => a2 k))).trans ?_))
  rw [Finset.sum_const, nsmul_eq_mul]
  have hLl : 200*L ≤ Real.log N := by
    refine le_of_sq_le_sq ?_ hl0.le
    nlinarith [hB.slope]
  have hcN : (K.card:ℝ) ≤ 3*N*Real.log N := by nlinarith [mul_pos hN0 hl0]
  have hs : √N*√N = N := Real.mul_self_sqrt hN0.le
  have hs0 : 0 < √N := Real.sqrt_pos.mpr hN0
  have hs1 : 1/ε ≤ √N := Real.le_sqrt_of_sq_le hN2
  have c1 : (K.card:ℝ)*(4/(N*N)) ≤ ε/3 := by
    calc (K.card:ℝ)*(4/(N*N)) ≤ 3*N*(√N/81)*(4/(N*N)) := by
          have := hB.root
          gcongr; refine hcN.trans ?_; gcongr; linarith
      _ = 4/27/√N := by
          have : N ≠ 0 := hN0.ne'
          rw [eq_div_iff hs0.ne']
          calc _ = 4/27*(√N*√N)*N/(N*N) := by ring
            _ = _ := by rw [hs]; field_simp
      _ ≤ 4/27*ε := by
          rw [div_le_iff₀ hs0]
          have : 1 ≤ ε*√N := by rwa [div_le_iff₀' hε] at hs1
          linarith
      _ ≤ _ := by linarith
  have c2 : (K.card:ℝ)*(2*(ε/1300)/(N*Real.log N)) ≤ ε/3 := by
    calc _ ≤ 3*N*Real.log N*(2*(ε/1300)/(N*Real.log N)) := by gcongr
      _ = 6*ε/1300 := by field_simp; ring
      _ ≤ _ := by linarith
  rw [mul_add]; linarith

end OracleCount.RandomCuts
