import Greedy.NoiseSample

/-!
# Bad places of a path of counts

A sequence τ stands for the centred counts at 0, 1/n, 2/n, ... or for a Brownian path at the times 0,
1, 2, ... `BadCell`: near one cell of s steps the path moves too much, or it has a calm two-sided
peak. `BadBlock`: near one block of g steps there is a bad cell, or a large swing on some scale. The
bounds here are for Brownian motion, one block at a time.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace GrownNoise

/-- Every window of G steps holds between G/2 and 3G/2 observations. -/
def Full (n G : ℕ) (τ : ℕ → ℝ) : Prop := ∀ i, i + G ≤ n → |τ (i+G) - τ i| ≤ G/2

/-- A swing of more than ε (2^i g)^2/n in the window of radius K 2^i g around j g. -/
def Swing (n g K : ℕ) (ε : ℝ) (τ : ℕ → ℝ) (i j : ℕ) : Prop :=
  ∃ v ≤ 2*(K*2^i*g), j*g - K*2^i*g + v ≤ n ∧
    ε * (2^i*g)^2/n < |τ (j*g - K*2^i*g + v) - τ (j*g - K*2^i*g)|

/-- Cell number k, of s steps, has a large oscillation, or a calm peak of height σ. -/
def BadCell (n s N j₀ J : ℕ) (a b θ c : ℝ) (τ : ℕ → ℝ) (k : ℕ) : Prop :=
  N ≤ k ∧ (k+N+1)*s ≤ n ∧ ((∃ i ≤ s, b*√s < |τ (k*s+i) - τ (k*s)|) ∨
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ Peak N j₀ J a θ c (fun j => σ*(τ ((k-j)*s) - τ (k*s))/√s)
      fun j => σ*(τ ((k+j)*s) - τ (k*s))/√s)

/-- Block number j, of g steps, has a swing on some scale or a bad cell near it. -/
def BadBlock (n s g K : ℕ) (ε a₀ C M : ℝ) (τ : ℕ → ℝ) (j : ℕ) : Prop :=
  (∃ i < n, Swing n g K ε τ i j) ∨ ∃ k : ℕ, |(k:ℝ)*s - j*g| ≤ K*g ∧
    BadCell n s (steps M) (first M) (blocks M) (a₀*√(Real.log M)) (4*√(Real.log M)) (slope M)
      (calm C M) τ k

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

theorem after_large (h : IsPreBrownianReal X P) (k : ℕ) {N : ℕ} (hN : 0 < N) {b : ℝ} (hb : 0 ≤ b) :
    P.real {ω | ∃ j ≤ N, b * √N < |walk X ω (k+j) - walk X ω k|} ≤ 4 * Real.exp (-b^2/2) := by
  refine le_trans (le_of_eq ?_) (path_large (h.shift (k:ℝ≥0)) hN hb)
  congr 1; ext ω
  simp [walk]

theorem swing_prob (h : IsPreBrownianReal X P) {n g K : ℕ} (hn : 0 < n) (hg : 0 < g) (hK : 0 < K)
    {ε : ℝ} (hε : 0 < ε) (i j : ℕ) : P.real {ω | Swing n g K ε (walk X ω) i j} ≤
      4 * Real.exp (-(ε^2*g^3/(4*K*n^2)*(8:ℝ)^i)) := by
  have hp := h.isGaussianProcess.isProbabilityMeasure
  have hL : 0 < 2*(K*2^i*g) := by positivity
  have hL' : (0:ℝ) < ((2*(K*2^i*g) : ℕ):ℝ) := by exact_mod_cast hL
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hg' : (0:ℝ) < g := by exact_mod_cast hg
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  set R := √((2*(K*2^i*g) : ℕ):ℝ)
  have hR : 0 < R := Real.sqrt_pos.mpr hL'
  have hR2 : R^2 = 2*(K*2^i*g) := by rw [Real.sq_sqrt hL'.le]; push_cast; ring
  refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans ((after_large h
    (j*g - K*2^i*g) hL (b := ε * (2^i*g)^2/n/R) (by positivity)).trans (le_of_eq ?_))
  · obtain ⟨v, hv, -, h⟩ := hω
    refine ⟨v, hv, ?_⟩
    rwa [div_mul_cancel₀ _ hR.ne']
  · congr 2
    rw [div_pow, hR2, show (8:ℝ)^i = (2^i)^3 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    field_simp
    ring

theorem swings_prob (h : IsPreBrownianReal X P) {n g K : ℕ} (hn : 0 < n) (hg : 0 < g) (hK : 0 < K)
    {ε : ℝ} (hε : 0 < ε) (hq : 1 ≤ ε^2*g^3/(4*K*n^2)) (j : ℕ) :
    P.real {ω | ∃ i < n, Swing n g K ε (walk X ω) i j} ≤
      8 * Real.exp (-(ε^2*g^3/(4*K*n^2))) := by
  have hp := h.isGaussianProcess.isProbabilityMeasure
  set q := ε^2*g^3/(4*K*n^2)
  have h1 : {ω | ∃ i < n, Swing n g K ε (walk X ω) i j} =
      ⋃ i ∈ Finset.range n, {ω | Swing n g K ε (walk X ω) i j} := by ext ω; simp
  have hx0 : 0 < Real.exp (-q) := Real.exp_pos _
  have hx1 : Real.exp (-q) ≤ 1/2 := by
    have := Real.add_one_le_exp q
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num; linarith
  rw [h1]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have h2 (i : ℕ) : P.real {ω | Swing n g K ε (walk X ω) i j} ≤
      4 * Real.exp (-q) * (1/2)^i := by
    refine (swing_prob h hn hg hK hε i j).trans ?_
    change 4 * Real.exp (-(q*8^i)) ≤ _
    rw [mul_assoc (4:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_four
    have h3 : (i:ℝ) + 1 ≤ 8^i := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ]; push_cast; nlinarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    calc Real.exp (-(q*8^i)) ≤ Real.exp (((i:ℝ)+1) * (-q)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (-q) * Real.exp (-q)^i := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf
      _ ≤ _ := by gcongr
  refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
  rw [← Finset.mul_sum]
  have h4 : ∑ i ∈ Finset.range n, ((1:ℝ)/2)^i ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    have : (0:ℝ) < (1/2)^n := by positivity
    rw [div_le_iff_of_neg (by norm_num)]; linarith
  calc _ ≤ 4 * Real.exp (-q) * 2 := by gcongr
    _ = _ := by ring

theorem full_prob (h : IsPreBrownianReal X P) {n G : ℕ} (hG : 0 < G) :
    P.real {ω | ∃ i ≤ n, (G:ℝ)/4 < |walk X ω (i+G) - walk X ω i|} ≤
      (n+1) * (4 * Real.exp (-(G/32))) := by
  have hp := h.isGaussianProcess.isProbabilityMeasure
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have h1 : {ω | ∃ i ≤ n, (G:ℝ)/4 < |walk X ω (i+G) - walk X ω i|} =
      ⋃ i ∈ Finset.range (n+1), {ω | (G:ℝ)/4 < |walk X ω (i+G) - walk X ω i|} := by
    ext ω; simp
  rw [h1]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have h2 (i : ℕ) : P.real {ω | (G:ℝ)/4 < |walk X ω (i+G) - walk X ω i|} ≤
      4 * Real.exp (-(G/32)) := by
    have hs : √(G:ℝ) * √G = G := Real.mul_self_sqrt hG'.le
    refine (measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)).trans ((after_large h i hG
      (b := √G/4) (by positivity)).trans (le_of_eq ?_))
    · refine ⟨G, le_rfl, ?_⟩
      rw [div_mul_eq_mul_div, hs]; exact hω
    · congr 2
      rw [div_pow, Real.sq_sqrt hG'.le]; ring
  refine (Finset.sum_le_sum fun i _ => h2 i).trans (le_of_eq ?_)
  simp

/-- One cell of a Brownian path is rarely bad. -/
theorem cell_prob {a₀ C : ℝ} (ha : 0 ≤ a₀) (hC : 0 ≤ C) {η : ℝ} (hη : 0 < η) : ∃ L : ℝ, ∀ M : ℝ,
    L ≤ Real.log M → 0 < M → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ},
      IsPreBrownianReal X P → ∀ n s k : ℕ, 0 < s →
        P.real {ω | BadCell n s (steps M) (first M) (blocks M) (a₀*√(Real.log M))
          (3*√(Real.log M)) (slope M) (calm C M) (walk X ω) k} ≤ η / (M * Real.log M) := by
  obtain ⟨L, hL⟩ := peak_rare ha hC (show 0 < η/4 by positivity)
  have hsm : ∀ᶠ l : ℝ in atTop, l^1 * Real.exp (-l) ≤ η/8 :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).eventually_le_const (by positivity)
  obtain ⟨L', hL'⟩ := eventually_atTop.mp hsm
  refine ⟨max L (max L' 1), fun M hM hM0 Ω _ P X h n s k hs => ?_⟩
  simp only [max_le_iff] at hM
  obtain ⟨m1, m2, m3⟩ := hM
  have hp := h.isGaussianProcess.isProbabilityMeasure
  have hl := hL' _ m2
  set l := Real.log M
  have eM : M = Real.exp l := (Real.exp_log hM0).symm
  have hl0 : 0 < l := by linarith
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hc : ((s:ℝ≥0)) ≠ 0 := by simp [hs.ne']
  have hZ := h.smul hc
  set Z : ℝ≥0 → Ω → ℝ := fun t ω => (√((s:ℝ≥0):ℝ))⁻¹ * X (s*t) ω with hZdef
  have hZ' : IsPreBrownianReal Z P := hZ
  have eZ (i : ℕ) (ω : Ω) : Z i ω = walk X ω (i*s) / √s := by
    simp only [hZdef, walk]; push_cast; rw [mul_comm (s:ℝ≥0), inv_mul_eq_div]
  by_cases hk : steps M ≤ k
  swap
  · have : {ω | BadCell n s (steps M) (first M) (blocks M) (a₀*√l) (3*√l) (slope M) (calm C M)
        (walk X ω) k} = ∅ := by ext ω; simp [BadCell, hk]
    rw [this, measureReal_empty]; positivity
  have p1 := hL M m1 hM0 hZ' k hk
  have p2 := hL M m1 hM0 hZ'.neg k hk
  have p3 := after_large h (k*s) hs (b := 3*√l) (by positivity)
  have hsub : {ω | BadCell n s (steps M) (first M) (blocks M) (a₀*√l) (3*√l) (slope M) (calm C M)
      (walk X ω) k} ⊆ {ω | ∃ j ≤ s, 3*√l * √s < |walk X ω (k*s+j) - walk X ω (k*s)|} ∪
      ({ω | Peak (steps M) (first M) (blocks M) (a₀*√l) (slope M) (calm C M) (before Z k ω)
        (after Z k ω)} ∪ {ω | Peak (steps M) (first M) (blocks M) (a₀*√l) (slope M) (calm C M)
        (before (-Z) k ω) (after (-Z) k ω)}) := by
    rintro ω ⟨-, -, h1 | ⟨σ, rfl | rfl, h1⟩⟩
    · exact .inl h1
    · refine .inr (.inl ?_)
      simp only [mem_ofPred_eq]
      convert h1 using 2 <;> simp only [before, after, eZ] <;> ring
    · refine .inr (.inr ?_)
      simp only [mem_ofPred_eq]
      convert h1 using 2 <;> simp only [before, after, Pi.neg_apply, eZ] <;> ring
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add_right (measureReal_union_le _ _) _).trans ?_))
  rw [le_div_iff₀ (by positivity)]
  have p4 : M * l * (4*Real.exp (-(3*√l)^2/2)) ≤ η/2 := by
    have e1 : -(3*√l)^2/2 ≤ -l + -l := by
      rw [mul_pow, Real.sq_sqrt hl0.le]; linarith
    have e2 : Real.exp (-(3*√l)^2/2) ≤ Real.exp (-l) * Real.exp (-l) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr e1
    have e3 : M * Real.exp (-l) = 1 := by rw [eM, ← Real.exp_add]; simp
    calc _ ≤ M * l * (4*(Real.exp (-l) * Real.exp (-l))) := by gcongr
      _ = 4 * (M * Real.exp (-l)) * (l^1 * Real.exp (-l)) := by ring
      _ ≤ 4 * 1 * (η/8) := by rw [e3]; gcongr
      _ = _ := by ring
  have p5 := mul_le_mul_of_nonneg_left p3 (by positivity : 0 ≤ M*l)
  linarith

end GrownNoise
