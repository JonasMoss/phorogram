module

public import SlopeRule.DataCap
public import FrequencyRule.FreeMean

/-! # One rule for all densities

`data_cap`: compute any consistent slope from the sample, bound the bins by `dataWidth`, minimize the
criterion. For every density in H¹[0,1] the scaled risk tends to the limit of the oracle risk. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SlopeRule
open GeneralPilot SharpRisk FrequencyRule
variable {f s : ℝ → ℝ} {n : ℕ}

/-- The bound for (1 - κ) n^{2/3} times the loss. The random terms are the loss `u` of the
competitor, the squared loss `y` of the even bins, the error `e` of the slope, the noise `N`, the
squared error `d` of the energy and the noise `v` of the masses. `g` is the fourth power of the
constant in the bound on the bins. -/
def capEnv (g T κ δ ε c J R r t u y e N d v : ℝ) : ℝ :=
  (1 + κ) * (T ^ 2 * u + κ * y) +
    ((1 + κ) / (κ * c) + 4 * g * (1 + 1 / ε) / δ) * (2 * e + 4 * N + 5 * R) +
    (1 + κ) / (κ * c) * ((2 + d) / √T) + T ^ 2 * t + 2 / κ * (T ^ 2 * r) +
    8 * δ * (v + 1 + 2 * J) + 4 * g * ε / δ * (3 + d) + 4 * g / δ * ((1 + √T) * N)

private theorem env_arith {g T κ δ ε c J R r t u y e N d v b w A L Lp q : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    (hδ : 0 < δ) (hc : 0 < c) (hb : 1 ≤ b)
    (g1 : (1 - κ) * L ≤ (1 + κ) * Lp + 2 / κ * r + excess T b (δ / b ^ 4) J w q t)
    (g2 : T ^ 2 * Lp ≤ T ^ 2 * u + κ * y + A / (κ * c))
    (g3 : b ^ 4 * q ≤ g * (2 * ε * (3 + d) + 2 * (1 + 1 / ε) * (2 * e + 4 * N + 5 * R) +
      2 * ((1 + √T) * N)))
    (g4 : A ≤ 2 * e + 4 * N + 5 * R + (2 + d) / √T)
    (g5 : T ^ 8 / b ^ 5 * w ^ 2 ≤ v) :
    (1 - κ) * (T ^ 2 * L) ≤ capEnv g T κ δ ε c J R r t u y e N d v := by
  have hb0 : 0 < b := by linarith
  have k1 : T ^ 2 * excess T b (δ / b ^ 4) J w q t =
      8 * δ * (T ^ 8 / b ^ 5 * w ^ 2) + 2 / δ * (b ^ 4 * q) + T ^ 2 * t + 8 * δ / b ^ 3 +
        16 * δ * J := by
    rw [excess]; field_simp; ring
  have k2 : 8 * δ / b ^ 3 ≤ 8 * δ := div_le_self (by positivity) (one_le_pow₀ hb)
  have k3 := mul_le_mul_of_nonneg_left g1 (by positivity : 0 ≤ T ^ 2)
  have k4 := mul_le_mul_of_nonneg_left g2 (by positivity : 0 ≤ 1 + κ)
  have k5 := mul_le_mul_of_nonneg_left g3 (by positivity : 0 ≤ 2 / δ)
  have k6 := mul_le_mul_of_nonneg_left g4 (by positivity : 0 ≤ (1 + κ) / (κ * c))
  have k7 := mul_le_mul_of_nonneg_left g5 (by positivity : 0 ≤ 8 * δ)
  have e1 : (1 + κ) * (T ^ 2 * u + κ * y + A / (κ * c)) =
      (1 + κ) * (T ^ 2 * u + κ * y) + (1 + κ) / (κ * c) * A := by ring
  have e2 : 2 / δ * (g * (2 * ε * (3 + d) + 2 * (1 + 1 / ε) * (2 * e + 4 * N + 5 * R) +
      2 * ((1 + √T) * N))) = 4 * g * ε / δ * (3 + d) +
        4 * g * (1 + 1 / ε) / δ * (2 * e + 4 * N + 5 * R) + 4 * g / δ * ((1 + √T) * N) := by ring
  have e3 : T ^ 2 * ((1 + κ) * Lp + 2 / κ * r + excess T b (δ / b ^ 4) J w q t) =
      (1 + κ) * (T ^ 2 * Lp) + 2 / κ * (T ^ 2 * r) + T ^ 2 * excess T b (δ / b ^ 4) J w q t := by
    ring
  rw [e1] at k4; rw [e2] at k5; rw [e3, k1] at k3
  rw [capEnv, add_mul]
  linarith

/-- B minimizes the criterion up to τ over the partitions in 𝒜 with bins of length at most w. -/
def FitOn {n : ℕ} (𝒜 : Bins → Prop) (X : Fin n → ℝ) (w : ℝ) (s : ℝ → ℝ) (τ : ℝ) (B : Bins) :
    Prop :=
  Short w B ∧ ∀ C, 𝒜 C → Short w C → slopeCrit X s B ≤ slopeCrit X s C + τ

theorem SlopeFit.fitOn {X : Fin n → ℝ} {w τ : ℝ} {B : Bins} (h : SlopeFit X w s τ B)
    (𝒜 : Bins → Prop) : FitOn 𝒜 X w s τ B := ⟨h.1, fun C _ hC => h.2 C hC⟩

/-- What the comparison needs from the partitions 𝒜 n: some with short bins have almost the risk of
the oracle, and one that does not depend on the sample has loss of order n^{-2/3}. -/
structure Rich (f : ℝ → ℝ) (𝒜 : ℕ → Bins → Prop) : Prop where
  near : ∀ η : ℝ, 0 < η → ∃ T₀ : ℕ, 0 < T₀ ∧ ∃ U : ∀ n : ℕ, (Fin n → ℝ) → ℝ,
    (∀ n X, 0 ≤ U n X) ∧ (∀ᶠ n in atTop, Integrable (U n) (sampleLaw f n)) ∧
    (∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw f n ≤ limitRisk f + η) ∧
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, ∃ P, 𝒜 n P ∧ Short (2 ^ T₀ / cbrt n) P ∧
      histLoss f X P ≤ U n X
  cheap : ∃ C : ℝ, 0 < C ∧ ∃ E : ℕ → Bins, ∀ᶠ n : ℕ in atTop, 𝒜 n (E n) ∧
    Short (1 / cbrt n) (E n) ∧ Integrable (fun X => histLoss f X (E n) ^ 2) (sampleLaw f n) ∧
    ∫ X, histLoss f X (E n) ^ 2 ∂sampleLaw f n ≤ C / cbrt n ^ 4

theorem Rich.free (h : H1Density f) : Rich f fun _ _ => True := by
  refine ⟨fun η hη => ?_, ?_⟩
  · obtain ⟨T₀, -, hT₀, U, a0, -, ai, al, ab⟩ := short_competitor h hη 1
    refine ⟨T₀, hT₀, U, a0, (eventually_ge_atTop 1).mono fun n hn => ai n hn, al, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn X
    obtain ⟨P, b1, b2⟩ := ab n hn X
    refine ⟨P, trivial, b1.mono ?_, b2⟩
    have hT := cbrt_ge_one hn
    have h0 : (0:ℝ) < T₀ := by exact_mod_cast hT₀
    calc 1 / (blocks T₀ n : ℝ) ≤ 1 / (cbrt n / T₀) :=
          one_div_le_one_div_of_le (by positivity) (Nat.le_ceil _)
      _ = T₀ / cbrt n := by rw [one_div_div]
      _ ≤ _ := by gcongr; exact_mod_cast Nat.lt_two_pow_self.le
  · obtain ⟨C, hC, hY⟩ := cbrtBins_loss h
    exact ⟨C, hC, cbrtBins, (eventually_ge_atTop 1).mono fun n hn =>
      ⟨trivial, cbrtBins_short hn, (hY n hn).2.1, (hY n hn).2.2⟩⟩

/-- `Rich` for any limit ℓ in place of that of the oracle, and with a fixed partition with bins of
length at most v n. -/
structure RichTo (f : ℝ → ℝ) (ℓ : ℝ) (v : ℕ → ℝ) (𝒜 : ℕ → Bins → Prop) : Prop where
  near : ∀ η : ℝ, 0 < η → ∃ T₀ : ℕ, 0 < T₀ ∧ ∃ U : ∀ n : ℕ, (Fin n → ℝ) → ℝ,
    (∀ n X, 0 ≤ U n X) ∧ (∀ᶠ n in atTop, Integrable (U n) (sampleLaw f n)) ∧
    (∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw f n ≤ ℓ + η) ∧
    ∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, ∃ P, 𝒜 n P ∧ Short (2 ^ T₀ / cbrt n) P ∧
      histLoss f X P ≤ U n X
  cheap : ∃ C : ℝ, 0 < C ∧ ∃ E : ℕ → Bins, ∀ᶠ n : ℕ in atTop, 𝒜 n (E n) ∧
    Short (v n) (E n) ∧ Integrable (fun X => histLoss f X (E n) ^ 2) (sampleLaw f n) ∧
    ∫ X, histLoss f X (E n) ^ 2 ∂sampleLaw f n ≤ C / cbrt n ^ 4

theorem Rich.to {𝒜 : ℕ → Bins → Prop} (h : Rich f 𝒜) :
    RichTo f (limitRisk f) (fun n => 1 / cbrt n) 𝒜 := ⟨h.near, h.cheap⟩

/-- A bound W on the bins, computed from the sample and the slope: at least v, and `dataWidth` up to
constant factors 1 and a. -/
def WidthOk (a : ℝ) (v : ℕ → ℝ) (W : ∀ n : ℕ, (Fin n → ℝ) → (ℝ → ℝ) → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (X : Fin n → ℝ) (s : ℝ → ℝ),
    2 ^ capLevel X s / cbrt n ≤ W n X s ∧ v n ≤ W n X s ∧ W n X s ≤ dataWidth a X s

theorem dataWidth_ok {a : ℝ} (ha : 1 ≤ a) :
    WidthOk a (fun n => 1 / cbrt n) fun _ X s => dataWidth a X s := by
  filter_upwards [eventually_ge_atTop 1] with n hn X s
  have hT := cbrt_ge_one hn
  have hb : (1:ℝ) ≤ 2 ^ capLevel X s := one_le_pow₀ (by norm_num)
  have h1 : (2:ℝ) ^ capLevel X s / cbrt n ≤ dataWidth a X s := by
    rw [dataWidth, mul_one_div]
    gcongr
    exact le_mul_of_one_le_left (by positivity) ha
  refine ⟨h1, le_trans ?_ h1, le_rfl⟩
  gcongr

/-- The bound on one sample. -/
theorem cap_sample {a : ℝ} (ha : 1 ≤ a) (h : H1Density f) (hn : 2 ≤ n) {X : Fin n → ℝ} (hX : ∀ i, X i ∈ Ico (0:ℝ) 1)
    (hs : MemLp s 2 unitVol) {C τ κ δ ε e u v : ℝ} {V : (Fin n → ℝ) → ℝ} {D : (Fin n → ℝ) → ℝ → ℝ}
    (hw : WindowBound f (dataWidth a X s) C V D) (hD : ErrBound f X (dataWidth a X s) (D X))
    (hκ : 0 < κ) (hδ : 0 < δ) (hε : 0 < ε) (he : sqDist s (deriv f) ≤ e) {T₀ : ℕ} {𝒜 : Bins → Prop}
    {P : Bins} (hPA : 𝒜 P) (hP : Short (2 ^ T₀ / cbrt n) P) (hP' : histLoss f X P ≤ u) (hu : 0 ≤ u)
    (hv : cbrt n ^ 8 / (a * 2 ^ capLevel X s) ^ 5 * V X ^ 2 ≤ v)
    {w : ℝ} (hw1 : 2 ^ capLevel X s / cbrt n ≤ w) (hw2 : w ≤ dataWidth a X s)
    {Q₀ : Bins} (hQA : 𝒜 Q₀) (hQ₀ : Short w Q₀)
    {B : Bins} (hB : FitOn 𝒜 X w s τ B) :
    (1 - κ) * (cbrt n ^ 2 * histLoss f X B) ≤
      capEnv (a ^ 4) (cbrt n) κ δ ε (1 / (2 ^ T₀) ^ 8) (∫ x in (0:ℝ)..1, deriv f x ^ 2)
        (sqDist (lowSlope (lowFreq n) f) (deriv f)) (sqDist (lowPart ⌊cbrt n⌋₊ f) f) τ u
        (cbrt n ^ 4 * histLoss f X Q₀ ^ 2) e (slopeNoise (lowFreq n) f X)
        (cbrt n * (midEnergy (lowFreq n) ⌊cbrt n⌋₊ X - midTrue (lowFreq n) ⌊cbrt n⌋₊ f) ^ 2) v := by
  have hn1 : 1 ≤ n := by omega
  have hT1 := cbrt_ge_one hn1
  set T := cbrt n with hTdef
  have hT : 0 < T := by linarith
  set m := lowFreq n with hm
  set M := ⌊T⌋₊ with hM
  have hmM : m ≤ M := Nat.sqrt_le_self _
  set b := (2:ℝ) ^ capLevel X s with hb
  have hb1 : 1 ≤ b := one_le_pow₀ (by norm_num)
  have hb0 : 0 < b := by linarith
  have ha0 : 0 < a := by linarith
  have hab : b ≤ a * b := le_mul_of_one_le_left hb0.le ha
  have ew : dataWidth a X s = a * b / T := by rw [dataWidth, mul_one_div]
  set J := ∫ x in (0:ℝ)..1, deriv f x ^ 2
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  set R := sqDist (lowSlope m f) (deriv f)
  have hR : 0 ≤ R := sqDist_nonneg _ _
  set N := slopeNoise m f X
  have hN : 0 ≤ N := slopeNoise_nonneg _ _ _
  set ω := midTrue m M f with hω
  have hω0 : 0 ≤ ω := midTrue_nonneg _ _ _
  have hωR : ω ≤ R := midTrue_le h m M
  set Δ := |midEnergy m M X - ω| with hΔ
  have hΔ0 : 0 ≤ Δ := abs_nonneg _
  have hS : 0 < √T := by positivity
  have hSS : √T ^ 2 = T := Real.sq_sqrt hT.le
  set A := capScore X s with hA
  have hA0 : 0 < A := capScore_pos hn1 X s
  have hA1 : 1 / √T ≤ A := capScore_ge X s
  set D₀ := sqDist s (cosSlope m X) with hD₀
  have hD0 : 0 ≤ D₀ := sqDist_nonneg _ _
  have eA : A = D₀ + max (midEnergy m M X) 0 + 1 / √T := rfl
  have hcs : MemLp (cosSlope m X) 2 unitVol := sinePoly_memLp _ _
  have hls (M : ℕ) : MemLp (lowSlope M f) 2 unitVol := sinePoly_memLp _ _
  have hd := deriv_memLp h
  -- The distances.
  have d1 : D₀ ≤ 2 * e + 4 * N + 4 * R := by
    have h1 := sqDist_tri hs hd hcs
    have h2 := sqDist_tri hcs (hls m) hd
    have h3 : sqDist (cosSlope m X) (lowSlope m f) = N := by
      rw [cosSlope_dist le_rfl, midTrue, Finset.Ioc_self, Finset.sum_empty, add_zero]
    rw [sqDist_comm (deriv f)] at h1
    rw [h3] at h2
    linarith
  have d2 : sqDist s (lowSlope M f) ≤ 2 * D₀ + 2 * (N + ω) := by
    have h1 := sqDist_tri hs hcs (hls M)
    rwa [cosSlope_dist hmM] at h1
  -- The error of the energy.
  have s1 : √T * Δ ≤ 1 + T * (midEnergy m M X - ω) ^ 2 := by
    have : T * (midEnergy m M X - ω) ^ 2 = (√T * Δ) ^ 2 := by rw [mul_pow, hSS, hΔ, sq_abs]
    rw [this]; nlinarith [sq_nonneg (√T * Δ - 1)]
  have s2 : Δ ≤ (1 + T * (midEnergy m M X - ω) ^ 2) / √T := by
    rw [le_div_iff₀ hS]; linarith
  have s3 : ω ≤ A + Δ := by
    have h1 := neg_abs_le (midEnergy m M X - ω)
    have h2 := le_max_left (midEnergy m M X) 0
    have h3 : 0 < 1 / √T := by positivity
    rw [eA]; linarith
  have s4 : A ≤ 2 * e + 4 * N + 5 * R + (2 + T * (midEnergy m M X - ω) ^ 2) / √T := by
    have h1 := le_abs_self (midEnergy m M X - ω)
    have h2 : max (midEnergy m M X) 0 ≤ ω + Δ := max_le (by linarith) (by positivity)
    have h3 : (2 + T * (midEnergy m M X - ω) ^ 2) / √T =
        (1 + T * (midEnergy m M X - ω) ^ 2) / √T + 1 / √T := by ring
    rw [eA, h3]; linarith
  -- The bound and the errors.
  have hbA : b = 1 ∨ b ^ 8 * A ≤ 1 := by
    rcases capLevel_spec hn1 X s with h0 | h0
    · left; rw [hb, h0, pow_zero]
    · exact Or.inr h0
  have c1 := cap_seen (κ := ε) (Δ := 0) hbA hS hA1 hε le_rfl hD0 (by
    have := le_max_right (midEnergy m M X) 0
    have h3 : 0 < 1 / √T := by positivity
    rw [eA]; linarith)
  have c2 := cap_seen (κ := ε) hbA hS hA1 hε hΔ0 hω0 s3
  have c3 := cap_noise hb1 hbA hS hA1 hN
  have g3 : b ^ 4 * sqDist s (lowSlope M f) ≤
      2 * ε * (3 + T * (midEnergy m M X - ω) ^ 2) + 2 * (1 + 1 / ε) * (2 * e + 4 * N + 5 * R) +
        2 * ((1 + √T) * N) := by
    have h1 := mul_le_mul_of_nonneg_left d2 (by positivity : 0 ≤ b ^ 4)
    have h2 := mul_le_mul_of_nonneg_left s1 hε.le
    have h3 := mul_le_mul_of_nonneg_left (show D₀ + ω ≤ 2 * e + 4 * N + 5 * R by linarith)
      (by positivity : 0 ≤ 1 + 1 / ε)
    calc _ ≤ 2 * (b ^ 4 * D₀) + 2 * (b ^ 4 * N) + 2 * (b ^ 4 * ω) := by linarith
      _ ≤ _ := by linarith
  -- The competitor.
  have hLc := histLoss_nonneg f X Q₀
  obtain ⟨Q, hQB, hQ, hQL⟩ : ∃ Q, 𝒜 Q ∧ Short w Q ∧ T ^ 2 * histLoss f X Q ≤
      T ^ 2 * u + κ * (T ^ 4 * histLoss f X Q₀ ^ 2) + A / (κ * (1 / (2 ^ T₀) ^ 8)) := by
    by_cases hj : ((2:ℝ) ^ T₀) ^ 8 * A ≤ 1
    · refine ⟨P, hPA, hP.mono ?_, ?_⟩
      · have h2 : (2:ℝ) ^ T₀ ≤ b := pow_le_pow_right₀ (by norm_num) (capLevel_ge hn1 hj)
        refine le_trans ?_ hw1
        gcongr
      · have h1 := mul_le_mul_of_nonneg_left hP' (by positivity : 0 ≤ T ^ 2)
        have h2 : 0 ≤ κ * (T ^ 4 * histLoss f X Q₀ ^ 2) := by positivity
        have h3 : 0 ≤ A / (κ * (1 / (2 ^ T₀) ^ 8)) := by positivity
        linarith
    · refine ⟨Q₀, hQA, hQ₀, ?_⟩
      · have h1 : 1 / κ ≤ A / (κ * (1 / (2 ^ T₀) ^ 8)) := by
          have : A / (κ * (1 / ((2:ℝ) ^ T₀) ^ 8)) = 1 / κ * ((2 ^ T₀) ^ 8 * A) := by field_simp
          rw [this]
          exact le_mul_of_one_le_right (by positivity) (not_le.mp hj).le
        have h2 : 0 ≤ T ^ 2 * u := by positivity
        set l := histLoss f X Q₀
        have h3 : T ^ 2 * l ≤ κ * (T ^ 4 * l ^ 2) + 1 / κ := by
          have k1 : 0 ≤ 1 / κ * (κ * (T ^ 2 * l) - 1) ^ 2 + T ^ 2 * l := by positivity
          have k2 : 1 / κ * (κ * (T ^ 2 * l) - 1) ^ 2 + T ^ 2 * l =
              κ * (T ^ 4 * l ^ 2) + 1 / κ - T ^ 2 * l := by field_simp; ring
          linarith
        linarith
  have hw0 : 0 ≤ dataWidth a X s := by rw [ew]; positivity
  have k := slope_compare_low h (by omega) hX hs hD (hw.memLp X) hw0 (hB.1.mono hw2)
    (hQ.mono hw2) (hB.2 Q hQB hQ) M hκ
  rw [ew] at k
  have k' := excess_bound (t := τ) (θ := δ / (a * b) ^ 4) (q := sqDist s (lowSlope M f)) hT
    (by positivity : 0 < a * b)
    (by positivity) hJ (hw.V_nonneg X) (hw.sq_le X) le_rfl (sqDist_nonneg _ _)
  exact env_arith hT hκ hδ (by positivity) (by linarith) (k.trans (by linarith)) hQL
    (by rw [mul_pow, mul_assoc]; gcongr) s4 hv

/-! ### Means -/

private theorem env_linear (g T κ δ ε c J R r t u y e N d v : ℝ) :
    capEnv g T κ δ ε c J R r t u y e N d v = capEnv g T κ δ ε c J R r t 0 0 0 0 0 0 +
      ((1 + κ) * T ^ 2 * u + (1 + κ) * κ * y +
        2 * ((1 + κ) / (κ * c) + 4 * g * (1 + 1 / ε) / δ) * e +
        (4 * ((1 + κ) / (κ * c) + 4 * g * (1 + 1 / ε) / δ) + 4 * g / δ * (1 + √T)) * N +
        ((1 + κ) / (κ * c) / √T + 4 * g * ε / δ) * d + 8 * δ * v) := by
  unfold capEnv; ring

private theorem env_mean {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    {u y e N d v : (Fin n → ℝ) → ℝ} (i1 : Integrable u μ) (i2 : Integrable y μ)
    (i3 : Integrable e μ) (i4 : Integrable N μ) (i5 : Integrable d μ) (i6 : Integrable v μ)
    (g T κ δ ε c J R r t : ℝ) :
    Integrable (fun X => capEnv g T κ δ ε c J R r t (u X) (y X) (e X) (N X) (d X) (v X)) μ ∧
      ∫ X, capEnv g T κ δ ε c J R r t (u X) (y X) (e X) (N X) (d X) (v X) ∂μ =
        capEnv g T κ δ ε c J R r t (∫ X, u X ∂μ) (∫ X, y X ∂μ) (∫ X, e X ∂μ) (∫ X, N X ∂μ)
          (∫ X, d X ∂μ) (∫ X, v X ∂μ) := by
  simp_rw [env_linear g T κ δ ε c J R r t (u _), env_linear g T κ δ ε c J R r t (∫ X, u X ∂μ)]
  set a1 := (1 + κ) * T ^ 2
  set a2 := (1 + κ) * κ
  set a3 := 2 * ((1 + κ) / (κ * c) + 4 * g * (1 + 1 / ε) / δ)
  set a4 := 4 * ((1 + κ) / (κ * c) + 4 * g * (1 + 1 / ε) / δ) + 4 * g / δ * (1 + √T)
  set a5 := (1 + κ) / (κ * c) / √T + 4 * g * ε / δ
  have j1 : Integrable (fun X => a1 * u X) μ := i1.const_mul _
  have j2 : Integrable (fun X => a2 * y X) μ := i2.const_mul _
  have j3 : Integrable (fun X => a3 * e X) μ := i3.const_mul _
  have j4 : Integrable (fun X => a4 * N X) μ := i4.const_mul _
  have j5 : Integrable (fun X => a5 * d X) μ := i5.const_mul _
  have j6 : Integrable (fun X => 8 * δ * v X) μ := i6.const_mul _
  have l2 : Integrable (fun X => a1 * u X + a2 * y X) μ := j1.add j2
  have l3 : Integrable (fun X => a1 * u X + a2 * y X + a3 * e X) μ := l2.add j3
  have l4 : Integrable (fun X => a1 * u X + a2 * y X + a3 * e X + a4 * N X) μ := l3.add j4
  have l5 : Integrable (fun X => a1 * u X + a2 * y X + a3 * e X + a4 * N X + a5 * d X) μ := l4.add j5
  have l6 : Integrable (fun X => a1 * u X + a2 * y X + a3 * e X + a4 * N X + a5 * d X +
    8 * δ * v X) μ := l5.add j6
  refine ⟨(integrable_const _).add l6, ?_⟩
  rw [integral_add (integrable_const _) l6, integral_add l5 j6, integral_add l4 j5,
    integral_add l3 j4, integral_add l2 j3, integral_add j1 j2]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul]

theorem lowFreq_sq (n : ℕ) : (lowFreq n : ℝ) ^ 2 ≤ cbrt n := by
  have h1 : lowFreq n ^ 2 ≤ ⌊cbrt n⌋₊ := Nat.sqrt_le' _
  calc (lowFreq n : ℝ) ^ 2 ≤ ⌊cbrt n⌋₊ := by exact_mod_cast h1
    _ ≤ _ := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)

theorem lowFreq_tendsto : Tendsto lowFreq atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => ⌊cbrt n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp FrequencyRule.cbrt_tendsto
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [h1.eventually_ge_atTop (k * k)] with n hn
  exact Nat.le_sqrt.mpr hn

/-- The noise of the pilot slope is of order n^{-1/3}. -/
theorem lowNoise (h : H1Density f) (hn : 1 ≤ n) :
    Integrable (slopeNoise (n := n) (lowFreq n) f) (sampleLaw f n) ∧
      ∫ X, slopeNoise (lowFreq n) f X ∂sampleLaw f n ≤ 20 / cbrt n := by
  obtain ⟨h1, h2⟩ := noise_mean h (by omega : 0 < n) (lowFreq n)
  refine ⟨h1, h2.trans ?_⟩
  have hT := cbrt_ge_one hn
  have h3 := lowFreq_sq n
  have h4 : (lowFreq n : ℝ) ≤ (lowFreq n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by norm_num) _
  have h5 : (lowFreq n : ℝ) ^ 3 ≤ cbrt n ^ 2 := by
    calc _ = (lowFreq n : ℝ) * (lowFreq n : ℝ) ^ 2 := by ring
      _ ≤ cbrt n * cbrt n := mul_le_mul (h4.trans h3) h3 (by positivity) (by linarith)
      _ = _ := by ring
  rw [cbrt_cube n]
  calc _ ≤ 20 * cbrt n ^ 2 / cbrt n ^ 3 := by gcongr
    _ = _ := by field_simp

/-- `window_family` for the lengths a 2^j n^{-1/3}. -/
theorem window_family_mul (h : H1Density f) {a : ℝ} (ha : 1 ≤ a) : ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ J : ℕ, a * (2:ℝ) ^ J ≤ cbrt n →
      ∃ (V : ℕ → (Fin n → ℝ) → ℝ) (D : ℕ → (Fin n → ℝ) → ℝ → ℝ),
        ∀ j ≤ J, WindowBound f (a * 2 ^ j * (1 / cbrt n)) C (V j) (D j) := by
  obtain ⟨C, hC, H⟩ := exists_window h
  refine ⟨C, hC, fun n hn J hJ => ?_⟩
  have hT1 := cbrt_ge_one (by omega : 1 ≤ n)
  have hT := zero_lt_one.trans_le hT1
  have ha0 := zero_lt_one.trans_le ha
  have hex (j : ℕ) : ∃ (V : (Fin n → ℝ) → ℝ) (D : (Fin n → ℝ) → ℝ → ℝ),
      j ≤ J → WindowBound f (a * 2 ^ j * (1 / cbrt n)) C V D := by
    by_cases hj : j ≤ J
    · obtain ⟨V, D, hVD⟩ := H n hn (a * 2 ^ j * (1 / cbrt n)) (by
        rw [cbrt_cube n]
        have h1 : 1 / cbrt n ^ 3 ≤ 1 / cbrt n :=
          one_div_le_one_div_of_le hT (le_self_pow₀ hT1 (by norm_num))
        exact h1.trans (le_mul_of_one_le_left (by positivity)
          (one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ one_le_two)))) (by
        rw [mul_one_div, div_le_one hT]
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hj) ha0.le).trans hJ)
      exact ⟨V, D, fun _ => hVD⟩
    · exact ⟨fun _ => 0, fun _ _ => 0, fun h => (hj h).elim⟩
  choose V D hVD using hex
  exact ⟨V, D, hVD⟩

/-- **One random variable bounds the loss of all fits**, and its scaled mean is at most ℓ + η, for
any family of partitions that reaches the limit ℓ with short bins. -/
theorem fits_to {𝒜 : ℕ → Bins → Prop} {ℓ : ℝ} {vn : ℕ → ℝ} (hA : RichTo f ℓ vn 𝒜) {a : ℝ}
    (ha : 1 ≤ a) {Wd : ∀ n : ℕ, (Fin n → ℝ) → (ℝ → ℝ) → ℝ} (hWd : WidthOk a vn Wd) (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 unitVol)
    {E : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (he : ∀ᶠ n in atTop, ∀ X, sqDist (s n X) (deriv f) ≤ E n X)
    (hi : ∀ᶠ n in atTop, Integrable (E n) (sampleLaw f n))
    (hl : Tendsto (fun n => ∫ X, E n X ∂sampleLaw f n) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ U : ∀ n : ℕ, (Fin n → ℝ) → ℝ,
      (∀ᶠ n in atTop, Integrable (U n) (sampleLaw f n)) ∧
      (∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw f n ≤ ℓ + η) ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ B : Bins,
        FitOn (𝒜 n) X (Wd n X (s n X)) (s n X) (τ n) B → histLoss f X B ≤ U n X := by
  have hp := sampleLaw_prob h
  obtain ⟨T₀, hT₀, Ua, a0, ai, al, ab⟩ := hA.near (η / 8) (by positivity)
  have ha0 : 0 < a := by linarith
  obtain ⟨C, hC, hW⟩ := window_family_mul h ha
  obtain ⟨C₂, hC₂, Q₀, hY⟩ := hA.cheap
  obtain ⟨C₅, hC₅, hE⟩ := midEnergy_error h
  set J := ∫ x in (0:ℝ)..1, deriv f x ^ 2
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  let δ := η / (64 * (2 * C + 1 + 2 * J))
  have hδ : 0 < δ := by positivity
  have hδ' : 8 * δ * (2 * C + 1 + 2 * J) = η / 8 := by simp only [δ]; field_simp; ring
  let ε := η * δ / (32 * a ^ 4 * (3 + C₅))
  have hε : 0 < ε := by positivity
  have hε' : 4 * a ^ 4 * ε / δ * (3 + C₅) = η / 8 := by simp only [ε]; field_simp; ring
  obtain ⟨κ, hκ, hκ1, hκ'⟩ : ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      (1 + κ) * (ℓ + η / 8 + κ * C₂) + 3 * η / 8 ≤ (1 - κ) * (ℓ + η) := by
    have h1 : ContinuousAt (fun κ : ℝ => (1 - κ) * (ℓ + η) -
        ((1 + κ) * (ℓ + η / 8 + κ * C₂) + 3 * η / 8)) 0 := by fun_prop
    have h2 : ∀ᶠ κ : ℝ in 𝓝 0, 0 < (1 - κ) * (ℓ + η) -
        ((1 + κ) * (ℓ + η / 8 + κ * C₂) + 3 * η / 8) :=
      h1.eventually (lt_mem_nhds (by norm_num; linarith))
    have h3 : ∀ᶠ κ : ℝ in 𝓝[>] 0, κ ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT (zero_lt_one' ℝ)
    obtain ⟨κ, k1, k3⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and h3).exists
    exact ⟨κ, k3.1, k3.2, by linarith⟩
  let c : ℝ := 1 / (2 ^ T₀) ^ 8
  have hc : 0 < c := by positivity
  let q := (1 + κ) / (κ * c)
  let K := 4 * a ^ 4 * (1 + 1 / ε) / δ
  let jm (n : ℕ) := Nat.log 2 ⌊cbrt n / a⌋₊
  have hjm {n : ℕ} (hn : a ^ 2 ≤ cbrt n) : a * (2:ℝ) ^ jm n ≤ cbrt n := by
    have hT : 1 ≤ cbrt n / a := by rw [le_div_iff₀ ha0]; nlinarith
    have h1 : 2 ^ jm n ≤ ⌊cbrt n / a⌋₊ := Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hT).ne'
    have h2 : (2:ℝ) ^ jm n ≤ cbrt n / a := by
      calc (2:ℝ) ^ jm n ≤ ⌊cbrt n / a⌋₊ := by exact_mod_cast h1
        _ ≤ _ := Nat.floor_le (by linarith)
    rw [le_div_iff₀ ha0] at h2; linarith
  have hV (n : ℕ) : ∃ (V : ℕ → (Fin n → ℝ) → ℝ) (D : ℕ → (Fin n → ℝ) → ℝ → ℝ),
      2 ≤ n ∧ a ^ 2 ≤ cbrt n → ∀ j ≤ jm n,
        WindowBound f (a * 2 ^ j * (1 / cbrt n)) C (V j) (D j) := by
    by_cases hn : 2 ≤ n ∧ a ^ 2 ≤ cbrt n
    · obtain ⟨V, D, hVD⟩ := hW n hn.1 (jm n) (hjm hn.2)
      exact ⟨V, D, fun _ => hVD⟩
    · exact ⟨fun _ _ => 0, fun _ _ _ => 0, fun h' => (hn h').elim⟩
  choose V D hVD using hV
  let y (n : ℕ) (X : Fin n → ℝ) := cbrt n ^ 4 * histLoss f X (Q₀ n) ^ 2
  let d (n : ℕ) (X : Fin n → ℝ) := cbrt n *
    (midEnergy (lowFreq n) ⌊cbrt n⌋₊ X - midTrue (lowFreq n) ⌊cbrt n⌋₊ f) ^ 2
  let v (n : ℕ) (X : Fin n → ℝ) :=
    ∑ j ∈ Finset.range (jm n + 1), cbrt n ^ 8 / (a * (2:ℝ) ^ j) ^ 5 * V n j X ^ 2
  let R (n : ℕ) := sqDist (lowSlope (lowFreq n) f) (deriv f)
  let r (n : ℕ) := sqDist (lowPart ⌊cbrt n⌋₊ f) f
  let W (n : ℕ) (X : Fin n → ℝ) := capEnv (a ^ 4) (cbrt n) κ δ ε c J (R n) (r n) (τ n) (Ua n X) (y n X)
    (E n X) (slopeNoise (lowFreq n) f X) (d n X) (v n X)
  -- The means.
  have my : ∀ᶠ n in atTop, Integrable (y n) (sampleLaw f n) ∧
      ∫ X, y n X ∂sampleLaw f n ≤ C₂ := by
    filter_upwards [hY, eventually_ge_atTop 1] with n hYn hn
    have hT := cbrt_ge_one hn
    obtain ⟨-, -, k1, k2⟩ := hYn
    refine ⟨k1.const_mul _, ?_⟩
    simp only [y]
    rw [integral_const_mul]
    calc _ ≤ cbrt n ^ 4 * (C₂ / cbrt n ^ 4) := by gcongr
      _ = C₂ := by field_simp
  have md {n : ℕ} (hn : 2 ≤ n) : Integrable (d n) (sampleLaw f n) ∧
      ∫ X, d n X ∂sampleLaw f n ≤ C₅ := by
    have hT := cbrt_ge_one (by omega : 1 ≤ n)
    obtain ⟨k1, k2⟩ := hE n hn (lowFreq n) ⌊cbrt n⌋₊ (Nat.floor_le (by linarith))
    refine ⟨k1.const_mul _, ?_⟩
    simp only [d]
    rw [integral_const_mul]
    calc _ ≤ cbrt n * (C₅ / cbrt n) := by gcongr
      _ = C₅ := by field_simp
  have mv {n : ℕ} (hn : 2 ≤ n ∧ a ^ 2 ≤ cbrt n) : Integrable (v n) (sampleLaw f n) ∧
      ∫ X, v n X ∂sampleLaw f n ≤ 2 * C := by
    have hT := cbrt_ge_one (by omega : 1 ≤ n)
    have k1 (j : ℕ) (hj : j ∈ Finset.range (jm n + 1)) : Integrable (fun X : Fin n → ℝ =>
        cbrt n ^ 8 / (a * (2:ℝ) ^ j) ^ 5 * V n j X ^ 2) (sampleLaw f n) :=
      (hVD n hn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).int.const_mul _
    refine ⟨integrable_finsetSum _ k1, ?_⟩
    simp only [v]
    rw [integral_finsetSum _ k1]
    have k2 (j : ℕ) (hj : j ∈ Finset.range (jm n + 1)) : ∫ X : Fin n → ℝ,
        cbrt n ^ 8 / (a * (2:ℝ) ^ j) ^ 5 * V n j X ^ 2 ∂sampleLaw f n ≤ C * (1 / 2) ^ j := by
      have k3 := (hVD n hn j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mean
      rw [integral_const_mul]
      have k4 : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      have k6 : (2:ℝ) ^ j ≤ a * 2 ^ j := le_mul_of_one_le_left (by positivity) ha
      have k5 : (a * 2 ^ j * (1 / cbrt n) / (n:ℝ)) = a * 2 ^ j / cbrt n ^ 4 := by
        have : (n:ℝ) = cbrt n ^ 3 := cbrt_cube n
        rw [this]; field_simp
      rw [k5] at k3
      calc _ ≤ cbrt n ^ 8 / (a * (2:ℝ) ^ j) ^ 5 * (C * (a * 2 ^ j / cbrt n ^ 4) ^ 2) := by gcongr
        _ = C * (1 / (a * (2:ℝ) ^ j) ^ 3) := by field_simp
        _ ≤ C * (1 / 2 ^ j) := by
          gcongr; exact k6.trans (le_self_pow₀ (k4.trans k6) (by norm_num))
        _ = _ := by rw [one_div_pow]
    refine (Finset.sum_le_sum k2).trans ?_
    rw [← Finset.mul_sum]
    nlinarith [sum_geometric_two_le (jm n + 1)]
  -- The terms that vanish.
  have hS : Tendsto (fun n : ℕ => 1 / √(cbrt n)) atTop (𝓝 0) := by
    simp_rw [one_div]
    exact (Real.tendsto_sqrt_atTop.comp FrequencyRule.cbrt_tendsto).inv_tendsto_atTop
  have hN0 (n : ℕ) : 0 ≤ ∫ X, slopeNoise (n := n) (lowFreq n) f X ∂sampleLaw f n :=
    integral_nonneg fun X => slopeNoise_nonneg _ _ _
  have hNS : Tendsto (fun n : ℕ => (1 + √(cbrt n)) *
      ∫ X, slopeNoise (n := n) (lowFreq n) f X ∂sampleLaw f n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (by positivity) (hN0 n)) ?_
      (by simpa only [mul_zero] using hS.const_mul 40)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hT := cbrt_ge_one hn
    have hs1 : 1 ≤ √(cbrt n) := Real.one_le_sqrt.mpr hT
    have hs2 : √(cbrt n) ^ 2 = cbrt n := Real.sq_sqrt (by linarith)
    calc _ ≤ (√(cbrt n) + √(cbrt n)) * (20 / √(cbrt n) ^ 2) := by
          rw [hs2]
          exact mul_le_mul (by linarith) (lowNoise h hn).2 (hN0 n) (by positivity)
      _ = 40 * (1 / √(cbrt n)) := by field_simp; ring
  have hN : Tendsto (fun n : ℕ => ∫ X, slopeNoise (n := n) (lowFreq n) f X ∂sampleLaw f n) atTop
      (𝓝 0) :=
    squeeze_zero hN0 (fun n => le_mul_of_one_le_left (hN0 n)
      (by linarith [Real.sqrt_nonneg (cbrt n)])) hNS
  have hR : Tendsto R atTop (𝓝 0) := (lowSlope_tendsto h).comp lowFreq_tendsto
  have hr : Tendsto (fun n => cbrt n ^ 2 * r n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ⌊cbrt n⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp FrequencyRule.cbrt_tendsto
    refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (sq_nonneg _)
      (sqDist_nonneg _ _)) ?_ (by simpa using ((bias_small h).comp h1).const_mul 4)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hT := cbrt_ge_one hn
    have h2 : (1:ℝ) ≤ ⌊cbrt n⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hT
    have h3 : cbrt n ≤ 2 * ⌊cbrt n⌋₊ := by linarith [Nat.lt_floor_add_one (cbrt n)]
    have h4 : cbrt n ^ 2 ≤ 4 * (⌊cbrt n⌋₊:ℝ) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h4 (sqDist_nonneg (lowPart ⌊cbrt n⌋₊ f) f)
    simp only [r]; linarith
  let o (n : ℕ) : ℝ := (q + K) * (2 * (∫ X, E n X ∂sampleLaw f n) +
      4 * (∫ X, slopeNoise (n := n) (lowFreq n) f X ∂sampleLaw f n) + 5 * R n) +
    q * (2 + C₅) * (1 / √(cbrt n)) + (n:ℝ)^(2/3:ℝ) * τ n + 2 / κ * (cbrt n ^ 2 * r n) +
    4 * a ^ 4 / δ * ((1 + √(cbrt n)) * ∫ X, slopeNoise (n := n) (lowFreq n) f X ∂sampleLaw f n)
  have ho : Tendsto o atTop (𝓝 0) := by
    have := (((((((hl.const_mul 2).add (hN.const_mul 4)).add (hR.const_mul 5)).const_mul
      (q + K)).add (hS.const_mul (q * (2 + C₅)))).add hτ).add (hr.const_mul (2 / κ))).add
      (hNS.const_mul (4 * a ^ 4 / δ))
    simp only [mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    simp only [o]
  have mean : ∀ᶠ n in atTop, Integrable (W n) (sampleLaw f n) ∧
      ∫ X, W n X ∂sampleLaw f n ≤ (1 - κ) * (ℓ + η) := by
    filter_upwards [eventually_ge_atTop 2, FrequencyRule.cbrt_tendsto.eventually_ge_atTop (a ^ 2),
      hi, al, ho.eventually (gt_mem_nhds
      (by positivity : 0 < η / 8)), my, ai] with n hn haT hE hU hon hy ha1
    obtain ⟨y1, y2⟩ := hy
    obtain ⟨d1, d2⟩ := md hn
    obtain ⟨v1, v2⟩ := mv ⟨hn, haT⟩
    have hT := cbrt_ge_one (by omega : 1 ≤ n)
    obtain ⟨w1, w2⟩ := env_mean ha1 y1 hE (lowNoise h (by omega)).1 d1 v1
      (a ^ 4) (cbrt n) κ δ ε c J (R n) (r n) (τ n)
    refine ⟨w1, ?_⟩
    simp only [W]
    rw [w2]
    rw [cbrt_sq] at hU
    simp only [o] at hon
    rw [cbrt_sq] at hon
    have q0 : 0 < q := by positivity
    have k1 : (1 + κ) * (cbrt n ^ 2 * (∫ X, Ua n X ∂sampleLaw f n) +
        κ * ∫ X, y n X ∂sampleLaw f n) ≤ (1 + κ) * (ℓ + η / 8 + κ * C₂) := by gcongr
    have k2 : q * ((2 + ∫ X, d n X ∂sampleLaw f n) / √(cbrt n)) ≤
        q * (2 + C₅) * (1 / √(cbrt n)) := by
      calc _ ≤ q * ((2 + C₅) / √(cbrt n)) := by gcongr
        _ = _ := by ring
    have k3 : 8 * δ * ((∫ X, v n X ∂sampleLaw f n) + 1 + 2 * J) ≤ η / 8 := by
      rw [← hδ']; gcongr
    have k4 : 4 * a ^ 4 * ε / δ * (3 + ∫ X, d n X ∂sampleLaw f n) ≤ η / 8 := by
      rw [← hε']; gcongr
    unfold capEnv
    simp only [q, K] at *
    linarith
  refine ⟨fun n X => (cbrt n ^ 2)⁻¹ * ((1 - κ)⁻¹ * W n X), ?_, ?_, ?_⟩
  · exact mean.mono fun n hn => (hn.1.const_mul _).const_mul _
  · filter_upwards [mean, eventually_ge_atTop 1] with n hn h1
    have hT := cbrt_ge_one h1
    have hκ2 : 0 < 1 - κ := by linarith
    rw [cbrt_sq, integral_const_mul, integral_const_mul, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul, inv_mul_le_iff₀ hκ2]
    exact hn.2
  filter_upwards [eventually_ge_atTop 2, FrequencyRule.cbrt_tendsto.eventually_ge_atTop (a ^ 2),
    he, hY, ab, hWd] with n hn haT hEn hYn hab hwn
  have hreg := h.dens.reg n
  rw [h.law_ext] at hreg
  have hnear : ∀ᵐ X ∂sampleLaw f n, ∀ j : Fin (jm n + 1),
      ErrBound f X (a * 2 ^ (j:ℕ) * (1 / cbrt n)) (D n j X) :=
    ae_all_iff.mpr fun j => (hVD n ⟨hn, haT⟩ j (Nat.lt_succ_iff.mp j.2)).near
  filter_upwards [hnear, hreg] with X hX hr B hB
  have hT := cbrt_ge_one (by omega : 1 ≤ n)
  have hj : capLevel X (s n X) < jm n + 1 := Nat.lt_succ_iff.mpr (capLevel_le_div (by omega) ha haT X _)
  obtain ⟨P, b0, b1, b2⟩ := hab X
  obtain ⟨w1, w2, w3⟩ := hwn X (s n X)
  have k := cap_sample ha h hn (fun i => Ioo_subset_Ico_self (hr.mem i)) (hs n X)
    (hVD n ⟨hn, haT⟩ _ (Nat.lt_succ_iff.mp hj)) (hX ⟨_, hj⟩) hκ hδ hε (hEn X) b0 b1 b2 (a0 n X)
    (v := v n X) (Finset.single_le_sum (f := fun j => cbrt n ^ 8 / (a * (2:ℝ) ^ j) ^ 5 * V n j X ^ 2)
      (fun j _ => by positivity) (Finset.mem_range.mpr hj)) w1 w3 hYn.1 (hYn.2.1.mono w2) hB
  have hκ2 : 0 < 1 - κ := by linarith
  have hT2 : 0 < cbrt n ^ 2 := by positivity
  rw [le_inv_mul_iff₀ hT2, le_inv_mul_iff₀ hκ2]
  exact k

theorem data_cap_fits_on {𝒜 : ℕ → Bins → Prop} (hA : Rich f 𝒜) {a : ℝ} (ha : 1 ≤ a)
    (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 unitVol)
    {E : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (he : ∀ᶠ n in atTop, ∀ X, sqDist (s n X) (deriv f) ≤ E n X)
    (hi : ∀ᶠ n in atTop, Integrable (E n) (sampleLaw f n))
    (hl : Tendsto (fun n => ∫ X, E n X ∂sampleLaw f n) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ U : ∀ n : ℕ, (Fin n → ℝ) → ℝ,
      (∀ᶠ n in atTop, Integrable (U n) (sampleLaw f n)) ∧
      (∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw f n ≤ limitRisk f + η) ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ B : Bins,
        FitOn (𝒜 n) X (dataWidth a X (s n X)) (s n X) (τ n) B → histLoss f X B ≤ U n X :=
  fits_to hA.to ha (dataWidth_ok ha) h hs he hi hl hτ hη

theorem data_cap_fits {a : ℝ} (ha : 1 ≤ a) (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 unitVol)
    {E : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (he : ∀ᶠ n in atTop, ∀ X, sqDist (s n X) (deriv f) ≤ E n X)
    (hi : ∀ᶠ n in atTop, Integrable (E n) (sampleLaw f n))
    (hl : Tendsto (fun n => ∫ X, E n X ∂sampleLaw f n) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∃ U : ∀ n : ℕ, (Fin n → ℝ) → ℝ,
      (∀ᶠ n in atTop, Integrable (U n) (sampleLaw f n)) ∧
      (∀ᶠ n : ℕ in atTop, (n:ℝ)^(2/3:ℝ) * ∫ X, U n X ∂sampleLaw f n ≤ limitRisk f + η) ∧
      ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, ∀ B : Bins,
        SlopeFit X (dataWidth a X (s n X)) (s n X) (τ n) B → histLoss f X B ≤ U n X := by
  obtain ⟨U, u1, u2, u3⟩ := data_cap_fits_on (Rich.free h) ha h hs he hi hl hτ hη
  exact ⟨U, u1, u2, u3.mono fun n hn => hn.mono fun X hX B hB => hX B (hB.fitOn _)⟩

/-- **The oracle's constant from the data alone.** Let the slope s n X be computed from the sample,
with mean squared error tending to zero at any rate. Bound the bins by `dataWidth` with any constant
a ≥ 1 and minimize the
criterion. The scaled risk tends to the limit of the oracle risk, for every density in H¹[0,1]. -/
theorem data_cap {a : ℝ} (ha : 1 ≤ a) (h : H1Density f) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ n X, MemLp (s n X) 2 unitVol)
    {E : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (he : ∀ᶠ n in atTop, ∀ X, sqDist (s n X) (deriv f) ≤ E n X)
    (hi : ∀ᶠ n in atTop, Integrable (E n) (sampleLaw f n))
    (hl : Tendsto (fun n => ∫ X, E n X ∂sampleLaw f n) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hm : ∀ n, Measurable fun X => histLoss f X (B n X))
    (hB : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n,
      SlopeFit X (dataWidth a X (s n X)) (s n X) (τ n) (B n X)) :
    (∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
        (𝓝 (limitRisk f)) := by
  obtain ⟨C, -, hC⟩ := oracle_risk h
  have key {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop,
      Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) ∧
        |(n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n - limitRisk f| ≤ η := by
    obtain ⟨U, u1, u2, u3⟩ := data_cap_fits ha h hs he hi hl hτ hη
    filter_upwards [u1, u2, u3, hB, oracle_lower h hη, eventually_ge_atTop 1]
      with n h1 h2 h3 h4 h5 hn
    have h6 : ∀ᵐ X ∂sampleLaw f n, histLoss f X (B n X) ≤ U n X := by
      filter_upwards [h3, h4] with X hX hF using hX _ hF
    have hint : Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n) :=
      h1.mono' (hm n).aestronglyMeasurable (h6.mono fun X hX => by
        rwa [Real.norm_eq_abs, abs_of_nonneg (histLoss_nonneg _ _ _)])
    refine ⟨hint, abs_le.mpr ⟨?_, ?_⟩⟩
    · have := mul_le_mul_of_nonneg_left (integral_mono_ae (hC n hn).1 hint
        (h4.mono fun X hX => oracleLoss_le f X hX.1.1)) (by positivity : (0:ℝ) ≤ (n:ℝ)^(2/3:ℝ))
      change limitRisk f - η ≤ _ at h5
      linarith
    · have := mul_le_mul_of_nonneg_left (integral_mono_ae hint h1 h6)
        (by positivity : (0:ℝ) ≤ (n:ℝ)^(2/3:ℝ))
      linarith
  refine ⟨(key one_pos).mono fun n hn => hn.1, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (key (half_pos hε))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact (hN n hn).2.trans_lt (half_lt_self hε)

/-- The rule with the slope of a least squares linear spline. -/
theorem spline_data_cap {a : ℝ} (ha : 1 ≤ a) (h : H1Density f) {J : ℕ → ℕ} (hJ : Tendsto J atTop atTop)
    (hJn : Tendsto (fun n : ℕ => (J n:ℝ) ^ 3 / n) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hm : ∀ n, Measurable fun X => histLoss f X (B n X))
    (hB : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n,
      SlopeFit X (dataWidth a X (splineSlope (J n) X)) (splineSlope (J n) X) (τ n) (B n X)) :
    (∀ᶠ n : ℕ in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n) atTop
        (𝓝 (limitRisk f)) := by
  obtain ⟨E, e1, e2, e3⟩ := spline_slope h hJ hJn
  exact data_cap ha h (s := fun n X => splineSlope (J n) X) (fun n X => splineSlope_memLp (J n) X)
    e1 e2 e3 hτ hm hB

end OracleCount.SlopeRule
