import StringSlope

/-! Audit of the slope of the taut string. Run with `lake env lean oracle/lean/StringSlopeCheck.lean`. -/

open MeasureTheory Set Filter
open OracleCount OracleCount.GeneralPilot OracleCount.StringSlope
open scoped Topology

#print axioms run_count
#print axioms run_rare
#print axioms runs_event
#print axioms gridErr_event
#print axioms GridErr.gapErr
#print axioms maxFn_sq
#print axioms stretch_run
#print axioms noise_window
#print axioms sign_bound
#print axioms point_bound
#print axioms nice_small
#print axioms string_slope_consistent
#print axioms taut_slope_consistent
#print axioms string_sharp
#print axioms window_ok
#print axioms exists_measurable_slope
#print axioms adaptive_string
#print axioms sixth_string
#print axioms string_prob
#print axioms string_program
#print axioms gridExp_ok
#print axioms program_width
#print axioms between_consistent
#print axioms mix_program

/-! The consistency theorem with the definitions written out. -/

noncomputable section
open Classical

/-- S is a taut string of radius ε for X, with knots t 0 < … < t m and slopes w. -/
structure Str {n : ℕ} (X : Fin n → ℝ) (ε : ℝ) (S : ℝ → ℝ) (m : ℕ) (t w : ℕ → ℝ) : Prop where
  pos : 0 < m
  mono : Monotone t
  lt : ∀ i < m, t i < t (i+1)
  ends : t 0 = 0 ∧ t m = 1
  lin : ∀ i < m, ∀ x ∈ Icc (t i) (t (i+1)), S x = S (t i) + w i * (x - t i)
  zero : S 0 = 0
  one : S 1 = 1
  low : ∀ x ∈ Icc (0:ℝ) 1, (∑ i, if X i ≤ x then (1:ℝ) else 0) / n - ε ≤ S x
  high : ∀ x ∈ Icc (0:ℝ) 1, S x ≤ (∑ i, if X i < x then (1:ℝ) else 0) / n + ε
  turn : ∀ i, i+1 < m →
    (w i < w (i+1) ∧ S (t (i+1)) = (∑ l, if X l < t (i+1) then (1:ℝ) else 0) / n + ε) ∨
    (w (i+1) < w i ∧ S (t (i+1)) = (∑ l, if X l ≤ t (i+1) then (1:ℝ) else 0) / n - ε)

/-- First, last, local maximum or local minimum. -/
def Extreme (m : ℕ) (w : ℕ → ℝ) (i : ℕ) : Prop :=
  i = 0 ∨ i+1 = m ∨ ¬ (w (i-1) < w i ↔ w i < w (i+1))

/-- The stretch from the extreme piece a to the next one, b. -/
def Next (m : ℕ) (w : ℕ → ℝ) (a b : ℕ) : Prop :=
  a < b ∧ b < m ∧ Extreme m w a ∧ Extreme m w b ∧ ∀ c, a < c → c < b → ¬ Extreme m w c

/-- Its cuts: the knots inside, and the middles of the extreme pieces or the ends of [0,1]. -/
def edge (m : ℕ) (t : ℕ → ℝ) (a b j : ℕ) : ℝ :=
  if j ≤ a then (if a = 0 then 0 else (t a + t (a+1))/2)
  else if b < j then (if b+1 = m then 1 else (t b + t (b+1))/2) else t j

/-- The least squares slope in [u,v], plus z standard errors in the direction σ, cut at zero. -/
def slopeOn {n : ℕ} (X : Fin n → ℝ) (σ z u v : ℝ) : ℝ :=
  σ * max 0 (σ * (12/(v-u)^3 * ((∑ i, if X i ∈ Icc u v then X i - (u+v)/2 else 0)/n)) +
    z * (√(12 * ((∑ i, if X i ∈ Icc u v then (1:ℝ) else 0)/n)/n)/(v-u)^2))

/-- The value on part j of the stretch (a,b): windows of 2k+1 parts, or all parts. -/
def value {n : ℕ} (X : Fin n → ℝ) (k : ℕ) (z : ℝ) (m : ℕ) (t w : ℕ → ℝ) (a b j : ℕ) : ℝ :=
  let c := max a (min (j-k) (b-2*k))
  slopeOn X (if w a < w (a+1) then 1 else -1) z (edge m t a b c)
    (edge m t a b (min (b+1) (c+2*k+1)))

theorem slopeOn_eq {n : ℕ} (X : Fin n → ℝ) (σ z u v : ℝ) : signed X σ z u v = slopeOn X σ z u v := by
  simp only [signed, fit, se, cnt, slopeOn, indicator_apply]

/-- **Consistency.** ŝ is any function that is `value` on each part of each stretch, and 0 if the
string has one piece. -/
example {f : ℝ → ℝ} (h : H1Density f) {z r : ℝ} (hz : 0 ≤ z) (hr : 0 < r) {k : ℕ → ℕ}
    (hk1 : Tendsto (fun n => (k n : ℝ) / Real.log n) atTop atTop)
    (hk2 : Tendsto (fun n => (k n : ℝ)^2 * √(Real.log n / n)) atTop (𝓝 0))
    {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, ∃ S m t w, Str X (r/√n) S m t w ∧
      (m = 1 → ∀ x ∈ Ico (0:ℝ) 1, s n X x = 0) ∧
      ∀ a b j, Next m w a b → a ≤ j → j ≤ b →
        ∀ x ∈ Ico (edge m t a b j) (edge m t a b (j+1)), s n X x = value X (k n) z m t w a b j)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => (sampleLaw f n).real
      {X | η < ∫ x in (0:ℝ)..1, (s n X x - deriv f x)^2}) atTop (𝓝 0) := by
  -- the string slope of the same string
  let g (n : ℕ) (X : Fin n → ℝ) : ℝ → ℝ :=
    if h : ∃ g, IsStringSlope X (r/√n) (k n) z g ∧ ∀ x ∈ Ico (0:ℝ) 1, s n X x = g x
    then h.choose else 0
  have hg : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, IsStringSlope X (r/√n) (k n) z (g n X) ∧
      ∀ x ∈ Ico (0:ℝ) 1, s n X x = g n X x := by
    filter_upwards [hs, eventually_gt_atTop 0] with n hn hn0
    filter_upwards [hn, SharpCount.sample_regular h n] with X hX hreg
    obtain ⟨S, m, t, w, H, h1, h2⟩ := hX
    have hXm := hreg.1.mem
    have T : TautString.Taut (TautString.upCdf X) (TautString.loCdf X) S (r/√n) m t w :=
      ⟨H.pos, H.mono, H.lt, H.ends.1, H.ends.2, H.lin,
        by rw [H.zero, TautString.upCdf_zero hXm, TautString.loCdf_zero hXm]; simp,
        by rw [H.one, TautString.upCdf_one hXm hn0, TautString.loCdf_one hXm hn0]; simp,
        H.low, H.high, H.turn⟩
    have hex : ∃ g, IsStringSlope X (r/√n) (k n) z g ∧ ∀ x ∈ Ico (0:ℝ) 1, s n X x = g x := by
      refine ⟨_, ⟨S, m, t, w, T, rfl⟩, fun x hx => ?_⟩
      rcases lt_or_ge m 2 with hm | hm
      · rw [stringSlope_one hm]; exact h1 (by have := T.pos; omega) x hx
      · obtain ⟨a, b, j, K, k1, k2, k3⟩ := exists_part T hm hx
        rw [stringSlope_eq T K ⟨k1, k2⟩ k3, slopeOn_eq]
        exact h2 a b j ⟨K.lt, K.lt_m, K.left, K.right, K.inner⟩ k1 k2 x k3
    simp only [g, dite_eq_left hex]
    exact hex.choose_spec
  refine (string_slope_consistent h hz hr hk1 hk2 (hg.mono fun n hn => hn.mono fun X hX => hX.1)
    hη).congr' ?_
  filter_upwards [hg] with n hn
  refine measureReal_congr ?_
  filter_upwards [hn] with X hX
  have e : ∫ x in (0:ℝ)..1, (s n X x - deriv f x)^2 = sqDist (g n X) (deriv f) := by
    rw [sqDist]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (1:ℝ)] with x hx hxI
    rw [uIoc_of_le zero_le_one] at hxI
    rw [hX.2 x ⟨hxI.1.le, lt_of_le_of_ne hxI.2 hx⟩]
  change η < sqDist (g n X) (deriv f) ↔ η < ∫ x in (0:ℝ)..1, (s n X x - deriv f x)^2
  rw [e]

/-- k = n^{1/6}, rounded, is allowed. -/
example : let k := fun n : ℕ => ⌊(n:ℝ)^(1/6:ℝ) + 1/2⌋₊
    Tendsto (fun n => (k n : ℝ) / Real.log n) atTop atTop ∧
    Tendsto (fun n => (k n : ℝ)^2 * √(Real.log n / n)) atTop (𝓝 0) := window_ok

/-- **One rule for all densities**, with r = 1/2, z = 1, k = n^{1/6}, rounded, and tolerance 1/(n+1).
s is the slope of the string, for samples of distinct observations in (0,1) and large n. -/
example {a : ℝ} (ha : 1 ≤ a) : ∃ (s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) (B : ∀ n : ℕ, (Fin n → ℝ) → Bins),
    (∀ᶠ n : ℕ in atTop, ∀ X : Fin n → ℝ, Function.Injective X ∧ (∀ i, X i ∈ Ioo (0:ℝ) 1) →
      IsStringSlope X (1/2/√n) ⌊(n:ℝ)^(1/6:ℝ) + 1/2⌋₊ 1 (s n X)) ∧
    (∀ n, 1 ≤ n → ∀ X : Fin n → ℝ, (∀ i, X i ∈ Ico (0:ℝ) 1) →
      SlopeRule.SlopeFit X (SlopeRule.dataWidth a X (SlopeRule.guard X (s n X)))
        (SlopeRule.guard X (s n X)) (1/((n:ℝ)+1)) (B n X)) ∧
    ∀ f : ℝ → ℝ, H1Density f →
      (∀ n, Measurable fun X => ∫ x in (0:ℝ)..1, (histogram X (B n X) x - f x)^2) ∧
      (∀ᶠ n : ℕ in atTop, Integrable
        (fun X => ∫ x in (0:ℝ)..1, (histogram X (B n X) x - f x)^2) (sampleLaw f n)) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
        ∫ X, (∫ x in (0:ℝ)..1, (histogram X (B n X) x - f x)^2) ∂sampleLaw f n) atTop
        (𝓝 (FrequencyRule.limitRisk f)) := sixth_string ha

/-- **The program** `sim/slope/duel/string_rule.cpp`. s is the slope of a taut string of the sample,
and B minimizes ∫ H² - 2 ∫ (F_n - ∫ H) s over the partitions with ends i/G, G the least power of two
with G ≥ 32 √n, and bins of length at most `dataWidth a X s`, which is a n^{-1/3} for n < 2^48. The
infimum is over all partitions. -/
example {f : ℝ → ℝ} (h : H1Density f) {a : ℝ} (ha : 1 ≤ a) {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      IsStringSlope X (1/2/√n) ⌊(n:ℝ)^(1/6:ℝ) + 1/2⌋₊ 1 (s n X))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      let G := 2 ^ Nat.clog 2 ⌈32 * √(n:ℝ)⌉₊
      let ok (A : Bins) : Prop := FreePartition A ∧ (∀ e ∈ A, OnGrid G e.1 ∧ OnGrid G e.2) ∧
        ∀ e ∈ A, e.2 - e.1 ≤ SlopeRule.dataWidth a X (s n X)
      let K (A : Bins) : ℝ := (∫ x in (0:ℝ)..1, histogram X A x ^ 2) - 2 * ∫ x in (0:ℝ)..1,
        (leftCDF X x - ∫ t in (0:ℝ)..x, histogram X A t) * s n X x
      ok (B n X) ∧ ∀ C, ok C → K (B n X) ≤ K C) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real {X | η < (n:ℝ)^(2/3:ℝ) *
      ((∫ x in (0:ℝ)..1, (histogram X (B n X) x - f x)^2) -
        ⨅ C : {C : Bins // FreePartition C}, ∫ x in (0:ℝ)..1, (histogram X C.1 x - f x)^2)})
      atTop (𝓝 0) := by
  refine string_program h ha gridExp_ok hs (τ := fun _ => 0) (by simp) (hB.mono fun n hn => ?_) hη
  filter_upwards [hn] with X hX
  refine ⟨⟨hX.1.1, hX.1.2.2⟩, fun C hC hC' => ?_⟩
  rw [add_zero]
  exact hX.2 C ⟨hC'.1, hC.knots, hC'.2⟩

/-- **The mean of the two slopes**, as in the program: u is the slope of a taut string and v that of
the cosine series with the number of terms chosen by cross-validation. -/
example {f : ℝ → ℝ} (h : H1Density f) {a : ℝ} (ha : 1 ≤ a) {u : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    {m : ∀ n : ℕ, (Fin n → ℝ) → ℕ}
    (hu : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      IsStringSlope X (1/2/√n) ⌊(n:ℝ)^(1/6:ℝ) + 1/2⌋₊ 1 (u n X))
    (hu0 : ∀ n X, Measurable (u n X))
    (hm : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, m n X ≤ ⌊(n:ℝ)^(1/3:ℝ)⌋₊ ∧
      ∀ j, 1 ≤ j → j ≤ ⌊(n:ℝ)^(1/3:ℝ)⌋₊ → SlopeRule.levelCrit (m n X) X ≤ SlopeRule.levelCrit j X)
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      let s (x : ℝ) : ℝ := (u n X x + SlopeRule.cosSlope (m n X) X x) / 2
      let G := 2 ^ Nat.clog 2 ⌈32 * √(n:ℝ)⌉₊
      let ok (A : Bins) : Prop := FreePartition A ∧ (∀ e ∈ A, OnGrid G e.1 ∧ OnGrid G e.2) ∧
        ∀ e ∈ A, e.2 - e.1 ≤ SlopeRule.dataWidth a X s
      let K (A : Bins) : ℝ := (∫ x in (0:ℝ)..1, histogram X A x ^ 2) - 2 * ∫ x in (0:ℝ)..1,
        (leftCDF X x - ∫ t in (0:ℝ)..x, histogram X A t) * s x
      ok (B n X) ∧ ∀ C, ok C → K (B n X) ≤ K C) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real {X | η < (n:ℝ)^(2/3:ℝ) *
      ((∫ x in (0:ℝ)..1, (histogram X (B n X) x - f x)^2) -
        ⨅ C : {C : Bins // FreePartition C}, ∫ x in (0:ℝ)..1, (histogram X C.1 x - f x)^2)})
      atTop (𝓝 0) := by
  refine mix_program h ha gridExp_ok hu hm
    (s := fun n X x => (u n X x + SlopeRule.cosSlope (m n X) X x) / 2)
    (fun n X => (((hu0 n X).add (SlopeRule.sinePoly_cont _ _).measurable).div_const
      2).aestronglyMeasurable)
    (.of_forall fun n => ae_of_all _ fun X x => ?_) (τ := fun _ => 0) (by simp)
    (hB.mono fun n hn => ?_) hη
  · rw [mem_uIcc]
    rcases le_total (u n X x) (SlopeRule.cosSlope (m n X) X x) with h | h
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  filter_upwards [hn] with X hX
  refine ⟨⟨hX.1.1, hX.1.2.2⟩, fun C hC hC' => ?_⟩
  rw [add_zero]
  exact hX.2 C ⟨hC'.1, hC.knots, hC'.2⟩
end
