import SlopeBudget

/-! Audit of slope fits under a bin budget. Run with
`lake env lean oracle/lean/SlopeBudgetCheck.lean`. -/

open MeasureTheory Set Filter
open OracleCount OracleCount.GeneralPilot OracleCount.StringSlope OracleCount.SlopeBudget
open scoped Topology

#print axioms access
#print axioms reach
#print axioms capped_rich
#print axioms budgetWidth_ok
#print axioms capped_nonempty
#print axioms exists_budgetFit
#print axioms budget_prob
#print axioms budget_limit
#print axioms budget_mean
#print axioms guardBy_consistent
#print axioms budget_guarded
#print axioms string_consistent
#print axioms cosine_consistent
#print axioms mean_consistent
#print axioms string_budget
#print axioms mean_budget
#print axioms string_budget_mean
#print axioms mean_budget_mean
#print axioms crude_loss
#print axioms fit_mean_to
#print axioms string_mean
#print axioms noise_second
#print axioms cosine_mean
#print axioms average_mean
#print axioms budget_free
#print axioms oracle_free
#print axioms gridExp_le
#print axioms slopes_free

/-! The theorems with the definitions written out. -/

noncomputable section
open Classical

/-- ∫(H-f)² for the histogram H of the sample X with bins A. -/
def loss {n : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) (A : Bins) : ℝ :=
  ∫ x in (0:ℝ)..1, (histogram X A x - f x)^2

/-- A is a partition of [0,1) with ends i/G, at most K bins, and bins of length at most w. -/
structure Allowed (G K : ℕ) (w : ℝ) (A : Bins) : Prop where
  proper : ∀ e ∈ A, 0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ 1
  knots : ∀ e ∈ A, (∃ i : ℕ, i ≤ G ∧ e.1 = i/G) ∧ ∃ i : ℕ, i ≤ G ∧ e.2 = i/G
  sep : ∀ e ∈ A, ∀ d ∈ A, e = d ∨ e.2 ≤ d.1 ∨ d.2 ≤ e.1
  covers : ∀ t ∈ Ico (0:ℝ) 1, ∃ e ∈ A, t ∈ Ico e.1 e.2
  card : A.card ≤ K
  short : ∀ e ∈ A, e.2 - e.1 ≤ w

/-- B minimizes ∫ H² - 2 ∫ (F_n - ∫ H) s up to τ over the allowed partitions. The bins have length
at most a 2^j n^{-1/3}, j = `capLevel`, or 2/K if this is larger. -/
def Fits {n : ℕ} (a : ℝ) (G K : ℕ) (X : Fin n → ℝ) (s : ℝ → ℝ) (τ : ℝ) (B : Bins) : Prop :=
  let w := max (a * 2 ^ SlopeRule.capLevel X s * (1 / (n:ℝ)^(1/3:ℝ))) (2 / (K:ℝ))
  let crit (A : Bins) : ℝ := (∫ x in (0:ℝ)..1, histogram X A x ^ 2) - 2 * ∫ x in (0:ℝ)..1,
    (leftCDF X x - ∫ t in (0:ℝ)..x, histogram X A t) * s x
  Allowed G K w B ∧ ∀ C, Allowed G K w C → crit B ≤ crit C + τ

theorem fits_iff {n : ℕ} {a l τ : ℝ} {G : ℕ → ℕ} {X : Fin n → ℝ} {s : ℝ → ℝ} {B : Bins} :
    Fits a (G n) ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊ X s τ B ↔ BudgetFit a l G X s τ B := by
  have e (A : Bins) : Allowed (G n) ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊ (budgetWidth a l n X s) A ↔
      capped l G n A ∧ FrequencyRule.Short (budgetWidth a l n X s) A :=
    ⟨fun h => ⟨⟨⟨h.proper, h.knots, h.sep, h.covers⟩, h.card⟩,
      ⟨h.proper, fun _ _ => ⟨trivial, trivial⟩, h.sep, h.covers⟩, h.short⟩,
     fun h => ⟨h.1.1.proper, h.1.1.knots, h.1.1.sep, h.1.1.covers, h.1.2, h.2.2⟩⟩
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨((e B).mp h1).1, ((e B).mp h1).2, fun C hC hC' => h2 C ((e C).mpr ⟨hC, hC'⟩)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(e B).mpr ⟨h1, h2⟩, fun C hC => h3 C ((e C).mp hC).1 ((e C).mp hC).2⟩

/-- **Any slope that is consistent in probability.** The infimum is over all partitions of [0,1)
with at most l n^{1/3} bins, for the same sample and with knots anywhere. No guard. -/
example {f : ℝ → ℝ} (h : H1Density f) {l a : ℝ} (hl : 0 < l) (ha : 1 ≤ a) {b : ℕ → ℕ}
    (hG : Tendsto (fun n : ℕ => ((2 ^ b n : ℕ):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop)
    {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hs2 : ∀ n X, MemLp (s n X) 2 (volume.restrict (Ioc 0 1)))
    (hs : ∀ η : ℝ, 0 < η → Tendsto (fun n => (sampleLaw f n).real
      {X | η < ∫ x in (0:ℝ)..1, (s n X x - deriv f x)^2}) atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      Fits a (2 ^ b n) ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊ X (s n X) (τ n) (B n X)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real {X | η < (n:ℝ)^(2/3:ℝ) * (loss f X (B n X) -
      ⨅ C : {C : Bins // FreePartition C ∧ C.card ≤ ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊}, loss f X C.1)})
      atTop (𝓝 0) :=
  budget_prob h hl ha hG ⟨.of_forall fun n => ae_of_all _ (hs2 n), hs⟩ hτ
    (hB.mono fun _ hn => hn.mono fun _ hX => fits_iff (G := fun n => 2 ^ b n).mp hX) hη

/-- An exact minimizer exists. -/
example {l a : ℝ} (hl : 0 < l) {b : ℕ → ℕ}
    (hG : Tendsto (fun n : ℕ => ((2 ^ b n : ℕ):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Fin n → ℝ) (s : ℝ → ℝ),
      ∃ B, Fits a (2 ^ b n) ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊ X s 0 B :=
  (exists_budgetFit hl hG).mono fun _ hn X s =>
    (hn X s).imp fun _ hB => fits_iff (G := fun n => 2 ^ b n).mpr hB

/-- **The mean of the string slope and the cosine slope**, on the grid of the program. No guard. -/
example {f : ℝ → ℝ} (h : H1Density f) {l a : ℝ} (hl : 0 < l) (ha : 1 ≤ a)
    {u : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {m : ∀ n : ℕ, (Fin n → ℝ) → ℕ}
    (hu : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      IsStringSlope X (1/2/√n) ⌊(n:ℝ)^(1/6:ℝ) + 1/2⌋₊ 1 (u n X))
    (hm : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, m n X ≤ ⌊(n:ℝ)^(1/3:ℝ)⌋₊ ∧
      ∀ j, 1 ≤ j → j ≤ ⌊(n:ℝ)^(1/3:ℝ)⌋₊ → SlopeRule.levelCrit (m n X) X ≤ SlopeRule.levelCrit j X)
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      Fits a (2 ^ Nat.clog 2 ⌈32 * √(n:ℝ)⌉₊) ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊ X
        (fun x => (u n X x + SlopeRule.cosSlope (m n X) X x) / 2) 0 (B n X)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real {X | η < (n:ℝ)^(2/3:ℝ) * (loss f X (B n X) -
      ⨅ C : {C : Bins // FreePartition C ∧ C.card ≤ ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊}, loss f X C.1)})
      atTop (𝓝 0) :=
  mean_budget h hl ha hu hm
    (hB.mono fun _ hn => hn.mono fun _ hX => fits_iff (G := fun n => 2 ^ gridExp n).mp hX) hη

/-- **In mean**, for a slope whose mean squared error is at most e_n → 0. -/
example {f : ℝ → ℝ} (h : H1Density f) {l a : ℝ} (hl : 0 < l) (ha : 1 ≤ a) {b : ℕ → ℕ}
    (hG : Tendsto (fun n : ℕ => ((2 ^ b n : ℕ):ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop)
    {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hs2 : ∀ n X, MemLp (s n X) 2 (volume.restrict (Ioc 0 1)))
    (hi : ∀ᶠ n in atTop,
      Integrable (fun X => ∫ x in (0:ℝ)..1, (s n X x - deriv f x)^2) (sampleLaw f n))
    (hs : Tendsto (fun n => ∫ X, (∫ x in (0:ℝ)..1, (s n X x - deriv f x)^2) ∂sampleLaw f n)
      atTop (𝓝 0))
    {τ : ℕ → ℝ} (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * τ n) atTop (𝓝 0))
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hm : ∀ n, Measurable fun X => loss f X (B n X))
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      Fits a (2 ^ b n) ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊ X (s n X) (τ n) (B n X)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, (loss f X (B n X) -
      ⨅ C : {C : Bins // FreePartition C ∧ C.card ≤ ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊}, loss f X C.1)
        ∂sampleLaw f n) atTop (𝓝 0) :=
  (budget_mean h hl ha hG hs2 (.of_forall fun _ _ => le_rfl) hi hs hτ hm
    (hB.mono fun _ hn => hn.mono fun _ hX => fits_iff (G := fun n => 2 ^ b n).mp hX)).2.2

/-- **In mean with the guard**, for the mean of the two slopes: the cosine slope c with ⌊n^{1/3}⌋^{1/2}
terms replaces s if ∫(s-c)² > κ(1 + ∫c²). -/
example {f : ℝ → ℝ} (h : H1Density f) {l a κ : ℝ} (hl : 0 < l) (ha : 1 ≤ a) (hκ : 0 < κ)
    {u : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {m : ∀ n : ℕ, (Fin n → ℝ) → ℕ}
    (hu : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      IsStringSlope X (1/2/√n) ⌊(n:ℝ)^(1/6:ℝ) + 1/2⌋₊ 1 (u n X))
    (hv : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, m n X ≤ ⌊(n:ℝ)^(1/3:ℝ)⌋₊ ∧
      ∀ j, 1 ≤ j → j ≤ ⌊(n:ℝ)^(1/3:ℝ)⌋₊ → SlopeRule.levelCrit (m n X) X ≤ SlopeRule.levelCrit j X)
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hm : ∀ n, Measurable fun X => loss f X (B n X))
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      let s (x : ℝ) : ℝ := (u n X x + SlopeRule.cosSlope (m n X) X x) / 2
      let c := SlopeRule.cosSlope (Nat.sqrt ⌊(n:ℝ)^(1/3:ℝ)⌋₊) X
      Fits a (2 ^ Nat.clog 2 ⌈32 * √(n:ℝ)⌉₊) ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊ X
        (if ∫ x in (0:ℝ)..1, (s x - c x)^2 ≤ κ * (1 + ∫ x in (0:ℝ)..1, (c x - 0)^2) then s else c)
        0 (B n X)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, (loss f X (B n X) -
      ⨅ C : {C : Bins // FreePartition C ∧ C.card ≤ ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊}, loss f X C.1)
        ∂sampleLaw f n) atTop (𝓝 0) :=
  (mean_budget_mean h hl ha hκ hu hv hm
    (hB.mono fun _ hn => hn.mono fun _ hX => fits_iff (G := fun n => 2 ^ gridExp n).mp hX)).2

/-- **In mean without a guard**, for the string slope u, the cosine slope with the level from
cross-validation, and the mean of the two, on the grid of the program. -/
example {f : ℝ → ℝ} (h : H1Density f) {l a : ℝ} (hl : 0 < l) (ha : 1 ≤ a)
    {u : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} {m : ∀ n : ℕ, (Fin n → ℝ) → ℕ}
    (hu : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      IsStringSlope X (1/2/√n) ⌊(n:ℝ)^(1/6:ℝ) + 1/2⌋₊ 1 (u n X))
    (hv : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n, m n X ≤ ⌊(n:ℝ)^(1/3:ℝ)⌋₊ ∧
      ∀ j, 1 ≤ j → j ≤ ⌊(n:ℝ)^(1/3:ℝ)⌋₊ → SlopeRule.levelCrit (m n X) X ≤ SlopeRule.levelCrit j X)
    {s : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}
    (hs : s = u ∨ (s = fun n X => SlopeRule.cosSlope (m n X) X) ∨
      s = fun n X x => (u n X x + SlopeRule.cosSlope (m n X) X x) / 2)
    {B : ∀ n : ℕ, (Fin n → ℝ) → Bins} (hm : ∀ n, Measurable fun X => loss f X (B n X))
    (hB : ∀ᶠ n : ℕ in atTop, ∀ᵐ X ∂sampleLaw f n,
      Fits a (2 ^ Nat.clog 2 ⌈32 * √(n:ℝ)⌉₊) ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊ X (s n X) 0 (B n X)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, (loss f X (B n X) -
      ⨅ C : {C : Bins // FreePartition C ∧ C.card ≤ ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊}, loss f X C.1)
        ∂sampleLaw f n) atTop (𝓝 0) :=
  (slopes_free h hl ha hu hv hs hm
    (hB.mono fun _ hn => hn.mono fun _ hX => fits_iff (G := fun n => 2 ^ gridExp n).mp hX)).2
