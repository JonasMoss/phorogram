import PilotCv

/-! Audit of the cross-validated kernel pilot. Run with `lake env lean oracle/lean/PilotCvCheck.lean`. -/

open MeasureTheory Set Filter
open OracleCount OracleCount.GeneralPilot OracleCount.PilotCv
open scoped Topology ENNReal

#print axioms refKernel_good
#print axioms risk_le
#print axioms risk_ge_inv
#print axioms risk_ge_pow
#print axioms exists_cvMin
#print axioms cv_error
#print axioms best_width
#print axioms cv_size
#print axioms cv_loss
#print axioms cv_lower
#print axioms cv_range
#print axioms cv_condS
#print axioms cv_slopeConsistent
#print axioms cv_cuts
#print axioms cv_limit
#print axioms cv_coarse
#print axioms cv_upper
#print axioms cv_vs_oracle

/-! The main theorems with the definitions written out. -/

noncomputable section

/-- The normal density with standard deviation b. -/
def phi (b u : ℝ) : ℝ := Real.exp (-(u / b) ^ 2 / 2) / (b * √(2 * Real.pi))

/-- The kernel reflected at 0 and 1. -/
def ker (b x t : ℝ) : ℝ := ∑' m : ℤ, (phi b (x - (t + 2*m)) + phi b (x - (-t + 2*m)))

/-- The kernel estimate at the point y. -/
def est {n : ℕ} (b : ℝ) (X : Fin n → ℝ) (y : ℝ) : ℝ := (∑ i, ker b y (X i)) / n

/-- Least-squares cross-validation, ∫₀¹ g_b² - 2/(n(n-1)) Σ_{i≠j} K_b(X_i,X_j). -/
def crit {n : ℕ} (b : ℝ) (X : Fin n → ℝ) : ℝ :=
  (∫ x in (0:ℝ)..1, est b X x ^ 2) -
    2 / ((n:ℝ) * (n - 1)) * ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, ker b (X p.1) (X p.2)

/-- b minimizes the criterion over 2^{-j}, 0 ≤ j ≤ log₂ n. -/
def Chosen {n : ℕ} (X : Fin n → ℝ) (b : ℝ) : Prop :=
  (∃ j ≤ Nat.log 2 n, b = (1/2 : ℝ) ^ j) ∧ ∀ i ≤ Nat.log 2 n, crit b X ≤ crit ((1/2 : ℝ) ^ i) X

/-- The law of n independent observations with density f on [0,1]. -/
def law (f : ℝ → ℝ) (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ =>
  (volume.restrict (Ioc (0:ℝ) 1)).withDensity fun x => ENNReal.ofReal (f x)

theorem chosen_eq {n : ℕ} (X : Fin n → ℝ) (b : ℝ) : Chosen X b = CvMin X b := rfl

variable {f : ℝ → ℝ}

/-- What the class of densities is. -/
example : H1Density f ↔ AbsolutelyContinuousOnInterval f 0 1 ∧
    IntervalIntegrable (fun x => deriv f x ^ 2) volume 0 1 ∧ (∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) ∧
    ∫ x in (0:ℝ)..1, f x = 1 :=
  ⟨fun h => ⟨h.ac, h.sq, h.nonneg, h.mass⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- There is a chosen bandwidth for every sample, as a measurable function of the sample. -/
example (n : ℕ) : ∃ bh : (Fin n → ℝ) → ℝ, Measurable bh ∧ ∀ X, Chosen X (bh X) := exists_cvMin n

/-- 1. All minimizers lie in a range with b₂ → 0 and n b₁³ → ∞. -/
example (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) : ∃ b₁ b₂ : ℕ → ℝ,
    (∀ n, 0 < b₁ n) ∧ (∀ n, b₁ n ≤ b₂ n) ∧ Tendsto b₂ atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => n * b₁ n ^ 3) atTop atTop ∧
    Tendsto (fun n => law f n {X | ∃ b, Chosen X b ∧ b ∉ Icc (b₁ n) (b₂ n)}) atTop (𝓝 0) :=
  cv_range h hne

/-- The lower end, also for the uniform density. -/
example (h : H1Density f) : ∃ b₁ : ℕ → ℝ, (∀ n, 0 < b₁ n) ∧ (∀ n, b₁ n ≤ 1) ∧
    Tendsto (fun n : ℕ => n * b₁ n ^ 3) atTop atTop ∧
    Tendsto (fun n => law f n {X | ∃ b, Chosen X b ∧ b ∉ Icc (b₁ n) 1}) atTop (𝓝 0) :=
  cv_lower h

/-- The loss is o(n^{-2/3}) in probability. -/
example (h : H1Density f) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => law f n {X | ∃ b, Chosen X b ∧
      ε < (n:ℝ)^(2/3:ℝ) * ∫ x in (0:ℝ)..1, (est b X x - f x) ^ 2}) atTop (𝓝 0) :=
  cv_loss h hε

/-- The slope is consistent, for every density of the class. -/
example (h : H1Density f) {bh : ∀ n : ℕ, (Fin n → ℝ) → ℝ} (hbh : ∀ n X, Chosen X (bh n X))
    {η : ℝ} (hη : 0 < η) : Tendsto (fun n => law f n {X | ENNReal.ofReal η <
      eVariationOn (fun y => est (bh n X) X y - f y) (Icc 0 1)}) atTop (𝓝 0) :=
  (cv_slopeConsistent h hbh).var η hη

/-- 2. The cuts and the count of the oracle on a grid of order n^(1/3). -/
example (h : H1Density f) (hz : volume {x ∈ Icc (0:ℝ) 1 | f x = 0} = 0)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {G : ℕ → ℕ} {l : ℝ} (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => law f n {X | ∃ b, Chosen X b ∧ ∃ B C,
      SharpRisk.GridFit (est b X) X (G n) B ∧ SharpRisk.GridFit f X (G n) C ∧
      ¬ ((GridPilot.cutDiff (G n) B C : ℝ) ≤ ε * occupied X C ∧
        |(occupied X B : ℝ) - occupied X C| ≤ ε * occupied X C)}) atTop (𝓝 0) :=
  cv_cuts h hz hne hl hG hε

/-- 3. The upper bound on finer grids, for every best fit B and every minimizer b. -/
example (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x) (E : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ E*(n:ℝ)^(3/4:ℝ) →
      (law f n).real {X | ∃ b, Chosen X b ∧ C*((n:ℝ)^(4/15:ℝ)*(G:ℝ)^(1/5:ℝ)) <
        GridGeneral.gridMaxOf (est b X) G X} ≤ ε :=
  cv_upper h h0 E hε

/-- 4. At most a constant times the least count of the oracle. -/
example (h : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
      (law f n).real {X | ∃ b, Chosen X b ∧ C*GridGeneral.gridMinOf f G X <
        GridGeneral.gridMaxOf (est b X) G X} ≤ ε :=
  cv_vs_oracle h h0 hne hε

/-- The hypotheses can be met: the density 1/2 + x is positive and not uniform. -/
example : H1Density (fun x => 1/2 + x) ∧ (∀ x ∈ Icc (0:ℝ) 1, 0 < 1/2 + x) ∧
    ∃ x ∈ Icc (0:ℝ) 1, 1/2 + x ≠ 1 := by
  have hs : ContDiff ℝ 1 fun x : ℝ => 1/2 + x := by fun_prop
  refine ⟨⟨hs.contDiffOn.absolutelyContinuousOnInterval, ?_, fun x hx => by linarith [hx.1], ?_⟩,
    fun x hx => by linarith [hx.1], 0, by simp, by norm_num⟩
  · exact ((hs.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _
  · rw [intervalIntegral.integral_add (by simp) (by simp)]; norm_num

end
