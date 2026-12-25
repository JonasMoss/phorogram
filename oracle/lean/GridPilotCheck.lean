import GridPilot

/-! Audit of Theorem 1 on pilots.
Run with `lake env lean oracle/lean/GridPilotCheck.lean`. -/

open OracleCount OracleCount.GridPilot OracleCount.GridGeneral OracleCount.SharpRisk
open OracleCount.GeneralPilot
open MeasureTheory Set Filter
open scoped Topology

#print axioms tame_card
#print axioms point_decided
#print axioms coarse_yes
#print axioms cuts_same
#print axioms pilot_critical
#print axioms pilot_critical_limit
#print axioms pilot_coarse
#print axioms pilot_uniform
#print axioms slopeConsistent_of_integral

/-! The definitions. -/

example (X : Fin 3 → ℝ) (g : ℝ → ℝ) (G : ℕ) (B : Bins) : GridFit g X G B ↔
    PartitionOn (OnGrid G) B ∧
      ∀ C, PartitionOn (OnGrid G) C → histLoss g X B ≤ histLoss g X C := Iff.rfl

open scoped Classical in
/-- Grid points i/G, i < G, that are a knot of exactly one of the two partitions. -/
example (G : ℕ) (B C : Bins) : cutDiff G B C = ((Finset.range G).filter fun i : ℕ =>
    ¬ (OracleCount.IsKnot B ((i:ℝ)/G) ↔ OracleCount.IsKnot C ((i:ℝ)/G))).card := count_eq _ _

open scoped Classical in
example (G : ℕ) (B : Bins) : uncut G B = ((Finset.range G).filter fun i : ℕ =>
    ¬ OracleCount.IsKnot B ((i:ℝ)/G)).card := count_eq _ _

/-- Best fits exist, so the statements about all of them are not empty. -/
example {n G : ℕ} (hG : 0 < G) (g : ℝ → ℝ) (X : Fin n → ℝ) : ∃ B, GridFit g X G B :=
  exists_fit g X hG

/-! The theorems. -/

variable {f : ℝ → ℝ} {G : ℕ → ℕ} {l : ℝ} {p : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ}

/-- Part (a). -/
example (h : H1Density f) (hp : ∀ n X, ContinuousOn (p n X) (Icc 0 1))
    (hv : ∀ ε > 0, Tendsto (fun n => sampleLaw f n {X | ENNReal.ofReal ε <
      eVariationOn (fun y => p n X y - f y) (Icc 0 1)}) atTop (𝓝 0))
    (hz : volume {x ∈ Icc (0:ℝ) 1 | f x = 0} = 0) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => sampleLaw f n {X | ∃ B C, GridFit (p n X) X (G n) B ∧ GridFit f X (G n) C ∧
      ¬ ((cutDiff (G n) B C : ℝ) ≤ ε * occupied X C ∧
        |(occupied X B : ℝ) - occupied X C| ≤ ε * occupied X C)}) atTop (𝓝 0) :=
  pilot_critical h ⟨hp, hv⟩ hz hne hl hG hε

/-- Part (a), the limit of the counts. -/
example (h : H1Density f) (hp : SlopeConsistent f p)
    (hz : volume {x ∈ Icc (0:ℝ) 1 | f x = 0} = 0) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) {ε : ℝ} (hε : 0 < ε) :
    let Ψ := ∫ x in (0:ℝ)..1, {x | deriv f x ≠ 0}.indicator
      (fun x => psi (deriv f x ^ 2 / (l^3 * f x))) x
    Tendsto (fun n => sampleLaw f n {X | ∃ B C, GridFit (p n X) X (G n) B ∧ GridFit f X (G n) C ∧
      ¬ ((cutDiff (G n) B C : ℝ) ≤ ε * G n ∧
        |(occupied X B : ℝ) - occupied X C| ≤ ε * G n ∧
        |(occupied X B : ℝ) / G n - Ψ| ≤ ε ∧ |(occupied X C : ℝ) / G n - Ψ| ≤ ε)}) atTop (𝓝 0) :=
  pilot_critical_limit h hp hz hl hG hε

/-- Part (b). -/
example (h : H1Density f) (hp : SlopeConsistent f p)
    (hs : volume {x ∈ Icc (0:ℝ) 1 | deriv f x = 0} = 0) (hG : Tendsto G atTop atTop)
    (hG0 : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => sampleLaw f n {X | ∃ B C, GridFit (p n X) X (G n) B ∧ GridFit f X (G n) C ∧
      ¬ ((uncut (G n) B : ℝ) ≤ ε * G n ∧ (uncut (G n) C : ℝ) ≤ ε * G n ∧
        |(occupied X B : ℝ) - occupied X C| ≤ ε * occupied X C)}) atTop (𝓝 0) :=
  pilot_coarse h hp hs hG hG0 hε

/-- Part (c). -/
example (h : H1Density f) (hp : SlopeConsistent f p)
    (hz : volume {x ∈ Icc (0:ℝ) 1 | f x = 0} = 0) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ Λ : ℕ → ℝ, Tendsto Λ atTop atTop ∧ ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ,
      (n:ℝ)^(1/3:ℝ) / Λ n ≤ G → (G:ℝ) ≤ Λ n * (n:ℝ)^(1/3:ℝ) →
      sampleLaw f n {X | ∃ B C, GridFit (p n X) X G B ∧ GridFit f X G C ∧
        ¬ ((cutDiff G B C : ℝ) ≤ ε * occupied X C ∧
          |(occupied X B : ℝ) - occupied X C| ≤ ε * occupied X C)} ≤ ENNReal.ofReal ε :=
  pilot_uniform h hp hz hne

/-- A knot is a point that lies in the interior of no bin. -/
example (B : Bins) (x : ℝ) : OracleCount.IsKnot B x ↔ ∀ e ∈ B, e.1 < x → e.2 ≤ x := Iff.rfl
