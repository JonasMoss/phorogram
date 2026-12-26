module

public import RegularSecond.LineGap.Mesh

/-! # Near ties of grids are near ties of mesh points -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap

variable {D : Set (ℝ × ℝ)} {R L : ℕ} {fr ℓ J : ℝ × ℝ → ℝ} {S : Finset (ℝ × ℝ)} {ε θ ξ : ℝ}

/-- The least frozen part over the grids that round to Q. -/
def least (D : Set (ℝ × ℝ)) (R : ℕ) (fr : ℝ × ℝ → ℝ) (Q : ℝ × ℝ) : ℝ :=
  sInf (fr '' {P | P ∈ D ∧ rd R P = Q})

/-- If the loss is the frozen part plus a function of the rounded grid, up to ξ, then two near ties
at distance ε give a near tie on the mesh, far from the best mesh point. -/
theorem tie_transfer (hS : ∀ Q, Q ∈ S ↔ ∃ P ∈ D, rd R P = Q) (hfr : ∀ P ∈ D, 0 ≤ fr P)
    (hc : ∀ P ∈ D, |ℓ P - (fr P + J (rd R P))| ≤ ξ) (hL : 0 < L) (hLR : L ≤ R) (hε : 16 / ε ≤ L)
    (hε0 : 0 < ε) {P P' : ℝ × ℝ} (hP : P ∈ D) (hP' : P' ∈ D) (hd : ε ≤ dist2 P P')
    (h1 : ∀ P'' ∈ D, ℓ P ≤ ℓ P'' + θ) (h2 : ∀ P'' ∈ D, ℓ P' ≤ ℓ P'' + θ) :
    ∃ i ∈ S, ∃ i' ∈ S, (∀ k ∈ S, least D R fr i + J i ≤ least D R fr k + J k) ∧
      ε / 4 ≤ dist2 (rd L i) i' ∧
      least D R fr i' + J i' ≤ least D R fr i + J i + (θ + 2 * ξ) := by
  have hbdd (Q) : BddBelow (fr '' {P | P ∈ D ∧ rd R P = Q}) :=
    ⟨0, by rintro _ ⟨P, h, rfl⟩; exact hfr P h.1⟩
  have low (k) (hk : k ∈ S) (P : ℝ × ℝ) (h1 : ∀ P'' ∈ D, ℓ P ≤ ℓ P'' + θ) :
      ℓ P - θ - ξ ≤ least D R fr k + J k := by
    obtain ⟨P₀, h₀, e₀⟩ := (hS k).1 hk
    rw [← sub_le_iff_le_add]
    refine le_csInf ⟨_, P₀, ⟨h₀, e₀⟩, rfl⟩ ?_
    rintro _ ⟨P₁, ⟨a1, rfl⟩, rfl⟩
    linarith [h1 P₁ a1, (abs_le.1 (hc P₁ a1)).2]
  have up (P) (hP : P ∈ D) : least D R fr (rd R P) + J (rd R P) ≤ ℓ P + ξ := by
    have : least D R fr (rd R P) ≤ fr P := csInf_le (hbdd _) ⟨P, ⟨hP, rfl⟩, rfl⟩
    linarith [(abs_le.1 (hc P hP)).1]
  have mem (P) (hP : P ∈ D) : rd R P ∈ S := (hS _).2 ⟨P, hP, rfl⟩
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun k => least D R fr k + J k) ⟨_, mem P hP⟩
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hR' : (0:ℝ) < R := hL'.trans_le (by exact_mod_cast hLR)
  have r1 : 2 / (L:ℝ) ≤ ε / 8 := by
    rw [div_le_iff₀ hε0] at hε
    rw [div_le_iff₀ hL']; linarith
  have r2 : 2 / (R:ℝ) ≤ ε / 8 :=
    le_trans (by gcongr) r1
  have hR0 : 0 < R := hL.trans_le hLR
  have key : ε / 4 ≤ dist2 (rd L i) (rd R P) ∨ ε / 4 ≤ dist2 (rd L i) (rd R P') := by
    by_contra h
    push Not at h
    have t1 := dist2_tri P (rd R P) (rd L i)
    have t2 := dist2_tri P (rd L i) (rd R P')
    have t3 := dist2_tri P (rd R P') P'
    have t4 := dist2_rd hR0 P
    have t5 := dist2_rd hR0 P'
    rw [dist2_symm] at t5
    rw [dist2_symm (rd R P)] at t1
    linarith [h.1, h.2]
  rcases key with h | h
  · exact ⟨i, hi, _, mem P hP, hmin, h, by linarith [up P hP, low i hi P h1]⟩
  · exact ⟨i, hi, _, mem P' hP', hmin, h, by linarith [up P' hP', low i hi P' h2]⟩

/-! ## The event on the sample -/

variable {n : ℕ}

/-- Two grids of D, at distance ε or more, are within θ of all others. -/
def TieP (f : ℝ → ℝ) (n : ℕ) (D : Set (ℝ × ℝ)) (θ ε : ℝ) : Set (Fin n → ℝ) :=
  {X | ∃ P ∈ D, ∃ P' ∈ D, ε ≤ dist2 P P' ∧ (∀ P'' ∈ D, lossP f X P ≤ lossP f X P'' + θ) ∧
    ∀ P'' ∈ D, lossP f X P' ≤ lossP f X P'' + θ}

theorem measurable_lossP {f : ℝ → ℝ} (hf : WeakDensity f) {P : ℝ × ℝ} (hP : 0 < P.1) (n : ℕ) :
    Measurable fun X : Fin n → ℝ => lossP f X P :=
  measurable_loss (by positivity) hf.sq n

theorem measurableSet_tieP {f : ℝ → ℝ} (hf : WeakDensity f) (hD : D.Countable)
    (hp : ∀ P ∈ D, 0 < P.1) (n : ℕ) (θ ε : ℝ) : MeasurableSet (TieP f n D θ ε) := by
  have e : TieP f n D θ ε = ⋃ P ∈ D, ⋃ P' ∈ D, {X | ε ≤ dist2 P P'} ∩
      ((⋂ P'' ∈ D, {X | lossP f X P ≤ lossP f X P'' + θ}) ∩
        ⋂ P'' ∈ D, {X | lossP f X P' ≤ lossP f X P'' + θ}) := by
    ext X; simp only [TieP, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, exists_prop]
  have one (P) (hP : P ∈ D) :
      MeasurableSet (⋂ P'' ∈ D, {X : Fin n → ℝ | lossP f X P ≤ lossP f X P'' + θ}) :=
    .biInter hD fun P'' h'' => measurableSet_le (measurable_lossP hf (hp P hP) n)
      ((measurable_lossP hf (hp P'' h'') n).add_const _)
  rw [e]
  exact .biUnion hD fun P hP => .biUnion hD fun P' hP' =>
    (MeasurableSet.const _).inter ((one P hP).inter (one P' hP'))

/-! ## Close pairs -/

theorem measurableSet_apart (η : ℝ) (N : ℕ) : MeasurableSet {y : Fin N → ℝ | Apart η y} := by
  have e : {y : Fin N → ℝ | Apart η y} = ⋂ i, ⋂ i', ⋂ (_ : i ≠ i'), {y | η < |y i - y i'|} := by
    ext y; simp only [Apart, mem_ofPred_eq, mem_iInter]
  rw [e]
  exact .iInter fun i => .iInter fun i' => .iInter fun _ =>
    measurableSet_lt measurable_const
      ((measurable_pi_apply i).sub (measurable_pi_apply i')).norm

end OracleCount.RegularSecond.LineGap
