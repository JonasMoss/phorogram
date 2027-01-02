module
public import GridCounts.ConePair
public import Mathlib.Data.Nat.Dist

/-!
# A cone at the discrete minimum

For Lemma 1 of oracle/notes/ratio-one-general.md, require the minimum to be in
the middle half of the spike. This can be imposed in the original tube event.
A violation includes ties, even at distance one. The probability estimate is
unconditional. No division by the probability of the tube is needed.
-/

open MeasureTheory ProbabilityTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {Ω : Type*} {X : ℕ → Ω → ℝ} {N m M : ℕ} {C δ A : ℝ}

/-- The minimum at i has a second site j within the closed cone of slope A
up to distance M. A is the slope in standardized units per grid step. -/
def badTip (X : ℕ → Ω → ℝ) (N M : ℕ) (A : ℝ) : Set Ω :=
  {ω | ∃ i j : ℕ, N ≤ 4*i ∧ 4*i ≤ 3*N ∧ j ≤ N ∧ i ≠ j ∧ Nat.dist i j ≤ M ∧
    (∀ k ≤ N, X i ω ≤ X k ω) ∧ X j ω ≤ X i ω + A * (Nat.dist i j : ℝ)}

/-- At a given scale the smaller index determines the two blocks. -/
def pairAt (X : ℕ → Ω → ℝ) (N m : ℕ) (A : ℝ) (p : ℕ) : Set Ω :=
  let a := p*m
  if N ≤ 8*a ∧ 8*(a+9*m) ≤ 7*N then
    compete X N a (a+m-1) (a+2*m-1) (a+9*m) (8*A*m)
  else ∅

def level (X : ℕ → Ω → ℝ) (N m : ℕ) (A : ℝ) : Set Ω :=
  ⋃ p ∈ Finset.range (N/m+1), pairAt X N m A p

theorem cover_tip (hA : 0 ≤ A) (hM : 128*M ≤ N) :
    badTip X N M A ⊆ ⋃ k ∈ Finset.range (Nat.log 4 M + 1), level X N (4^k) A := by
  rintro ω ⟨i,j,hil,hir,hj,hne,hij,hmin,hnear⟩
  let r := Nat.dist i j
  let u := min i j
  let v := max i j
  have hr : 0 < r := by unfold r Nat.dist; omega
  have hdist : v = u+r := by dsimp [r,u,v,Nat.dist]; omega
  have hrM : r ≤ M := hij
  let k := Nat.log 4 ((r+1)/2)
  let m := 4^k
  have hm : 0 < m := by unfold m; positivity
  have h1 : m ≤ (r+1)/2 := Nat.pow_log_le_self 4 (by omega)
  have h2 : (r+1)/2 < m*4 := by
    simpa [m,k,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 4) ((r+1)/2)
  have hk : k ≤ Nat.log 4 M := Nat.log_mono_right (by omega)
  refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
  let p := u/m
  have h3 : p*m ≤ u := Nat.div_mul_le_self _ _
  have h4 : u < p*m + m := Nat.lt_div_mul_add hm
  have h5 : u ≤ i ∧ i ≤ v := ⟨min_le_left _ _, le_max_left _ _⟩
  have hp : p ≤ N/m := Nat.div_le_div_right (by omega : u ≤ N)
  change ω ∈ level X N m A
  refine Set.mem_iUnion₂.mpr ⟨p, Finset.mem_range.mpr (by omega), ?_⟩
  have ht : N ≤ 8*(p*m) ∧ 8*(p*m+9*m) ≤ 7*N := by omega
  simp only [pairAt, ite_eq_left ht]
  refine ⟨u,v,by omega, by omega,by omega,by omega,?_⟩
  have hr' : (r:ℝ) ≤ 8*m := by exact_mod_cast (show r ≤ 8*m by omega)
  have hb := mul_le_mul_of_nonneg_left hr' hA
  change X j ω ≤ X i ω + A * (r:ℝ) at hnear
  intro l hl
  have hi' : X i ω ≤ X l ω + 8*A*m := le_add_of_le_of_nonneg (hmin l hl) (by positivity)
  have hj' : X j ω ≤ X l ω + 8*A*m := by linarith [hmin l hl]
  rcases le_total i j with he|he
  · simpa [u,v,he] using And.intro hi' hj'
  · simpa [u,v,he] using And.intro hj' hi'

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem ConeInputs.level_bound (w : ConeInputs μ X N C δ)
    (hm : 0 < m) (hn : m ≤ N) (hA : 0 ≤ A) (hs : 8*A*√m ≤ 1) :
    μ.real (level X N m A) ≤ 50*C^5*(8*A*√m + δ/√m) := by
  have hC : 0 < C := by linarith [w.one]
  have hδ := w.mesh
  have hN : 0 < N := by omega
  have hs' : 8*A*m ≤ √m := by
    have h := mul_le_mul_of_nonneg_right hs (sqrt_nonneg (m : ℝ))
    rwa [mul_assoc, mul_self_sqrt (by positivity), one_mul] at h
  let B := (5*C^2*√m/√N) * (5*C^2*√m/√N) * (C*(8*A*m+δ)/√m)
  have hB : 0 ≤ B := by unfold B; positivity
  have hpair (p : ℕ) : μ.real (pairAt X N m A p) ≤ B := by
    unfold pairAt
    dsimp only
    split
    · exact w.pair (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by positivity) hs'
    · simpa using hB
  have hc : (↑(N/m+1) : ℝ) ≤ 2*N/m := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (show (N/m+1)*m ≤ 2*N by
      rw [add_mul,one_mul]; have := Nat.div_mul_le_self N m; omega)
  calc
    _ ≤ ∑ p ∈ Finset.range (N/m+1), μ.real (pairAt X N m A p) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ Finset.range (N/m+1), B := Finset.sum_le_sum (fun p _ => hpair p)
    _ = (↑(N/m+1) : ℝ) * B := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    _ ≤ (2*N/m) * B := mul_le_mul_of_nonneg_right hc hB
    _ = _ := by
      unfold B
      have hn' := sq_sqrt (show (0:ℝ) ≤ N by positivity)
      have hm' := sq_sqrt (show (0:ℝ) ≤ m by positivity)
      field_simp
      ring_nf
      simp only [hn',hm']
      ring

private theorem sums (k : ℕ) (A δ : ℝ) :
    (∑ j ∈ Finset.range (k+1), (8*A*(2:ℝ)^j + δ/2^j)) =
      8*A*(2*2^k-1) + (2*δ - δ/2^k) := by
  induction k with
  | zero => simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    field_simp
    ring

/-- Cone failure at an interior minimum, including lattice ties. The constant
is independent of the number of sites and of the lattice spacing. -/
theorem ConeInputs.cone_bound (w : ConeInputs μ X N C δ)
    (hM : 0 < M) (hN : 128*M ≤ N) (hA : 0 ≤ A) :
    μ.real (badTip X N M A) ≤ 800*C^5*(A*√M + δ) := by
  have hC : 1 ≤ C := w.one
  have hp : 0 < C := by linarith
  have hδ := w.mesh
  by_cases hs : 8*A*√M ≤ 1
  swap
  · refine measureReal_le_one.trans ?_
    have hc : 1 ≤ C^5 := one_le_pow₀ hC
    nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ A*√M + δ by positivity)]
  let k := Nat.log 4 M
  have hk : 4^k ≤ M := Nat.pow_log_le_self 4 (by omega)
  have he (j : ℕ) : √((↑(4^j : ℕ)) : ℝ) = (2:ℝ)^j := by
    rw [Nat.cast_pow, show ((4:ℕ):ℝ) = (2:ℝ)^2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul, sqrt_sq (by positivity)]
  have hlev (j : ℕ) (hj : j ∈ Finset.range (k+1)) :
      μ.real (level X N (4^j) A) ≤ 50*C^5*(8*A*(2:ℝ)^j + δ/2^j) := by
    have hj' : 4^j ≤ M :=
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans hk
    rw [← he j]
    apply w.level_bound (by positivity) (by omega) hA
    exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by exact_mod_cast hj')) (by positivity)).trans hs
  have hk' : (2:ℝ)^k ≤ √M := (he k).symm.le.trans (sqrt_le_sqrt (by exact_mod_cast hk))
  calc
    _ ≤ _ := measureReal_mono (cover_tip hA hN) (measure_ne_top _ _)
    _ ≤ ∑ j ∈ Finset.range (k+1), μ.real (level X N (4^j) A) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range (k+1), 50*C^5*(8*A*(2:ℝ)^j + δ/2^j) := Finset.sum_le_sum hlev
    _ = 50*C^5*(8*A*(2*2^k-1) + (2*δ - δ/2^k)) := by rw [← Finset.mul_sum, sums]
    _ ≤ 50*C^5*(16*(A*√M+δ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [show 0 ≤ δ/2^k by positivity]
    _ = _ := by ring

end OracleCount.GridCone
