module

public import GridH1.ProbeCells
public import GridH1.NearNodes

/-! # A common scan budget for selected parents

At a fixed grid and dyadic depth, the near-node bound controls the number
of selected parents and their ancestors. The swing marks then pay for
the scans with any integer offset in each parent, plus one incomplete
probe window per parent. -/

open Set MeasureTheory Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk

variable {f g : ℝ → ℝ} {lam M : ℝ}

def ProbeBudget (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (G N Q : ℕ) (H R b : ℝ) : Prop :=
  ∀ P, GridFit f X G P → ∀ S : Finset ℕ, (∀ i ∈ S, 0 < i ∧ i < G) →
    (∀ i ∈ S, |drift X P ((i:ℝ)/G)| ≤ H) →
    let W := S.image fun i => cellOf N (gridTime f G i)
    ∀ j : ℕ → ℤ,
      (∑ a ∈ W, (scanCount (gridTime f G) n Q (left N a) R
        (probeIndices (gridTime f G) G Q N a) (j a) (times f X):ℝ)) + W.card ≤ b

private theorem probe_arith {p y z m a d u K : ℝ}
    (hp : 0 ≤ p) (hy : 0 ≤ y) (hz : 0 ≤ z) (hd : 1 ≤ d)
    (hm : m ≤ y) (ha : a ≤ y) (h : y+z ≤ K*u) :
    p*(z + 2*a + m*d) + m ≤ ((4*p+1)*K)*d*u := by
  have h1 : y ≤ K*u := by linarith
  have h2 : z ≤ K*u := by linarith
  have h3 : K*u ≤ K*u*d := le_mul_of_one_le_right (hy.trans h1) hd
  have h4 : m*d ≤ K*u*d := mul_le_mul_of_nonneg_right (hm.trans h1) (by linarith)
  have h5 : z + 2*a + m*d ≤ 4*(K*u*d) := by linarith
  linarith only [mul_le_mul_of_nonneg_left h5 hp,hm,h1,h3]

/-- The failure budget and density determine the constants before any choice of grid,
depth, radii or subdivision ratio. The fit, sites and offsets can depend on the sample. -/
theorem grid_probe_budget (hf : PosDens f g lam) (bound : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C H₀ : ℝ, 1 ≤ C ∧ 1 ≤ H₀ ∧ ∀ (n G Q N : ℕ) (T H R L : ℝ),
      2 ≤ T → (n:ℝ) = T^3 → T ≤ G → 1+log n ≤ √(T/width N) →
      2 ≤ n*width N → H ≤ √(n*width N) → H₀ ≤ R → R^2 = (n:ℝ)/G*Q →
      1 ≤ L → n*width N ≤ L*R^2 →
      (iidLaw (densLaw f) n).real
        {X | ¬ ProbeBudget f X G N Q H R (C*(1+log (2*(L+6)+3))*√(T/width N))} ≤ ε := by
  have := hf.prob
  have mp := (hf.fpos 0).trans_le (bound 0 ⟨le_rfl,zero_le_one⟩)
  obtain ⟨A,ha,near⟩ := grid_near_nodes hf
  obtain ⟨p,H₀,D,_,h₀,hd,marks⟩ := local_swing_marks hf.pos mp
  let K := (A+D)/ε
  have kp : 0 < K := by positivity
  refine ⟨max 1 ((4*p+1)*K),H₀,le_max_left _ _,h₀,?_⟩
  intro n G Q N T H R L ht hn hg lg depth rad hr eq hl size
  have tp : 0 < T := by linarith
  have gp : 0 < G := by exact_mod_cast tp.trans_le hg
  have np : 0 < n := by
    have : (0:ℝ) < n := by rw [hn]; positivity
    exact_mod_cast this
  let U := √(T/width N)
  have up : 0 < U := by have := width_pos N; unfold U; positivity
  have logp : 1 ≤ 1+log (2*(L+6)+3) := le_add_of_nonneg_right (log_nonneg (by linarith))
  obtain ⟨Y,iy,py,ey,tree⟩ := near n T ht hn G N hg depth
  obtain ⟨Z,iz,pz,ez,scan⟩ := marks (gridClock hf bound np gp) hr eq hl size
    (probeIndices (gridTime f G) G Q N)
    (fun _ _ _ hi => ⟨(probeIndices_mem.mp hi).1,(probeIndices_mem.mp hi).2.1⟩) hf.toDens
  let μ := iidLaw (densLaw f) n
  have tail : μ.real {X | K*U ≤ Y X + Z X} ≤ ε := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < K*U)
    refine (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun X => add_nonneg (py X) (pz X)) (iy.add iz) _).trans ?_
    rw [integral_add iy iz]
    refine (add_le_add ey (ez.trans (mul_le_mul_of_nonneg_left lg hd.le))).trans_eq ?_
    change A*U + D*U = K*U*ε
    unfold K
    field_simp
  refine le_trans ?_ tail
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [tree,scan] with X nearX scanX bad
  by_contra out
  have cost : Y X + Z X ≤ K*U := (not_le.mp out).le
  apply bad
  intro P fit S valid hit W j
  have mem (i) (hi : i ∈ S) : (i:ℝ)/G ∈ Ioc (0:ℝ) 1 := by
    have ip := (valid i hi).1
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast (valid i hi).2.le)⟩
  have small := nearX P fit (S.image fun i : ℕ => (i:ℝ)/G) (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨mem i hi,(hit i hi).trans rad⟩)
  dsimp only at small
  rw [Finset.image_image] at small
  have ok (a) (ha : a ∈ W) : a < 2^N := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact cellOf_lt (prim_zero.symm.le.trans_lt (hf.strict (mem i hi).1))
      ((hf.mono (mem i hi).2).trans_eq hf.prim_one)
  have total := scanX W ok j
  rw [add_comm (log _)] at total
  refine (add_le_add total le_rfl).trans ?_
  refine (probe_arith (Nat.cast_nonneg p) (py X) (pz X) logp small.1 small.2 cost).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans logp)) up.le

end OracleCount.GridH1
