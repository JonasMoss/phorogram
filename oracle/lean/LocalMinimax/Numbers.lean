import LocalMinimax.Bayes
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The numbers of the local prior

A block of the axis is divided into four cells. The five functions of the prior jump from 0 to 1 at one of
the five cell edges. `kap c` is the antisymmetric matrix used in cell c, found by solving a linear system
and rounding to two decimals. In the limit the affinity of the functions k and j is q^|k-j| with
q = e^(-1/5). `bound_near`: the four bounds add up to more than 2, also for numbers close to the limits. -/

open Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.LocalMinimax

/-- The antisymmetric weights for the four cells. -/
def kap : Fin 4 → Fin 5 → Fin 5 → ℝ := ![
  ![![0, 35/100, 14/100, 7/100, 4/100], ![-35/100, 0, 4/100, 4/100, 3/100],
    ![-14/100, -4/100, 0, 1/100, 1/100], ![-7/100, -4/100, -1/100, 0, 0],
    ![-4/100, -3/100, -1/100, 0, 0]],
  ![![0, 4/100, 14/100, 11/100, 7/100], ![-4/100, 0, 31/100, 13/100, 8/100],
    ![-14/100, -31/100, 0, 4/100, 4/100], ![-11/100, -13/100, -4/100, 0, 1/100],
    ![-7/100, -8/100, -4/100, -1/100, 0]],
  ![![0, 1/100, 4/100, 8/100, 7/100], ![-1/100, 0, 4/100, 13/100, 11/100],
    ![-4/100, -4/100, 0, 31/100, 14/100], ![-8/100, -13/100, -31/100, 0, 4/100],
    ![-7/100, -11/100, -14/100, -4/100, 0]],
  ![![0, 0, 1/100, 3/100, 4/100], ![0, 0, 1/100, 4/100, 7/100],
    ![-1/100, -1/100, 0, 4/100, 14/100], ![-3/100, -4/100, -4/100, 0, 35/100],
    ![-4/100, -7/100, -14/100, -35/100, 0]]]

/-- The value in cell c of the function that jumps at the edge k. -/
def tgt (c : Fin 4) (k : Fin 5) : ℝ := if (k:ℕ) ≤ c then 1 else 0

/-- The limit of the affinities. -/
def limA (k j : Fin 5) : ℝ := Real.exp (-(1/5)) ^ (((k:ℕ):ℤ) - (j:ℕ)).natAbs

theorem kap_anti (c : Fin 4) (k j : Fin 5) : kap c k j = - kap c j k := by
  fin_cases c <;> fin_cases k <;> fin_cases j <;> norm_num [kap]

theorem root_mem : (0.8187:ℝ) < Real.exp (-(1/5)) ∧ Real.exp (-(1/5)) < 0.8188 := by
  have h : Real.exp (-(1/5)) ^ 5 = Real.exp (-1) := by rw [← Real.exp_natCast_mul]; norm_num
  have h1 := Real.exp_neg_one_gt_d9
  have h2 := Real.exp_neg_one_lt_d9
  constructor
  · refine lt_of_pow_lt_pow_left₀ 5 (Real.exp_pos _).le ?_
    rw [h]; refine lt_trans ?_ h1; norm_num
  · refine lt_of_pow_lt_pow_left₀ 5 (by norm_num) ?_
    rw [h]; refine h2.trans ?_; norm_num

theorem bound_limit : 2 < ∑ c, bound (kap c) limA (tgt c) := by
  obtain ⟨h1, h2⟩ := root_mem
  have h3 : ∑ c, bound (kap c) limA (tgt c) = -1569/1250 + Real.exp (-(1/5)) * (4321/2500) +
      Real.exp (-(1/5)) ^ 2 * (1851/1250) + Real.exp (-(1/5)) ^ 3 * (707/625) +
      Real.exp (-(1/5)) ^ 4 * (659/1250) := by
    simp only [bound, Fin.sum_univ_four, Fin.sum_univ_five, kap, tgt, limA]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf
  have p2 := pow_lt_pow_left₀ h1 (by norm_num) (two_ne_zero)
  have p3 := pow_lt_pow_left₀ h1 (by norm_num) (three_ne_zero)
  have p4 := pow_lt_pow_left₀ h1 (by norm_num) (four_ne_zero)
  rw [h3]
  norm_num at p2 p3 p4 ⊢
  linarith

theorem limA_symm (k j : Fin 5) : limA k j = limA j k := by
  rw [limA, limA, ← Int.natAbs_neg]; congr 2; ring

theorem bound_near : ∃ η : ℝ, 0 < η ∧ ∀ (A : Fin 5 → Fin 5 → ℝ) (a : Fin 4 → Fin 5 → ℝ),
    (∀ k j, |A k j - limA k j| ≤ η) → (∀ c k, |a c k - tgt c k| ≤ η) →
      2 < ∑ c, bound (kap c) A (a c) := by
  obtain ⟨F, hFd⟩ : ∃ F : (Fin 5 → Fin 5 → ℝ) × (Fin 4 → Fin 5 → ℝ) → ℝ, ∀ z, F z =
      ∑ c, bound (kap c) z.1 (z.2 c) := ⟨_, fun _ => rfl⟩
  have hF : Continuous F := by rw [funext hFd]; simp only [bound]; fun_prop
  have h0 : 2 < F (limA, tgt) := by rw [hFd]; exact bound_limit
  have h1 : ∀ᶠ z in 𝓝 (limA, tgt), 2 < F z := hF.continuousAt.eventually_const_lt h0
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.mp h1
  have hε2 : 0 ≤ ε/2 := by positivity
  refine ⟨ε/2, by positivity, fun A a hA ha => ?_⟩
  have e1 : dist A limA ≤ ε/2 :=
    (dist_pi_le_iff hε2).2 fun k => (dist_pi_le_iff hε2).2 fun j => by
      rw [Real.dist_eq]; exact hA k j
  have e2 : dist a tgt ≤ ε/2 :=
    (dist_pi_le_iff hε2).2 fun c => (dist_pi_le_iff hε2).2 fun k => by
      rw [Real.dist_eq]; exact ha c k
  have h3 : dist (A, a) (limA, tgt) < ε := by
    rw [Prod.dist_eq]; exact (max_le e1 e2).trans_lt (half_lt_self hε)
  have h4 := h2 h3
  rwa [hFd] at h4

end OracleCount.LocalMinimax
