module
public import RegularSecond.AIC.LogCov
public import RegularSecond.AIC.LogLinear

/-! # A common Gaussian vector for the tilted likelihood comparison
See oracle/notes/regular-ranking.md sections 13.3 and 15.4. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}

def heightLog (f : ℝ → ℝ) (m j : ℕ) := log (m*pr f m j)

def vec (f : ℝ → ℝ) (n M m : ℕ) (i : Fin M) :=
  √n * √(pr f M i) / n * (heightLog f M i - heightLog f m (block M m i))

def tiltMat (f : ℝ → ℝ) (n M m : ℕ) (t : ℝ) := (-(1+t)) • mat f n M m

def fluct (f : ℝ → ℝ) (n M m : ℕ) (t : ℝ) :=
  gForm (tiltMat f n M m t) (vec f n M m)

private theorem expand (hm : 0 < m) (hM : 0 < M) (hd : m ∣ M) (w : Fin M → ℝ) :
    empirical m (grid f n M m (white f n M w)) (pr f m) =
      -base f m + ∑ i : Fin M, √n * √(pr f M i) / n *
        heightLog f m (block M m i) * w i := by
  simp only [empirical,grid,base,neg_neg,add_mul,sum_add_distrib]
  congr 1
  simp_rw [block_inc hm hM hd, sum_div, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (block M m i) (mem_range.mpr (block_lt hm hM hd i.isLt))]
  · rw [ite_eq_left rfl,heightLog]; ring
  · intro j _ h
    simp [Ne.symm h]

theorem fluct_eq (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hm : 0 < m) (hM : 0 < M)
    (hd : m ∣ M) (hn : 0 < n) (w : Fin M → ℝ) (t : ℝ) :
    bridgeScore f n M m (white f n M w) - t*bridgeLoss f n M m (white f n M w) =
      (1-t)*(bias f m + m/(2*n:ℝ)) + fluct f n M m t w -
      ((∫ x in (0:ℝ)..1, f x * log (f x)) + 1/n +
        ∑ i : Fin M, √n * √(pr f M i) / n * heightLog f M i * w i) := by
  have e : fluct f n M m t w = -(1+t)*gForm (mat f n M m) 0 w +
      ∑ i, vec f n M m i * w i := by
    rw [fluct,tiltMat,← Maxima.gForm_smul]
    simp [gForm]
  rw [e,matrix_form hf hc hb hm hM hd hn,bridgeScore,bridgeLoss,expand hm hM hd]
  simp only [vec,mul_sub,sub_mul,sum_sub_distrib,bias]
  ring

theorem gap_eq (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (hm : 0 < m) (hk : 0 < k) (hM : 0 < M)
    (hd : m ∣ M) (he : k ∣ M) (hn : 0 < n) (w : Fin M → ℝ) (t : ℝ) :
    tiltedGap f n M m k t (gcum f n M w) =
      (1-t)*((bias f m + m/(2*n:ℝ)) - (bias f k + k/(2*n:ℝ))) +
      fluct f n M m t w - fluct f n M k t w -
      white f n M w M / n * (bias f m - bias f k) := by
  have h := tilted_gap_white hf hc hb hm hk hM hd he n w t
  rw [eq_sub_iff_add_eq.mpr h.symm,tiltedGap]
  linarith only [fluct_eq hf hc hb hm hM hd hn w t,fluct_eq hf hc hb hk hM he hn w t]

theorem tilt_cov (f : ℝ → ℝ) (n M m k : ℕ) (t : ℝ) :
    gCov (tiltMat f n M m t) (vec f n M m) (tiltMat f n M k t) (vec f n M k) =
      (1+t)^2 * gCov (mat f n M m) 0 (mat f n M k) 0 +
        ∑ i, vec f n M m i * vec f n M k i := by
  have e := Maxima.gCov_smul (-(1+t)) (-(1+t)) (mat f n M m) (mat f n M k) 0 0
  simp only [smul_zero,← sq,neg_sq] at e
  rw [← e]
  simp [gCov,tiltMat]

end OracleCount.RegularSecond.AIC.LogScore
