module
public import GridCounts.StableTollPick
import Mathlib.Tactic

/-! # A price statistic summing the gains at every endpoint

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The two signs share the same reference path. After division by the
positive price, the dyadic drop is exactly a sum of nonnegative terms.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u h t A B ε q R η : ℝ} {k j N K i b m : ℕ} {p : Path × Path}
    {x y : ℕ → ℝ}

def tollStatistic (k : ℕ) (u : ℝ) (N : ℕ) (h : ℝ) (p : Path × Path) :=
  (tollArea k u h N p + tollArea k u (-h) N p)/h

def tollPrefixSum (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j N : ℕ) (v : ℝ) :=
  ∑ a ∈ range (N+1), tollBend S W x v (min a j)

theorem tollStatistic.diff (hh : 0 < h)
    (hf : uniqueFirst (latticeSites 0 u) (fee (linePath p) id 0))
    (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (ox : BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j) (N : ℕ) :
    let G := tollPrefixSum (latticeSites 0 u) (linePath p) x j N
    let v := linePrice u (h/2)
    G v + G (-v) = h*(tollStatistic k u N h p - tollStatistic k u N (h/2) p) := by
  intro G v
  have h₁ : linePrice u h = 2*v := by unfold v linePrice; ring
  have h₂ : linePrice u (-h) = 2*(-v) := by unfold v linePrice; ring
  have h₃ : linePrice u (-(h/2)) = -v := by unfold v linePrice; ring
  unfold tollStatistic
  simp only [tollArea_eq hf hx ox,h₁,h₂,h₃,show linePrice u (h/2) = v from rfl]
  unfold G tollPrefixSum tollBend
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum]
  field_simp
  ring

theorem tollStatistic.mono (hu : 0 < u) (hk : 0 < k) (N : ℕ) (hh : 0 < h) :
    ∀ᵐ p ∂lineLaw, tollStatistic k u N (h/2) p ≤ tollStatistic k u N h p := by
  have hc : (latticeSites 0 u).Countable := Set.countable_range _
  filter_upwards [uniqueFirst_ae hc 0] with p hp
  obtain ⟨x,hl,hr,ox⟩ := lineBins_attained hk hu 0 p
  rw [show linePrice u 0 = 0 by simp [linePrice]] at ox
  have hx := ox.route hl hr
  have hs := sampleSites_finite 0 0 (u*k) hu
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hh
  rw [← tollStatistic.diff hh hp hx ox]
  exact add_nonneg (hx.toll_bend_sum hs ox _ _) (hx.toll_bend_sum hs ox _ _)

theorem tollStatistic.bound (hu : 0 < u) (hk : 0 < k) (ht : t = (1/u)^((1:ℝ)/5))
    (hh : 0 < h) (hh' : h < 1)
    (hf : uniqueFirst (latticeSites 0 u) (fee (linePath p) id 0))
    (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (ox : BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j)
    (hn : (lineBins k u (-1) p:ℝ) ≤ B*t) (N : ℕ) :
    tollStatistic k u N h p ≤ 2*B*((N+1:ℝ)*u) := by
  have hs := sampleSites_finite 0 0 (u*k) hu
  have h₁ (β) (hβ : |β| = h) : tollArea k u β N p ≤ (N+1:ℝ)*(B*h*u) := by
    rw [tollArea_eq hf hx ox]
    have hg := hx.toll_gain_bound ox hu hk ht (hβ.trans_lt hh') hn
    rw [hβ] at hg
    refine (sum_le_sum fun a _ => (hx.toll_gain_mono hs (min_le_right a j) le_rfl
      (fee (linePath p) id (linePrice u β))).trans hg).trans_eq ?_
    simp
  unfold tollStatistic
  rw [div_le_iff₀ hh]
  linarith only [h₁ h (abs_of_pos hh),h₁ (-h) ((abs_neg _).trans (abs_of_pos hh))]

end OracleCount.GridCone
