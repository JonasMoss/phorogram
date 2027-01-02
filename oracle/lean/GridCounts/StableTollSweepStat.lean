module
public import GridCounts.StableTollSweepMeas
public import GridCounts.StableTollPick
import Mathlib.Tactic

/-! # Sliding windows at both signs of the price

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The dyadic change records the sum of every local second difference.
Normalization uses window length, independently of the mesh.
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

def tollSweepStat (k : ℕ) (u : ℝ) (N : ℕ) (h : ℝ) (p : Path × Path) :=
  (tollSweepValue k u h N p + tollSweepValue k u (-h) N p)/h

theorem tollSweepStat.diff (hh : 0 < h)
    (hf : uniqueFirst (latticeSites 0 u) (fee (linePath p) id 0))
    (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (ox : BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j) (N : ℕ) :
    let G := tollSweepBend (latticeSites 0 u) (linePath p) x j N
    let v := linePrice u (h/2)
    G v + G (-v) = h*(tollSweepStat k u N h p - tollSweepStat k u N (h/2) p) := by
  intro G v
  have h₁ : linePrice u h = 2*v := by unfold v linePrice; ring
  have h₂ : linePrice u (-h) = 2*(-v) := by unfold v linePrice; ring
  have h₃ : linePrice u (-(h/2)) = -v := by unfold v linePrice; ring
  unfold tollSweepStat
  simp only [tollSweepValue_eq hf hx ox,h₁,h₂,h₃,show linePrice u (h/2) = v from rfl]
  unfold G
  rw [tollSweepBend.eq,tollSweepBend.eq]
  field_simp
  ring

theorem tollSweepStat.mono (hu : 0 < u) (hk : 0 < k) {N : ℕ} (hN : 0 < N) (hh : 0 < h) :
    ∀ᵐ p ∂lineLaw, tollSweepStat k u N (h/2) p ≤ tollSweepStat k u N h p := by
  have hc : (latticeSites 0 u).Countable := Set.countable_range _
  filter_upwards [uniqueFirst_ae hc 0] with p hp
  obtain ⟨x,hl,hr,ox⟩ := lineBins_attained hk hu 0 p
  rw [show linePrice u 0 = 0 by simp [linePrice]] at ox
  have hx := ox.route hl hr
  have hs := sampleSites_finite 0 0 (u*k) hu
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hh
  rw [← tollSweepStat.diff hh hp hx ox]
  exact add_nonneg (hx.toll_sweep_bend hs ox hN _) (hx.toll_sweep_bend hs ox hN _)

theorem tollSweepStat.bound (hu : 0 < u) (hk : 0 < k) (ht : t = (1/u)^((1:ℝ)/5))
    (hh : 0 < h) (hh' : h < 1)
    (hf : uniqueFirst (latticeSites 0 u) (fee (linePath p) id 0))
    (hx : Route (latticeSites 0 u) 0 (u*k) x j)
    (ox : BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j)
    (hn : (lineBins k u (-1) p:ℝ) ≤ B*t) (N : ℕ) :
    tollSweepStat k u N h p ≤ 2*B*((N:ℝ)*u) := by
  have hs := sampleSites_finite 0 0 (u*k) hu
  have h₁ (β) (hβ : |β| = h) : tollSweepValue k u β N p ≤ (N:ℝ)*(B*h*u) := by
    rw [tollSweepValue_eq hf hx ox]
    have hg := hx.toll_gain_bound ox hu hk ht (hβ.trans_lt hh') hn
    rw [hβ] at hg
    refine (hx.toll_sweep hs (linePath p) (linePrice u β) (K:=N)
      (f:=fun i => min (i+N) j) (fun i hi => ⟨le_min (Nat.le_add_right ..) hi.le,le_rfl⟩)).trans ?_
    exact mul_le_mul_of_nonneg_left hg (by positivity)
  unfold tollSweepStat
  rw [div_le_iff₀ hh]
  linarith only [h₁ h (abs_of_pos hh),h₁ (-h) ((abs_neg _).trans (abs_of_pos hh))]



end OracleCount.GridCone
