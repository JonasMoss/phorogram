module
public import GridCounts.JumpTieSlice
public import GridCounts.TieMeasurable
public import GridCounts.TieNormal
import Mathlib.Tactic

/-! # Expected number of near ties on a finite Brownian grid

For oracle/notes/ratio-one-general.md §1, hypothesis (J), and §5,
Step 3a(c,d). Transfer the zero-price site test to independent
increments of variance u, then sum the one-site probabilities.
-/

open Real Set MeasureTheory ProbabilityTheory OracleCount.Penalised.Local
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {u d ε z : ℝ} {k : ℕ}

/-- Count the sites with both classes of paths nonempty and the two
minimum costs within 2ε. Endpoints cannot pass the test. -/
def jumpTies (k : ℕ) {u : ℝ} (hu : 0 < u) (d ε : ℝ) (p : Path × Path) : ℝ :=
  ((tieSites (sampleSites_finite 0 0 (u*k) hu) d ε (fee (linePath p) id 0)).card:ℝ)

theorem measurable_jumpTies (k : ℕ) (hu : 0 < u) (d ε : ℝ) :
    Measurable (jumpTies k hu d ε) :=
  measurable_tieSites_card (F := fun p => fee (linePath p) id 0) _
    (fun _ _ _ _ _ => by unfold fee energy linePath; fun_prop)

theorem integrable_jumpTies (k : ℕ) (hu : 0 < u) (d ε : ℝ) :
    Integrable (jumpTies k hu d ε) lineLaw :=
  integrable_tieSites_card (F := fun p => fee (linePath p) id 0) _
    (fun _ _ _ _ _ => by unfold fee energy linePath; fun_prop) _

theorem jumpTies_nonneg (k : ℕ) (hu : 0 < u) (d ε : ℝ) (p : Path × Path) :
    0 ≤ jumpTies k hu d ε p := Nat.cast_nonneg _

private theorem jump_test (hu : 0 < u) (p : Path × Path) :
    SiteTie (latticeSites 0 u) 0 (u*k) z d ε (fee (linePath p) id 0) ↔
    SiteTie (latticeSites 0 u) 0 (u*k) z d ε
      (fee (readGrid (1/u) (lineGrid k 0 u p)) id 0) := by
  let Y := readGrid (1/u) (lineGrid k 0 u p)
  have hy {a : ℝ} (ha : a ∈ latticeSites 0 u ∩ Icc 0 (u*k)) :
      Y a = linePath p a - linePath p 0 := by
    obtain ⟨i,rfl⟩ := jump_site_index hu ha
    unfold Y
    rw [jump_readGrid hu,lineGrid,zero_add]
  have hc (P : (ℕ → ℝ) → ℕ → Prop) :
      routeCosts (latticeSites 0 u) 0 (u*k) P (fee (linePath p) id 0) =
      routeCosts (latticeSites 0 u) 0 (u*k) P (fee Y id 0) := by
    ext v
    rw [mem_routeCosts,mem_routeCosts]
    refine exists_congr fun x => exists_congr fun j => and_congr_right fun hx => ?_
    rw [hx.cost_eq (F := fee (linePath p) id 0) (G := fee Y id 0)
      fun a ha b hb _ => by simp only [fee,energy,hy ha,hy hb,sub_sub_sub_cancel_right]]
  unfold SiteTie
  rw [hc,hc]

theorem jump_tie_site (k : ℕ) (hu : 0 < u) (hd : 0 < d) (he : 0 ≤ ε) (z : ℝ) :
    lineLaw.real {p | SiteTie (latticeSites 0 u) 0 (u*k) z d ε (fee (linePath p) id 0)} ≤
      exp 1 * (2*((d/u+1)+(d/u+1)) * (4*√(ε*d))) / √u := by
  have hs := sampleSites_finite 0 0 (u*k) hu
  let E := {Y : Fin (k+1) → ℝ |
    SiteTie (latticeSites 0 u) 0 (u*k) z d ε (fee (readGrid (1/u) Y) id 0)}
  have hE : MeasurableSet E := measurableSet_siteTie
    (F := fun Y => fee (readGrid (1/u) Y) id 0) hs
    (fun _ _ _ _ _ => by unfold fee energy readGrid; fun_prop)
  have hset : {p | SiteTie (latticeSites 0 u) 0 (u*k) z d ε (fee (linePath p) id 0)} =
      lineGrid k 0 u ⁻¹' E := Set.ext fun p => jump_test hu p
  have hl := lineGrid_law k 0 hu
  rw [hset,← map_measureReal_apply hl.measurable hE,hl.map_eq,
    map_measureReal_apply measurable_gridPath hE]
  by_cases hx : (gridPath ⁻¹' E).Nonempty
  · obtain ⟨Y,hY⟩ := hx
    have hz := (SiteTie.sites hY hs).1
    obtain ⟨i,j,hij,hshift⟩ := jump_shift hu hz
    have hv (_ : Fin k) : 0 < u.toNNReal := Real.toNNReal_pos.mpr hu
    have hu' : u ≤ (u.toNNReal:ℝ) := Real.le_coe_toNNReal _
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    refine normalProduct_fiber hv hu hu' hu' hij (hE.preimage measurable_gridPath) ?_
    intro v
    exact line_tie_volume hs hu hd he ⟨hz.1,Ioo_subset_Icc_self hz.2⟩ _ _ (hshift v)
  rw [not_nonempty_iff_eq_empty.mp hx,measureReal_empty]
  positivity

theorem jump_tie_mean (hk : 0 < k) (hu : 0 < u) (hd : 0 < d) (he : 0 ≤ ε) :
    (∫ p, jumpTies k hu d ε p ∂lineLaw) ≤
      ((k:ℝ)+1) * (exp 1 * (2*((d/u+1)+(d/u+1)) * (4*√(ε*d))) / √u) := by
  have hs := sampleSites_finite 0 0 (u*k) hu
  have hc : (hs.toFinset.card:ℝ) ≤ (k:ℝ)+1 := by
    have hl : 0 ≤ u*k := (show 0 < u*k by positivity).le
    refine (tie_card_interval (a := 0) (one_div_pos.mpr hu) hl ?_).trans_eq ?_
    · intro a ha
      simpa only [one_div,inv_inv] using hs.mem_toFinset.mp ha
    · field_simp; ring
  unfold jumpTies
  rw [integral_tieSites_card (F := fun p => fee (linePath p) id 0) hs
    (fun _ _ _ _ _ => by unfold fee energy linePath; fun_prop)]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => jump_tie_site k hu hd he i)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end OracleCount.GridCone
