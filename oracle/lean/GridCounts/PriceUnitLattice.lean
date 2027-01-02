module
public import GridCounts.PriceUnitDrift
public import GridCounts.GMomentLattice
import Mathlib.Tactic

/-! # A lattice bound independent of the boundary location

For oracle/notes/ratio-one-general.md §3, (3.2). Take the auxiliary
density 1/2+x at x=1/2, whose value and slope are both one. Compare
the Gaussian increment laws on a box as in the proof of (5.3).
-/

open Real Set MeasureTheory ProbabilityTheory Filter OracleCount.Penalised.Local
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone


private theorem unit_grid {T Λ : ℝ} (hT : 6 ≤ T) (hΛ : 1 ≤ Λ)
    {k : ℕ} (hk : (k:ℝ) ≤ 3*Λ) :
    ∃ r : ℝ, ∃ t : Fin (k+1) → Icc (1/2 : ℝ) r, WindowGrid T Λ (1/2) 3 t := by
  have ht : 0 < T := by linarith
  have hl := zero_lt_one.trans_le hΛ
  have hw : (k:ℝ)/Λ/T ≤ 3/T :=
    div_le_div_of_nonneg_right ((div_le_iff₀ hl).mpr hk) ht.le
  let r : ℝ := 1/2 + (k:ℝ)/Λ/T
  let t : Fin (k+1) → Icc (1/2 : ℝ) r := fun i =>
    ⟨1/2 + (i.val:ℝ)/Λ/T,le_add_of_nonneg_right (by positivity),
      add_le_add_right (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)) hl.le) ht.le) _⟩
  have hw' : 3/T ≤ 1/2 := (div_le_iff₀ ht).mpr (by linarith)
  refine ⟨r,t,ht,hl,by norm_num,by unfold r; linarith,sub_le_self _ (by positivity),
    add_le_add_right hw _,?_,?_,?_⟩
  · simp [t]
  · simp [t,r]
  · intro i
    simp only [t,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
    field_simp
    ring

private theorem unit_box_remainder {n k : ℕ} (hn : 0 < n) (hkn : (k:ℝ) ≤ n) :
    (k:ℝ)^2 * ((k:ℝ)*(4/(n:ℝ)^4)) ≤ 4 := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ ≤ (n:ℝ)^2 * ((n:ℝ)*(4/(n:ℝ)^4)) := by gcongr
    _ = 4/(n:ℝ) := by field_simp
    _ ≤ 4 := div_le_self (by norm_num) h1


def UnitMoment (B Λ : ℝ) : Prop :=
  ∀ {k : ℕ} {β : ℝ}, 0 < k → (k:ℝ) ≤ 3*Λ → |β| ≤ 1 →
    (∫ z, unitMax Λ (β*Λ^(-(6:ℝ)/5)) z ^ 2 ∂
      (normalProduct (0 : Fin k → ℝ) (fun _ => (1/Λ).toNNReal)).map gridPath) ≤ B

theorem unit_lattice_second {G : ℕ → ℝ} {a : ℝ}
    (hg : SampleRegime cubeTime G) (ha : a < 7/11)
    (hG : ∀ᶠ n : ℕ in atTop, G n ≤ (n:ℝ)^a) :
    ∃ B > (0:ℝ), ∀ᶠ n in atTop, UnitMoment B (G n/cubeTime n) := by
  have : IsProbabilityMeasure (densLaw density) := inferInstanceAs (IsProbabilityMeasure linearLaw)
  have hf : ContDiffOn ℝ 1 density (Icc 0 1) := by unfold density; fun_prop
  have hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < density x := fun _ h => by unfold density; linarith [h.1]
  have hd (x : ℝ) : HasDerivAt density 1 x := (hasDerivAt_id' x).const_add _
  have hl : LipschitzOnWith 0 (derivWithin density (Icc 0 1)) (Icc 0 1) := by
    have he (x) (hx : x ∈ Icc (0:ℝ) 1) :=
      (hd x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simp [he x hx,he y hy]
  have hR : (0:ℝ) ≤ 3 := by norm_num
  obtain ⟨C,hC,hcell⟩ := moment_cells hf hp hl hR
  obtain ⟨B,hB,hbudget⟩ := unit_drift_second hf hp hg ha hG hR
  refine ⟨exp 1 * B + 4,by positivity,?_⟩
  filter_upwards [hbudget,moment_box_rate hg ha hG 3 C hR hC.le,moment_mesh hg 3,
    hg.fine.eventually_ge_atTop 1,eventually_gt_atTop 0] with n hbn hr hmesh hΛ hn
  intro k β hk hsize hβ
  obtain ⟨r,t,ht⟩ := unit_grid (by linarith [hmesh.1] : 6 ≤ cubeTime n) hΛ hsize
  obtain ⟨hv,hw,hv',hm⟩ := hcell ht hΛ (by constructor <;> norm_num)
  obtain ⟨hlog,hd',hgrid⟩ := hr
  let Λ := G n/cubeTime n
  let p := β*Λ^(-(6:ℝ)/5)
  let F := fun z : Fin k → ℝ => unitMax Λ p (gridPath z) ^ 2
  have hme := (measurable_unitMax (k := k) ht.mesh p).pow_const 2
  have hF : Measurable F := hme.comp measurable_gridPath
  have hc := moment_compare hv hw (div_nonneg hC.le ht.time.le) hd' hn hlog
    (hgrid k ht.size) hv' hm F hF (fun _ => sq_nonneg _) (fun z =>
      pow_le_pow_left₀ (unitMax_nonneg ht.mesh p _) (unitMax_bound hΛ p _) 2)
  have hU := hbn ht hk hβ
  have hkn := ht.cells_le hmesh.1 hmesh.2
  have he : refVariance k density (1/2) Λ = fun _ => (1/Λ).toNNReal := by
    funext i
    norm_num [refVariance,density]
  rw [show deriv density (1/2) = 1 from (hd _).deriv,he] at hc
  rw [integral_map measurable_gridPath.aemeasurable hme.aestronglyMeasurable] at hU ⊢
  exact hc.trans (add_le_add (mul_le_mul_of_nonneg_left hU (exp_pos 1).le)
    (unit_box_remainder hn hkn))

end OracleCount.GridCone
