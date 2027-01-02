module

public import Penalised.Series
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! The maximum score along a deterministic perturbation is convex.
At a differentiability point every active tiling has the same response. -/

open Filter
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def probe (r : ℝ) : Path := ⟨fun x => min (max x 0) r, by fun_prop⟩

def best (θ p : ℝ) (n : ℕ) (W : Path) :=
  baseline W θ 0 n - value θ p 0 n W

theorem best_measurable (θ p : ℝ) (n : ℕ) : Measurable (best θ p n) := by
  have hi : Continuous (fun W : Path => ∫ x in (0:ℝ)..n, W x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (W : Path) x => W x) (by exact continuous_eval) _ _
  have hb : Continuous (fun W : Path => baseline W θ 0 n) := by
    unfold baseline
    fun_prop
  exact hb.measurable.sub (value_measurable θ p 0 n)

variable {θ p r : ℝ} {n : ℕ} {W : Path} {l k : List Bin}

theorem score_le_best (hl : Tiles 0 n l) (θ p : ℝ) (W : Path) :
    total (score W θ p) l ≤ best θ p n W := by
  unfold best
  linarith [value_le θ p 0 W hl, hl.cost_score W θ p]

theorem score_eq_best (hl : Tiles 0 n l)
    (hl' : total (cost W θ p 0) l = value θ p 0 n W) :
    total (score W θ p) l = best θ p n W := by
  unfold best
  linarith [hl.cost_score W θ p]

private def response (W : Path) (θ r : ℝ) (e : Bin) :=
  fitted W θ e * (min e.2 r - min e.1 r)

private theorem expansion {a b : ℝ} (h : Tiles a b l) (ha : 0 ≤ a) (W : Path)
    (θ p r t : ℝ) :
    total (score (W + t • probe r) θ p) l =
      total (score W θ p) l + t * (2 * total (response W θ r) l) +
      t^2 * total (noise (probe r)) l := by
  induction h with
  | nil => simp [total]
  | @cons a b c l hab _ ih =>
    have hb : 0 ≤ b := by linarith
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih hb]
    simp only [score, observation, add_apply, smul_apply,
      smul_eq_mul, response, fitted, noise, probe, ContinuousMap.coe_mk,
      max_eq_left ha, max_eq_left hb, div_eq_mul_inv]
    ring

private theorem sq_weight_nonneg {a b : ℝ} (h : Tiles a b l) (Y : Path) :
    0 ≤ total (noise Y) l := by
  induction h with
  | nil => simp [total]
  | cons hab _ ih =>
    exact add_nonneg (div_nonneg (sq_nonneg _) (sub_nonneg.mpr (by linarith))) ih

theorem best_convex (θ p : ℝ) (n : ℕ) (W : Path) (r : ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ => best θ p n (W + t • probe r)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ u v hu hv huv
  simp only [smul_eq_mul]
  obtain ⟨l,h,h'⟩ := attained θ p 0 n (W + (u*x+v*y) • probe r)
  rw [← score_eq_best h h'.symm]
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (score_le_best h θ p (W + x • probe r)) hu)
    (mul_le_mul_of_nonneg_left (score_le_best h θ p (W + y • probe r)) hv))
  rw [expansion h le_rfl, expansion h le_rfl, expansion h le_rfl]
  have hs : (u*x+v*y)^2 ≤ u*x^2+v*y^2 := by
    have hm := mul_nonneg (mul_nonneg hu hv) (sq_nonneg (x-y))
    linear_combination hm + (u*x^2+v*y^2) * huv
  linear_combination mul_le_mul_of_nonneg_right hs (sq_weight_nonneg h (probe r))
    - total (score W θ p) l * huv

private theorem active_deriv
    (hd : DifferentiableAt ℝ (fun t : ℝ => best θ p n (W + t • probe r)) 0)
    (hl : Tiles 0 n l) (hl' : total (cost W θ p 0) l = value θ p 0 n W) :
    deriv (fun t : ℝ => best θ p n (W + t • probe r)) 0 = 2 * total (response W θ r) l := by
  let U := fun t : ℝ => best θ p n (W + t • probe r)
  let T := fun t : ℝ => total (score (W + t • probe r) θ p) l
  have hmin : IsLocalMin (U - T) 0 := by
    apply IsMinOn.isLocalMin (s := Set.univ) _ Filter.univ_mem
    intro t _
    simp only [Pi.sub_apply, U, T, zero_smul, add_zero, score_eq_best hl hl', sub_self]
    exact sub_nonneg.mpr (score_le_best hl θ p _)
  have ht : HasDerivAt T (2 * total (response W θ r) l) 0 := by
    have he := fun t => expansion hl le_rfl W θ p r t
    have hid := hasDerivAt_id' (0:ℝ)
    unfold T
    simp_rw [he]
    convert (((hid.mul_const (2 * total (response W θ r) l)).const_add (total (score W θ p) l)).add
      ((hid.pow 2).mul_const (total (noise (probe r)) l))) using 1
    norm_num
  exact sub_eq_zero.mp (hmin.hasDerivAt_eq_zero (hd.hasDerivAt.sub ht))

theorem probe_eq
    (hd : DifferentiableAt ℝ (fun t : ℝ => best θ p n (W + t • probe r)) 0)
    (hl : Tiles 0 n l) (hk : Tiles 0 n k)
    (hl' : total (cost W θ p 0) l = value θ p 0 n W)
    (hk' : total (cost W θ p 0) k = value θ p 0 n W) :
    total (fun e => fitted W θ e * (min e.2 r - min e.1 r)) l =
      total (fun e => fitted W θ e * (min e.2 r - min e.1 r)) k := by
  change total (response W θ r) l = total (response W θ r) k
  linarith [active_deriv hd hl hl', active_deriv hd hk hk']

end OracleCount.Penalised.Local
