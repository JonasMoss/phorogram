module

public import BrownianRange.Drift
public import BrownianRange.Least
public import BrownianRange.Certificate
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! # The distance from a path to its polygon

At a fixed time t the squared distance is at most a function `price` of the path, not depending on the
partition, plus a charge whose integral over a bin is a multiple of the cube of its length. The mean
of `price` is bounded in `BothSigns`. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open Penalised.Local (Path wiener wiener_brownian)

variable {D : Finset ℝ} {H T t u v : ℝ}

/-- One sign: split the slope H into dH before t and (1-d)H after t, d in D. -/
def half (D : Finset ℝ) (hD : D.Nonempty) (H T σ t : ℝ) (W : Path) : ℝ :=
  least D hD (fun d => dmax (look σ t W) (d*H) t)
    (fun d => dmax (ahead σ t W) ((1-d)*H) (T-t)^2)

def price (D : Finset ℝ) (hD : D.Nonempty) (H T t : ℝ) (W : Path) : ℝ :=
  max (half D hD H T 1 t W) (half D hD H T (-1) t W)

theorem half_continuous (hD : D.Nonempty) (H T σ : ℝ) :
    Continuous fun p : ℝ × Path => half D hD H T σ p.1 p.2 := by
  refine least_continuous hD (fun d => ?_) fun d => ?_
  · refine dmax_continuous (F := fun (p : ℝ × Path) => look σ p.1 p.2) ?_ (by fun_prop) _
    unfold look Function.uncurry; fun_prop
  · refine (dmax_continuous (F := fun (p : ℝ × Path) => ahead σ p.1 p.2) ?_ (by fun_prop) _).pow 2
    unfold ahead Function.uncurry; fun_prop

theorem price_continuous (hD : D.Nonempty) (H T : ℝ) :
    Continuous fun p : ℝ × Path => price D hD H T p.1 p.2 :=
  (half_continuous hD H T 1).max (half_continuous hD H T (-1))

theorem price_nonneg (hD : D.Nonempty) (H T t : ℝ) (W : Path) : 0 ≤ price D hD H T t W :=
  le_max_of_le_left (least_nonneg hD fun _ => sq_nonneg _)

/-! ### The bound on one path -/

private theorem cauchy {A B κ y θ L : ℝ} (hL : 0 < L)
    (hθ : (κ*(1-κ))^2 ≤ θ * (1 - L*(1-2*(κ*(1-κ))))) (hs : 0 < 1 - L*(1-2*(κ*(1-κ)))) :
    (κ*A + (1-κ)*B + κ*(1-κ)*y)^2 ≤ (A^2 + B^2)/L + θ*y^2 := by
  set k := κ*(1-κ) with hk
  set s := 1 - L*(1-2*k) with hs'
  set x := κ*A + (1-κ)*B with hx
  have h1 : k^2/s ≤ θ := (div_le_iff₀ hs).2 hθ
  have hp : 0 < 1-2*k := by rw [hk]; nlinarith [sq_nonneg (2*κ-1)]
  have ha : 0 < 1-s := by rw [hs']; have := mul_pos hL hp; linarith
  have h3 : 0 ≤ (1-s)*(A^2+B^2) - L*x^2 := by
    have : (1-s)*(A^2+B^2) - L*x^2 = L*((1-κ)*A - κ*B)^2 := by rw [hs', hx, hk]; ring
    rw [this]; positivity
  have h2 : (x + k*y)^2 ≤ (A^2 + B^2)/L + k^2/s*y^2 := by
    rw [← sub_nonneg]
    have e : (A^2 + B^2)/L + k^2/s*y^2 - (x + k*y)^2 =
        (s*((1-s)*(A^2+B^2) - L*x^2) + L*(s*x - (1-s)*(k*y))^2)/((1-s)*L*s) := by
      field_simp; ring
    rw [e]; positivity
  linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg y)]

private theorem half_ge (hD : D.Nonempty) {L θ σ κ : ℝ} (hL : 0 < L) {W : Path}
    (hu : 0 ≤ u) (hut : u ≤ t) (htv : t ≤ v) (hv : v ≤ T)
    (hu' : t-u = (1-κ)*(v-u)) (hv' : v-t = κ*(v-u)) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hθ : (κ*(1-κ))^2 ≤ θ * (1 - L*(1-2*(κ*(1-κ))))) (hs : 0 < 1 - L*(1-2*(κ*(1-κ))))
    (h0 : 0 ≤ κ * look σ t W (t-u) + (1-κ) * ahead σ t W (v-t)) :
    (κ * look σ t W (t-u) + (1-κ) * ahead σ t W (v-t))^2 ≤
      half D hD H T σ t W / L + θ*(H*(v-u))^2 := by
  obtain ⟨d, _, he⟩ := D.exists_mem_eq_inf' hD fun d => dmax (look σ t W) (d*H) t^2 +
    dmax (ahead σ t W) ((1-d)*H) (T-t)^2
  rw [half, least, he]
  refine le_trans (pow_le_pow_left₀ h0 ?_ 2) (cauchy hL hθ hs)
  have h1 := le_dmax (f := look σ t W) (by unfold look; fun_prop) (d*H) (sub_nonneg.2 hut)
    (show t-u ≤ t by linarith)
  have h2 := le_dmax (f := ahead σ t W) (by unfold ahead; fun_prop) ((1-d)*H) (sub_nonneg.2 htv)
    (show v-t ≤ T-t by linarith)
  have h3 := mul_le_mul_of_nonneg_left h1 hκ
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hκ1)
  refine (add_le_add h3 h4).trans (le_of_eq ?_)
  rw [hu', hv']; ring

/-- **The squared distance at a fixed time.** -/
theorem chord_le (hD : D.Nonempty) {L θ : ℝ} (hL : 0 < L) {W : Path} (H : ℝ)
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ T) (ht : t ∈ Icc u v)
    (hθ : ((v-t)*(t-u)/(v-u)^2)^2 ≤ θ * (1 - L*(1-2*((v-t)*(t-u)/(v-u)^2))))
    (hs : 0 < 1 - L*(1-2*((v-t)*(t-u)/(v-u)^2))) :
    (chord W u v t - W t)^2 ≤ price D hD H T t W / L + θ*(H*(v-u))^2 := by
  have hd := sub_pos.2 huv
  set κ := (v-t)/(v-u) with hκ
  have e1 : v-t = κ*(v-u) := by rw [hκ]; field_simp
  have e2 : t-u = (1-κ)*(v-u) := by linarith
  have e3 : (v-t)*(t-u)/(v-u)^2 = κ*(1-κ) := by rw [e1, e2]; field_simp
  rw [e3] at hθ hs
  have h0 : 0 ≤ κ := div_nonneg (sub_nonneg.2 ht.2) hd.le
  have h1 : κ ≤ 1 := (div_le_one hd).2 (by linarith [ht.1])
  have e4 (σ : ℝ) : κ * look σ t W (t-u) + (1-κ) * ahead σ t W (v-t) = σ * (chord W u v t - W t) := by
    rw [chord, e1, e2]
    unfold look ahead
    rw [show t - (1-κ)*(v-u) = u by linarith, show t + κ*(v-u) = v by linarith]
    field_simp; ring
  have ht0 := hu.trans ht.1
  have htT := ht.2.trans hv
  rcases le_total 0 (chord W u v t - W t) with h | h
  · have h2 := half_ge (H := H) hD (σ := 1) hL (W := W) hu ht.1 ht.2 hv e2 e1 h0 h1 hθ hs
      (by rw [e4]; linarith)
    rw [e4, one_mul] at h2
    refine h2.trans ?_
    gcongr
    exact le_max_left _ _
  · have h2 := half_ge (H := H) hD (σ := -1) hL (W := W) hu ht.1 ht.2 hv e2 e1 h0 h1 hθ hs
      (by rw [e4]; linarith)
    rw [e4, neg_one_mul, neg_sq] at h2
    refine h2.trans ?_
    gcongr
    exact le_max_right _ _

end OracleCount.BrownianRange
