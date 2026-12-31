module

public import BrownianRange.Drift
public import BrownianRange.Couple
public import BrownianRange.Certificate
public import Penalised.FastScanClock
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! # The distance from a path to its polygon

At a fixed time t the squared distance is at most a function `price` of the path, not depending on the
partition, plus a charge whose integral over a bin is a multiple of the cube of its length. The mean
of `price` is bounded by the integral `worst` over the unit square. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open Penalised.Local (Path wiener wiener_brownian)
open Penalised.Extreme.Fast.ScanGaussian (advance advance_meas)
open Penalised.Extreme.Fast.ScanUnique (pastPath pastPath_meas pastPath_eq pastPath_future)

variable {D : Finset ℝ} {H T t u v : ℝ}

/-- One sign: split the slope H into dH before t and (1-d)H after t, d in D. -/
def half (D : Finset ℝ) (hD : D.Nonempty) (H T σ t : ℝ) (W : Path) : ℝ :=
  least D hD (fun d => dmax (look σ t W) (d*H) t)
    (fun d => dmax (ahead σ t W) ((1-d)*H) (T-t)^2)

def price (D : Finset ℝ) (hD : D.Nonempty) (H T t : ℝ) (W : Path) : ℝ :=
  max (half D hD H T 1 t W) (half D hD H T (-1) t W)

/-- The mean for the worst coupling. -/
def worst (D : Finset ℝ) (hD : D.Nonempty) (H : ℝ) : ℝ≥0∞ :=
  ∫⁻ v in Ioo (0:ℝ) 1, ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (max
    (least D hD (quant (fun d => 2*(d*H)) u) fun d => quant (fun d => 2*((1-d)*H)) v d^2)
    (least D hD (quant (fun d => 2*(d*H)) (1-u)) fun d => quant (fun d => 2*((1-d)*H)) (1-v) d^2))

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

/-! ### The mean -/

private theorem dmax_congr {f g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (d : ℝ) (h : ∀ s ∈ Icc 0 L, f s = g s) :
    dmax f d L = dmax g d L := by
  unfold dmax
  congr 1
  refine image_congr fun x hx => ?_
  simp only [h (L*x) ⟨mul_nonneg hL hx.1, mul_le_of_le_one_right hL hx.2⟩]

private theorem look_past (ht : 0 ≤ t) (d σ : ℝ) (W : Path) :
    dmax (look σ t (pastPath t W)) d t = dmax (look σ t W) d t :=
  dmax_congr ht d fun s hs => by
    unfold look
    rw [pastPath_eq W ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩, pastPath_eq W ⟨ht, le_rfl⟩]

private theorem ahead_adv (htT : t ≤ T) (d σ : ℝ) (W : Path) :
    dmax (ahead σ 0 (advance t W)) d (T-t) = dmax (ahead σ t W) d (T-t) :=
  dmax_congr (sub_nonneg.2 htT) d fun s hs => by
    simp [ahead, advance, max_eq_left hs.1]

private theorem least_comm (hD : D.Nonempty) (A B : ℝ → ℝ) :
    least D hD A (fun d => B d^2) = least D hD B (fun d => A d^2) := by
  unfold least; congr 1; funext d; ring

private theorem dm (σ d L t : ℝ) : Measurable fun W : Path => dmax (look σ t W) d L :=
  (dmax_continuous (F := fun (W : Path) => look σ t W) (by unfold look Function.uncurry; fun_prop)
    continuous_const _).measurable

private theorem dm' (σ d L t : ℝ) : Measurable fun W : Path => dmax (ahead σ t W) d L :=
  (dmax_continuous (F := fun (W : Path) => ahead σ t W) (by unfold ahead Function.uncurry; fun_prop)
    continuous_const _).measurable

private theorem half_eq (hD : D.Nonempty) (H σ : ℝ) (ht : 0 ≤ t) (htT : t ≤ T) (W : Path) :
    half D hD H T σ t W = least D hD (fun d => dmax (ahead σ 0 (advance t W)) ((1-d)*H) (T-t))
      (fun d => dmax (look σ t (pastPath t W)) (d*H) t^2) := by
  simp only [half, ahead_adv htT, look_past ht]
  exact least_comm hD _ _

theorem price_mean (hD : D.Nonempty) (hD1 : ∀ d ∈ D, 0 < d ∧ d < 1) (hH : 0 < H)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    ∫⁻ W, ENNReal.ofReal (price D hD H T t W) ∂wiener ≤ worst D hD H := by
  have hL := sub_nonneg.2 htT
  let c : ℝ → ℝ := fun d => 2*(d*H)
  let c' : ℝ → ℝ := fun d => 2*((1-d)*H)
  let A : ℝ → Path → ℝ → ℝ := fun σ q d => dmax (ahead σ 0 q) ((1-d)*H) (T-t)
  let L : ℝ → Path → ℝ → ℝ := fun σ p d => dmax (look σ t p) (d*H) t
  have mA (σ d : ℝ) : Measurable fun q => A σ q d := dm' _ _ _ _
  have mL (σ d : ℝ) : Measurable fun p => L σ p d := dm _ _ _ _
  have pA (σ d : ℝ) (q : Path) : 0 ≤ A σ q d :=
    dmax_nonneg (by unfold ahead; fun_prop) (by simp [ahead]) _ hL
  have pL (σ d : ℝ) (p : Path) : 0 ≤ L σ p d :=
    dmax_nonneg (by unfold look; fun_prop) (by simp [look]) _ ht
  have tA {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : ∀ d ∈ D, ∀ a, 0 ≤ a →
      wiener {q | a ≤ A σ q d} ≤ ENNReal.ofReal (exp (-(c' d*a))) := fun d hd a ha =>
    ahead_tail hσ le_rfl hL (mul_pos (sub_pos.2 (hD1 d hd).2) hH) ha
  have tL {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : ∀ d ∈ D, ∀ a, 0 ≤ a →
      wiener {q | a ≤ L σ q d} ≤ ENNReal.ofReal (exp (-(c d*a))) := fun d hd a ha =>
    look_tail hσ ht (mul_pos (hD1 d hd).1 hH) ha
  let F : Path × Path → ℝ≥0∞ := fun z => ENNReal.ofReal
    (max (least D hD (A 1 z.2) fun d => L 1 z.1 d^2) (least D hD (A (-1) z.2) fun d => L (-1) z.1 d^2))
  have mF : Measurable F := by
    refine ENNReal.measurable_ofReal.comp (Measurable.max ?_ ?_) <;>
    exact least_measurable hD (fun d => (mA _ d).comp measurable_snd)
      fun d => ((mL _ d).comp measurable_fst).pow_const 2
  let G : ℝ → Path → ℝ≥0∞ := fun v p => ENNReal.ofReal
    (max (least D hD (quant c' v) fun d => L 1 p d^2)
      (least D hD (quant c' (1-v)) fun d => L (-1) p d^2))
  have mG : Measurable (Function.uncurry G) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.max ?_ ?_) <;>
    · refine least_measurable hD (fun d => ?_) fun d => ((mL _ d).comp measurable_snd).pow_const 2
      unfold quant; fun_prop
  calc ∫⁻ W, ENNReal.ofReal (price D hD H T t W) ∂wiener
      = ∫⁻ W, F (pastPath t W, advance t W) ∂wiener := by
        refine lintegral_congr fun W => ?_
        simp only [price, half_eq hD H _ ht htT]
        rfl
    _ = ∫⁻ z, F z ∂((wiener.map (pastPath t)).prod wiener) := by
        rw [← (pastPath_future ht).map_eq,
          lintegral_map mF ((pastPath_meas t).prodMk (advance_meas t))]
    _ = ∫⁻ W, ∫⁻ q, F (pastPath t W, q) ∂wiener ∂wiener := by
        rw [lintegral_prod _ mF.aemeasurable, lintegral_map mF.lintegral_prod_right' (pastPath_meas t)]
    _ = ∫⁻ W, ∫⁻ q, F (W, q) ∂wiener ∂wiener := by
        simp only [F, L, look_past ht]
    _ ≤ ∫⁻ W, (∫⁻ v in Ioo (0:ℝ) 1, G v W) ∂wiener := by
        refine lintegral_mono fun W => ?_
        exact worst_coupling hD (A := fun d q => A 1 q d) (A' := fun d q => A (-1) q d) (c := c')
          (g := fun d => L 1 W d^2) (g' := fun d => L (-1) W d^2)
          (fun d hd => mul_pos two_pos (mul_pos (sub_pos.2 (hD1 d hd).2) hH)) (mA 1) (mA (-1))
          (pA 1) (pA (-1)) (fun _ => sq_nonneg _) (tA (Or.inl rfl)) (tA (Or.inr rfl))
    _ = ∫⁻ v in Ioo (0:ℝ) 1, ∫⁻ W, G v W ∂wiener :=
        lintegral_lintegral_swap (f := fun W v => G v W) (mG.comp measurable_swap).aemeasurable
    _ ≤ worst D hD H := by
        refine lintegral_mono fun v => ?_
        have e (W : Path) : G v W = ENNReal.ofReal
            (max (least D hD (fun d => L 1 W d) fun d => quant c' v d^2)
              (least D hD (fun d => L (-1) W d) fun d => quant c' (1-v) d^2)) := by
          simp only [G]
          rw [least_comm hD (quant c' v), least_comm hD (quant c' (1-v))]
        simp only [e]
        exact worst_coupling hD (A := fun d q => L 1 q d) (A' := fun d q => L (-1) q d) (c := c)
          (g := fun d => quant c' v d^2) (g' := fun d => quant c' (1-v) d^2)
          (fun d hd => mul_pos two_pos (mul_pos (hD1 d hd).1 hH)) (mL 1) (mL (-1))
          (pL 1) (pL (-1)) (fun _ => sq_nonneg _) (tL (Or.inl rfl)) (tL (Or.inr rfl))

end OracleCount.BrownianRange
