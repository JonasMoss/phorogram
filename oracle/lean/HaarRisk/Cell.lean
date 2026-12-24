module
public import HaarRisk.Pair
public import HaarRisk.Signal
import Mathlib.Tactic

/-! Local approximation on each equal subdivision of a shrinking macroblock. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
public section
namespace OracleCount.HaarRisk.Adaptive
open SharpRisk Information
variable {f g : ℝ → ℝ} {T k i : ℕ} {x a : ℝ}

theorem node_width (hT : 0 < T) (k i : ℕ) (x : ℝ) :
    Tendsto (fun n => widthScale n * (node (blocks T n) k ⌊(blocks T n:ℝ)*x⌋₊ (i+1) -
      node (blocks T n) k ⌊(blocks T n:ℝ)*x⌋₊ i)) atTop (𝓝 ((T:ℝ)/k)) := by
  have h := ((blocks_ratio T).inv₀ (by positivity)).div_const (k:ℝ)
  simp only [one_div,inv_inv,inv_div] at h
  refine h.congr fun n => ?_
  rw [node_sub,Nat.cast_succ,add_sub_cancel_left,widthScale]
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul]; ring

theorem signal_cell (hf : Continuous f) (hT : 0 < T) (hk : 0 < k)
    (hx : x ∈ Ico (0:ℝ) 1) (hd : HasDerivAt f a x) (hi : i < k)
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) (hpq : p*(1-p) = 6/25) :
    let z := fun j (n : ℕ) => node (blocks T n) k ⌊(blocks T n:ℝ)*x⌋₊ j
    Tendsto (fun n => trueEnergy f n (z i n) (z i n+p*(z (i+1) n-z i n)) (z (i+1) n))
      atTop (𝓝 (a^2*((T:ℝ)/k)^3*6/100)) := by
  intro z
  have dist (j) (hj : j ≤ k) (n : ℕ) : |z j (n+1)-x| ≤ T/widthScale (n+1) := by
    have hN := blocks_pos hT n.succ_pos
    refine (block_dist hx.1 hN ⟨node_ge_first _ _ _ _,node_le_last hk hj _ _⟩).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by unfold widthScale; positivity),one_mul,mul_comm]
    exact blocks_mul_ge hT _
  let w n := z i n+p*(z (i+1) n-z i n)
  have hw n : z i (n+1) < w (n+1) ∧ w (n+1) < z (i+1) (n+1) := by
    have h : z i (n+1) < z (i+1) (n+1) := node_strict (blocks_pos hT n.succ_pos) hk _ (Nat.lt_succ_self i)
    unfold w
    constructor <;> nlinarith
  have h := (node_width hT k i x).comp (tendsto_add_atTop_nat 1)
  apply (tendsto_add_atTop_iff_nat 1).mp
  let t := (T:ℝ)/k
  rw [show a^2*((T:ℝ)/k)^3*6/100 =
      a^2*(p*t+(1-p)*t)*(p*t)*((1-p)*t)/4 by
        calc
          _ = a^2*t^3*(p*(1-p))/4 := by rw [hpq]; unfold t; ring
          _ = _ := by ring]
  apply signal_limit hf hd (by positivity : (0:ℝ) < T) (strictMono_nat_of_lt_succ
    (f := fun n => n+1) (fun _ => by omega)) (dist i hi.le) (dist (i+1) hi) hw
  · exact (h.const_mul p).congr fun n => by simp only [Function.comp_apply,w,z]; ring
  · exact (h.const_mul (1-p)).congr fun n => by simp only [Function.comp_apply,w,z]; ring

private theorem gain_close (u v a b H : ℝ) :
    |min 0 (min (u-a) (v-b)) - (min H (min u v)-H)| ≤ |a-H| + |b-H| := by
  have ha := abs_le.mp (le_refl |a-H|)
  have hb := abs_le.mp (le_refl |b-H|)
  rw [abs_le]
  simp only [min_def]
  split_ifs <;> constructor <;> linarith [abs_nonneg (a-H),abs_nonneg (b-H)]

theorem expected_close (hD : Dens f g) {n : ℕ} (hn : 0 < n)
    {l t u r H : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (ht : t ∈ Ioo l r) (hu : u ∈ Ioo l r) (hH : 0 ≤ H) :
    |(∫ X, (n:ℝ) * blockLoss f X l t u r ∂iidLaw (densLaw f) n) -
      ((∫ X, (n:ℝ) * binLossOf f X l r ∂iidLaw (densLaw f) n) +
      ((∫ X, min H (min (noiseEnergy f X l t r) (noiseEnergy f X l u r))
        ∂iidLaw (densLaw f) n) - H))| ≤
      |trueEnergy f n l t r-H| + |trueEnergy f n l u r-H| := by
  have := hD.prob
  have hi := integrable_binLossOf hD hn hl hlr hr
  have cut (s : ℝ) (hs : s ∈ Ioo l r) :=
    (integrable_binLossOf hD hn hl hs.1 (hs.2.le.trans hr)).add
      (integrable_binLossOf hD hn (hl.trans hs.1.le) hs.2 hr)
  have ib : Integrable (fun X => (n:ℝ)*blockLoss f X l t u r) (iidLaw (densLaw f) n) :=
    (hi.inf ((cut t ht).inf (cut u hu))).const_mul _
  let F := fun X : Fin n → ℝ => min H (min (noiseEnergy f X l t r) (noiseEnergy f X l u r))
  have im : Integrable F (iidLaw (densLaw f) n) := by
    have hm (s : ℝ) : Measurable fun X : Fin n → ℝ => noiseEnergy f X l s r := by
      unfold noiseEnergy
      exact ((((measurable_massErr_left f n l s).pow_const 2).div_const _ |>.add
        (((measurable_massErr_left f n s r).pow_const 2).div_const _) |>.sub
        (((measurable_massErr_left f n l r).pow_const 2).div_const _))).const_mul _
    refine Integrable.of_bound (measurable_const.min ((hm t).min (hm u))).aestronglyMeasurable H
      (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ F X from le_min hH (le_min
      (noiseEnergy_nonneg f X ht.1 ht.2) (noiseEnergy_nonneg f X hu.1 hu.2)))]
    exact min_le_left _ _
  have eq : (∫ X, F X ∂iidLaw (densLaw f) n) - H =
      ∫ X, F X - H ∂iidLaw (densLaw f) n := by rw [integral_sub im (integrable_const _)]; simp
  have ig : Integrable (fun X => F X-H) (iidLaw (densLaw f) n) := im.sub (integrable_const H)
  have ia : Integrable (fun X => (n:ℝ)*binLossOf f X l r + (F X-H)) (iidLaw (densLaw f) n) :=
    (hi.const_mul _).add ig
  rw [eq,← integral_add (hi.const_mul (n:ℝ)) ig,← integral_sub ib ia,← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const _).trans
  · rw [probReal_univ,mul_one]
  filter_upwards with X
  simp only [Real.norm_eq_abs,F,block_gain hD.cont X ht.1 ht.2 hu.1 hu.2,add_sub_add_left_eq_sub]
  exact gain_close _ _ _ _ _

theorem cell_limit_of_pair (hD : Dens f g) (hT : 0 < T) (hk : 0 < k)
    (hx : x ∈ Ico (0:ℝ) 1) (hd : HasDerivAt f a x) (hi : i < k)
    (pair : ∀ {l r : ℕ → ℝ} {t H : ℝ},
      (∀ᶠ n in atTop, 0 ≤ l n ∧ l n < r n ∧ r n ≤ 1) →
      Tendsto l atTop (𝓝 x) → Tendsto r atTop (𝓝 x) → 0 < t →
      Tendsto (fun n => widthScale n*(r n-l n)) atTop (𝓝 t) → 0 ≤ H →
      Tendsto (fun n => ∫ X, min H (min (noiseEnergy f X (l n) (l n+2/5*(r n-l n)) (r n))
        (noiseEnergy f X (l n) (l n+3/5*(r n-l n)) (r n))) ∂iidLaw (densLaw f) n) atTop
        (𝓝 (∫ p, min H (f x * pairSq p) ∂(gaussianReal 0 1).prod (gaussianReal 0 1)))) :
    Tendsto (fun n => ∫ X, pairBlock f X (blocks T n) k ⌊(blocks T n:ℝ)*x⌋₊ i
      ∂iidLaw (densLaw f) n) atTop (𝓝 ((T:ℝ)/k * cost a (f x) (T/k))) := by
  let z (i n : ℕ) := node (blocks T n) k ⌊(blocks T n:ℝ)*x⌋₊ i
  let t := (T:ℝ)/k
  let H := a^2*t^3*6/100
  have ht : 0 < t := by unfold t; positivity
  have hH : 0 ≤ H := by unfold H; positivity
  have hz (j : ℕ) (hj : j ≤ k) : Tendsto (z j) atTop (𝓝 x) :=
    block_point_tendsto hT hx.1 (Eventually.of_forall fun n =>
      ⟨node_ge_first _ _ _ _, node_le_last hk hj _ _⟩)
  have hb : ∀ᶠ n in atTop, 0 ≤ z i n ∧ z i n < z (i+1) n ∧ z (i+1) n ≤ 1 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hN := blocks_pos hT hn
    exact ⟨node_nonneg _ _ _ _,node_strict hN hk _ (Nat.lt_succ_self _),
      node_le_one (floor_lt hx hN) hk hi⟩
  have hpair := pair hb (hz i hi.le) (hz _ hi) ht (node_width hT k i x) hH
  have hc := (expected_cell_limit hD hT hk hx hd hi).add (hpair.sub_const H)
  have h1 := signal_cell hD.cont hT hk hx hd hi (2/5) (by norm_num) (by norm_num) (by norm_num)
  have h2 := signal_cell hD.cont hT hk hx hd hi (3/5) (by norm_num) (by norm_num) (by norm_num)
  have h0 := ((h1.sub_const H).abs.add (h2.sub_const H).abs)
  change Tendsto _ _ (𝓝 (|H-H|+|H-H|)) at h0
  rw [sub_self,abs_zero,add_zero] at h0
  rw [cost,mul_div_cancel₀ _ ht.ne',add_comm (f x),sub_add_eq_add_sub,add_sub_assoc]
  refine hc.congr_dist ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
  filter_upwards [hb,eventually_gt_atTop 0] with n h hn
  rw [Real.dist_eq,abs_sub_comm]
  have hw := h.2.1
  exact expected_close hD hn h.1 hw h.2.2 ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ hH
end OracleCount.HaarRisk.Adaptive
