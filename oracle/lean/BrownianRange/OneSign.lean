module

public import BrownianRange.PeakLaw
public import BrownianRange.Least
public import BrownianRange.SplitSum
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! # The mean of the best split for one sign

For two independent Brownian paths the mean of the least value over d of U_p(dH)² + U_q((1-d)H)² is
at most 16/(7H²), up to the error of the grid. Here U(d) is the maximum of W_s - ds. -/

open MeasureTheory Real Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open Penalised.Local (Path wiener)

variable {d δ H : ℝ} {W p q : Path} {m n : ℕ}

theorem up_convex (h : upE d W ≠ ∞) (hδ : 0 ≤ δ) :
    up (d+δ) W^2 - up (d+δ+δ) W^2 ≤ up d W^2 - up (d+δ) W^2 := by
  have h2 : upE (d+δ+δ) W ≠ ∞ := ne_top_of_le_ne_top h (upE_anti (by linarith))
  have h3 : up (d+δ) W ≤ (up d W + up (d+δ+δ) W)/2 := by
    refine up_le (by have := up_nonneg d W; have := up_nonneg (d+δ+δ) W; positivity) fun s hs => ?_
    have := le_up h hs
    have := le_up h2 hs
    linarith
  have := pow_le_pow_left₀ (up_nonneg _ _) h3 2
  nlinarith [sq_nonneg (up d W - up (d+δ+δ) W)]

/-- The grid i/n, m ≤ i ≤ n-m. -/
def mid (m n : ℕ) : Finset ℝ := (Finset.Icc m (n-m)).image fun i : ℕ => (i:ℝ)/n

theorem mid_nonempty (h : 2*m ≤ n) : (mid m n).Nonempty :=
  (Finset.nonempty_Icc.2 (by omega)).image _

theorem mid_mem (hm : 0 < m) (d : ℝ) (hd : d ∈ mid m n) : 0 < d ∧ d < 1 := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hd
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
  have hn : 0 < n := by omega
  have h1' : (0:ℝ) < i := by exact_mod_cast hm.trans_le h1
  have h2' : (i:ℝ) < n := by exact_mod_cast (by omega : i < n)
  exact ⟨by positivity, (div_lt_one (by exact_mod_cast hn)).2 h2'⟩

/-- The best split for two paths. -/
def best (D : Finset ℝ) (hD : D.Nonempty) (H : ℝ) (p q : Path) : ℝ :=
  least D hD (fun d => up (d*H) p) fun d => up ((1-d)*H) q^2

theorem best_meas (D : Finset ℝ) (hD : D.Nonempty) (H : ℝ) :
    Measurable (Function.uncurry (best D hD H)) :=
  least_measurable hD (fun d => (up_meas _).comp measurable_fst)
    fun d => ((up_meas _).comp measurable_snd).pow_const 2

/-- The i-th decrease, divided by the step. -/
private def slopeAt (d δ : ℝ) (W : Path) : ℝ := (up d W^2 - up (d+δ) W^2)/δ

private theorem slope_meas (d δ : ℝ) : Measurable (slopeAt d δ) := by
  have h1 := up_meas d
  have h2 := up_meas (d+δ)
  unfold slopeAt; fun_prop

private theorem diff_mono (h : upE d W ≠ ∞) (hδ : 0 ≤ δ) {i j : ℕ} (hij : i ≤ j) :
    up (d+j*δ) W^2 - up (d+j*δ+δ) W^2 ≤ up (d+i*δ) W^2 - up (d+i*δ+δ) W^2 := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine le_trans ?_ ih
    have h1 : upE (d+j*δ) W ≠ ∞ := ne_top_of_le_ne_top h (upE_anti (by
      have : 0 ≤ j*δ := by positivity
      linarith))
    have := up_convex h1 hδ
    push_cast
    rw [show d + ((j:ℝ)+1)*δ = d+j*δ+δ by ring]
    exact this

private theorem best_le (hm : 0 < m) (hmn : 2*m ≤ n) (hH : 0 < H)
    (hp : upE ((m:ℝ)/n*H) p ≠ ∞) (hq : upE ((m:ℝ)/n*H) q ≠ ∞) :
    best (mid m n) (mid_nonempty hmn) H p q ≤
      up ((1-(m:ℝ)/n)*H) p^2 + up ((1-(m:ℝ)/n)*H) q^2 +
      ∑ i ∈ Finset.Ico m (n-m), H/n * min (slopeAt ((i:ℝ)/n*H) (H/n) p)
        (slopeAt (((n:ℝ)-i-1)/n*H) (H/n) q) := by
  have hn : 0 < n := by omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hδ : 0 < H/n := by positivity
  have hsub {i j : ℕ} (h : j ≤ i) : ((i-j:ℕ):ℝ) = i - j := Nat.cast_sub h
  obtain ⟨j, hj, h⟩ := split_sum (m := m) (N := n-m) (by omega)
    (a := fun i : ℕ => up ((i:ℝ)/n*H) p^2) (b := fun i : ℕ => up ((1-(i:ℝ)/n)*H) q^2)
    (fun i j h1 h2 h3 => by
      have := diff_mono hp hδ.le (i := i-m) (j := j-m) (by omega)
      rw [hsub h1, hsub (h1.trans h2)] at this
      convert this using 4 <;> (push_cast; field_simp; try ring))
    (fun i j h1 h2 h3 => by
      have := diff_mono hq hδ.le (i := n-m-1-j) (j := n-m-1-i) (by omega)
      have c (k : ℕ) (hk : k < n-m) : ((n-m-1-k:ℕ):ℝ) = n - m - 1 - k := by
        rw [hsub (show k ≤ n-m-1 by omega), hsub (show 1 ≤ n-m by omega), hsub (show m ≤ n by omega)]
        push_cast; ring
      rw [c j h3, c i (by omega)] at this
      convert this using 4 <;> (push_cast; field_simp; try ring))
  have hjD : (j:ℝ)/n ∈ mid m n := Finset.mem_image_of_mem _ hj
  refine (Finset.inf'_le _ hjD).trans (h.trans (le_of_eq ?_))
  rw [hsub (by omega), show ((n:ℝ)-m)/n = 1 - m/n by field_simp]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_min_of_nonneg _ _ hδ.le]
  unfold slopeAt
  rw [mul_div_cancel₀ _ hδ.ne', mul_div_cancel₀ _ hδ.ne']
  congr 5 <;> (push_cast; field_simp; try ring)

private theorem peak_pos : ∀ᵐ z ∂peakLaw, 0 < z := by
  have hm : Measurable fun q : ℝ × ℝ => 2*q.1*q.2 := by fun_prop
  rw [peakLaw, ae_map_iff hm.aemeasurable measurableSet_Ioi]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with q hq
  have h1 : 0 < q.1 := hq.1
  have h2 : 0 < q.2 := hq.2
  positivity

private theorem trim_comm (x y : ℝ) : trim x y = trim y x := by rw [trim, trim, min_comm]

private theorem trim_joint : Measurable fun z : ℝ × ℝ => trim z.1 z.2 :=
  ENNReal.measurable_ofReal.comp (measurable_snd.min measurable_fst)

/-- The mean of the smaller of two independent decreases. -/
private theorem pair_mean {d e : ℝ} (hd : 0 < d) (he : 0 < e) (hδ : 0 < δ) :
    ∫⁻ q, ∫⁻ p, trim (slopeAt e δ q) (slopeAt d δ p) ∂wiener ∂wiener ≤
      ∫⁻ z, ∫⁻ y, trim (z/d^3) (y/e^3) ∂peakLaw ∂peakLaw := by
  have key {d : ℝ} (hd : 0 < d) {c : ℝ} (hc : 0 ≤ c) :
      ∫⁻ p, trim c (slopeAt d δ p) ∂wiener ≤ ∫⁻ z, trim c (z/d^3) ∂peakLaw := by
    have := peak_le hd (show d < d+δ by linarith) hc
    simp only [slopeAt]
    simpa only [add_sub_cancel_left] using this
  have hs : ∀ᵐ q ∂wiener, 0 ≤ slopeAt e δ q := by
    filter_upwards [upE_finite he] with q hq
    refine div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (up_nonneg _ _) (up_anti hq (by linarith)) 2)) hδ.le
  calc _ ≤ ∫⁻ q, ∫⁻ z, trim (slopeAt e δ q) (z/d^3) ∂peakLaw ∂wiener := by
        refine lintegral_mono_ae ?_
        filter_upwards [hs] with q hq using key hd hq
    _ = ∫⁻ z, ∫⁻ q, trim (slopeAt e δ q) (z/d^3) ∂wiener ∂peakLaw := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact trim_joint.comp (((slope_meas e δ).comp measurable_fst).prodMk
          (measurable_snd.div_const _))
    _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [peak_pos] with z hz
        simp only [trim_comm _ (z/d^3)]
        exact key he (by positivity)

private theorem sum_mean (hm : 0 < m) (hmn : 2*m ≤ n) (hH : 0 < H) :
    ∑ i ∈ Finset.Ico m (n-m), ENNReal.ofReal (H/n) * (∫⁻ z, ∫⁻ y,
      trim (z/((i:ℝ)/n*H)^3) (y/(((n:ℝ)-i-1)/n*H)^3) ∂peakLaw ∂peakLaw) ≤
    ENNReal.ofReal ((1+1/(m:ℝ))^3 * (9/7) / H^2) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc (i : ℕ) : Measurable (Function.uncurry fun z y : ℝ =>
      trim (z/((i:ℝ)/n*H)^3) (y/(((n:ℝ)-i-1)/n*H)^3)) :=
    trim_joint.comp ((measurable_fst.div_const _).prodMk (measurable_snd.div_const _))
  set K := (1+1/(m:ℝ))^3 * (3/2) / H^2 with hK
  have hK0 : 0 ≤ K := by positivity
  let f (r z : ℝ) : ℝ≥0∞ := ENNReal.ofReal (z^r)
  have hf (r) : Measurable (f r) := by simp only [f]; fun_prop
  calc _ = ∫⁻ z, ∫⁻ y, ∑ i ∈ Finset.Ico m (n-m), ENNReal.ofReal (H/n) *
        trim (z/((i:ℝ)/n*H)^3) (y/(((n:ℝ)-i-1)/n*H)^3) ∂peakLaw ∂peakLaw := by
        simp only [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [← lintegral_finsetSum _ fun (i : ℕ) _ => Measurable.lintegral_prod_right'
          (f := fun q : ℝ × ℝ => ENNReal.ofReal (H/n) *
            trim (q.1/((i:ℝ)/n*H)^3) (q.2/(((n:ℝ)-i-1)/n*H)^3)) ((hc i).const_mul _)]
        refine lintegral_congr fun z => ?_
        have hz (i : ℕ) : Measurable fun y => ENNReal.ofReal (H/n) *
            trim (z/((i:ℝ)/n*H)^3) (y/(((n:ℝ)-i-1)/n*H)^3) :=
          ((hc i).comp (measurable_prodMk_left (x := z))).const_mul _
        rw [lintegral_finsetSum _ fun i _ => hz i]
    _ ≤ ∫⁻ z, ∫⁻ y, ENNReal.ofReal K * (f (2/3) z * f (1/3) y + f (1/3) z * f (2/3) y)
        ∂peakLaw ∂peakLaw := by
        refine lintegral_mono_ae ?_
        filter_upwards [peak_pos] with z hz
        refine lintegral_mono_ae ?_
        filter_upwards [peak_pos] with y hy
        have hx' := Real.rpow_pos_of_pos hz (1/3)
        have hy' := Real.rpow_pos_of_pos hy (1/3)
        have h := grid_sum hx' hy' hm (N := n-m) (n := n) (by omega) (by omega)
        have c3 {x : ℝ} (hx : 0 < x) : (x^(1/3:ℝ))^3 = x := by
          rw [← Real.rpow_mul_natCast hx.le]; norm_num
        have c2 {x : ℝ} (hx : 0 < x) : x^(2/3:ℝ) = (x^(1/3:ℝ))^2 := by
          rw [← Real.rpow_mul_natCast hx.le]; norm_num
        simp only [f, trim]
        rw [c2 hz, c2 hy, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hK0]
        rw [c3 hz, c3 hy] at h
        generalize z^(1/3:ℝ) = x at *
        generalize y^(1/3:ℝ) = w at *
        have e (i : ℕ) (hi : i ∈ Finset.Ico m (n-m)) : ENNReal.ofReal (H/n) *
            ENNReal.ofReal (min (y/(((n:ℝ)-i-1)/n*H)^3) (z/((i:ℝ)/n*H)^3)) =
            ENNReal.ofReal (1/H^2 * (1/(n:ℝ) * min (z/((i:ℝ)/n)^3) (y/((n-i-1)/n)^3))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have e1 (a : ℝ) (t : ℝ) : a/(t*H)^3 = a/t^3/H^3 := by rw [mul_pow, div_div]
          rw [e1, e1, min_div_div_right (show (0:ℝ) ≤ H^3 by positivity), min_comm]
          field_simp
        rw [Finset.sum_congr rfl e, ← ENNReal.ofReal_sum_of_nonneg, ← Finset.mul_sum]
        · refine ENNReal.ofReal_le_ofReal ?_
          refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
          rw [hK]; field_simp
        · intro i hi
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
          have h3 : (i:ℝ) + 1 ≤ n := by exact_mod_cast (by omega : i+1 ≤ n)
          have h4 : 0 ≤ (n:ℝ)-i-1 := by linarith
          positivity
    _ = ENNReal.ofReal K * ((∫⁻ z, f (1/3) z ∂peakLaw) * (∫⁻ z, f (2/3) z ∂peakLaw) +
          (∫⁻ z, f (1/3) z ∂peakLaw) * (∫⁻ z, f (2/3) z ∂peakLaw)) := by
        simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        have h1 (z : ℝ) : ∫⁻ y, (f (2/3) z * f (1/3) y + f (1/3) z * f (2/3) y) ∂peakLaw =
            (∫⁻ y, f (1/3) y ∂peakLaw) * f (2/3) z + (∫⁻ y, f (2/3) y ∂peakLaw) * f (1/3) z := by
          rw [lintegral_add_left ((hf _).const_mul _), lintegral_const_mul _ (hf _),
            lintegral_const_mul _ (hf _), mul_comm, mul_comm (f (1/3) z)]
        simp only [h1]
        rw [lintegral_add_left ((hf _).const_mul _), lintegral_const_mul _ (hf _),
          lintegral_const_mul _ (hf _)]
        ring
    _ = _ := by
        simp only [f]
        rw [peak_product, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul hK0]
        congr 1; rw [hK]; ring

/-- **The mean for one sign.** -/
theorem best_mean (hm : 0 < m) (hmn : 2*m ≤ n) (hH : 0 < H) :
    ∫⁻ q, ∫⁻ p, ENNReal.ofReal (best (mid m n) (mid_nonempty hmn) H p q) ∂wiener ∂wiener ≤
      ENNReal.ofReal ((1/(1-(m:ℝ)/n)^2 + (1+1/(m:ℝ))^3 * (9/7)) / H^2) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have h2m : 2*(m:ℝ) ≤ n := by exact_mod_cast hmn
  have hr : 0 < 1-(m:ℝ)/n := by rw [sub_pos, div_lt_one hn0]; linarith
  have hδ : 0 < H/n := by positivity
  let A : Path → ℝ≥0∞ := fun p => ENNReal.ofReal (up ((1-(m:ℝ)/n)*H) p^2)
  have hA : Measurable A := ENNReal.measurable_ofReal.comp ((up_meas _).pow_const 2)
  let T (i : ℕ) (q p : Path) : ℝ≥0∞ :=
    trim (slopeAt (((n:ℝ)-i-1)/n*H) (H/n) q) (slopeAt ((i:ℝ)/n*H) (H/n) p)
  have hT (i : ℕ) : Measurable (Function.uncurry (T i)) :=
    trim_joint.comp (((slope_meas _ _).comp measurable_fst).prodMk ((slope_meas _ _).comp measurable_snd))
  have hTs : Measurable (Function.uncurry fun q p =>
      ∑ i ∈ Finset.Ico m (n-m), ENNReal.ofReal (H/n) * T i q p) := by
    unfold Function.uncurry
    exact Finset.measurable_sum _ fun i _ => (hT i).const_mul _
  have hf := upE_finite (show 0 < (m:ℝ)/n*H by positivity)
  have hAm : ∫⁻ p, A p ∂wiener ≤ ENNReal.ofReal (1/(2*((1-(m:ℝ)/n)*H)^2)) := up_sq (by positivity)
  calc _ ≤ ∫⁻ q, ∫⁻ p, (A p + (A q + ∑ i ∈ Finset.Ico m (n-m), ENNReal.ofReal (H/n) * T i q p))
        ∂wiener ∂wiener := by
        refine lintegral_mono_ae ?_
        filter_upwards [hf] with q hq
        refine lintegral_mono_ae ?_
        filter_upwards [hf] with p hp
        refine (ENNReal.ofReal_le_ofReal (best_le hm hmn hH hp hq)).trans ?_
        rw [add_assoc]
        refine ENNReal.ofReal_add_le.trans (add_le_add_right (ENNReal.ofReal_add_le.trans
          (add_le_add_right ?_ _)) _)
        refine (Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le (fun _ _ => ENNReal.ofReal_add_le)
          _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
        rw [ENNReal.ofReal_mul hδ.le]; rfl
    _ = (∫⁻ p, A p ∂wiener) + ((∫⁻ p, A p ∂wiener) + ∑ i ∈ Finset.Ico m (n-m),
          ENNReal.ofReal (H/n) * ∫⁻ q, ∫⁻ p, T i q p ∂wiener ∂wiener) := by
        have m1 (q : Path) (i : ℕ) : Measurable fun p => ENNReal.ofReal (H/n) * T i q p :=
          ((hT i).comp (measurable_prodMk_left (x := q))).const_mul _
        have m2 (i : ℕ) : Measurable fun q => ENNReal.ofReal (H/n) * ∫⁻ p, T i q p ∂wiener :=
          ((hT i).lintegral_prod_right').const_mul _
        have h1 (q : Path) : ∫⁻ p, (A p + (A q + ∑ i ∈ Finset.Ico m (n-m),
            ENNReal.ofReal (H/n) * T i q p)) ∂wiener = (∫⁻ p, A p ∂wiener) + (A q +
              ∑ i ∈ Finset.Ico m (n-m), ENNReal.ofReal (H/n) * ∫⁻ p, T i q p ∂wiener) := by
          rw [lintegral_add_left hA, lintegral_add_left measurable_const, lintegral_const,
            measure_univ, mul_one, lintegral_finsetSum _ fun i _ => m1 q i]
          simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp only [h1]
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_add_left hA, lintegral_finsetSum _ fun i _ => m2 i]
        simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (1/(2*((1-(m:ℝ)/n)*H)^2)) + (ENNReal.ofReal (1/(2*((1-(m:ℝ)/n)*H)^2)) +
          ENNReal.ofReal ((1+1/(m:ℝ))^3 * (9/7) / H^2)) := by
        refine add_le_add hAm (add_le_add hAm (le_trans ?_ (sum_mean hm hmn hH)))
        refine Finset.sum_le_sum fun i hi => mul_le_mul_right ?_ _
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
        have h3 : (0:ℝ) < i := by exact_mod_cast hm.trans_le h1
        have h4 : (i:ℝ) + 1 < n := by exact_mod_cast (by omega : i+1 < n)
        have h5 : 0 < (n:ℝ)-i-1 := by linarith
        exact pair_mean (by positivity) (by positivity) hδ
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        field_simp; ring

end OracleCount.BrownianRange
