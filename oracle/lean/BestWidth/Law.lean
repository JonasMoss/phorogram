module
public import Penalised.SumVariance
public import Penalised.SumIndep
public import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-! The best total cost over a long interval, divided by the length, converges in mean. Split the
interval in long blocks. The block values are independent. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {θ p q : ℝ}

private def clip (m : ℕ) (t : ℝ) : ℝ := max 0 (min t m)

private def clipped (m k : ℕ) (W : Path) : Path := ⟨fun t => shift k W (clip m t), by unfold clip; fun_prop⟩

private theorem value_clipped (m k : ℕ) (W : Path) :
    value θ p q m (shift k W) = value θ p q m (clipped m k W) := by
  apply value_eqOn
  intro t ht
  simp [clipped,clip,min_eq_left ht.2,max_eq_right ht.1]

private def future (a : ℝ≥0) (W : Path) (t : ℝ≥0) := W (a+t : ℝ≥0) - W a
private def past (a : ℝ≥0) (W : Path) (t : Iic a) := W t.val

private theorem clipped_future (m k : ℕ) :
    Measurable[MeasurableSpace.comap (future k) inferInstance] (clipped m k) := by
  have hm : Measurable[MeasurableSpace.comap (future k) inferInstance] (future k) :=
    measurable_iff_comap_le.mpr le_rfl
  let : MeasurableSpace Path := MeasurableSpace.comap (future k) inferInstance
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  have h0 : 0 ≤ clip m t := le_max_left _ _
  have he : (fun W => clipped m k W t) = fun W => future k W ⟨clip m t,h0⟩ := by
    ext W
    simp only [clipped,shift,future,ContinuousMap.coe_mk,max_eq_left h0,NNReal.coe_natCast]
    rw [add_comm]
    rfl
  rw [he]
  exact (measurable_pi_apply _).comp hm

private theorem clipped_past {m j k : ℕ} (hjk : j+m ≤ k) :
    Measurable[MeasurableSpace.comap (past k) inferInstance] (clipped m j) := by
  have hm : Measurable[MeasurableSpace.comap (past k) inferInstance] (past k) :=
    measurable_iff_comap_le.mpr le_rfl
  let : MeasurableSpace Path := MeasurableSpace.comap (past k) inferInstance
  have hjk' : (j:ℝ)+m ≤ k := by exact_mod_cast hjk
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  have h0 : 0 ≤ clip m t := le_max_left _ _
  have h1 : clip m t ≤ m := max_le (by positivity) (min_le_right _ _)
  let b : Iic (k:ℝ≥0) := ⟨j,by
    change (j:ℝ≥0) ≤ k; exact_mod_cast (by omega : j ≤ k)⟩
  let c : Iic (k:ℝ≥0) := ⟨⟨clip m t+j,by positivity⟩,by
    change clip m t+j ≤ ((k:ℝ≥0):ℝ); rw [NNReal.coe_natCast]; linarith⟩
  have he : (fun W => clipped m j W t) = fun W => past k W c-past k W b := by
    ext W
    simp [clipped,shift,past,b,c,max_eq_left h0]
    rfl
  rw [he]
  exact ((measurable_pi_apply c).comp hm).sub ((measurable_pi_apply b).comp hm)

private theorem future_meas (m k : ℕ) :
    Measurable[MeasurableSpace.comap (future k) inferInstance] (fun W => value θ p q m (shift k W)) := by
  simp_rw [value_clipped]
  exact (value_measurable θ p q m).comp (clipped_future m k)

private theorem past_meas {m j k : ℕ} (hjk : j+m ≤ k) :
    Measurable[MeasurableSpace.comap (past k) inferInstance] (fun W => value θ p q m (shift j W)) := by
  simp_rw [value_clipped]
  exact (value_measurable θ p q m).comp (clipped_past hjk)

theorem blocks_indep {m j k : ℕ} (hjk : j+m ≤ k) :
    IndepFun (fun W => value θ p q m (shift k W)) (fun W => value θ p q m (shift j W)) wiener := by
  have hind : IndepFun (future k) (past k) wiener :=
    wiener_brownian.toIsPreBrownianReal.indepFun_shift _
  rw [IndepFun_iff_Indep] at hind ⊢
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind
    (measurable_iff_comap_le.mp (past_meas hjk))) (measurable_iff_comap_le.mp (future_meas m k))

/-- The sum of the values on the first k blocks of length m. -/
def blockSum (θ p q : ℝ) (m k : ℕ) (W : Path) := ∑ i ∈ Finset.range k, value θ p q m (shift (m*i) W)

theorem value_blocks (θ p q : ℝ) (m k r : ℕ) (W : Path) :
    value θ p q (m*k+r) W ≤ blockSum θ p q m k W+value θ p q r (shift (m*k) W) := by
  have h (k : ℕ) : value θ p q (m*k) W ≤ blockSum θ p q m k W := by
    induction k with
    | zero =>
      have := value_le θ p q (n := 0) W (l := []) (by simpa using Tiles.nil 0)
      simpa [blockSum,total] using this
    | succ k ih =>
      have := value_join θ p q (m*k) m W
      rw [blockSum,Finset.sum_range_succ,Nat.mul_succ]
      unfold blockSum at ih
      linarith
  linarith [value_join θ p q (m*k) r W,h k]

theorem blockSum_int (hp : 0 ≤ p) (hq : |q| ≤ 1/2) (m k : ℕ) : Integrable (blockSum θ p q m k) wiener :=
  integrable_finsetSum _ fun _ _ => (stationary_shift _).integrable_comp_of_integrable (value_int θ hp hq m)

/-- The block sum is within order √k of its mean. -/
theorem blockSum_dev (θ : ℝ) (hp : 0 ≤ p) (hq : |q| ≤ 1/2) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 0 < k →
    ∫ W, |blockSum θ p q m k W-k*mean θ p q m| ∂wiener ≤ C*√k := by
  obtain ⟨K,hK,h⟩ := value_variance hp hq m
  obtain ⟨hL,hv⟩ := h θ
  set v := Var[value θ p q m; wiener]
  have hv0 : 0 ≤ v := variance_nonneg _ _
  refine ⟨v+1,by positivity,fun k hk => ?_⟩
  have hLi (i : ℕ) : MemLp (fun W => value θ p q m (shift i W)) 2 wiener :=
    hL.comp_measurePreserving (stationary_shift i)
  have hvi (i : ℕ) : Var[fun W => value θ p q m (shift i W); wiener] = v :=
    (stationary_shift i).variance_fun_comp (value_measurable θ p q m).aemeasurable
  have hsum : Var[blockSum θ p q m k; wiener] = k*v := by
    have h1 := IndepFun.variance_sum (μ := wiener) (s := Finset.range k)
      (X := fun i W => value θ p q m (shift (m*i) W)) (fun i _ => hLi _) (by
        intro i _ j _ hij
        rcases Nat.lt_or_gt_of_ne hij with h|h
        · exact (blocks_indep (by calc m*i+m = m*(i+1) := by ring
                                  _ ≤ m*j := Nat.mul_le_mul_left _ h)).symm
        · exact blocks_indep (by calc m*j+m = m*(j+1) := by ring
                                  _ ≤ m*i := Nat.mul_le_mul_left _ h))
    have e : blockSum θ p q m k = ∑ i ∈ Finset.range k, fun W => value θ p q m (shift (m*i) W) := by
      ext W; simp [blockSum]
    rw [e,h1]
    simp [hvi]
  have hmean : ∫ W, blockSum θ p q m k W ∂wiener = k*mean θ p q m := by
    unfold blockSum
    rw [integral_finsetSum _ fun i _ => show Integrable (fun W => value θ p q m (shift (m*i) W)) wiener from
      (stationary_shift _).integrable_comp_of_integrable (value_int θ hp hq m)]
    simp [integral_shift _ (value_int θ hp hq m),mean]
  have hLs : MemLp (blockSum θ p q m k) 2 wiener := memLp_finsetSum _ fun i _ => hLi _
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hs : 0 < √(k:ℝ) := Real.sqrt_pos.mpr hk'
  have hsq := (hLs.sub (memLp_const (k*mean θ p q m))).integrable_sq
  have hd := variance_eq_integral (μ := wiener) hLs.aestronglyMeasurable.aemeasurable
  rw [hsum,hmean] at hd
  have h1 := integral_mono (((blockSum_int hp hq m k).sub (integrable_const _)).abs)
    ((hsq.div_const √k).add (integrable_const √k)) (fun W => by
      simp only [Pi.sub_apply,Pi.add_apply]
      set x := blockSum θ p q m k W-k*mean θ p q m
      rw [← sq_abs x,← sub_nonneg]
      have : |x| ^2/√k+√k-|x| = ((|x|-√k)^2+|x| *√k)/√k := by field_simp; ring
      rw [this]; positivity)
  simp only [Pi.sub_apply,Pi.add_apply] at h1
  rw [integral_add (by simpa using hsq.div_const √k) (integrable_const _),integral_div,integral_const,probReal_univ,one_smul,
    ← hd] at h1
  refine h1.trans (le_of_eq ?_)
  have : (k:ℝ) = √k*√k := (Real.mul_self_sqrt hk'.le).symm
  field_simp
  nlinarith

/-- **The best cost per unit of length converges in mean.** -/
theorem value_l1 (θ : ℝ) (hp : 0 ≤ p) (hq : |q| ≤ 1/2) :
    Tendsto (fun n : ℕ => ∫ W, |value θ p q n W/n-H θ p q| ∂wiener) atTop (𝓝 0) := by
  set h := H θ p q
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- a block length with mean close to the limit
  obtain ⟨m,hm0,hm⟩ := ((eventually_gt_atTop 0).and
    ((mean_limit θ hp hq).eventually_lt_const (show h < h+ε/8 by linarith))).exists
  have hm' : (0:ℝ) < m := by exact_mod_cast hm0
  obtain ⟨C,hC,hdev⟩ := blockSum_dev θ hp hq m
  let D := ∑ r ∈ Finset.range m, ∫ W, |value θ p q r W| ∂wiener
  have hD (r : ℕ) (hr : r < m) : ∫ W, |value θ p q r W| ∂wiener ≤ D :=
    Finset.single_le_sum (f := fun r => ∫ W, |value θ p q r W| ∂wiener)
      (fun _ _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_range.mpr hr)
  have ht : Tendsto (fun n : ℕ => C*(1/√(n:ℝ))+(D+m*|h|)/n) atTop (𝓝 (C*0+0)) := by
    refine Tendsto.add (Tendsto.const_mul _ ?_) (tendsto_const_div_atTop_nhds_zero_nat _)
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  rw [mul_zero,add_zero] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (((ht.eventually_lt_const (show (0:ℝ) < ε/8 by linarith)).and
    (eventually_ge_atTop m)).and ((mean_limit θ hp hq).eventually_const_lt (show h-ε/8 < h by linarith)))
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨⟨h1,h2⟩,h3⟩ := hN n hn
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  set k := n/m
  set r := n%m
  have hkr : m*k+r = n := Nat.div_add_mod n m
  have hr : r < m := Nat.mod_lt _ hm0
  have hk0 : 0 < k := Nat.div_pos h2 hm0
  have hkr' : (m:ℝ)*k+r = n := by exact_mod_cast hkr
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n m
  have hr' : (r:ℝ) ≤ m := by exact_mod_cast hr.le
  -- positive part
  let Y (W : Path) := |blockSum θ p q m k W-k*mean θ p q m|+(n*(ε/8)+m*|h|)+|value θ p q r (shift (m*k) W)|
  have iA := ((blockSum_int (θ := θ) hp hq m k).sub (integrable_const (k*mean θ p q m))).abs
  have iB := ((stationary_shift (m*k)).integrable_comp_of_integrable (value_int θ hp hq r)).abs
  have iY : Integrable Y wiener := (iA.add (integrable_const _)).add iB
  have hY : ∫ W, Y W ∂wiener ≤ C*√k+(n*(ε/8)+m*|h|)+D := by
    have e1 : ∫ W, Y W ∂wiener = (∫ W, |blockSum θ p q m k W-k*mean θ p q m| ∂wiener)+
        (n*(ε/8)+m*|h|)+∫ W, |value θ p q r (shift (m*k) W)| ∂wiener := by
      unfold Y
      rw [integral_add (by exact iA.add (integrable_const _)) (by exact iB),
        integral_add (by exact iA) (integrable_const _),integral_const,probReal_univ,one_smul]
    rw [e1,integral_shift (m*k) (F := fun W => |value θ p q r W|) (value_int θ hp hq r).abs]
    linarith [hdev k hk0,hD r hr]
  have hpos (W : Path) : max (value θ p q n W-n*h) 0 ≤ Y W := by
    refine max_le ?_ (by unfold Y; positivity)
    have g1 := value_blocks θ p q m k r W
    rw [hkr] at g1
    have g2 := le_abs_self (blockSum θ p q m k W-k*mean θ p q m)
    have g3 := le_abs_self (value θ p q r (shift (m*k) W))
    have g4 : k*mean θ p q m ≤ k*(m*(h+ε/8)) := by
      rw [div_lt_iff₀ hm'] at hm
      gcongr; linarith
    have g5 : (k:ℝ)*(m*(ε/8)) ≤ n*(ε/8) := by
      have : (m:ℝ)*k ≤ n := by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
      nlinarith
    have g6 : (k:ℝ)*(m*h)-n*h ≤ m*|h| := by
      have : (k:ℝ)*(m*h)-n*h = -(r*h) := by rw [← hkr']; ring
      rw [this]
      have := neg_abs_le h
      nlinarith [abs_nonneg h,mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) (abs_nonneg h),
        mul_le_mul_of_nonneg_right hr' (abs_nonneg h),mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r) (by linarith : 0 ≤ h+|h|)]
    unfold Y
    nlinarith
  have iV := value_int θ hp hq n
  have iV' : Integrable (fun W => value θ p q n W-n*h) wiener := iV.sub (integrable_const _)
  have g1 := (integral_mono iV'.pos_part iY hpos).trans hY
  have e2 : ∫ W, |value θ p q n W/n-h| ∂wiener =
      (2*(∫ W, max (value θ p q n W-n*h) 0 ∂wiener)-(mean θ p q n-n*h))/n := by
    have : (fun W => |value θ p q n W/n-h|) =
        fun W => (2*max (value θ p q n W-n*h) 0-(value θ p q n W-n*h))/n := by
      funext W
      have : value θ p q n W/n-h = (value θ p q n W-n*h)/n := by field_simp
      rw [this,abs_div,abs_of_pos hn']
      congr 1
      rcases le_total 0 (value θ p q n W-n*h) with g|g
      · rw [abs_of_nonneg g,max_eq_left g]; ring
      · rw [abs_of_nonpos g,max_eq_right g]; ring
    rw [this,integral_div,integral_sub (iV'.pos_part.const_mul 2) iV',integral_const_mul,
      integral_sub iV (integrable_const _),integral_const,probReal_univ,one_smul]
    rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _),e2,div_lt_iff₀ hn']
  rw [lt_div_iff₀ hn'] at h3
  have g2 : C*√k ≤ C*√n := by gcongr
  have g3 : (C*(1/√(n:ℝ))+(D+m*|h|)/n)*n = C*√n+(D+m*|h|) := by
    have hs : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn'
    have : (n:ℝ) = √n*√n := (Real.mul_self_sqrt hn'.le).symm
    rw [add_mul,div_mul_cancel₀ _ hn'.ne']
    congr 1
    nth_rw 2 [this]; field_simp
  have g4 := mul_lt_mul_of_pos_right h1 hn'
  rw [g3] at g4
  nlinarith

end OracleCount.BestWidth
