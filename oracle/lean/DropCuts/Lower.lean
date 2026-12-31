module
public import DropCuts.Upper
public import BrownianC.OpenLimit
public import BrownianC.Cut
import Mathlib.Tactic

/-! Every partition has risk at least the pinned optimum, and that optimum divided by the length tends
to the constant C in the mean. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.DropCuts
open Penalised.Local BestWidth SharpRisk BrownianC AlmostSure
open Penalised.Extreme.Fast.WienerClock (look law avg)

variable {W : Path} {S : Set ℝ} {T L ε : ℝ} {l : List Bin}

theorem on_part {a b : ℝ} (h : On S a b l) : ∃ B : Bins, PartOn a b B ∧ ∑ e ∈ B, pinCost W e = total (risk W 1) l := by
  induction h with
  | nil a => exact ⟨∅,PartOn.empty a,by simp [Penalised.Local.total]⟩
  | @cons a b c l hab _ ht ih =>
    obtain ⟨B,h1,h2⟩ := ih
    have h3 := PartOn.single hab
    refine ⟨{(a,b)} ∪ B,h3.union h1 hab.le ht.le,?_⟩
    rw [Finset.sum_union (h3.disjoint h1),h2]
    simp [Penalised.Local.total,pinCost,risk,Penalised.Local.bias,noise]

theorem pin_le_risk (h : On S 0 L l) : pinOpt L W ≤ total (risk W 1) l := by
  obtain ⟨B,h1,h2⟩ := on_part (W := W) h
  exact (pinOpt_le W h1).trans_eq h2

/-! ### The free optimum on blocks -/

def free (T : ℝ) (W : Path) : ℝ := openOpt T W

theorem free_bounds (hT : 0 < T) (W : Path) : 0 ≤ free T W ∧ free T W ≤ T^3/12 :=
  ⟨openOpt_nonneg T W,openOpt_le_cube hT W⟩

theorem free_measurable (hT : 0 < T) : Measurable (free T) := by
  have := PseudoRegular.pathPart_nonempty hT.le
  refine UpperSemicontinuous.measurable ?_
  unfold free openOpt
  refine upperSemicontinuous_ciInf (fun W => ?_) fun B => Continuous.upperSemicontinuous ?_
  · exact ⟨0,forall_mem_range.2 fun B => Finset.sum_nonneg fun _ he => openCost_nonneg T W (len_pos B.2 he)⟩
  · refine continuous_finsetSum _ fun e _ => ?_
    unfold openCost
    split_ifs <;> fun_prop

theorem free_piece (j : ℕ) (W : Path) : free T (piece T j W) = openOpt T (fun t => W (j*T+t)) :=
  openOpt_congr (c := W (j*T)) fun t ht => piece_eq W j ht.1 ht.2

theorem free_mean (hT : 0 < T) (j : ℕ) : ∫ W, free T (piece T j W) ∂wiener = ∫ W, free T W ∂wiener := by
  have hj : (0:ℝ) ≤ j*T := by positivity
  have hi : Integrable (free T) wiener := .of_bound (free_measurable hT).aestronglyMeasurable (T^3/12)
    (ae_of_all _ fun W => by rw [Real.norm_of_nonneg (free_bounds hT W).1]; exact (free_bounds hT W).2)
  rw [← avg (law hj one_pos) hi]
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  simp only [free_piece]
  exact (openOpt_congr (c := W (j*T)) fun t ht => by simp [look,max_eq_left ht.1]).symm

theorem free_sum_le (hT : 0 < T) (W : Path) (K : ℕ) : ∀ L, K*T < L →
    ∑ j ∈ Finset.range K, free T (piece T j W) ≤ openOpt L W := by
  have h (K : ℕ) : ∑ j ∈ Finset.range (K+1), free T (piece T j W) ≤ openOpt ((K+1:ℕ)*T) W := by
    induction K with
    | zero => simp [free_piece]
    | succ K ih =>
      rw [Finset.sum_range_succ,free_piece]
      have := open_cut (A := (K+1:ℕ)*T) (T := T) (by positivity) hT W
      rw [show ((K+1+1:ℕ):ℝ)*T = (K+1:ℕ)*T+T by push_cast; ring]
      linarith
  intro L hL
  cases K with
  | zero => simpa using openOpt_nonneg L W
  | succ K =>
    have := open_cut (A := (K+1:ℕ)*T) (T := L-(K+1:ℕ)*T) (by positivity) (by linarith) W
    rw [add_sub_cancel] at this
    linarith [h K,openOpt_nonneg (L-(K+1:ℕ)*T) fun t => W ((K+1:ℕ)*T+t)]

theorem pieces_fun_independent (hT : 0 ≤ T) : iIndepFun (fun j => piece T j) wiener := by
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun s sets hs => ?_
  classical
  have h := (iIndepSet_iff_meas_biInter (fun i => (piece_measurable T i)
    (show MeasurableSet (if i ∈ s then sets i else univ) by
      split_ifs with hi
      · exact hs i hi
      · exact .univ))).mp (pieces_independent hT (E := fun i => if i ∈ s then sets i else univ) fun i => by
      split_ifs with hi
      · exact hs i hi
      · exact .univ) s
  have e (i : ℕ) (hi : i ∈ s) : (if i ∈ s then sets i else univ) = sets i := ite_eq_left hi
  rw [Finset.prod_congr rfl fun i hi => by rw [e i hi]] at h
  rw [← h]
  congr 1
  exact iInter₂_congr fun i hi => by rw [e i hi]

/-- The sum over the blocks is close to its mean. -/
theorem free_dev (hT : 0 < T) (K : ℕ) : ∫ W, (∑ j ∈ Finset.range K, free T (piece T j W)-K*∫ W, free T W ∂wiener)^2 ∂wiener ≤
    K*(T^3/12)^2 := by
  have hm (j : ℕ) : Measurable fun W => free T (piece T j W) := (free_measurable hT).comp (piece_measurable T j)
  have hL (j : ℕ) : MemLp (fun W => free T (piece T j W)) 2 wiener := by
    refine MemLp.of_bound (hm j).aestronglyMeasurable (T^3/12) (ae_of_all _ fun W => ?_)
    rw [Real.norm_of_nonneg (free_bounds hT _).1]; exact (free_bounds hT _).2
  have hv (j : ℕ) : Var[fun W => free T (piece T j W); wiener] ≤ (T^3/12)^2 := by
    refine (variance_le_expectation_sq (hm j).aestronglyMeasurable).trans ?_
    refine (integral_mono (hL j).integrable_sq (integrable_const ((T^3/12)^2)) fun W => ?_).trans_eq (by simp)
    exact pow_le_pow_left₀ (free_bounds hT _).1 (free_bounds hT _).2 2
  have h1 := IndepFun.variance_sum (μ := wiener) (s := Finset.range K)
    (X := fun j W => free T (piece T j W)) (fun j _ => hL j) fun i _ j _ hij =>
      ((pieces_fun_independent hT.le).indepFun hij).comp (free_measurable hT) (free_measurable hT)
  have hs : MemLp (∑ j ∈ Finset.range K, fun W => free T (piece T j W)) 2 wiener := memLp_finsetSum' _ fun j _ => hL j
  rw [variance_eq_integral hs.aestronglyMeasurable.aemeasurable] at h1
  have h2 : ∫ W, (∑ j ∈ Finset.range K, fun W => free T (piece T j W)) W ∂wiener = K*∫ W, free T W ∂wiener := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun j _ => (hL j).integrable (by norm_num)]
    simp [free_mean hT]
  rw [h2] at h1
  simp only [Finset.sum_apply] at h1
  rw [h1]
  exact (Finset.sum_le_sum fun j _ => hv j).trans_eq (by simp)

theorem pin_congr (L : ℝ) (W : Path) : pinOpt L (path (fun (t : ℝ≥0) (W : Path) => W t) W) = pinOpt L W := by
  unfold pinOpt
  refine iInf_congr fun B => Finset.sum_congr rfl fun e he => ?_
  have hp := B.2.proper e he
  simp only [pinCost,path,Real.coe_toNNReal _ hp.1,Real.coe_toNNReal _ (hp.1.trans hp.2.1.le)]

theorem open_congr (L : ℝ) (W : Path) : openOpt L (path (fun (t : ℝ≥0) (W : Path) => W t) W) = openOpt L W :=
  openOpt_congr (c := 0) fun _ ht => by simp [path,Real.coe_toNNReal _ ht.1]

/-- **The best partition of all has the risk C·L in the mean of absolute differences.** -/
theorem pin_l1 (hε : 0 < ε) : ∀ᶠ L : ℝ in atTop, Integrable (fun W : Path => pinOpt L W) wiener ∧
    ∫ W : Path, |pinOpt L W-sharpC*L| ∂wiener ≤ ε*L := by
  have h1 := open_tendsto wiener_brownian
  have h2 := pin_tendsto wiener_brownian
  simp only [open_congr] at h1
  simp only [pin_congr] at h2
  have hC := sharpC_pos
  obtain ⟨T,hT,hT'⟩ := ((eventually_gt_atTop (0:ℝ)).and (h1.eventually_const_lt (show sharpC-ε/8 < sharpC by linarith))).exists
  set μ := ∫ W : Path, free T W ∂wiener
  have hμ : (sharpC-ε/8)*T < μ := (lt_div_iff₀ hT).mp hT'
  set B := (T^3/12)^2
  have hB : 0 ≤ B := by positivity
  filter_upwards [eventually_gt_atTop 0,h2.eventually_lt_const (show sharpC < sharpC+ε/8 by linarith),
    eventually_ge_atTop (16*(sharpC*T)/ε),eventually_ge_atTop (32*B/(T*ε^2))] with L hL hL2 hL3 hL4
  have ip : Integrable (fun W : Path => pinOpt L W) wiener := by
    simpa only [pin_congr] using pinOpt_integrable wiener_brownian L
  refine ⟨ip,?_⟩
  rw [div_lt_iff₀ hL] at hL2
  rw [div_le_iff₀ hε] at hL3
  rw [div_le_iff₀ (by positivity)] at hL4
  set K := ⌈L/T⌉₊-1
  have hc : 0 < ⌈L/T⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hK : ((K:ℕ):ℝ)+1 = ⌈L/T⌉₊ := by exact_mod_cast (show K+1 = ⌈L/T⌉₊ by omega)
  have hK1 : (K:ℝ)*T < L := by
    have := Nat.ceil_lt_add_one (show 0 ≤ L/T by positivity)
    rw [← lt_div_iff₀ hT]; linarith
  have hK2 : L ≤ (K+1)*T := by
    rw [← div_le_iff₀ hT,hK]; exact Nat.le_ceil _
  let X (W : Path) := ∑ j ∈ Finset.range K, free T (piece T j W)
  have hX0 (W : Path) : 0 ≤ X W := Finset.sum_nonneg fun j _ => (free_bounds hT _).1
  have hX1 (W : Path) : X W ≤ K*(T^3/12) :=
    (Finset.sum_le_sum fun j _ => (free_bounds hT _).2).trans_eq (by simp)
  have hXm : Measurable X := Finset.measurable_sum _ fun j _ => (free_measurable hT).comp (piece_measurable T j)
  have hXL : MemLp X 2 wiener := MemLp.of_bound hXm.aestronglyMeasurable (K*(T^3/12))
    (ae_of_all _ fun W => by rw [Real.norm_of_nonneg (hX0 W)]; exact hX1 W)
  have iX : Integrable X wiener := hXL.integrable (by norm_num)
  have mX : ∫ W, X W ∂wiener = K*μ := by
    simp only [X]
    rw [integral_finsetSum _ fun j _ => ?_]
    · simp [free_mean hT,μ]
    · refine .of_bound ((free_measurable hT).comp (piece_measurable T j)).aestronglyMeasurable (T^3/12) (ae_of_all _ fun W => ?_)
      rw [Real.norm_of_nonneg (free_bounds hT _).1]; exact (free_bounds hT _).2
  have iS : Integrable (fun W => (X W-K*μ)^2) wiener := (hXL.sub (memLp_const _)).integrable_sq
  have dS : ∫ W, (X W-K*μ)^2 ∂wiener ≤ K*B := free_dev hT K
  have le (W : Path) : X W ≤ pinOpt L W := (free_sum_le hT W K L hK1).trans (openOpt_le_pinOpt hL.le W)
  -- the mean of the lower bound
  have k1 : (sharpC-ε/4)*L ≤ K*μ := by
    rcases le_or_gt (sharpC-ε/8) 0 with h|h
    · have : 0 ≤ μ := integral_nonneg fun W => (free_bounds hT W).1
      have : (sharpC-ε/4)*L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hL.le
      exact this.trans (by positivity)
    · have a1 : (K:ℝ)*((sharpC-ε/8)*T) ≤ K*μ := by gcongr
      have a2 : (sharpC-ε/8)*L ≤ (sharpC-ε/8)*((K+1)*T) := by gcongr
      nlinarith [mul_pos hε hT]
  have k2 : K*μ ≤ (sharpC+ε/8)*L := by
    rw [← mX]; exact (integral_mono iX ip le).trans hL2.le
  set a := ε*L/8
  have ha : 0 < a := by positivity
  have pt (W : Path) : |pinOpt L W-sharpC*L| ≤ (pinOpt L W-X W)+(a+(X W-K*μ)^2/(4*a))+ε*L/4 := by
    have b1 : |X W-K*μ| ≤ a+(X W-K*μ)^2/(4*a) := by
      have : 0 ≤ (|X W-K*μ|-2*a)^2/(4*a) := by positivity
      have e : (|X W-K*μ|-2*a)^2/(4*a) = |X W-K*μ|^2/(4*a)-|X W-K*μ|+a := by field_simp; ring
      rw [e,sq_abs] at this; linarith
    obtain ⟨c1,c2⟩ := abs_le.mp b1
    rw [abs_le]
    have := le W
    constructor <;> nlinarith
  have i1 : Integrable (fun W : Path => pinOpt L W-X W) wiener := ip.sub iX
  have i2 : Integrable (fun W : Path => a+(X W-K*μ)^2/(4*a)) wiener := (integrable_const _).add (iS.div_const _)
  have i3 : Integrable (fun W : Path => (pinOpt L W-X W)+(a+(X W-K*μ)^2/(4*a))) wiener := i1.add i2
  refine (integral_mono (ip.sub (integrable_const _)).abs (i3.add (integrable_const (ε*L/4))) pt).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add i3 (integrable_const _),integral_add i1 i2,integral_sub ip iX,integral_add (integrable_const _) (iS.div_const _),mX]
  simp only [integral_const,probReal_univ,one_smul]
  have d1 : (∫ W, (X W-K*μ)^2 ∂wiener)/(4*a) ≤ ε*L/16*4/4 := by
    rw [div_le_iff₀ (by positivity)]
    refine dS.trans ?_
    have e1 : (K:ℝ)*B*T ≤ L*B := by nlinarith
    have e2 : L*(32*B) ≤ L*(L*(T*ε^2)) := by gcongr
    simp only [a]
    have : (K:ℝ)*B*T ≤ (ε*L/16*4/4*(4*(ε*L/8)))*T := by nlinarith
    exact le_of_mul_le_mul_right this hT
  have ea : a = ε*L/8 := rfl
  rw [← integral_div] at d1
  linarith [hL2,k1,d1,mul_pos hε hL,sub_mul sharpC (ε/4) L,add_mul sharpC (ε/8) L]

end OracleCount.DropCuts
