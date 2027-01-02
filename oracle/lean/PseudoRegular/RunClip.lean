module

public import PseudoRegular.RunStability
public import PseudoRegular.Expected
public import AlmostSure.OracleLoss
import Mathlib.Tactic

/-! Localizing grid optima around their deterministic bias. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk AlmostSure SharpCount

variable {n N m J T : ℕ} {f g : ℝ → ℝ} {t : ℝ}

def batchU (t : ℝ) (f : ℝ → ℝ) (n N m J : ℕ) (w : Batch) :=
  opt (fun i j => runEdge (fun a b => binCost f n w (node N m J a,node N m J b)) i j + t) m

def biasU (t : ℝ) (f : ℝ → ℝ) (n N m J : ℕ) :=
  opt (fun i j => runEdge (fun a b => freeCost f n (node N m J a) (node N m J b)) i j + t) m

theorem batchU_draw (t : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (hn : 0 < n) (N m J : ℕ) :
    batchU t f n N m J (draw n X) = blockU t f X N m J := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  unfold batchU blockU
  simp only [binCost,cnt_draw,mul_div_mul_left _ _ hn']
  rfl

theorem batchU_measurable (t : ℝ) (f : ℝ → ℝ) (n N J : ℕ) (hm : 0 < m) :
    Measurable[AlmostSure.regionField ((J:ℝ)/N) (((J:ℝ)+1)/N)] (batchU t f n N m J) := by
  let := AlmostSure.regionField ((J:ℝ)/N) (((J:ℝ)+1)/N)
  let c := fun w a b => binCost f n w (node N m J a,node N m J b)
  refine measurable_opt_of (c := fun w i j => runEdge (c w) i j + t)
    fun i j hij hj => Measurable.add_const ?_ t
  refine runEdge_lift (c := c) hij Measurable (fun _ _ => Measurable.inf) ?_
  intro d q _ _ he
  unfold stretch
  refine Finset.measurable_fun_sum _ fun k hk => ?_
  have hd : i+(k+1)*d ≤ m := by
    rw [← he] at hj
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right d (Finset.mem_range.mp hk)) i).trans hj
  exact binCost_measurable (W := id) (fun l r hl hr => cnt_region hl hr) f n
    (e := (node N m J (i+k*d),node N m J (i+(k+1)*d)))
    (node_ge_first N m J _) (node_le_last hm hd N J)

theorem batchU_near (ht : 0 ≤ t) (hf : Continuous f) (hn : 0 < n) (hm : 0 < m)
    (hj : J < N) {w : Batch} {q : ℝ} (hq : 0 ≤ q)
    (hR : RegAt f n (1/((N:ℝ)*m)) q w) :
    |batchU t f n N m J w - biasU t f n N m J| ≤ m*q := by
  have hN := (Nat.zero_le _).trans_lt hj
  apply runOpt_lip ht hq
  intro i j hij hje
  have hl := node_strict hN hm J hij
  have hd : 1/((N:ℝ)*m) ≤ node N m J j - node N m J i := by
    rw [node_sub]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [show (i:ℝ)+1 ≤ j by exact_mod_cast hij]
  have h1 := binCost_le hf hn (by positivity) hR (node_nonneg N m J i) (node_le_one hj hm hje) hd
  rw [abs_of_nonneg (sub_nonneg.mpr (freeCost_le_bin hf n w le_rfl hl.le le_rfl))]
  linarith only [h1]


theorem blocks_le_twice (hT : 0 < T) (hn : 0 < n) : (blocks T n:ℝ) ≤ 2 * scale n := by
  have hn' : 1 ≤ scale n := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  unfold blocks
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  have he : scale n / T ≤ scale n :=
    div_le_self (by linarith) (by exact_mod_cast hT)
  unfold scale at *
  linarith

theorem grid_sure (h : H1Density f) (hT : 0 < T) (hm : 0 < m) :
    Sure f fun n X => RegAt (ext f) n (1/((blocks T n:ℝ)*m)) ((n:ℝ)^(1/75:ℝ)) (draw n X) := by
  obtain ⟨F,hF⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image h.dens.cont.continuousOn
  let M := max 1 F
  have hM : 1 ≤ M := le_max_left _ _
  have hp : 0 < M := zero_lt_one.trans_le hM
  obtain ⟨B,hB,hB'⟩ := poly_exp_bdd (c := 1/(64*M)) (by positivity)
  refine ⟨8*B,?_⟩
  filter_upwards [eventually_gt_atTop 0, scale_limit.eventually (eventually_ge_atTop (6*(m:ℝ))),
    scale_limit.eventually (eventually_ge_atTop (16*M^2))] with n hn h1 h2
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hq : 1 ≤ (n:ℝ)^(1/75:ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hy : (n:ℝ)^(1/75:ℝ) ≤ scale n := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hcap (x) (hx : x ∈ Icc (0:ℝ) 1) : ext f x ≤ M :=
    (hF ⟨x,hx,rfl⟩).trans (le_max_right _ _)
  obtain ⟨E,hE,hpE,hreg⟩ := grid_prob h.dens hn hcap hM hq
  rw [h.law_ext] at hpE
  refine ⟨E,hE,hpE.trans ?_,fun X hX => ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ (2*(n:ℝ))^2 * (2 * Real.exp (-(1/(64*M)*(n:ℝ)^(1/75:ℝ)))) * n^3 :=
        by gcongr <;> norm_num; linarith
      _ = 8 * ((n:ℝ)^5 * Real.exp (-(1/(64*M)*(n:ℝ)^(1/75:ℝ)))) := by ring
      _ ≤ _ := by gcongr; exact hB' n
  have hN := blocks_pos hT hn
  have hs := scale_pos hn
  have hnv : 3 * scale n ≤ n * (1/((blocks T n:ℝ)*m)) := by
    rw [← mul_div_assoc, mul_one,le_div_iff₀ (by positivity)]
    calc
      _ ≤ 3 * scale n * ((2*scale n)*m) := by gcongr; exact blocks_le_twice hT hn
      _ ≤ scale n ^ 3 := by linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (scale n))]
      _ = _ := scale_cube n
  exact (hreg X hX).regAt h.dens hn hcap hp.le hq (by linarith) (by
    apply le_trans _ (le_mul_of_one_le_left (by positivity) hq)
    linarith)

end OracleCount.PseudoRegular
