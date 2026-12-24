import SharpRisk.FivePilots
import SharpRisk.PooledFinite
import Mathlib.Tactic

/-! # Average the pilot contrasts, then fit one empirical histogram

All scores, weights, knots and heights use the same sample. The
temperature parameter β is fixed. The data size scales the scores.
The proof allows an adaptive benchmark in the original menu.
-/

open MeasureTheory Filter Set Real
open scoped Topology
noncomputable section
namespace OracleCount.SharpRisk.Averaging
open GeneralPilot

variable {ι : Type} [Fintype ι] [Nonempty ι] {n : ℕ} {β : ℝ}

def wt (β : ℝ) (n : ℕ) (s : ι → ℝ) (j : ι) : ℝ :=
  exp (-(n:ℝ)*s j/β) / ∑ i, exp (-(n:ℝ)*s i/β)

theorem wt_pos (β : ℝ) (n : ℕ) (s : ι → ℝ) (j : ι) : 0 < wt β n s j :=
  div_pos (exp_pos _) (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty)

theorem wt_sum (β : ℝ) (n : ℕ) (s : ι → ℝ) : ∑ j, wt β n s j = 1 := by
  unfold wt
  rw [← Finset.sum_div, div_self]
  exact (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty).ne'

/-- Pointwise in location. Integrate to compare any two histograms.
The weighted pilot averages the actual loss gaps, including their sizes. -/
theorem average_gap (β : ℝ) (n : ℕ) (s q : ι → ℝ) (h k : ℝ) :
    (h - ∑ i, wt β n s i * q i)^2 - (k - ∑ i, wt β n s i * q i)^2 =
      ∑ i, wt β n s i * ((h-q i)^2 - (k-q i)^2) := by
  have eq (i) : wt β n s i * ((h-q i)^2 - (k-q i)^2) =
      (h^2-k^2)*wt β n s i - 2*(h-k)*(wt β n s i*q i) := by ring
  simp_rw [eq]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, wt_sum]
  ring

/-- Soft selection incurs a score gap of at most β log(m)/n. -/
theorem score_gap (hb : 0 < β) (hn : 0 < (n:ℝ)) (s : ι → ℝ) (k : ι) :
    ∑ j, wt β n s j * (s j - s k) ≤ β * log (Fintype.card ι) / n := by
  let m : ℝ := Fintype.card ι
  have hm : 0 < m := by unfold m; positivity
  let w := wt β n s
  have h (j : ι) : w j * ((n:ℝ)*(s j - s k)/β - log m + 1) ≤ w k / m := by
    apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (wt_pos β n s j).le).trans
    rw [exp_sub, exp_log hm]
    unfold w wt
    rw [← mul_div_assoc, div_mul_eq_mul_div, ← exp_add]
    rw [show -(n:ℝ)*s j/β + n*(s j - s k)/β = -(n:ℝ)*s k/β by ring]
  have hu := Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
  have hw : ∑ i, w i = 1 := wt_sum _ _ _
  have hk : w k ≤ 1 := (Finset.single_le_sum (f := w)
    (fun j _ => (wt_pos β n s j).le) (Finset.mem_univ k)).trans_eq hw
  have he (j : ι) : w j * (n*(s j - s k)/β - log m + 1) =
      (n:ℝ)/β * (w j * (s j - s k)) + (1-log m)*w j := by ring
  simp_rw [he] at hu
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, show (Fintype.card ι:ℝ) = m from rfl,
    mul_div_cancel₀ _ hm.ne'] at hu
  change ∑ j, w j * (s j - s k) ≤ β * log m / n
  have hl : (n:ℝ)/β * ∑ j, w j * (s j - s k) ≤ log m := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hb] at hl
  rw [le_div_iff₀ hn]
  linarith

def avg (β : ℝ) (K : ι → ℝ → ℝ → ℝ) (X : Fin n → ℝ) (x : ℝ) :=
  ∑ j, wt β n (fun i => cvScore (K i) X) j * linPilot (K j) X x

omit [Nonempty ι] in
theorem l2 {K : ι → ℝ → ℝ → ℝ} (hK : ∀ i, Measurable (Function.uncurry (K i)))
    (hcol : ∀ j t, MemLp (fun x => K j x t) 2 unitVol) :
    L2Pilot (n := n) (avg β K) := by
  constructor
  · refine Finset.measurable_sum _ fun j _ => Measurable.mul ?_ (linPilot_meas (hK j))
    have hs (i) : Measurable (fun z : (Fin n → ℝ) × ℝ =>
        exp (-(n:ℝ)*cvScore (K i) z.1/β)) :=
      (((cvScore_meas (hK i)).comp measurable_fst).const_mul _).div_const _ |>.exp
    exact (hs j).div (Finset.measurable_sum _ fun i _ => hs i)
  · intro X
    refine memLp_finsetSum _ fun j _ => MemLp.const_mul ?_ _
    exact (memLp_finsetSum Finset.univ (fun i _ => hcol j (X i))).mul_const _

theorem avg_loss {K : ι → ℝ → ℝ → ℝ} (X : Fin n → ℝ) {f : ℝ → ℝ}
    (hf : H1Density f) (hcol : ∀ j t, MemLp (fun x => K j x t) 2 unitVol)
    (havg : L2Pilot (n := n) (avg β K)) :
    sqDist (avg β K X) f ≤
      ∑ j, wt β n (fun i => cvScore (K i) X) j * sqDist (linPilot (K j) X) f := by
  let w := wt β n fun i => cvScore (K i) X
  have hw : ∑ i, w i = 1 := wt_sum _ _ _
  have hi (j) : MemLp (linPilot (K j) X) 2 unitVol :=
    (memLp_finsetSum Finset.univ (fun i _ => hcol j (X i))).mul_const _
  have h (j) : Integrable (fun x => w j * (linPilot (K j) X x - f x)^2) unitVol :=
    ((hi j).sub (density_memLp hf)).integrable_sq.const_mul _
  simp only [sqDist_eq, ← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => h j]
  refine integral_mono ((havg.memLp X).sub (density_memLp hf)).integrable_sq
    (integrable_finsetSum _ fun j _ => h j) fun x => ?_
  let a := avg β K X x
  have e (j) : w j * (linPilot (K j) X x - f x)^2 =
      w j * (linPilot (K j) X x - a)^2 + 2*(a-f x)*(w j * linPilot (K j) X x) +
      (f x ^ 2-a^2)*w j := by ring
  change (a-f x)^2 ≤ ∑ j, w j * (linPilot (K j) X x - f x)^2
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw]
  have hp : 0 ≤ ∑ j, w j * (linPilot (K j) X x - a)^2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (wt_pos β n _ j).le (sq_nonneg _)
  rw [show (∑ j, w j * linPilot (K j) X x) = a from rfl]
  linarith

omit [Nonempty ι] in
/-- Allow an explicit score gap in the pointwise comparison. -/
theorem compare_one {S L M : ι → ℝ} {d η : ℝ} (hd : 0 < d) (hd' : d < 1)
    (he : 0 < η) (hm : ∀ i, 0 ≤ M i) (j k : ι) :
    (1-d)^2 * L j ≤ (1+d)^2 * L k + 4*(d*η + errSum S L M η / d) +
      (1-d^2)*(S j-S k) := by
  let V := d*η + errSum S L M η / d
  have aux (i : ι) := err_le_delta (S := S) (L := L) hd he hm i
  have low : (1-d)*M j ≤ (1+d)*M k + 2*V + (S j-S k) := by
    dsimp only [V]
    linarith [(abs_le.mp (aux j).1).1, (abs_le.mp (aux k).1).2]
  have h₁ : L j ≤ (1+d)*M j + V := by
    dsimp only [V]
    linarith [(abs_le.mp (aux j).2).2]
  have h₂ : (1-d)*M k ≤ L k + V := by
    dsimp only [V]
    linarith [(abs_le.mp (aux k).2).1]
  have a := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (1-d))
  have b := mul_le_mul_of_nonneg_left low (mul_nonneg (sub_nonneg.mpr hd'.le)
    (show 0 ≤ 1+d by positivity))
  have c := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (1+d))
  change _ ≤ (1+d)^2 * L k + 4*V + _
  linarith only [a,b,c]

theorem compare_avg {S L M s : ι → ℝ} {d η : ℝ} (hd : 0 < d) (hd' : d < 1)
    (he : 0 < η) (hm : ∀ i, 0 ≤ M i) (k : ι)
    (hs : ∀ j, S j-S k = s j-s k) (hb : 0 < β) (hn : 0 < (n:ℝ)) :
    (1-d)^2 * ∑ j, wt β n s j * L j ≤
      (1+d)^2 * L k + 4*(d*η + errSum S L M η / d) + β * (Fintype.card ι) / n := by
  let V := (1+d)^2 * L k + 4*(d*η + errSum S L M η / d)
  have h (j) : (1-d)^2 * (wt β n s j * L j) ≤
      V * wt β n s j + (1-d^2)*(wt β n s j * (s j-s k)) := by
    have h₁ := compare_one (S := S) (L := L) hd hd' he hm j k
    rw [hs j] at h₁
    unfold V
    linarith only [mul_le_mul_of_nonneg_left h₁ (wt_pos β n s j).le]
  have hu := Finset.sum_le_sum (s := Finset.univ) fun j _ => h j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      wt_sum, mul_one] at hu
  have hm' : 0 < (Fintype.card ι:ℝ) := by positivity
  refine hu.trans (add_le_add_right ?_ _)
  have hg := (score_gap hb hn s k).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (log_le_self hm'.le) hb.le) hn.le)
  exact (mul_le_mul_of_nonneg_left hg (by nlinarith : 0 ≤ 1-d^2)).trans
    (mul_le_of_le_one_left (by positivity) (by nlinarith))

variable {I : ℕ → Type} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
  {K : ∀ n, I n → ℝ → ℝ → ℝ} {f : ℝ → ℝ}

/-- Finite sample inequality. B can depend on X, even via the truth. -/
theorem oracle_bound (hb : 0 < β) (hk : MenuOK K) (hf : H1Density f) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    Integrable (fun X => sqDist (avg β (K n) X) f) (sampleLaw f n) ∧
    ∀ B : (Fin n → ℝ) → ℝ, Integrable B (sampleLaw f n) →
    (∀ X, ∃ k, sqDist (linPilot (K n k) X) f ≤ B X) →
    ∀ d : ℝ, 0 < d → d < 1 →
    (1-d)^2 * (∫ X, sqDist (avg β (K n) X) f ∂sampleLaw f n) ≤
      (1+d)^2 * (∫ X, B X ∂sampleLaw f n) + 4*(d+C/d)*(Fintype.card (I n))/n := by
  have := hf.prob
  obtain ⟨A,D,hd⟩ := hk.good
  obtain ⟨C,hC,hE⟩ := linPilot_error hf A D
  refine ⟨C+β, by positivity, fun n hn => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hη : (0:ℝ) < 1 / n := by positivity
  let L (j : I n) (X : Fin n → ℝ) := sqDist (linPilot (K n j) X) f
  let M (j : I n) := ∫ X, L j X ∂sampleLaw f n
  have hM (j) : 0 ≤ M j := integral_nonneg fun _ => sqDist_nonneg _ _
  have hl2 : L2Pilot (n := n) (avg β (K n)) := l2 (hk.meas n) (hk.cols n)
  have hL (j) : Integrable (L j) (sampleLaw f n) :=
    (linPilot_risk hf (hd n hn j) (by omega : 0 < n)).1
  have hi : Integrable (fun X => sqDist (avg β (K n) X) f) (sampleLaw f n) := by
    refine (integrable_finsetSum Finset.univ (fun j _ => hL j)).mono'
      (hl2.measurable_sqDist hf).aestronglyMeasurable (ae_of_all _ fun X => ?_)
    rw [Real.norm_of_nonneg (sqDist_nonneg _ _)]
    refine (avg_loss X hf (hk.cols n) hl2).trans (Finset.sum_le_sum fun j _ => ?_)
    exact mul_le_of_le_one_left (sqDist_nonneg _ _)
      ((Finset.single_le_sum (f := wt β n fun i => cvScore (K n i) X)
        (fun i _ => (wt_pos _ _ _ i).le) (Finset.mem_univ j)).trans_eq (wt_sum _ _ _))
  refine ⟨hi,fun B hB hdom d hd₁ hd₂ => ?_⟩
  have he (j : I n) := hE n hn _ (K n j) le_rfl (hd n hn j) (M j) rfl
  let U (X : Fin n → ℝ) := errSum (fun j => shiftScore f (K n j) X)
    (fun j => L j X) M (1 / n)
  have hU : Integrable U (sampleLaw f n) :=
    integrable_finsetSum _ fun j _ => (he j).1.div_const _
  have hUi : ∫ X, U X ∂sampleLaw f n ≤ Fintype.card (I n) * (C / n) := by
    have e : ∫ X, U X ∂sampleLaw f n = ∑ j, ∫ X,
        ((shiftScore f (K n j) X - M j)^2 + (L j X - M j)^2) / (M j + 1 / n)
          ∂sampleLaw f n := integral_finsetSum _ fun j _ => (he j).1.div_const _
    rw [e]
    refine (Finset.sum_le_sum (g := fun _ => C / n) fun j _ => ?_).trans_eq (by simp)
    rw [integral_div, div_le_iff₀ (add_pos_of_nonneg_of_pos (hM j) hη)]
    refine (he j).2.trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  let m : ℝ := Fintype.card (I n)
  have hpt (X : Fin n → ℝ) : (1-d)^2 * sqDist (avg β (K n) X) f ≤
      (1+d)^2 * B X + 4*(d*(1/n) + U X/d) + β*m/n := by
    obtain ⟨k,hk'⟩ := hdom X
    refine (mul_le_mul_of_nonneg_left (avg_loss X hf (hk.cols n) hl2)
      (sq_nonneg (1-d))).trans ?_
    have hu := compare_avg (S := fun j => shiftScore f (K n j) X)
      (L := fun j => L j X) (s := fun j => cvScore (K n j) X) hd₁ hd₂ hη hM k
      (fun j => by unfold shiftScore; ring) hb hn0
    exact hu.trans (add_le_add_left (add_le_add_left
      (mul_le_mul_of_nonneg_left hk' (sq_nonneg _)) _) _)
  have hV : Integrable (fun X => d * (1 / (n:ℝ)) + U X / d) (sampleLaw f n) :=
    (integrable_const _).add (hU.div_const d)
  have hsum : Integrable (fun X => (1+d)^2*B X + 4*(d*(1/n)+U X/d)) (sampleLaw f n) :=
    (hB.const_mul _).add (hV.const_mul _)
  have hbound := integral_mono (hi.const_mul ((1-d)^2))
    (hsum.add (integrable_const (β*m/n))) hpt
  simp only [Pi.add_apply] at hbound
  rw [integral_const_mul, integral_add hsum (integrable_const _),
    integral_add (hB.const_mul _) (hV.const_mul _), integral_const_mul, integral_const_mul,
    integral_add (integrable_const _) (hU.div_const _), integral_div, integral_const,
    integral_const] at hbound
  simp only [probReal_univ, one_smul] at hbound
  have hm : (1:ℝ) ≤ m := by unfold m; exact_mod_cast Fintype.card_pos (α := I n)
  have h₃ := mul_le_mul_of_nonneg_left (show 1 ≤ 1/d by
    rw [le_div_iff₀ hd₁]; linarith) (by positivity : 0 ≤ β*m/n)
  have h₄ : β*m/n ≤ 4*β*m/n*(1/d) := by
    have h₅ : 0 ≤ β*m/n := by positivity
    rw [show 4*β*m/n = 4*(β*m/n) by ring]
    linarith only [h₃, h₅]
  refine hbound.trans ?_
  rw [add_assoc]
  refine add_le_add_right ?_ _
  calc
    _ ≤ 4*(d*(m/n) + m*(C/n)/d) + 4*β*m/n*(1/d) := by gcongr
    _ = _ := by unfold m; ring

/-- Compete with the best pilot on each realized sample, including
the resulting histogram's comparison with the empirical grid oracle. -/
theorem finite (hb : 0 < β) (hk : MenuOK K) (hf : H1Density f) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      Integrable (fun X => ⨅ k, sqDist (linPilot (K n k) X) f) (sampleLaw f n) ∧
      √(∫ X, sqDist (avg β (K n) X) f ∂sampleLaw f n) ≤
        √(hindsight f K n) + C * √((Fintype.card (I n):ℝ) / n) ∧
      ∀ G : ℕ, 0 < G → ∀ B : (Fin n → ℝ) → Bins,
        (∀ X, GridFit (avg β (K n) X) X G (B X)) → CountableRule B →
        Integrable (fun X => histLoss f X (B X)) (sampleLaw f n) ∧
        √(∫ X, histLoss f X (B X) ∂sampleLaw f n) ≤
          √(∫ X, gridLoss f X G ∂sampleLaw f n) +
            2 * (√(hindsight f K n) + C * √((Fintype.card (I n):ℝ) / n)) := by
  obtain ⟨C,hC,he⟩ := oracle_bound hb hk hf
  refine ⟨√(32 * (1+C)), by positivity, fun n hn => ?_⟩
  obtain ⟨hi,hb'⟩ := he n hn
  obtain ⟨A,D,hD⟩ := hk.good
  let L (j : I n) (X : Fin n → ℝ) := sqDist (linPilot (K n j) X) f
  have hL (j) : Integrable (L j) (sampleLaw f n) :=
    (linPilot_risk hf (hD n hn j) (by omega : 0 < n)).1
  have hmin : Integrable (fun X => ⨅ j, L j X) (sampleLaw f n) := by
    have hm := AEMeasurable.iInf (f := L) (fun j => (hL j).aemeasurable)
    obtain ⟨k⟩ := (inferInstance : Nonempty (I n))
    refine (hL k).mono' hm.aestronglyMeasurable (ae_of_all _ fun X => ?_)
    have hnneg (j : I n) : 0 ≤ L j X := sqDist_nonneg _ _
    rw [Real.norm_of_nonneg (le_ciInf hnneg)]
    exact ciInf_le ⟨0, forall_mem_range.mpr hnneg⟩ k
  have h0 : 0 ≤ hindsight f K n :=
    integral_nonneg fun _ => le_ciInf fun _ => sqDist_nonneg _ _
  have hp : √(∫ X, sqDist (avg β (K n) X) f ∂sampleLaw f n) ≤
      √(hindsight f K n) + √(32 * (1+C)) * √((Fintype.card (I n):ℝ) / n) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine root_regret (integral_nonneg fun _ => sqDist_nonneg _ _) h0 (by positivity)
      (fun d h₁ h₂ => ?_)
    rw [← mul_div_assoc]
    refine hb' _ hmin (fun X => ?_) d h₁ h₂
    obtain ⟨i,hi'⟩ := Finite.exists_min (fun j => L j X)
    exact ⟨i, le_ciInf hi'⟩
  refine ⟨hmin,hp,fun G hG B hB hr => ?_⟩
  have hc : ContinuousOn f (Icc 0 1) := by
    have := hf.ac.continuousOn
    rwa [uIcc_of_le zero_le_one] at this
  obtain ⟨hi',ht⟩ := grid_root_bound hf (by omega : 0 < n) hG (l2 (hk.meas n) (hk.cols n)) hi
    hB (hr.measurable_comp (measurable_histLoss_fixed hc))
  exact ⟨hi', ht.trans (add_le_add_right (mul_le_mul_of_nonneg_left hp (by norm_num)) _)⟩

/-- An accurate benchmark in the menu transfers to the weighted pilot. -/
theorem risk (hb : 0 < β) (hk : MenuOK K) (hf : H1Density f)
    {q : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hq : PilotRisk f q)
    (hbench : ∀ n X, ∃ i, sqDist (linPilot (K n i) X) f ≤ sqDist (q n X) f) :
    PilotRisk f (fun n => avg β (K n)) := by
  obtain ⟨C, -, bound⟩ := oracle_bound hb hk hf
  refine ⟨fun n => l2 (hk.meas n) (hk.cols n), ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn using (bound n hn).1
  have hu := (hq.lim.const_mul 9).add (hk.small.const_mul (16 * (1/2 + C / (1/2))))
  simp only [mul_zero, add_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (by positivity) (integral_nonneg fun X => sqDist_nonneg _ _)) ?_ hu
  filter_upwards [eventually_ge_atTop 2, hq.int] with n hn hi
  have hmul := (bound n hn).2 _ hi (hbench n) (1/2) (by norm_num) (by norm_num)
  have h0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpow : (n:ℝ)^(2/3:ℝ) / n = 1 / (n:ℝ)^(1/3:ℝ) := by
    rw [div_eq_div_iff h0.ne' (by positivity), ← Real.rpow_add h0]
    norm_num
  have hc := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (n:ℝ)^(2/3:ℝ))
  rw [mul_add, ← mul_div_assoc, mul_comm ((n:ℝ)^(2/3:ℝ)) (_ * _ * _),
    mul_div_assoc, hpow, mul_assoc (4 * _) _ (1 / _), ← mul_div_assoc, mul_one] at hc
  linarith only [hc]

/-- All five families on the published grid. The same data-only rule
works pointwise for every H¹ density, for every fixed β > 0 and offset. -/
theorem five_sharp (b : ℕ) (hb : 0 < β) :
    let q := fun n => avg (n := n) β (dyadicPool five b n)
    ∃ B : ∀ n : ℕ, (Fin n → ℝ) → Bins,
      (∀ n X, GridFit (q n X) X (poolGrid b n) (B n X)) ∧
      (∀ n, CountableRule (B n)) ∧
      (∀ n X, (B n X).card ≤ poolGrid b n) ∧
      ∀ f, H1Density f →
        PilotRisk f q ∧
        (∀ n, Measurable fun X => histLoss f X (B n X)) ∧
        (∀ᶠ n in atTop, Integrable (fun X => histLoss f X (B n X)) (sampleLaw f n)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * ∫ X, histLoss f X (B n X) ∂sampleLaw f n)
          atTop (𝓝 (sharpC * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ))) := by
  intro q
  have hk := five_ok b
  have hne : ∀ n : ℕ, Nonempty (Family × Fin (top n + b + 1)) := fun _ => ⟨(.spline,0)⟩
  have hG (n) : 0 < poolGrid b n := by unfold poolGrid; positivity
  have hq (n) : L2Pilot (q n) := l2 (hk.meas n) (hk.cols n)
  choose B hB hR using fun n => exists_grid_rule (hq n) (hG n)
  refine ⟨B, hB, hR, fun n X => grid_card (hB n X).1, fun f hf => ?_⟩
  have hcont : ContinuousOn f (Icc 0 1) := by
    have := hf.ac.continuousOn
    rwa [uIcc_of_le zero_le_one] at this
  have hm (n) : Measurable fun X => histLoss f X (B n X) :=
    (hR n).measurable_comp (measurable_histLoss_fixed hcont)
  obtain ⟨s,_,hs⟩ := OracleCount.SharpRisk.five_sharp b
  have hp : PilotRisk f q :=
    risk hb hk hf (hs.risk f hf).1 fun n X => ⟨s n X,le_rfl⟩
  exact ⟨hp, hm, grid_pilot_sharp hf hp hG (poolGrid_fine b) hB hm⟩

end OracleCount.SharpRisk.Averaging

#print axioms OracleCount.SharpRisk.Averaging.average_gap
#print axioms OracleCount.SharpRisk.Averaging.score_gap
#print axioms OracleCount.SharpRisk.Averaging.avg_loss
#print axioms OracleCount.SharpRisk.Averaging.oracle_bound
#print axioms OracleCount.SharpRisk.Averaging.finite
#print axioms OracleCount.SharpRisk.Averaging.risk
#print axioms OracleCount.SharpRisk.Averaging.five_sharp
