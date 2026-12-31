module

public import JumpRisk.Tree.Split
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-! # The average over all trees, with exponential weights

The first of two independent samples gives the least squares lines on every tree of depth at most
d, clipped to [0,B]. The second one gives each tree the weight exp(-m S/(2B)), where S is its least
squares score plus a price per piece. `avg` is the weighted mean of all fits. `avg_risk`: its risk
has the bound of the best single tree. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot
variable {M B : ℝ} {P : Measure ℝ} {f : ℝ → ℝ} {m d : ℕ}

/-- **Exponential weights.** The mean energy is at most that of any single item, plus a mean code
length ℓ. -/
theorem gibbs {τ : Type*} {S : Finset τ} (E ℓ : τ → ℝ) {i : τ} (hi : i ∈ S)
    (hℓ : ∑ j ∈ S, Real.exp (-ℓ j) ≤ 1) :
    ∑ j ∈ S, Real.exp (-E j) / (∑ k ∈ S, Real.exp (-E k)) * (E j - ℓ j) ≤ E i := by
  have hp := fun j (_ : j ∈ S) => Real.exp_pos (-E j)
  have hZ : 0 < ∑ k ∈ S, Real.exp (-E k) := Finset.sum_pos hp ⟨i, hi⟩
  set Z := ∑ k ∈ S, Real.exp (-E k) with hZe
  have h1 : ∑ j ∈ S, Real.exp (-E j) / Z = 1 := by rw [← Finset.sum_div, div_self hZ.ne']
  have h2 : ∀ j ∈ S, Real.exp (-E j) / Z * (E j - ℓ j + Real.log Z) ≤
      Real.exp (-ℓ j) - Real.exp (-E j) / Z := fun j _ => by
    have hw : 0 < Real.exp (-E j) / Z := div_pos (Real.exp_pos _) hZ
    have h3 := Real.add_one_le_exp (E j - ℓ j + Real.log Z)
    have h4 : Real.exp (-E j) / Z * Real.exp (E j - ℓ j + Real.log Z) = Real.exp (-ℓ j) := by
      rw [Real.exp_add, Real.exp_log hZ, div_mul_eq_mul_div, ← mul_assoc, ← Real.exp_add,
        mul_div_assoc, div_self hZ.ne', mul_one]
      congr 1; ring
    have := mul_le_mul_of_nonneg_left h3 hw.le
    rw [h4] at this; linarith
  have h5 := Finset.sum_le_sum h2
  rw [Finset.sum_sub_distrib, h1] at h5
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul] at h5
  have h6 : -E i ≤ Real.log Z := by
    rw [Real.le_log_iff_exp_le hZ]
    exact Finset.single_le_sum (f := fun k => Real.exp (-E k)) (fun j _ => (Real.exp_pos _).le) hi
  linarith

/-- The weight of a tree before normalization. -/
def wt (B : ℝ) (T : Tree) (p : (Fin m → ℝ) × (Fin m → ℝ)) : ℝ :=
  Real.exp (-(m / (2 * B) * treeScore B T p))

/-- **The average over all trees.** -/
def avg (B : ℝ) (m d : ℕ) (p : (Fin m → ℝ) × (Fin m → ℝ)) (x : ℝ) : ℝ :=
  ∑ T ∈ Tree.upTo d, wt B T p / (∑ T' ∈ Tree.upTo d, wt B T' p) * cand B p.1 T x

theorem measurable_avg (B : ℝ) (m d : ℕ) : Measurable (Function.uncurry (avg B m d)) := by
  have hw (T : Tree) : Measurable fun q : ((Fin m → ℝ) × (Fin m → ℝ)) × ℝ => wt B T q.1 := by
    have h : Measurable fun p : (Fin m → ℝ) × (Fin m → ℝ) => treeScore B T p :=
      measurable_score (measurable_cand measurable_fst T) measurable_snd _
    exact Real.measurable_exp.comp ((h.comp measurable_fst).const_mul _).neg
  have hc (T : Tree) : Measurable fun q : ((Fin m → ℝ) × (Fin m → ℝ)) × ℝ => cand B q.1.1 T q.2 :=
    measurable_cand (Y := fun p : (Fin m → ℝ) × (Fin m → ℝ) => p.1) measurable_fst T
  have hZ : Measurable fun q : ((Fin m → ℝ) × (Fin m → ℝ)) × ℝ => ∑ T ∈ Tree.upTo d, wt B T q.1 :=
    Finset.measurable_fun_sum _ fun T _ => hw T
  have hs : Measurable fun q : ((Fin m → ℝ) × (Fin m → ℝ)) × ℝ => ∑ T ∈ Tree.upTo d,
      wt B T q.1 / (∑ T' ∈ Tree.upTo d, wt B T' q.1) * cand B q.1.1 T q.2 :=
    Finset.measurable_fun_sum _ fun T _ => ((hw T).div hZ).mul (hc T)
  exact hs

theorem weights_sum (B : ℝ) (p : (Fin m → ℝ) × (Fin m → ℝ)) :
    0 < ∑ T ∈ Tree.upTo d, wt B T p ∧
      ∑ T ∈ Tree.upTo d, wt B T p / (∑ T' ∈ Tree.upTo d, wt B T' p) = 1 := by
  have hZ : 0 < ∑ T ∈ Tree.upTo d, wt B T p :=
    Finset.sum_pos (fun T _ => Real.exp_pos _) ⟨_, Tree.leaf_mem d⟩
  exact ⟨hZ, by rw [← Finset.sum_div, div_self hZ.ne']⟩

theorem avg_cand (hB : 0 ≤ B) (p : (Fin m → ℝ) × (Fin m → ℝ)) : Cand B (avg B m d p) := by
  obtain ⟨hZ, h1⟩ := weights_sum (d := d) B p
  have hw (T : Tree) : 0 ≤ wt B T p / (∑ T' ∈ Tree.upTo d, wt B T' p) :=
    div_nonneg (Real.exp_pos _).le hZ.le
  have hm : Measurable (avg B m d p) := by
    have h := (measurable_avg B m d).comp (measurable_prodMk_left (x := p))
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using h
  refine ⟨hm, fun x =>
    Finset.sum_nonneg fun T _ => mul_nonneg (hw T) ((cand_cand hB _ T).nonneg x), fun x => ?_,
    fun x hx => Finset.sum_eq_zero fun T _ => by rw [(cand_cand hB _ T).out x hx, mul_zero]⟩
  calc avg B m d p x ≤ ∑ T ∈ Tree.upTo d, wt B T p / (∑ T' ∈ Tree.upTo d, wt B T' p) * B :=
        Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left ((cand_cand hB _ T).le x) (hw T)
    _ = B := by rw [← Finset.sum_mul, h1, one_mul]

theorem avg_dead (hB : 0 ≤ B) {p : (Fin m → ℝ) × (Fin m → ℝ)}
    (hp : ∀ i, p.1 i ∉ Ioc (0:ℝ) 1) : avg B m d p = 0 := by
  ext x
  exact Finset.sum_eq_zero fun T _ => by rw [cand_dead hp hB T, Pi.zero_apply, mul_zero]

/-- The loss of an average is at most the average loss. -/
theorem average_loss {τ : Type*} {S : Finset τ} {w : τ → ℝ} {g : τ → ℝ → ℝ} (hw : ∀ j ∈ S, 0 ≤ w j)
    (h1 : ∑ j ∈ S, w j = 1) (hg : ∀ j, Cand B (g j)) (hf : Cand M f)
    (ha : Cand B fun x => ∑ j ∈ S, w j * g j x) :
    sqDist (fun x => ∑ j ∈ S, w j * g j x) f ≤ ∑ j ∈ S, w j * sqDist (g j) f := by
  have hi (j : τ) := ((hg j).sq_sub hf).const_mul (w j)
  simp only [sqDist, ← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun j _ => hi j]
  refine intervalIntegral.integral_mono_on zero_le_one (ha.sq_sub hf)
    (by simpa only [Finset.sum_fn] using IntervalIntegrable.sum S fun j _ => hi j) fun x _ => ?_
  have h3 : (∑ j ∈ S, w j * g j x) - f x = ∑ j ∈ S, w j * (g j x - f x) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
  rw [h3]
  simpa only [smul_eq_mul] using (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le hw h1
    fun j _ => mem_univ (g j x - f x)

theorem quarter_le {t : ℝ} (ht : 3/2 ≤ t) : Real.exp (-t) ≤ 1/4 := by
  refine (Real.exp_le_exp.2 (neg_le_neg ht)).trans ?_
  have h1 : (4:ℝ) ≤ Real.exp (3/2) := by
    have h2 := Real.exp_one_gt_d9
    have h3 : Real.exp 1 * (1 + 1/2) ≤ Real.exp 1 * Real.exp (1/2) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1/2:ℝ)]) (Real.exp_pos 1).le
    rw [← Real.exp_add] at h3
    norm_num at h3 h2 ⊢
    linarith
  rw [Real.exp_neg, show (1:ℝ)/4 = 4⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) h1

/-- The loss for given samples. -/
theorem avg_bound (h : Box M P f) (hB : 0 < B) (hm : 0 < m) {T₀ : Tree}
    (hT : T₀ ∈ Tree.upTo d) (p : (Fin m → ℝ) × (Fin m → ℝ)) {E : Tree → ℝ}
    (hE : ∀ T, 0 ≤ E T ∧
      2 * dev P f (cand B p.1 T) (cand B p.1 T₀) (29 * B / m * T.leaves) p.2 ≤ E T) :
    sqDist (avg B m d p) f ≤ 3 * sqDist (cand B p.1 T₀) f + 2 * price B m T₀.leaves +
      ∑ T ∈ Tree.upTo d, E T := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨hZ, h1⟩ := weights_sum (d := d) B p
  set Z := ∑ T ∈ Tree.upTo d, wt B T p with hZe
  have hw (T : Tree) : 0 ≤ wt B T p / Z := div_nonneg (Real.exp_pos _).le hZ.le
  have hw1 (T : Tree) (hT : T ∈ Tree.upTo d) : wt B T p / Z ≤ 1 :=
    (div_le_one hZ).2 (Finset.single_le_sum (f := fun T => wt B T p)
      (fun _ _ => (Real.exp_pos _).le) hT)
  have hg := gibbs (S := Tree.upTo d) (fun T => m / (2 * B) * treeScore B T p)
    (fun T => 3/2 * (T.leaves:ℝ)) hT (by
      have h2 (T : Tree) : Real.exp (-(3/2 * (T.leaves:ℝ))) = Real.exp (-(3/2)) ^ T.leaves := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      simp only [h2]
      have := quarter_le le_rfl
      exact (Tree.sum_leaves_le (Real.exp_pos _).le this d).trans (by linarith))
  have h3 (T : Tree) : m / (2 * B) * treeScore B T p - 3/2 * (T.leaves:ℝ) =
      m / (2 * B) * score (cand B p.1 T) (29 * B / m * T.leaves) p.2 := by
    unfold treeScore score price; field_simp; ring
  have h4 : ∑ T ∈ Tree.upTo d, wt B T p / Z * score (cand B p.1 T) (29 * B / m * T.leaves) p.2 ≤
      treeScore B T₀ p := by
    have h5 : 0 < m / (2 * B) := by positivity
    refine le_of_mul_le_mul_left ?_ h5
    refine le_trans (le_of_eq ?_) hg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [h3]
    change _ = wt B T p / Z * _
    ring
  have h6 (T : Tree) : sqDist (cand B p.1 T) f = 3 * sqDist (cand B p.1 T₀) f +
      2 * price B m T₀.leaves + 2 * dev P f (cand B p.1 T) (cand B p.1 T₀) (29 * B / m * T.leaves) p.2 +
      2 * (score (cand B p.1 T) (29 * B / m * T.leaves) p.2 - treeScore B T₀ p) := by
    have e1 := sqDist_expand h (cand_cand hB.le p.1 T)
    have e2 := sqDist_expand h (cand_cand hB.le p.1 T₀)
    unfold treeScore score dev
    linarith
  refine (average_loss (fun T _ => hw T) h1 (fun T => cand_cand hB.le p.1 T) h.cand
    (avg_cand hB.le p)).trans ?_
  calc _ ≤ ∑ T ∈ Tree.upTo d, (wt B T p / Z * (3 * sqDist (cand B p.1 T₀) f +
        2 * price B m T₀.leaves - 2 * treeScore B T₀ p) + E T +
        2 * (wt B T p / Z * score (cand B p.1 T) (29 * B / m * T.leaves) p.2)) := by
        refine Finset.sum_le_sum fun T hT => ?_
        rw [h6 T]
        have h7 := mul_le_mul_of_nonneg_left (hE T).2 (hw T)
        have h8 := mul_le_mul_of_nonneg_right (hw1 T hT) (hE T).1
        linarith
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, h1, ← Finset.mul_sum]
        linarith

/-- **The risk of the average** for a known height B. The bound is that of `est_risk`. -/
theorem avg_risk (h : Box M P f) (hB : 0 < B) (hM : M ≤ B) (hm : 0 < m) {T₀ : Tree}
    (hT : T₀ ∈ Tree.upTo d) {e : ℝ} (hg : Good f T₀ 0 1 e) :
    ∫ p, sqDist (avg B m d p) f ∂(Measure.pi fun _ => P).prod (Measure.pi fun _ => P) ≤
      3 * e + 86 * B / m * T₀.leaves := by
  have := h.prob
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [integral_prod _ (loss_integrable (measurable_avg B m d) (fun p => avg_cand hB.le p) h.cand)]
  obtain ⟨i1, j1⟩ := fit_risk (ι := Fin m) h T₀ le_rfl one_pos (by norm_num) hg
  have hS : ∀ Y : Fin m → ℝ, ∫ Z, sqDist (avg B m d (Y, Z)) f ∂(Measure.pi fun _ => P) ≤
      3 * (∫ x in (0:ℝ)..(0+1), (pw (lineFit Y) T₀ 0 1 x - f x) ^ 2) +
        (2 * price B m T₀.leaves + 32 * B / m * (1/2)) := fun Y => by
    choose E h1 h2 h3 using fun T : Tree => dev_mean (κ := Fin m) h hB hM (cand_cand hB.le Y T)
      le_rfl (cand_cand hB.le Y T₀) le_rfl (29 * B / m * T.leaves)
    have e1 (T : Tree) : Real.exp (-((m:ℝ) / (16 * B) * (29 * B / m * T.leaves))) =
        Real.exp (-(29/16)) ^ T.leaves := by
      rw [← Real.exp_natCast_mul]; congr 1; field_simp
    simp only [Fintype.card_fin, e1] at h3
    have h4 := (Tree.sum_leaves_le (Real.exp_pos _).le (quarter_le (by norm_num : (3/2:ℝ) ≤ 29/16)) d)
    have h5 : ∑ T ∈ Tree.upTo d, ∫ W, E T W ∂(Measure.pi fun _ : Fin m => P) ≤ 32 * B / m * (1/2) := by
      refine (Finset.sum_le_sum fun T _ => h3 T).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h4.trans
        (by linarith [quarter_le (by norm_num : (3/2:ℝ) ≤ 29/16)])) (by positivity)
    have h6 := integral_mono_of_nonneg (ae_of_all _ fun _ => sqDist_nonneg _ _)
      ((integrable_const (3 * sqDist (cand B Y T₀) f + 2 * price B m T₀.leaves)).add
        (integrable_finsetSum (Tree.upTo d) fun T _ => h2 T))
      (ae_of_all _ fun W => avg_bound h hB hm hT (Y, W) (E := fun T => E T W) fun T => h1 T W)
    refine h6.trans ?_
    have e2 := integral_add (integrable_const (μ := Measure.pi fun _ : Fin m => P)
      (3 * sqDist (cand B Y T₀) f + 2 * price B m T₀.leaves))
      (integrable_finsetSum (Tree.upTo d) fun T _ => h2 T)
    simp only [Pi.add_apply] at e2 ⊢
    rw [e2, integral_finsetSum _ fun T _ => h2 T]
    simp only [integral_const, probReal_univ, one_smul]
    have h7 := clip_error h hM Y T₀
    rw [add_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left h7 three_pos.le) (add_le_add_right h5 _)
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => integral_nonneg fun _ => sqDist_nonneg _ _)
    ((i1.const_mul 3).add (integrable_const _)) (ae_of_all _ hS)).trans ?_
  have e1 := integral_add (i1.const_mul 3) (integrable_const (μ := Measure.pi fun _ : Fin m => P)
    (2 * price B m T₀.leaves + 32 * B / m * (1/2)))
  simp only [Pi.add_apply] at e1 ⊢
  rw [e1, integral_const_mul]
  have hL : (1:ℝ) ≤ T₀.leaves := by exact_mod_cast T₀.leaves_pos
  have a1 := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ B / m)
  have a2 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hM hm'.le)
    (zero_le_one.trans hL)
  simp only [Fintype.card_fin, price, integral_const, probReal_univ, one_smul] at j1 ⊢
  have r1 : 2 * M / m * T₀.leaves = 2 * (M / m * T₀.leaves) := by ring
  have r2 : 32 * B / m * T₀.leaves = 32 * (B / m * T₀.leaves) := by ring
  have r3 : 86 * B / m * T₀.leaves = 86 * (B / m * T₀.leaves) := by ring
  have r4 : 32 * B / m * (1/2) = 16 * (B / m) := by ring
  rw [r1] at j1
  rw [r2, r3, r4]
  linarith

end OracleCount.JumpRisk
