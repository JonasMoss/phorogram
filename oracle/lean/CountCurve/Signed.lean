import Penalised.SumVariance
import Penalised.BrownianPeak
import CountCurve.PackedPath

/-! # Block costs at prices of any sign

The variance of the least cost of a block has a bound that does not depend on the price. The mean
cost is continuous in slope and price. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open Penalised Penalised.Local

private theorem cost_diff (W : Path) (θ p : ℝ) {q a b : ℝ} (hq : |q| ≤ 1/2)
    (ha : 0 ≤ a) (hab : a+1 ≤ b) :
    |cost W θ p q (a,b) - cost 0 θ p q (a,b)| ≤
      (1+|θ|) * ((b-a)^3 + 600 * charge W a b) := by
  have he : cost W θ p q (a,b) - cost 0 θ p q (a,b) =
      -(1-q) * noise W (a,b) + θ * (2 * cross W 1 (a,b)) := by
    simp [cost,noise,cross]
    ring
  have hn : 0 ≤ noise W (a,b) := div_nonneg (sq_nonneg _) (by dsimp; linarith)
  have hc : 0 ≤ charge W a b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd : 0 ≤ (b-a)^3 := pow_nonneg (by linarith) _
  have hq' : |1-q| ≤ 2 := (abs_sub _ _).trans (by rw [abs_one]; linarith)
  obtain ⟨h₁,h₂⟩ := local_bounds W 1 ha hab
  have h₃ : |2 * cross W 1 (a,b)| ≤ (b-a)^3 + 600 * charge W a b := by
    simp only [bias,one_pow,one_mul] at h₂
    linarith
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_neg,abs_of_nonneg hn,abs_mul,add_mul,one_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left h₃ (abs_nonneg _))
  linarith [mul_le_mul_of_nonneg_right hq' hn]

/-- The part of the cost that depends on the path. -/
theorem total_diff (W : Path) (θ p : ℝ) {q a c : ℝ} (hq : |q| ≤ 1/2)
    {l : List Bin} (h : Tiles a c l) (ha : 0 ≤ a) :
    |total (cost W θ p q) l - total (cost 0 θ p q) l| ≤
      (1+|θ|) * ((c-a)^3 + 600 * (account W c - account W a)) := by
  induction h with
  | nil => simp [total]
  | @cons a b c l hab h ih =>
    have hbc := h.ordered
    have hpow : (b-a)^3 + (c-b)^3 ≤ (c-a)^3 := by
      linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr (show a ≤ b by linarith))
        (sub_nonneg.mpr hbc)) (sub_nonneg.mpr (show a ≤ c by linarith))]
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add (cost_diff W θ p hq ha hab)
      (ih (by linarith))).trans ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith [charge_le W ha hab]) (by positivity)

/-- The size of a path on [0,J]. -/
def budget (J : ℕ) (W : Path) := (J:ℝ)^3 + 600 * account W J

theorem budget_nonneg (J : ℕ) (W : Path) : 0 ≤ budget J W := by
  unfold budget; have := account_nonneg W J; positivity

theorem tiles_diff (W : Path) (θ p : ℝ) {q : ℝ} (hq : |q| ≤ 1/2) {J : ℕ} {l : List Bin}
    (h : Tiles 0 J l) :
    |total (cost W θ p q) l - total (cost 0 θ p q) l| ≤ (1+|θ|) * budget J W := by
  refine (total_diff W θ p hq h le_rfl).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold budget
  rw [sub_zero]
  linarith [account_nonneg W 0]

theorem value_diff (W : Path) (θ p : ℝ) {q : ℝ} (hq : |q| ≤ 1/2) (J : ℕ) :
    |value θ p q J W - value θ p q J 0| ≤ (1+|θ|) * budget J W := by
  obtain ⟨l,hl,el⟩ := attained θ p q J W
  obtain ⟨k,hk,ek⟩ := attained θ p q J 0
  apply abs_le.mpr
  constructor
  · linarith [(abs_le.mp (tiles_diff W θ p hq hl)).1, value_le θ p q 0 hl]
  · linarith [(abs_le.mp (tiles_diff W θ p hq hk)).2, value_le θ p q W hk]

theorem budget_lp (J : ℕ) : MemLp (budget J) 2 wiener := by
  have hs : MemLp (fun W => osc W ^ 2) 2 wiener := by
    apply (memLp_two_iff_integrable_sq sq_integrable.aestronglyMeasurable).mpr
    simpa only [← pow_mul] using (show Integrable (fun W => osc W ^ (2*2)) wiener from fourth_int)
  have hi (i : ℕ) : MemLp (fun W => stepOsc W i ^ 2) 2 wiener :=
    hs.comp_measurePreserving (stationary_shift i)
  have h (n : ℕ) : MemLp (fun W => prefixSq W n) 2 wiener :=
    memLp_finsetSum _ (fun i _ => hi i)
  have ha : MemLp (fun W => account W J) 2 wiener := (h _).add (h _)
  exact (memLp_const ((J:ℝ)^3)).add (ha.const_mul _)

/-- The bound K for the variance does not depend on the price. -/
theorem value_var (J : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ θ p q : ℝ, |q| ≤ 1/2 → MemLp (value θ p q J) 2 wiener ∧
      Var[value θ p q J; wiener] ≤ K*(1+θ^2) := by
  let B := ∫ W, budget J W ^ 2 ∂wiener
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  refine ⟨2*B+1,by positivity,?_⟩
  intro θ p q hq
  let c := value θ p q J 0
  let F := fun W => value θ p q J W - c
  have hm := (value_int_signed θ p hq J).aestronglyMeasurable
  have hF : MemLp F 2 wiener := ((budget_lp J).const_mul (1+|θ|)).mono'
    (hm.sub aestronglyMeasurable_const) (ae_of_all _ fun W =>
      (Real.norm_eq_abs _).le.trans (value_diff W θ p hq J))
  constructor
  · have he : value θ p q J = F + (fun _ => c) := by ext W; simp [F]
    rw [he]
    exact hF.add (memLp_const _)
  rw [← variance_sub_const hm c]
  refine (variance_le_expectation_sq hF.aestronglyMeasurable).trans ?_
  change (∫ W, F W ^ 2 ∂wiener) ≤ _
  calc
    _ ≤ ∫ W, (1+|θ|)^2 * budget J W ^ 2 ∂wiener := by
      apply integral_mono hF.integrable_sq ((budget_lp J).integrable_sq.const_mul _)
      intro W
      simpa only [sq_abs,mul_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (value_diff W θ p hq J) 2
    _ = (1+|θ|)^2 * B := integral_const_mul _ _
    _ ≤ (2*B+1)*(1+θ^2) := by
      have he : (1+|θ|)^2 ≤ 2*(1+θ^2) := by nlinarith [sq_nonneg (|θ|-1),sq_abs θ]
      linarith [mul_le_mul_of_nonneg_right he hB,sq_nonneg θ]

variable {p q : ℝ}

/-- Moving the slope. -/
theorem total_slope {a b : ℝ} {l : List Bin} (h : Tiles a b l) (ha : 0 ≤ a) (hq : |q| ≤ 1/2)
    (x y p : ℝ) (W : Path) :
    total (cost W x p q) l ≤ total (cost W y p q) l +
      (|x^2-y^2| + |x-y|) * ((b-a)^3 + 600*(account W b - account W a)) := by
  induction h with
  | nil => simp [total]
  | @cons a b c l hab ht ih =>
    have hbc := ht.ordered
    have hd : 0 ≤ (b-a)^3 := pow_nonneg (by linarith) _
    have hpow : (b-a)^3 + (c-b)^3 ≤ (c-a)^3 := by
      linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr (show a ≤ b by linarith))
        (sub_nonneg.mpr hbc)) (sub_nonneg.mpr (show a ≤ c by linarith))]
    obtain ⟨-,h₂⟩ := local_bounds W 1 ha hab
    have hch := charge_le W ha hab
    have hc : 0 ≤ charge W a b := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hn : 0 ≤ noise W (a,b) := div_nonneg (sq_nonneg _) (by dsimp; linarith)
    have h₃ : |2 * cross W 1 (a,b)| ≤ (b-a)^3 + 600 * charge W a b := by
      simp only [bias,one_pow,one_mul] at h₂
      linarith
    have e : cost W x p q (a,b) - cost W y p q (a,b) =
        (1+q)/12*((x^2-y^2) * (b-a)^3) + (x-y)*(2 * cross W 1 (a,b)) := by
      simp only [cost, bias, cross]; ring
    have h4 : (x-y)*(2 * cross W 1 (a,b)) ≤ |x-y| * ((b-a)^3 + 600 * charge W a b) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)
    have h5 : (1+q)/12*((x^2-y^2) * (b-a)^3) ≤ |x^2-y^2| * (b-a)^3 := by
      have h6 := mul_le_mul_of_nonneg_right (le_abs_self (x^2-y^2)) hd
      have h7 : 0 ≤ |x^2-y^2| * (b-a)^3 := by positivity
      have h8 := abs_le.mp hq
      nlinarith
    have h9 := ih (by linarith)
    simp only [total,List.map_cons,List.sum_cons] at h9 ⊢
    have h10 : (|x^2-y^2| + |x-y|)*((b-a)^3 + 600*charge W a b) +
        (|x^2-y^2| + |x-y|)*((c-b)^3 + 600*(account W c - account W b)) ≤
        (|x^2-y^2| + |x-y|)*((c-a)^3 + 600*(account W c - account W a)) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h11 : 0 ≤ |x^2-y^2| * (600*charge W a b) := by positivity
    nlinarith

theorem budget_int (J : ℕ) : Integrable (budget J) wiener := (budget_lp J).integrable one_le_two

theorem mean_slope (hq : |q| ≤ 1/2) (x y p : ℝ) (J : ℕ) :
    mean x p q J ≤ mean y p q J + (|x^2-y^2| + |x-y|) * ∫ W, budget J W ∂wiener := by
  have h := integral_mono (value_int_signed x p hq J)
    ((value_int_signed y p hq J).add ((budget_int J).const_mul (|x^2-y^2| + |x-y|))) fun W => by
      obtain ⟨l,hl,he⟩ := attained y p q J W
      simp only [Pi.add_apply, he]
      refine (value_le x p q W hl).trans ((total_slope hl le_rfl hq x y p W).trans ?_)
      gcongr
      unfold budget; rw [sub_zero]; linarith [account_nonneg W 0]
  simp only [Pi.add_apply] at h
  rwa [integral_add (value_int_signed y p hq J) ((budget_int J).const_mul _),
    integral_const_mul] at h

theorem mean_cont (hq : |q| ≤ 1/2) (J : ℕ) :
    Continuous fun x : ℝ × ℝ => mean x.1 x.2 q J := by
  set B := ∫ W, budget J W ∂wiener
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h1 : Tendsto (fun y : ℝ × ℝ => (|y.1^2-x.1^2| + |y.1-x.1|)*B + |y.2-x.2| * J) (𝓝 x) (𝓝 0) := by
    have : Continuous fun y : ℝ × ℝ => (|y.1^2-x.1^2| + |y.1-x.1|)*B + |y.2-x.2| * J := by fun_prop
    simpa using this.tendsto x
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) h1)
  rw [Real.dist_eq, abs_le]
  have a1 := mean_slope hq y.1 x.1 y.2 J
  have a2 := mean_slope hq x.1 y.1 y.2 J
  have a3 := mean_price_le x.1 y.2 x.2 hq J
  have a4 := mean_price_le x.1 x.2 y.2 hq J
  rw [abs_sub_comm x.1, abs_sub_comm (x.1^2)] at a2
  rw [abs_sub_comm x.2] at a4
  constructor <;> linarith

end OracleCount.CountCurve
