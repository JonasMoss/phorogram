import CountCurve.Curve
import Penalised.ClockIndependent
import Penalised.ClockModulus
import Penalised.SumMoment

/-! # The mean cost of nearly unit bins

`unit θ q` is the mean cost of a bin of length one. Bins near a unit grid cost at least as much as
the grid, up to a small error, and the grid has the mean cost at every phase. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace OracleCount.CountCurve
open Penalised Penalised.Local

variable {q θ p : ℝ}

/-- The mean cost of a bin of length one, without the price. -/
def unit (θ q : ℝ) : ℝ := mean θ 0 q 1

theorem unit_tiles {l : List Bin} (h : Tiles 0 ((1:ℕ):ℝ) l) : l = [(0,1)] := by
  have key : ∀ (a b : ℝ) (l : List Bin), Tiles a b l → a = 0 → b = 1 → l = [(0,1)] := by
    intro a b l h ha hb
    cases h with
    | nil => linarith
    | @cons a c b l hab ht =>
      have h1 := ht.ordered
      have hc : c = 1 := by linarith
      cases ht with
      | nil => rw [ha, hc]
      | @cons _ d _ l hab' ht' => have := ht'.ordered; linarith
  exact key _ _ l h rfl (by simp)

theorem value_unit (θ p q : ℝ) (W : Path) : value θ p q 1 W = cost W θ 0 q (0,1) + p := by
  obtain ⟨l, hl, he⟩ := attained θ p q 1 W
  rw [he, unit_tiles hl]
  simp [total, cost]

theorem mean_unit (θ p : ℝ) (hq : |q| ≤ 1/2) : mean θ p q 1 = unit θ q + p := by
  unfold unit mean
  have : (fun W => value θ p q 1 W) = fun W => value θ 0 q 1 W + p := by
    funext W; rw [value_unit, value_unit, add_zero]
  rw [this, integral_add (value_int_signed θ 0 hq 1) (integrable_const p)]
  simp

/-- The mean cost of a unit bin is affine in the tilt. -/
theorem unit_affine (θ : ℝ) (hq : |q| ≤ 1/2) : unit θ q + unit θ (-q) = 2*unit θ 0 := by
  have hq' : |-q| ≤ 1/2 := by rwa [abs_neg]
  unfold unit mean
  rw [← integral_add (value_int_signed θ 0 hq 1) (value_int_signed θ 0 hq' 1),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  simp only [value_unit, cost]; ring

/-- The error of moving a bin by δ. -/
def shake (θ δ : ℝ) (W : Path) : ℝ :=
  6*(modulus 3 δ W * modulus 3 3 W) + |θ| * (4*modulus 3 δ W + 2*δ*modulus 3 3 W)

theorem shake_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (W : Path) : 0 ≤ shake θ δ W := by
  have := modulus_nonneg 3 δ W; have := modulus_nonneg 3 3 W
  unfold shake; positivity

theorem near_cost {α δ : ℝ} (hα : α ∈ Icc (0:ℝ) 1) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hq : |q| ≤ 1/2)
    (W : Path) (e : Bin) (he : e.1+1 ≤ e.2) (h1 : e.1 ∈ Icc α (α+δ))
    (h2 : e.2 ∈ Icc (α+1) (α+1+δ)) :
    cost W θ 0 q (α,α+1) - shake θ δ W ≤ cost W θ 0 q e := by
  obtain ⟨a, b⟩ := e
  dsimp only at he h1 h2
  set μ := modulus 3 δ W
  set S := modulus 3 3 W
  have hμ : 0 ≤ μ := modulus_nonneg _ _ _
  have hS : 0 ≤ S := modulus_nonneg _ _ _
  have I : ∀ x, 0 ≤ x → x ≤ 3 → x ∈ Icc (0:ℝ) ((3:ℕ):ℝ) := fun x h h' => ⟨h, by exact_mod_cast h'⟩
  have near : ∀ x y, 0 ≤ x → x ≤ 3 → 0 ≤ y → y ≤ 3 → |x-y| ≤ δ → |W x - W y| ≤ μ :=
    fun x y a b c d h => modulus_bound W (I x a b) (I y c d) h
  have far : ∀ x y, 0 ≤ x → x ≤ 3 → 0 ≤ y → y ≤ 3 → |W x - W y| ≤ S := fun x y a b c d =>
    modulus_bound W (I x a b) (I y c d) (by rw [abs_le]; constructor <;> linarith)
  obtain ⟨α0, α1⟩ := hα
  obtain ⟨a0, a1⟩ := h1
  obtain ⟨b0, b1⟩ := h2
  have n1 := abs_le.mp (near a α (by linarith) (by linarith) (by linarith) (by linarith)
    (by rw [abs_le]; constructor <;> linarith))
  have n2 := abs_le.mp (near b (α+1) (by linarith) (by linarith) (by linarith) (by linarith)
    (by rw [abs_le]; constructor <;> linarith))
  have f1 := abs_le.mp (far b a (by linarith) (by linarith) (by linarith) (by linarith))
  have f2 := abs_le.mp (far (α+1) α (by linarith) (by linarith) (by linarith) (by linarith))
  have hd : 0 < b-a := by linarith
  -- noise
  have hn1 : noise W (a,b) ≤ (W b - W a)^2 := div_le_self (sq_nonneg _) (by dsimp; linarith)
  have hn2 : noise W (α,α+1) = (W (α+1) - W α)^2 := by simp [noise]
  have hn3 : (W b - W a)^2 - (W (α+1) - W α)^2 ≤ 4*(μ*S) := by
    have e1 : (W b - W a)^2 - (W (α+1) - W α)^2 =
        ((W b - W (α+1)) - (W a - W α)) * ((W b - W a) + (W (α+1) - W α)) := by ring
    rw [e1]
    have e2 : |(W b - W (α+1)) - (W a - W α)| ≤ 2*μ := by rw [abs_le]; constructor <;> linarith
    have e3 : |(W b - W a) + (W (α+1) - W α)| ≤ 2*S := by rw [abs_le]; constructor <;> linarith
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul e2 e3 (abs_nonneg _) (by positivity)).trans (by linarith)
  -- cross
  have hi : ∀ u v, IntervalIntegrable (fun x => W x) volume u v := fun u v =>
    W.continuous.intervalIntegrable _ _
  have c1 : ∀ u v, cross W 1 (u,v) = ∫ x in u..v, ((W u + W v)/2 - W x) := fun u v => by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hi _ _)]
    simp [cross]; ring
  have hj : ∀ r u v, IntervalIntegrable (fun x => r - W x) volume u v := fun r u v =>
    intervalIntegrable_const.sub (hi u v)
  have hcr : |cross W 1 (a,b) - cross W 1 (α,α+1)| ≤ 2*μ + δ*S := by
    rw [c1, c1, ← intervalIntegral.integral_add_adjacent_intervals (hj _ a (a+1)) (hj _ (a+1) b)]
    have s1 : (∫ x in a..(a+1), ((W a + W b)/2 - W x)) =
        ∫ x in α..(α+1), ((W a + W b)/2 - W (x+(a-α))) := by
      rw [intervalIntegral.integral_comp_add_right (fun x => (W a + W b)/2 - W x)]
      congr 1 <;> ring
    have s2 : |(∫ x in α..(α+1), ((W a + W b)/2 - W (x+(a-α)))) -
        ∫ x in α..(α+1), ((W α + W (α+1))/2 - W x)| ≤ 2*μ := by
      rw [← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (hj _ _ _), ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2*μ) fun x hx => ?_).trans
        (by simp)
      rw [uIoc_of_le (by linarith)] at hx
      have := abs_le.mp (near (x+(a-α)) x (by linarith [hx.1]) (by linarith [hx.2])
        (by linarith [hx.1]) (by linarith [hx.2]) (by rw [abs_le]; constructor <;> linarith))
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    have s3 : |∫ x in (a+1)..b, ((W a + W b)/2 - W x)| ≤ δ*S := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := S) fun x hx => ?_).trans ?_
      · rw [uIoc_of_le he] at hx
        have g1 := abs_le.mp (far a x (by linarith) (by linarith) (by linarith [hx.1])
          (by linarith [hx.2]))
        have g2 := abs_le.mp (far b x (by linarith) (by linarith) (by linarith [hx.1])
          (by linarith [hx.2]))
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
      · rw [abs_of_nonneg (by linarith), mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith) hS
    rw [s1]
    have s2' := abs_le.mp s2
    have s3' := abs_le.mp s3
    rw [abs_le]; constructor <;> linarith
  have hcr' : |θ*(cross W 1 (a,b) - cross W 1 (α,α+1))| ≤ |θ| *(2*μ+δ*S) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hcr (abs_nonneg _)
  have hb : bias θ (α,α+1) ≤ bias θ (a,b) := by
    have : 1 ≤ (b-a)^3 := one_le_pow₀ (by linarith)
    simp only [bias, add_sub_cancel_left, one_pow, mul_one]
    nlinarith [sq_nonneg θ]
  have hq' := abs_le.mp hq
  have k1 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+q by linarith)
  have k2 : (1-q)*(noise W (a,b) - noise W (α,α+1)) ≤ 6*(μ*S) := by
    have h5 : noise W (a,b) - noise W (α,α+1) ≤ 4*(μ*S) := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 1-q by linarith)
    have h7 : 0 ≤ μ*S := by positivity
    nlinarith
  have k3 := (abs_le.mp hcr').1
  have hθ : ∀ e : Bin, cross W θ e = θ * cross W 1 e := fun e => by simp [cross]
  unfold cost shake
  rw [hθ (a,b), hθ (α,α+1)]
  linarith

theorem shake_mean (θ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧
    Integrable (shake θ δ) wiener ∧ ∫ W, shake θ δ W ∂wiener ≤ ε := by
  let A := ∫ W, modulus 3 3 W ^ 2 ∂wiener
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have int1 : ∀ d, Integrable (modulus 3 d) wiener := fun d =>
    ((memLp_two_iff_integrable_sq (modulus_measurable 3 d).aestronglyMeasurable).mpr
      (modulus_sq_int 3 d)).integrable one_le_two
  let t := ε/(8*(6+4*|θ|)*(A+1))
  have ht : 0 < t := by positivity
  let s := ε/(8*(6+4*|θ|))
  have hs : 0 < s := by positivity
  let r := min (s*t) (s*s)
  have hr : 0 < r := by positivity
  let B := ∫ W, modulus 3 3 W ∂wiener
  have hB : 0 ≤ B := integral_nonneg fun W => modulus_nonneg _ _ _
  have hev := (modulus_sq_limit 3).eventually (gt_mem_nhds hr)
  have hev2 : ∀ᶠ d : ℝ in 𝓝 0, 2*|θ| *d*B < ε/4 := by
    have : Tendsto (fun d : ℝ => 2*|θ| *d*B) (𝓝 0) (𝓝 0) := by
      have : Continuous fun d : ℝ => 2*|θ| *d*B := by fun_prop
      simpa using this.tendsto 0
    exact this.eventually (gt_mem_nhds (by positivity))
  obtain ⟨δ, ⟨h1, h2⟩, h3, h4⟩ := (((hev.and hev2).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and
    (eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds (zero_lt_one' ℝ))))).exists
  have hδ : 0 < δ := h3
  have i2 := modulus_sq_int 3 δ
  have i3 := modulus_sq_int 3 3
  -- pointwise bound by squares
  have hle : ∀ W, shake θ δ W ≤ (6+4*|θ|)*((1/t+1/s)*modulus 3 δ W^2 + t*modulus 3 3 W^2 + s) +
      2*|θ| *δ*modulus 3 3 W := fun W => by
    set μ := modulus 3 δ W
    set S := modulus 3 3 W
    have hμ : 0 ≤ μ := modulus_nonneg _ _ _
    have a1 : μ*S ≤ 1/t*μ^2 + t*S^2 := by
      have : 0 ≤ (μ/t - S)^2*t := by positivity
      have e : (μ/t - S)^2*t = 1/t*μ^2 + t*S^2 - 2*(μ*S) := by field_simp; ring
      have : 0 ≤ 1/t*μ^2 + t*S^2 := by positivity
      linarith
    have a2 : μ ≤ 1/s*μ^2 + s := by
      have : 0 ≤ (μ/s - 1)^2*s := by positivity
      have e : (μ/s - 1)^2*s = 1/s*μ^2 + s - 2*μ := by field_simp; ring
      linarith
    have b1 : 0 ≤ 1/s*μ^2 + s := by positivity
    have b2 : 0 ≤ 1/t*μ^2 + t*S^2 := by positivity
    have b3 : (1/t+1/s)*μ^2 + t*S^2 + s = (1/t*μ^2 + t*S^2) + (1/s*μ^2+s) := by ring
    unfold shake
    rw [b3]
    have := mul_le_mul_of_nonneg_left a2 (abs_nonneg θ)
    have := mul_nonneg (abs_nonneg θ) b2
    nlinarith
  have hi : Integrable (fun W => (6+4*|θ|)*((1/t+1/s)*modulus 3 δ W^2 + t*modulus 3 3 W^2 + s) +
      2*|θ| *δ*modulus 3 3 W) wiener :=
    ((((i2.const_mul _).add (i3.const_mul _)).add (integrable_const s)).const_mul _).add
      ((int1 3).const_mul _)
  have hm : Measurable (shake θ δ) := by
    have m1 := modulus_measurable 3 δ
    have m2 := modulus_measurable 3 3
    unfold shake; fun_prop
  have hsi : Integrable (shake θ δ) wiener := hi.mono' hm.aestronglyMeasurable
    (ae_of_all _ fun W => by rw [Real.norm_of_nonneg (shake_nonneg hδ.le W)]; exact hle W)
  refine ⟨δ, hδ, h4, hsi, (integral_mono hsi hi hle).trans ?_⟩
  have j1 : Integrable (fun W => (1/t+1/s)*modulus 3 δ W^2) wiener := i2.const_mul _
  have j2 : Integrable (fun W => t*modulus 3 3 W^2) wiener := i3.const_mul _
  have j3 : Integrable (fun W => (1/t+1/s)*modulus 3 δ W^2 + t*modulus 3 3 W^2) wiener := j1.add j2
  have j4 : Integrable (fun W => (1/t+1/s)*modulus 3 δ W^2 + t*modulus 3 3 W^2 + s) wiener :=
    j3.add (integrable_const s)
  rw [integral_add (j4.const_mul _) ((int1 3).const_mul _), integral_const_mul, integral_const_mul,
    integral_add j3 (integrable_const s), integral_add j1 j2, integral_const_mul,
    integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  have r1 : 1/t*(∫ W, modulus 3 δ W^2 ∂wiener) ≤ s := by
    rw [one_div_mul_eq_div, div_le_iff₀ ht]; exact h1.le.trans (min_le_left _ _)
  have r2 : 1/s*(∫ W, modulus 3 δ W^2 ∂wiener) ≤ s := by
    rw [one_div_mul_eq_div, div_le_iff₀ hs]; exact h1.le.trans (min_le_right _ _)
  have r3 : t*A ≤ s := by
    have : t*(A+1) = s := by simp only [t, s]; field_simp
    nlinarith
  have r4 : (6+4*|θ|)*(4*s) = ε/2 := by simp only [s]; field_simp; norm_num
  have h5 : (6+4*|θ|)*((1/t+1/s)*(∫ W, modulus 3 δ W^2 ∂wiener) + t*A + s) ≤ (6+4*|θ|)*(4*s) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  change (6+4*|θ|)*((1/t+1/s)*(∫ W, modulus 3 δ W^2 ∂wiener) + t*A + s) + 2*|θ| *δ*B ≤ ε
  linarith

/-- The cost of m unit bins at a fixed phase is close to its mean. -/
theorem grid_mean_all : ∃ K, 0 < K ∧ ∀ (θ q : ℝ), |q| ≤ 1/2 → ∀ (m : ℕ) (α : ℝ), 0 ≤ α →
    let S := fun W : Path => ∑ i ∈ Finset.range m, cost W θ 0 q ((i:ℝ)+α, (i:ℝ)+α+1)
    Integrable (fun W => |S W - m*unit θ q|) wiener ∧
      ∫ W, |S W - m*unit θ q| ∂wiener ≤ √(K*(1+θ^2)*m) := by
  obtain ⟨K, hK, hv⟩ := value_var 1
  refine ⟨K, hK, fun θ q hq m α hα => ?_⟩
  intro S
  let B : ℝ≥0 → Path → ℝ := fun t W => W t
  have hB : IsBrownianReal B wiener := wiener_brownian
  let P : Fin m → Path → Path := fun i => scaledPath B ((i:ℕ)+α) 1
  have s0 : ∀ i : Fin m, 0 ≤ ((i:ℕ):ℝ)+α := fun i => by positivity
  have hP : ∀ i, HasLaw (P i) wiener wiener := fun i =>
    ⟨scaledPath_aemeasurable hB (s0 i) one_pos, scaledPath_map hB (s0 i) one_pos⟩
  have hind := scaledPath_independent (s := fun i : Fin m => ((i:ℕ):ℝ)+α) (r := fun _ => 1) hB 1
    s0 (fun _ => one_pos) fun i j hij => by
      have : ((i:ℕ):ℝ)+1 ≤ (j:ℕ) := by exact_mod_cast hij
      push_cast; linarith
  let X : Fin m → Path → ℝ := fun i W => value θ 0 q 1 (P i W)
  have hid : HasLaw id wiener wiener := ⟨aemeasurable_id, Measure.map_id⟩
  have he (i) : IdentDistrib (X i) (value θ 0 q 1) wiener wiener :=
    ((hP i).identDistrib hid).comp (value_measurable _ _ _ _)
  have hx (i) : MemLp (X i) 2 wiener := (he i).memLp_iff.mpr (hv θ 0 q hq).1
  have hin : iIndepFun X wiener := value_independent hind (fun _ => θ) 0 q
  have eS : S =ᵐ[wiener] fun W => ∑ i : Fin m, X i W := by
    have hall : ∀ᵐ W ∂wiener, ∀ i : Fin m, ∀ t : ℝ, 0 ≤ t →
        P i W t = (W (((i:ℕ)+α)+1*t).toNNReal - W (((i:ℕ):ℝ)+α).toNNReal)/√1 :=
      ae_all_iff.mpr fun i => scaledPath_ae hB (s0 i) one_pos
    filter_upwards [hall] with W hW
    simp only [S, X]
    rw [Finset.sum_range fun i : ℕ => cost W θ 0 q ((i:ℝ)+α, (i:ℝ)+α+1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [value_unit, add_zero]
    have h1 : ∀ t : ℝ, 0 ≤ t → P i W t = W (((i:ℕ)+α)+t) - W (((i:ℕ):ℝ)+α) := fun t ht => by
      rw [hW i t ht, Real.sqrt_one, div_one, one_mul, Real.coe_toNNReal _ (s0 i),
        Real.coe_toNNReal _ (add_nonneg (s0 i) ht)]
    have hI : (∫ x in (0:ℝ)..1, P i W x) =
        (∫ x in (((i:ℕ):ℝ)+α)..(((i:ℕ):ℝ)+α+1), W x) - W (((i:ℕ):ℝ)+α) := by
      rw [intervalIntegral.integral_congr (g := fun x => W (((i:ℕ)+α)+x) - W (((i:ℕ):ℝ)+α))
        fun x hx => h1 x (by rw [uIcc_of_le zero_le_one] at hx; exact hx.1),
        intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
          intervalIntegrable_const, intervalIntegral.integral_comp_add_left (fun x => W x)]
      simp
    simp only [cost, bias, noise, cross, hI, h1 0 le_rfl, h1 1 zero_le_one, add_zero, sub_self]
    ring
  have hY : MemLp (fun W => ∑ i : Fin m, X i W) 2 wiener := memLp_finsetSum _ fun i _ => hx i
  have hE : ∫ W, ∑ i : Fin m, X i W ∂wiener = m*unit θ q := by
    rw [integral_finsetSum _ fun i _ => (hx i).integrable one_le_two]
    simp only [(he _).integral_eq]
    simp [unit, mean]
  have hV : ∫ W, (∑ i : Fin m, X i W - m*unit θ q)^2 ∂wiener ≤ K*(1+θ^2)*m := by
    have h1 := IndepFun.variance_sum (s := Finset.univ) (fun i _ => hx i)
      (fun _ _ _ _ h => hin.indepFun h)
    have h2 : Var[∑ i : Fin m, X i; wiener] = ∫ W, (∑ i : Fin m, X i W - m*unit θ q)^2 ∂wiener := by
      rw [variance_eq_integral (by
        have := hY.aestronglyMeasurable.aemeasurable
        convert this using 1; ext W; simp)]
      simp only [Finset.sum_apply, hE]
    rw [← h2, h1]
    refine (Finset.sum_le_sum fun i _ => ((he i).variance_eq.le.trans (hv θ 0 q hq).2)).trans ?_
    simp; linarith
  have hD : MemLp (fun W => ∑ i : Fin m, X i W - m*unit θ q) 2 wiener := hY.sub (memLp_const _)
  have hD' := hD.integrable one_le_two
  have e2 : (fun W => |S W - m*unit θ q|) =ᵐ[wiener] fun W => |∑ i : Fin m, X i W - m*unit θ q| := by
    filter_upwards [eS] with W hW; rw [hW]
  refine ⟨hD'.abs.congr e2.symm, ?_⟩
  rw [integral_congr_ae e2]
  refine Real.le_sqrt_of_sq_le (le_trans ?_ hV)
  have := variance_nonneg (fun W => |∑ i : Fin m, X i W - m*unit θ q|) wiener
  rw [variance_eq_sub (by simpa using hD.norm)] at this
  simp only [Pi.pow_apply, sq_abs] at this
  linarith

theorem grid_mean (θ : ℝ) (hq : |q| ≤ 1/2) : ∃ K, 0 < K ∧ ∀ (m : ℕ) (α : ℝ), 0 ≤ α →
    let S := fun W : Path => ∑ i ∈ Finset.range m, cost W θ 0 q ((i:ℝ)+α, (i:ℝ)+α+1)
    Integrable (fun W => |S W - m*unit θ q|) wiener ∧
      ∫ W, |S W - m*unit θ q| ∂wiener ≤ √(K*m) := by
  obtain ⟨K, hK, h⟩ := grid_mean_all
  exact ⟨K*(1+θ^2), by positivity, fun m α hα => h θ q hq m α hα⟩

end OracleCount.CountCurve
