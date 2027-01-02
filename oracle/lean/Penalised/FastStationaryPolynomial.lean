module
public import Penalised.FastStationaryGrowing
public import Penalised.FastStationaryExterior
import Mathlib.Tactic

/-! Normalised mark probabilities outside all stationary bands of a polynomial density. See oracle/notes/critical-optimum.md, Growing local bin lengths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.StationaryPolynomial
open Real MeasureTheory Filter Topology Set ScanBlocks StationaryExterior

variable {P : Polynomial ℝ} {L x y r o C : ℕ → ℝ} {s : ℝ}

def q (L x : ℝ) := rare x + 1/L

/-- The part of the polynomial exterior on which the radius can grow.
Small radii are covered by the original bounded-radius analysis. -/
def eligible (P : Polynomial ℝ) (L x y r : ℝ) : Prop :=
  y ∈ Icc (0:ℝ) 1 ∧ outside P (q L x) y ∧ 1 ≤ r ∧
  (P.derivative.eval y)^2 * r^3 = 6 * P.eval y

theorem sparse (hd : P.derivative ≠ 0) (hl : Tendsto L atTop atTop)
    (hx : Tendsto x atTop atTop)
    (he : ∀ᶠ i in atTop, eligible P (L i) (x i) (y i) (r i)) :
    Tendsto (fun i => r i * q (L i) (x i)) atTop (𝓝 0) := by
  let u := fun i => q (L i) (x i)
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := (rare_limit hx).add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hl)
    rw [add_zero] at h
    exact h
  have hp : ∀ᶠ i in atTop, 0 < u i := by
    filter_upwards [hl.eventually (eventually_gt_atTop 0)] with i hi
    unfold u q rare
    positivity
  have hn : ∀ᶠ i in atTop, 0 ≤ r i * u i := by
    filter_upwards [hp,he] with i hi hi'
    exact mul_nonneg (zero_le_one.trans hi'.2.2.1) hi.le
  obtain ⟨z,_,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) P.continuous.abs.continuousOn
  let K := 6 * (1+|P.eval z|)
  have hk : 0 < K := by unfold K; positivity
  refine StationaryCore.power_zero (j:=3) (by decide) hn (tendsto_order.2 ⟨?_,?_⟩)
  · intro a ha
    filter_upwards [hn] with i hi
    exact ha.trans_le (pow_nonneg hi 3)
  intro b hb
  filter_upwards [he,StationaryExterior.exterior hd hu hp (K/b)] with i hi hi'
  obtain ⟨hy,ho,hr,heq⟩ := hi
  have hmax' : P.eval (y i) ≤ |P.eval z| := (le_abs_self _).trans (hmax hy)
  have h₁ := mul_lt_mul_of_pos_right (hi' _ hy ho)
    (pow_pos (zero_lt_one.trans_le hr) 3)
  rw [heq, mul_assoc, ← mul_pow] at h₁
  have h₂ : (K/b) * (u i * r i)^3 < K := h₁.trans (by unfold K; linarith)
  rw [mul_comm (u i)] at h₂
  exact lt_of_mul_lt_mul_left
    (h₂.trans_eq (div_mul_cancel₀ K hb.ne').symm) (div_nonneg hk.le hb.le)

theorem rates (hd : P.derivative ≠ 0) (hl : Tendsto L atTop atTop)
    (hx : Tendsto x atTop atTop)
    (he : ∀ᶠ i in atTop, eligible P (L i) (x i) (y i) (r i)) :
    (∀ᶠ i in atTop, r i ∈ Icc 1 (L i)) ∧
    Tendsto (fun i => r i/L i) atTop (𝓝 0) ∧
    Tendsto (fun i => r i*rare (x i)) atTop (𝓝 0) := by
  have h := sparse hd hl hx he
  have hp := hl.eventually (eventually_gt_atTop 0)
  have hr : Tendsto (fun i => r i/L i) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_ <;>
      filter_upwards [hp,he] with i hi he' <;>
      have hn := zero_le_one.trans he'.2.2.1
    · exact div_nonneg hn hi.le
    rw [q,mul_add,mul_one_div]
    exact le_add_of_nonneg_left (mul_nonneg hn (exp_pos _).le)
  refine ⟨?_,hr,?_⟩
  · filter_upwards [hp,he,hr.eventually (gt_mem_nhds zero_lt_one)] with i hi he' hi'
    exact ⟨he'.2.2.1,((div_lt_one hi).mp hi').le⟩
  have hz := h.sub hr
  rw [sub_zero] at hz
  exact hz.congr fun i => by rw [q,mul_add,mul_one_div,add_sub_cancel_right]

theorem growing (hd : P.derivative ≠ 0) (hl : Tendsto L atTop atTop)
    (hx : Tendsto x atTop atTop) (hs : ∀ᶠ i in atTop, x i ≤ 2*log (L i)+s)
    (he : ∀ᶠ i in atTop, eligible P (L i) (x i) (y i) (r i))
    (ho : ∀ᶠ i in atTop, 0 ≤ o i)
    (hC : Tendsto (fun i => C i*√(r i)) atTop (𝓝 (2*√6))) :
    Tendsto (fun i => StationaryGrowing.length (L i) (r i) (x i)) atTop (𝓝 0) ∧
    Tendsto (fun i => StationaryGrowing.probability (L i) (r i) (x i) (o i) (C i) /
      (r i * rare (x i))) atTop (𝓝 (1/(3*√(2*π)))) := by
  obtain ⟨hr,_,ht⟩ := rates hd hl hx he
  have h := StationaryGrowing.growing (c:=2*√6) (C:=C) hl hr ht hs ho (by positivity) hC
  have hk : 16*cStar/(2*√6)^2 = 1/(3*√(2*π)) := by
    simpa only [mul_one,one_pow] using ScanBlocks.interior_coeff
      (by positivity : (0:ℝ) < √6) (by norm_num : (0:ℝ) < 1)
      (by rw [sq_sqrt (by norm_num : (0:ℝ) ≤ 6)];norm_num)
  rw [hk] at h
  exact h

def drift (P : Polynomial ℝ) (y r : ℝ) :=
  2 * (|P.derivative.eval y| / √(P.eval y)) * r

theorem nominal {l t z d : ℝ} (hp : 0 < P.eval z) (h : eligible P l t z d) :
    drift P z d * √d = 2*√6 := by
  have hd := zero_lt_one.trans_le h.2.2.1
  have he := h.2.2.2
  unfold drift
  have heq : (2 * (|P.derivative.eval z| / √(P.eval z)) * d * √d)^2 =
      (2 * √6)^2 := by
    rw [mul_pow,mul_pow,mul_pow,div_pow,sq_abs,sq_sqrt hp.le,sq_sqrt hd.le,
      mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
    field_simp
    <;> nlinarith only [he]
  have h' := congrArg Real.sqrt heq
  rwa [sqrt_sq (by positivity),sqrt_sq (by positivity)] at h'

/-- In particular the coefficient at the 11/3 price follows for every
sequence of eligible exterior points, including points approaching a root. -/
theorem price {p : ℕ → ℝ} (hd : P.derivative ≠ 0)
    (hf : ∀ z ∈ Icc (0:ℝ) 1, 0 < P.eval z)
    (hl : Tendsto L atTop atTop) (hp : Tendsto p atTop (𝓝 s))
    (he : ∀ᶠ i in atTop, eligible P (L i) (2*log (L i)+p i) (y i) (r i))
    (ho : ∀ᶠ i in atTop, 0 ≤ o i) :
    Tendsto (fun i => L i *
      (StationaryGrowing.probability (L i) (r i) (2*log (L i)+p i) (o i)
        (drift P (y i) (r i)) / r i))
      atTop (𝓝 (rare s * (1/(3*√(2*π))))) := by
  obtain ⟨hr,hr',_⟩ := rates hd hl (ScanPin.price_shift hl hp).1 he
  refine StationaryGrowing.price (C:=fun i => drift P (y i) (r i)) hl hr hr' hp ho ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [he] with i hi
  exact (nominal (hf _ hi.1) hi).symm

end OracleCount.Penalised.Extreme.Fast.StationaryPolynomial
