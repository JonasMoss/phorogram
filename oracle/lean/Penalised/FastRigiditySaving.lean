module
public import Penalised.FastRigidityConditional
import Mathlib.Tactic

/-! The clipped variance estimate leaves a polynomial saving after the union over all segments and pairs of phase labels. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigiditySaving
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid PressureGaussian RigidityConditional RigidityRates RigidityConcentration RigidityLabels RefreshNormal
open scoped Classical

variable {m n : ℕ} {G : Grid m} {T : ℝ → Vec n → Vec m}
  {p C : ℝ}

def loss (p : ℝ) := p ^ (-(9:ℝ)/200)
def ratio (p : ℝ) := p ^ (-(29:ℝ)/400)
def factor := 8 + 4*(√(2*π))⁻¹
def pairs (p : ℝ) := segments p * size (band p)^2

theorem budget (hp : 1 ≤ p) : (pairs p:ℝ) ≤ 8 * p ^ ((2:ℝ)/75) := by
  have hp' : 0 < p := by linarith
  have hb : 1/band p = p^((1:ℝ)/200) := by
    rw [band,show -(1:ℝ)/200 = -(1/200) by ring,rpow_neg hp'.le,one_div,inv_inv]
  have ceil (u : ℝ) (h : 1 ≤ u) : (⌈u⌉₊:ℝ) ≤ 2*u := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ u)]
  unfold pairs segments size
  rw [Nat.cast_mul,Nat.cast_pow,hb]
  have h₁ := ceil _ (one_le_rpow hp (by norm_num : (0:ℝ) ≤ 1/60))
  have h₂ := ceil _ (one_le_rpow hp (by norm_num : (0:ℝ) ≤ 1/200))
  refine (mul_le_mul h₁ (pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ 2)
    (sq_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_pow,← rpow_mul_natCast hp'.le,show (2:ℝ)/75 = 1/60+1/200*(↑(2:ℕ):ℝ) by norm_num,
    rpow_add hp']
  ring

theorem clipping (hp : 2 ≤ p) (hn : (n:ℝ) ≤ p^(40:ℝ)) :
    n*(2*exp (-(RigidityScale.threshold p^2)/2)) ≤ loss p := by
  have hp' : 0 < p := by linarith
  have h : exp (-(RigidityScale.threshold p^2)/2) = p^(-350:ℝ) := by
    rw [RigidityScale.threshold_sq hp,rpow_def_of_pos hp']
    congr 1
    ring
  rw [h,← mul_assoc]
  have hn' : (n:ℝ)*2 ≤ p^(41:ℝ) := by
    rw [show (41:ℝ) = 40+1 by norm_num,rpow_add hp',rpow_one]
    exact mul_le_mul hn hp (by norm_num) (by positivity)
  refine (mul_le_mul_of_nonneg_right hn' (by positivity : 0 ≤ p^(-350:ℝ))).trans ?_
  rw [← rpow_add hp']
  exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

theorem room (C : ℝ) :
    ∀ᶠ p : ℝ in atTop, (2*RigidityScale.threshold p)^2 * (C*ratio p)^2 ≤ loss p ^ 3 := by
  filter_upwards [RefreshPowers.logs (4*700*C^2) 1 (by norm_num : (0:ℝ) < 1/20),
    eventually_ge_atTop (2:ℝ)] with p h hp
  have hp' : 0 < p := by linarith
  rw [rpow_one] at h
  rw [mul_pow,RigidityScale.threshold_sq hp,mul_pow,loss,ratio,← rpow_mul_natCast hp'.le,
    ← rpow_mul_natCast hp'.le,
    show -(9:ℝ)/200 * (↑(3:ℕ):ℝ) = 1/20/5 + -(29:ℝ)/400 * (↑(2:ℕ):ℝ) by norm_num,rpow_add hp']
  linarith only [mul_le_mul_of_nonneg_right h
    (show 0 ≤ p^(-(29:ℝ)/400 * (↑(2:ℕ):ℝ)) by positivity)]


theorem final_budget :
    ∀ᶠ p : ℝ in atTop, (pairs p:ℝ) * (factor * loss p) ≤ p ^ (-(1:ℝ)/60) := by
  filter_upwards [tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/600) |>.eventually
    (eventually_ge_atTop (8*factor)),eventually_ge_atTop (1:ℝ)] with p h hp
  have hp' : 0 < p := by linarith
  have h' : 0 ≤ factor * loss p := by unfold factor loss; positivity
  refine (mul_le_mul_of_nonneg_right (budget hp) h').trans ?_
  unfold loss
  rw [show -(1:ℝ)/60 = 1/600+(2/75+ -9/200) by norm_num,rpow_add hp',
    rpow_add hp' ((2:ℝ)/75)]
  linarith only [mul_le_mul_of_nonneg_right h
    (show 0 ≤ p^((2:ℝ)/75)*p^(-(9:ℝ)/200) by positivity)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → ℝ} {X X' : Ω → Vec n} {E : Set Ω}

theorem single (P : Pair G T) (hp : 2 ≤ p) (hn : (n:ℝ) ≤ p^(40:ℝ))
    (hr : (2*RigidityScale.threshold p)^2 * (C*ratio p)^2 ≤ loss p ^ 3)
    (hs : scale P.l P.r P.A P.t ≤ speed P * (C * ratio p))
    (hz : MeasurePreserving Z μ normal)
    (hx : HasLaw (fun ω => (Z ω,X ω)) (normal.prod (joint (Fin n))) μ)
    (hx' : HasLaw (fun ω => (Z ω,X' ω)) (normal.prod (joint (Fin n))) μ)
    (wins : ∀ ω ∈ E, scoreAt P P.second (Z ω) (X ω) ≤ scoreAt P P.first (Z ω) (X ω) ∧
      scoreAt P P.first (Z ω) (X' ω) ≤ scoreAt P P.second (Z ω) (X' ω)) :
    μ.real E ≤ factor * loss p := by
  have hd : 0 < loss p := by unfold loss; positivity
  have hv := RigidityConditional.positive P
  let M := RigidityScale.threshold p
  have hM : 0 ≤ M := sqrt_nonneg _
  have hw := disagreement P hM (mul_pos hv hd) hz hx hx' wins
  have hv' : 0 ≤ scale P.l P.r P.A P.t := by unfold scale; positivity
  have h₂ : (2*M)^2 * (scale P.l P.r P.A P.t)^2 / (speed P*loss p)^2 ≤ loss p := by
    rw [div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv' hs 2) (sq_nonneg (2*M))).trans ?_
    unfold M
    linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg (speed P))]
  unfold RigidityConditional.cost at hw
  rw [show 4*(speed P * loss p)/speed P = 4*loss p by field_simp] at hw
  unfold factor
  exact hw.trans (by linarith only [h₂,show n*(2*exp (-(M^2)/2)) ≤ loss p from clipping hp hn])

omit [IsProbabilityMeasure μ] in
theorem union {ι : Type*} [Fintype ι] [IsFiniteMeasure μ] (S : ι → Set Ω)
    (hc : Fintype.card ι ≤ pairs p) (hs : ∀ i, μ.real (S i) ≤ factor * loss p)
    (hp : 1 ≤ p) (hb : (pairs p:ℝ) * (factor * loss p) ≤ p ^ (-(1:ℝ)/60)) :
    μ.real (⋃ i, S i) ≤ p ^ (-(1:ℝ)/60) := by
  refine (measureReal_iUnion_fintype_le S).trans ?_
  have h' : 0 ≤ factor * loss p := by unfold factor loss; positivity
  have he := (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc) h').trans hb
  simpa using (Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => hs i)).trans
    (show (Finset.univ : Finset ι).card • (factor * loss p) ≤ p ^ (-(1:ℝ)/60) by simpa using he)


/-- Convert a normalized comb lower bound at the segment scale into the ratio used in single. -/
theorem normalized (P : Pair G T) (hp : 125 ≤ p)
    (hw : P.r-P.l = (RigidityScale.length p:ℝ))
    {B K : ℝ} (hb : 0 ≤ B) (ha : P.A ≤ B*p^(-(1:ℝ)/6))
    (hk : |P.t| * √(RigidityRates.span p * band p) ≤ speed P * K) :
    scale P.l P.r P.A P.t ≤ speed P * ((8*K*√(12*B)) * ratio p) := by
  have hp' : 0 < p := by linarith
  have hp'' : 1 ≤ p := by linarith
  have hj := segments_ge hp''
  have hj' : (segments p:ℝ) ≤ 2*p^((1:ℝ)/60) := by
    have he : (segments p:ℝ) < p^((1:ℝ)/60)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [one_le_rpow hp'' (by norm_num : (0:ℝ) ≤ 1/60)]
  have he : P.r-P.l = RigidityRates.span p * segments p :=
    hw.trans (div_mul_cancel₀ _ (by linarith : (segments p:ℝ) ≠ 0)).symm
  have hr : 0 ≤ RigidityRates.span p := by unfold RigidityRates.span; positivity
  have ht : 2*(P.r-P.l+8) ≤ 6*(RigidityRates.span p * (2*p^((1:ℝ)/60))) := by
    linarith [RigidityScale.large hp,mul_le_mul_of_nonneg_left hj' hr]
  have h₁ : p^((1:ℝ)/60) * p^(-(1:ℝ)/6) = band p * (ratio p)^2 := by
    unfold band ratio
    rw [← rpow_add hp',← rpow_mul_natCast hp'.le,← rpow_add hp']
    norm_num
  have h₂ : 2*(P.r-P.l+8)*P.A ≤ (RigidityRates.span p * band p) * (12*B) * ratio p ^ 2 := by
    have h' := mul_le_mul ht ha ((P.frame 0).block 0 0).coarse.1 (by positivity)
    exact h'.trans_eq (by linarith only [congrArg (fun x => 12*RigidityRates.span p*B*x) h₁])
  have h₃ : 0 ≤ band p := by unfold band; positivity
  have h₄ : 0 ≤ ratio p := by unfold ratio; positivity
  refine (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h₂) (by positivity : 0 ≤ 8*|P.t|)).trans ?_
  rw [sqrt_mul (by positivity),sqrt_mul (by positivity),sqrt_sq h₄]
  linarith only [mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ √(12*B)*ratio p)]

end OracleCount.Penalised.Extreme.Fast.RigiditySaving
