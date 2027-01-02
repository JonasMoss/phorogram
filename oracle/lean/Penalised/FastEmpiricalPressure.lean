module
public import Penalised.FastCross
import Mathlib.Tactic

/-! Pointwise centring of the empirical pressure, including the local
increment estimate needed when the partition depends on the sample. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.Pressure
open Bias MeasureTheory Real Set
variable {n : ℕ} {X : Fin n → ℝ} {e : ℝ × ℝ} {f g F B : ℝ → ℝ}
  {l u c β R δ ε γ : ℝ} {D : Bins}

/-- The empirical tangent at truth, restricted to one half-open cell. -/
def base (γ : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (e : ℝ × ℝ) : ℝ :=
  (n:ℝ) * (∫ t in e.1..e.2, phi γ (f t)) +
  ((∑ i, if e.1 ≤ X i ∧ X i < e.2 then psi γ (f (X i)) else 0) -
    n * (∫ t in e.1..e.2, f t * psi γ (f t)))

/-- Cost is baseline minus score. The arbitrary cell tilt can include
a clipped cubic on slope bins. -/
def cost (γ price : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (tilt : ℝ × ℝ → ℝ)
    (e : ℝ × ℝ) : ℝ :=
  base γ f X e - n * (e.2-e.1) * phi γ (sampleHeight X e.1 e.2) +
    price * (sampleHeight X e.1 e.2 ^ γ * (1 - sampleMass X e.1 e.2)) + tilt e

theorem cost_eq (he : Inside e) (γ price : ℝ) (f : ℝ → ℝ)
    (X : Fin n → ℝ) (tilt : ℝ × ℝ → ℝ) :
    cost γ price f X tilt e = n * Bias.gap f (phi γ) e +
      localTerm (psi γ ∘ f) f X e.1 e.2 (psi γ (avg f e)) - empiricalGap γ f X e +
      price * (sampleHeight X e.1 e.2 ^ γ * (1 - sampleMass X e.1 e.2)) + tilt e := by
  have hw := sub_pos.mpr he.2.1
  have h₁ : (e.2-e.1)*avg f e = prim f e.2 - prim f e.1 := mul_div_cancel₀ _ hw.ne'
  have h₂ : (e.2-e.1)*sampleHeight X e.1 e.2 = sampleMass X e.1 e.2 :=
    mul_div_cancel₀ _ hw.ne'
  simp only [cost, base, Bias.gap, localTerm, Function.comp_apply, empiricalGap,
    Bias.residual, massErr]
  linear_combination (n:ℝ)*psi γ (avg f e)*(h₁-h₂)

theorem cost_sum (hf : Continuous f) (hg : 0 ≤ γ) (hD : FreePartition D)
    (hac : AbsolutelyContinuousOnInterval (psi γ ∘ f) 0 1)
    (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (price : ℝ) (tilt : ℝ × ℝ → ℝ) :
    (∑ e ∈ D, cost γ price f X tilt e) =
      baseline γ f X - criterion γ price X D + ∑ e ∈ D, tilt e := by
  have hi : IntervalIntegrable (fun x => f x*psi γ (f x)) volume 0 1 :=
    hac.continuousOn.intervalIntegrable.continuousOn_mul hf.continuousOn
  have hj : IntervalIntegrable (fun x => phi γ (f x)) volume 0 1 :=
    ((phi_cont hg).comp hf).intervalIntegrable _ _
  have hobs : (∑ e ∈ D, ∑ i, if e.1 ≤ X i ∧ X i < e.2 then psi γ (f (X i)) else 0) =
      ∑ i, psi γ (f (X i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨e,he,hie⟩ := hD.covers _ (hX i)
    rw [Finset.sum_eq_single e,ite_eq_left ⟨hie.1,hie.2⟩]
    · exact fun b hb hne => ite_eq_right fun h =>
        disjoint_left.mp (hD.disjoint hb he hne) ⟨h.1,h.2⟩ hie
    exact fun h => (h he).elim
  simp only [cost,base,baseline,tangentSum,criterion,penalty,Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hobs,
    sum_integral_eq hD hi, sum_integral_eq hD hj]
  ring

/-- Frozen linear functional of a count increment B based at l. -/
def frozen (B : ℝ → ℝ) (l u β : ℝ) :=
  β * ((u-l)/2) * B u - ∫ t in l..u, B t * β


/-- Local coupling estimate. Only a count increment approximation on this cell
is needed. Both endpoints are interpreted with the half-open convention. -/
theorem local_freeze (hf : Continuous f) (hn : 0 < n) (hl : l < u)
    (h : AbsolutelyContinuousOnInterval F l u) (hi : IntervalIntegrable B volume l u)
    (hr : ∀ t ∈ Icc l u, |(n:ℝ)*massErr f X l t| ≤ R)
    (hd : ∀ t ∈ Icc l u, |(n:ℝ)*massErr f X l t - B t| ≤ δ)
    (hend : |F u-c-β*((u-l)/2)| ≤ ε) :
    |localTerm F f X l u c - frozen B l u β| ≤
       ε*R + |β*((u-l)/2)| * δ + (R*(∫ t in l..u, |deriv F t - β|) + (u-l)*(δ*|β|)) := by
  obtain ⟨hp,he⟩ := local_parts hf hn X h hl c
  have hu : |(n:ℝ)*((F u-c)*massErr f X l u) - β*((u-l)/2)*B u| ≤
      ε*R + |β*((u-l)/2)| * δ := by
    rw [show (n:ℝ)*((F u-c)*massErr f X l u) - β*((u-l)/2)*B u =
      (F u-c-β*((u-l)/2))*((n:ℝ)*massErr f X l u) +
        β*((u-l)/2)*((n:ℝ)*massErr f X l u-B u) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul (β*((u-l)/2))]
    exact add_le_add (mul_le_mul hend (hr u ⟨hl.le,le_rfl⟩) (abs_nonneg _)
      ((abs_nonneg _).trans hend)) (mul_le_mul_of_nonneg_left (hd u ⟨hl.le,le_rfl⟩)
        (abs_nonneg _))
  have hz : IntervalIntegrable (fun t => |deriv F t - β|) volume l u :=
    (h.intervalIntegrable_deriv.sub intervalIntegrable_const).abs
  rw [he,frozen,mul_sub,sub_sub_sub_comm]
  refine (abs_sub _ _).trans (add_le_add hu ?_)
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hp.const_mul _) (hi.mul_const _)]
  refine (intervalIntegral.abs_integral_le_integral_abs hl.le).trans ?_
  refine (intervalIntegral.integral_mono_on hl.le ((hp.const_mul _).sub (hi.mul_const _)).abs
    ((hz.const_mul R).add (intervalIntegrable_const (c := δ * |β|))) ?_).trans_eq ?_
  · intro t ht
    rw [show (n:ℝ)*(massErr f X l t * deriv F t) - B t * β =
      ((n:ℝ)*massErr f X l t)*(deriv F t - β) + ((n:ℝ)*massErr f X l t - B t)*β by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul _ β]
    exact add_le_add (mul_le_mul_of_nonneg_right (hr t ht) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (hd t ht) (abs_nonneg _))
  · rw [intervalIntegral.integral_add (hz.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]



/-- Replace the empirical Bregman term by a squared coupled increment with
the exact local variance denominator. The count error enters quadratically
only through its product with an increment envelope. -/
theorem coupled_gap {a A K w r : ℝ} (hf : Dens f g) (hs : Slopes f a A) (ha : 0 < a)
    (hn : 2 ≤ n) (hg : 0 ≤ γ) (hk : 0 ≤ K)
    (hp : ∀ t : ℝ, |t-1| ≤ 1/2 → |t^(γ-1)-1| ≤ K*|t-1|)
    (hr : r ≤ 1/2) (hx : Relative f X w r) (hD : Valid w D) (he : e ∈ D)
    {b : ℝ} (hd : |(n:ℝ)*massErr f X e.1 e.2-b| ≤ δ)
    (hm : |(n:ℝ)*massErr f X e.1 e.2| ≤ R) :
    let H := powerWeight f γ e / mean (densLaw f) n (Ico e.1 e.2)
    |empiricalGap γ f X e - H*b^2| ≤
      K*r*(H*((n:ℝ)*massErr f X e.1 e.2)^2) + |H| * (δ*(2*R+δ)) := by
  intro H
  obtain ⟨hl,hlu,hu⟩ := hD.1.proper e he
  have hm0 : 0 ≤ mean (densLaw f) n (Ico e.1 e.2) := by
    rw [mass_eq hf hn hl hlu.le hu]
    exact mul_nonneg (by positivity) ((mul_pos ha (sub_pos.mpr hlu)).le.trans
      (hs _ _ hl hlu.le hu).1)
  have ht := taylor_cell hf hs ha hn hg hk hp hr hx hD e he
  dsimp only at ht
  rw [score, div_pow, sq_sqrt hm0, ← mul_div_assoc, ← div_mul_eq_mul_div] at ht
  let x := (n:ℝ)*massErr f X e.1 e.2
  have ht' : |empiricalGap γ f X e - H*x^2| ≤ K*r*(H*x^2) := by
    unfold H x
    rw [← centered_eq hf (by omega) X hl hlu.le hu]
    exact ht
  refine (abs_sub_le _ (H*x^2) _).trans (add_le_add ht' ?_)
  rw [← mul_sub, sq_sub_sq, abs_mul, abs_mul (x+b), mul_comm |x+b|]
  refine mul_le_mul_of_nonneg_left (mul_le_mul hd ?_ (abs_nonneg _)
    ((abs_nonneg _).trans hd)) (abs_nonneg _)
  change |x| ≤ R at hm
  change |x-b| ≤ δ at hd
  rw [show x+b = 2*x-(x-b) by ring]
  refine (abs_sub _ _).trans (add_le_add ?_ hd)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left hm (by norm_num)



/-- Transfer a cellwise budget through a data-dependent partition. The
same tilt is used on both sides, so its size does not affect the error. -/
theorem partition_bound (hf : Continuous f) (hg : 0 ≤ γ) (hD : FreePartition D)
    (hac : AbsolutelyContinuousOnInterval (psi γ ∘ f) 0 1)
    (hX : ∀ i, X i ∈ Ico (0:ℝ) 1) (price : ℝ) (tilt : ℝ × ℝ → ℝ)
    {b x q p eb ex eq ep : ℝ × ℝ → ℝ}
    (hb : ∀ e ∈ D, |(n:ℝ)*Bias.gap f (phi γ) e - b e| ≤ eb e)
    (hx : ∀ e ∈ D,
      |localTerm (psi γ ∘ f) f X e.1 e.2 (psi γ (avg f e)) - x e| ≤ ex e)
    (hq : ∀ e ∈ D, |empiricalGap γ f X e - q e| ≤ eq e)
    (hp : ∀ e ∈ D,
      |price * (sampleHeight X e.1 e.2 ^ γ * (1 - sampleMass X e.1 e.2)) - p e| ≤ ep e) :
    |baseline γ f X - criterion γ price X D + (∑ e ∈ D, tilt e) -
      ∑ e ∈ D, (b e + x e - q e + p e + tilt e)| ≤
        ∑ e ∈ D, (eb e + ex e + eq e + ep e) := by
  rw [← cost_sum hf hg hD hac hX, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_)
  rw [cost_eq (hD.proper e he)]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp (hb e he), abs_le.mp (hx e he),
    abs_le.mp (hq e he), abs_le.mp (hp e he)]

end OracleCount.Penalised.Extreme.Fast.Pressure
