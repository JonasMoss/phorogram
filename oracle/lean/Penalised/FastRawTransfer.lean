module
public import Penalised.FastRawRate
public import Penalised.FastRawAverage
public import Penalised.FastRawEvents
import Mathlib.Tactic

/-! From comparisons of selected events to weighted endpoint counts.
The coefficient on each side can vary from one tile to the next.
The two inequalities allow different weights on the interfaces. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RawTransfer
open Set MeasureTheory Real EventPhase RawLattice RawRestore ScanBlocks EventApply

def loss (h τ L D M : ℝ) := (1/(h*τ)+3)*(D/L^6)*M

def upperRate (L x γ : ℝ) := rare (x-γ)/EventApply.shift L
def lowerRate (L x γ : ℝ) := rare (x+γ)*EventApply.shift L

def upperError (R H M A δ E : ℝ) := R*(A*H) + M*(2/δ) + H + M*E
def lowerError (R H M A δ E : ℝ) := R*(M*E + A*H) + M*(2/δ) + H

/-- A probability budget for one phase. All tiles may use the same sample. -/
structure Input {n : ℕ} (μ : Measure (Fin n → ℝ)) (fit : (Fin n → ℝ) → Bins)
    (f : ℝ → ℝ) (w h τ L p q B α x s δ γ D C b T e g A : ℝ)
    (a₁ a₂ : ℤ → ℝ) : Prop where
  sparse : RawSparse.Ready ℤ μ f w h L α b τ (T*τ) e g
  tiles : ShapeSparse.Tiles f (RawClip.active h τ s p q) (RawClip.a h τ s p)
    (RawClip.b h τ s q) h L τ (T*τ)
  price : ScanBlocks.threshold L x 0 ∈ Icc (98/100*L) (2*L)
  obs : EventMeas.Observable fit μ
  near : ∀ᵐ X ∂μ, NearMax w 1 (criterion α (ScanBlocks.threshold L x 0) X) (fit X)
  pos : 0 < h
  time : 0 < τ
  buffer : 0 ≤ B
  floor : 0 < b
  level : 0 < L
  margin : 0 < ScanMargin.margin L
  tol : 0 < δ
  scan : 0 ≤ D
  geo : 0 ≤ C
  cap : 0 ≤ A
  lo : ∀ k ∈ eligible h τ s p q B, a₁ k ∈ Icc 0 A
  hi : ∀ k ∈ eligible h τ s p q B, a₂ k ∈ Icc 0 A
  good : ∀ k ∈ eligible h τ s p q B, ∃ E : Set (Fin n → ℝ), μ.real E ≤ C/L^6 ∧
    ∀ᵐ X ∂μ, X ∉ E → RawSite.Good X (fit X) w (origin h τ s k) h τ L α
      (ScanBlocks.threshold L x 0)
  test : ∀ k ∈ eligible h τ s p q B,
    EventTile.Bounds μ fit w (origin h τ s k) h τ L x α δ γ (a₁ k) (a₂ k) D
      (EventGrid.origin τ L)

structure Weight (p q M : ℝ) (v : ℝ → ℝ) : Prop where
  meas : Measurable v
  bound : ∀ x ∈ Icc (0:ℝ) 1, |v x| ≤ M
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ v x
  supp : ∀ x, v x ≠ 0 → x ∈ Icc p q

variable {n : ℕ} {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    {fit : (Fin n → ℝ) → Bins} {f v r : ℝ → ℝ}
    {w h τ L p q B α x s δ γ D C b T e g A M : ℝ} {a₁ a₂ u : ℤ → ℝ}
    {I : Set ℝ}

namespace Input
variable (Z : Input μ fit f w h τ L p q B α x s δ γ D C b T e g A a₁ a₂)
include Z

theorem events (hM : 0 ≤ M) (hu : ∀ k ∈ eligible h τ s p q B, u k ∈ Icc 0 M) :
    let S := EventGrid.grid τ L
    let P := pr μ fit h τ s L p q B
    let H := loss h τ L D M
    P S true u ≤ upperRate L x γ * (P (Ioo 0 τ) false (fun k => u k * a₂ k) + A*H) +
      M*(2/δ) + H ∧
    lowerRate L x γ * (P S false (fun k => u k * a₁ k) - A*H) -
      M*(2/δ) - H ≤ P (Ioo 0 τ) true u := by
  intro S P H
  obtain ⟨h₁,h₂⟩ := RawEvents.aggregate Z.obs Z.near Z.pos Z.sparse.width Z.tol
    (EventPhase.disjoint Z.pos Z.time s) hM Z.scan hu Z.lo Z.hi Z.test
  have hc : ((eligible h τ s p q B).card:ℝ)*(D/L^6)*M ≤ H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (eligible_card Z.pos Z.time s p q B)
      (div_nonneg Z.scan (by positivity))) hM
  have hc' := mul_le_mul_of_nonneg_left hc Z.cap
  constructor
  · exact h₁.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hc')
      (RawEvents.upper_nonneg x γ L)) le_rfl) hc)
  exact le_trans (sub_le_sub (sub_le_sub (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hc')
    (RawEvents.lower_nonneg x γ L)) le_rfl) hc) h₂

theorem lower (hm : MeasurableSet I) (hv : Weight p q M v)
    (hu : ∀ k ∈ eligible h τ s p q B, ∀ t, (t-origin h τ s k)/h ∈ I → u k ≤ v t)
    (mark : Bool) :
    pr μ fit h τ s L p q B I mark u ≤ RawRestore.mass μ fit h τ s L I mark v :=
  RawRestore.lower Z.obs (Z.near.mono fun _ hx => hx.valid) Z.sparse.width Z.pos
    hv.meas hv.bound hm hv.pos hu mark L

theorem upper (hm : MeasurableSet I) (hi : I ⊆ Ioo 0 τ) (hM : 0 ≤ M) (hv : Weight p q M v)
    (hu : ∀ k ∈ eligible h τ s p q B, 0 ≤ u k)
    (ha : ∀ k ∈ eligible h τ s p q B, ∀ t, (t-origin h τ s k)/h ∈ I → v t ≤ u k)
    (mark : Bool) :
    RawRestore.mass μ fit h τ s L I mark v ≤ pr μ fit h τ s L p q B I mark u +
      M * RawRate.cost b τ (T*τ) w h L e g B τ C := by
  obtain ⟨F,hF,hG⟩ := failures Z.pos Z.time Z.buffer Z.geo Z.good
  exact (RawRestore.upper Z.sparse Z.tiles Z.price Z.obs Z.near Z.pos Z.time hi hm Z.buffer
    hM hv.meas hv.bound hv.supp hu ha hG mark).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (RawRate.bound_le_cost Z.floor Z.time.le hF) hM))

omit [IsProbabilityMeasure μ] in
theorem retained : EventGrid.grid τ L ⊆ Ioo 0 τ :=
  EventGrid.subset Z.time.le Z.level Z.margin

theorem phase_upper (hM : 0 ≤ M) (hv : Weight p q M v) (hr : Weight p q M r)
    (hu : ∀ k ∈ eligible h τ s p q B, u k ∈ Icc 0 M)
    (hpair : ∀ k ∈ eligible h τ s p q B, ∀ t, (t-origin h τ s k)/h ∈ Ioo 0 τ →
      v t ≤ u k ∧ u k * a₂ k ≤ r t) :
    RawRestore.mass μ fit h τ s L (EventGrid.grid τ L) true v ≤
      upperRate L x γ * RawRestore.mass μ fit h τ s L (Ioo 0 τ) false r +
      upperError (upperRate L x γ) (loss h τ L D M) M A δ
        (RawRate.cost b τ (T*τ) w h L e g B τ C) := by
  have hm := Z.upper (EventApply.measurable L (EventGrid.origin τ L)) Z.retained hM hv
    (fun k hk => (hu k hk).1) (fun k hk t ht => (hpair k hk t (Z.retained ht)).1) true
  have hn := Z.lower measurableSet_Ioo hr (u := fun k => u k * a₂ k)
    (fun k hk t ht => (hpair k hk t ht).2) false
  have hw := mul_le_mul_of_nonneg_left hn
    (show 0 ≤ upperRate L x γ from RawEvents.upper_nonneg x γ L)
  unfold upperError
  linarith only [hm,hw,(Z.events hM hu).1]

theorem phase_lower (hM : 0 ≤ M) (hv : Weight p q M v) (hr : Weight p q M r)
    (hu : ∀ k ∈ eligible h τ s p q B, u k ∈ Icc 0 M)
    (hpair : ∀ k ∈ eligible h τ s p q B, ∀ t, (t-origin h τ s k)/h ∈ Ioo 0 τ →
      u k ≤ v t ∧ r t ≤ u k * a₁ k) :
    lowerRate L x γ * RawRestore.mass μ fit h τ s L (EventGrid.grid τ L) false r ≤
      RawRestore.mass μ fit h τ s L (Ioo 0 τ) true v +
      lowerError (lowerRate L x γ) (loss h τ L D M) M A δ
        (RawRate.cost b τ (T*τ) w h L e g B τ C) := by
  have hm := Z.lower measurableSet_Ioo hv (u := u)
    (fun k hk t ht => (hpair k hk t ht).1) true
  have hn := Z.upper (EventApply.measurable L (EventGrid.origin τ L)) Z.retained hM hr
    (u := fun k => u k * a₁ k) (fun k hk => mul_nonneg (hu k hk).1 (Z.lo k hk).1)
    (fun k hk t ht => (hpair k hk t (Z.retained ht)).2) false
  have hw := mul_le_mul_of_nonneg_left hn
    (show 0 ≤ lowerRate L x γ from RawEvents.lower_nonneg x γ L)
  unfold lowerError
  linarith only [hm,hw,(Z.events hM hu).2]

end Input

def mean (μ : Measure (Fin n → ℝ)) (fit : (Fin n → ℝ) → Bins)
    (h L : ℝ) (mark : Bool) (v : ℝ → ℝ) :=
  ∫ X, RawWeight.total mark (h/L^6) v (fit X) ∂μ

/-- Translation-independent expected count bounds, with no failure
events left in the conclusion. Only the raw counts are averaged. -/
theorem transfer {a₁ a₂ u₁ u₂ : ℝ → ℤ → ℝ} {r₁ r₂ : ℝ → ℝ}
    (Z : ∀ s, Input μ fit f w h τ L p q B α x s δ γ D C b T e g A (a₁ s) (a₂ s))
    (hM : 0 ≤ M) (hv : Weight p q M v) (hr₁ : Weight p q M r₁) (hr₂ : Weight p q M r₂)
    (hu : ∀ s, ∀ k ∈ eligible h τ s p q B, u₁ s k ∈ Icc 0 M ∧ u₂ s k ∈ Icc 0 M)
    (hpair : ∀ s, ∀ k ∈ eligible h τ s p q B, ∀ t, (t-origin h τ s k)/h ∈ Ioo 0 τ →
      (u₁ s k ≤ v t ∧ r₁ t ≤ u₁ s k * a₁ s k) ∧
      (v t ≤ u₂ s k ∧ u₂ s k * a₂ s k ≤ r₂ t)) :
    let θ := volume.real (EventGrid.grid τ L) / τ
    let H := loss h τ L D M
    let E := RawRate.cost b τ (T*τ) w h L e g B τ C
    let N := mean μ fit h L false
    let P := mean μ fit h L true v
    θ * P ≤ upperRate L x γ * N r₂ + upperError (upperRate L x γ) H M A δ E ∧
    lowerRate L x γ * (θ * N r₁) ≤ P + lowerError (lowerRate L x γ) H M A δ E := by
  intro θ H E N P
  have hz := Z 0
  have hvalid := hz.near.mono fun _ hx => hx.valid
  constructor
  · exact RawAverage.grid_full hz.obs hvalid hz.sparse.width hz.pos hz.time
      hv.meas hv.bound hr₂.meas hr₂.bound hz.level hz.margin
      (fun s _ => (Z s).phase_upper hM hv hr₂ (fun k hk => (hu s k hk).2)
        (fun k hk t ht => (hpair s k hk t ht).2))
  let R := lowerRate L x γ
  let err := lowerError R H M A δ E
  have hR : 0 < R := mul_pos (exp_pos _) (RawEvents.shift_pos _)
  have h := RawAverage.grid_full (c := R⁻¹) (e := R⁻¹*err) (mark := false) (mark' := true)
    hz.obs hvalid hz.sparse.width hz.pos hz.time hr₁.meas hr₁.bound hv.meas hv.bound
    hz.level hz.margin
  rw [mul_comm (lowerRate L x γ),← le_div_iff₀ hR,div_eq_inv_mul,mul_add]
  refine h fun s _ => ?_
  rw [← mul_add,le_inv_mul_iff₀ hR]
  exact (Z s).phase_lower hM hv hr₁ (fun k hk => (hu s k hk).1)
    (fun k hk t ht => (hpair s k hk t ht).1)

end OracleCount.Penalised.Extreme.Fast.RawTransfer
