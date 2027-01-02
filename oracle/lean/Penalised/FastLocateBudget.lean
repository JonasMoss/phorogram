module
public import Penalised.FastLocateCount
import Mathlib.Tactic

/-! A common count bound at every price asymptotic to L. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LocateBudget
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate EndpointGrid LocateCount
open scoped Classical

structure Row (N : ℕ → ℕ) (L h W z : ℕ → ℝ) (f : ℝ → ℝ) (α : ℝ)
    (fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins) : Prop where
  reg : Regime atTop N L h W
  power : 0 ≤ α
  price : Tendsto (fun i => z i/L i) atTop (𝓝 1)
  obs : ∀ᶠ i in atTop, EventMeas.Observable (fit i) (data f (N i))
  near : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i),
    NearMax (W i) 1 (criterion α (z i) X) (fit i X)

variable {N : ℕ → ℕ} {L h W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins}
    {f g : ℝ → ℝ} {b U T α p q : ℝ}

theorem Row.valid (r : Row N L h W z f α fit) :
    ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i), Valid (W i) (fit i X) :=
  r.near.mono fun _ hi => hi.mono fun _ hx => hx.valid

theorem Row.extend (r : Row N L h W z f α fit) (hf : H1Density f) :
    Row N L h W z (ext f) α fit := by
  refine ⟨r.reg,r.power,r.price,?_,?_⟩
  · simpa only [data,hf.law_ext] using r.obs
  simpa only [data,hf.law_ext] using r.near

def size (f : ℝ → ℝ) {n : ℕ} (fit : (Fin n → ℝ) → Bins) (h p q : ℝ) :=
  h * ∫ X, number (fit X) p q ∂data f n

variable (r : Row N L h W z f α fit) (P : MarkedCell.Model f g b U T)
include r P

private theorem envelope {τ : ℕ → ℝ} {B : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q)
    (ht : ∀ᶠ i in atTop, 0 < τ i) (ht' : Tendsto (fun i => 1/τ i) atTop (𝓝 B))
    (tiles : ∀ᶠ i in atTop, ShapeSparse.Tiles f (active (h i) (τ i) p q)
      (RawClip.a (h i) (τ i) 0 p) (RawClip.b (h i) (τ i) 0 q) (h i) (L i) 1 T) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 (RawSparse.factor b 1 T * B)) ∧
      ∀ᶠ i in atTop, size f (fit i) (h i) p q ≤ e i := by
  have := P.dens.prob
  obtain ⟨K,_,hr⟩ := RawSparse.uniform r.reg P.dens P.slopes P.pos P.ordered
    r.power 1 T zero_le_one 2 5 ℤ
  let e := fun i => h i*RawSparse.bound b 1 T (W i) (L i) (K/(N i:ℝ)^2)
    (K/(h i*L i^6)) 0 (1/(h i*τ i)+3)
  refine ⟨e,?_,?_⟩
  · have h₁ : Tendsto (fun i => K/L i^6/L i) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp
        r.reg.level)).div_atTop r.reg.level
    have h₂ := (RawRate.global_zero r.reg K).div_atTop r.reg.level
    have h₃ := (((ht'.add (r.reg.h_zero.mul_const 3)).add h₁).const_mul
      (RawSparse.factor b 1 T)).add h₂
    simp only [zero_mul,add_zero] at h₃
    refine h₃.congr' ?_
    filter_upwards [r.reg.pos,r.reg.level.eventually (eventually_gt_atTop 0),ht]
      with i hh hL ht
    unfold e RawSparse.bound
    rw [mul_right_comm (h i) (L i),mul_div_cancel_right₀ _ hL.ne',add_zero]
    field_simp
  filter_upwards [r.reg.pos,ht,tiles,hr,ShapeSpacing.price r.reg.level r.price,r.obs,r.near]
    with i hh hi hti hri hzi ho hd
  exact mul_le_mul_of_nonneg_left (estimate hp hq hpq hh hi P.pos hti hri hzi ho hd) hh.le

theorem bounded :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, size f (fit i) (h i) 0 1 ≤ C := by
  obtain ⟨e,he,hbound⟩ := envelope r P (p := 0) (q := 1) (τ := fun _ => 1)
    le_rfl le_rfl zero_le_one (Eventually.of_forall fun _ => zero_lt_one)
    tendsto_const_nhds (by
      filter_upwards [r.reg.pos,r.reg.level.eventually (eventually_ge_atTop 1)] with i hh hl
      simpa only [mul_one] using RawClip.tiles_on hh zero_lt_one le_rfl le_rfl
        (one_le_pow₀ hl (n := 3)) P.nn P.lip 0 (active (h i) 1 0 1))
  let C := RawSparse.factor b 1 T * (1/1)
  refine ⟨|C|+1,by positivity,?_⟩
  filter_upwards [hbound,he.eventually (ge_mem_nhds (show C < |C|+1 from
    (le_abs_self _).trans_lt (lt_add_one _)))] with i hi hj using hi.trans hj

theorem flat (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q)
    (hf : ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, f x = f y) :
    Tendsto (fun i => size f (fit i) (h i) p q) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => 1/L i^3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp r.reg.level)
  obtain ⟨e,he,hbound⟩ := envelope r P hp hq hpq
    (r.reg.level.eventually (eventually_gt_atTop 0) |>.mono fun _ hi => pow_pos hi 3) ht (by
      filter_upwards [r.reg.pos,r.reg.level.eventually (eventually_gt_atTop 0)] with i hh hl
      have htiles := RawClip.tiles_on hh (pow_pos hl 3) hp hq le_rfl P.nn
        (fun x hx y hy => P.lip x (Icc_subset_Icc hp hq hx) y (Icc_subset_Icc hp hq hy))
        0 (active (h i) (L i^3) p q)
      refine ⟨htiles.disjoint,htiles.left,htiles.right,htiles.width,fun k _ => .inr ?_⟩
      exact fun x hx y hy => hf _ (Icc_subset_Icc (le_max_left ..) (min_le_left ..) hx)
        _ (Icc_subset_Icc (le_max_left ..) (min_le_left ..) hy))
  rw [mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ hbound
  filter_upwards [r.reg.pos] with i hh
  exact mul_nonneg hh.le (integral_nonneg fun _ => Nat.cast_nonneg _)

end OracleCount.Penalised.Extreme.Fast.LocateBudget
