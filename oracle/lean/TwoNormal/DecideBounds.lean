module

public import TwoNormal.DecideCtx
import Mathlib.Tactic

/-!
# Bounds from the context of one flat interval

Small facts that both cases of the decision use: places, the tilt `kap` of the chord of the
data, the deviation `kdev` near the ends and in the zone, the jumps of `lev` in the zone and
the number `m` of observations.
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace TwoNormal.Decide
open FreeCuts (Knot below upto)
open FreeCuts.Notch (Rel)
open TameBins.Gap (IsCore IsBest knots)
open TameBins.FlatPiece (core_iff dv at' at_mem num' smp Err Padded)

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {s : List Knot}
  {c α β p zL zR half F₀ Bm rel ti R ε₁ g ε₀ δ : ℝ} {m : ℕ} {z z' : Knot}

namespace Ctx

variable (C : Ctx f n X s c α β p zL zR half F₀ Bm rel ti m R ε₁ g ε₀ δ)
include C

theorem u_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast C.hn)

theorem ℓ_pos : 0 < β - α := sub_pos.2 C.lt

theorem half_le_one : half / 2 ≤ 1 := by linarith [C.half_le, C.β1, C.α0]

theorem Bm_le' : Bm ≤ ε₀ * √n := by
  have := C.Bm_le
  have := mul_le_mul_of_nonneg_left C.half_le_one (by have := C.u_pos; have := C.ε₀0; positivity :
    0 ≤ ε₀ * √(n : ℝ))
  linarith

theorem zL_ge : α + 2 * g ≤ zL := by
  have h1 := C.half_le; have h2 := C.g8; have h3 := C.lt; rw [C.zL_eq]; linarith
theorem zR_le : zR + 2 * g ≤ β := by
  have h1 := C.half_le; have h2 := C.g8; have h3 := C.lt; rw [C.zR_eq]; linarith
theorem zLR : zL ≤ zR := by
  have h1 := C.half_pos; rw [C.zL_eq, C.zR_eq]; linarith

theorem flow_lo : ∀ t ∈ Icc α (α + g), flow f n c t = F₀ := by
  intro t ht
  have h1 := C.zL_ge; have h2 := C.zLR; have h3 := C.zR_le; have h4 := C.half_pos
  have h5 := C.g0
  exact C.const t ⟨ht.1, by linarith [ht.2]⟩ (.inl (by linarith [ht.2]))

theorem flow_hi : ∀ t ∈ Icc (β - g) β, flow f n c t = F₀ := by
  intro t ht
  have h1 := C.zL_ge; have h2 := C.zLR; have h3 := C.zR_le; have h4 := C.half_pos
  have h5 := C.g0
  exact C.const t ⟨by linarith [ht.1], ht.2⟩ (.inr (by linarith [ht.1]))

theorem kap_le : |kap n X c α β| ≤ R * √n / (β - α) := by
  have e : kap n X c α β = dv f n (at' X α) (at' X β) / (β - α) := by
    rw [← C.m_eq, C.m_def]; unfold kap; field_simp [C.ℓ_pos.ne']
  rw [e, abs_div, abs_of_pos C.ℓ_pos]
  exact div_le_div_of_nonneg_right (C.glob _ (at_mem ⟨C.α0, C.lt.le.trans C.β1⟩) _
    (at_mem ⟨C.α0.trans C.lt.le, C.β1⟩) C.lt) C.ℓ_pos.le


theorem knot (hz : z ∈ s) : z ∈ knots (Icc 0 1) X := (core_iff.1 C.hs.1).2.2.1 z hz

theorem mem01 {x : ℝ} (h1 : α ≤ x) (h2 : x ≤ β) : x ∈ Icc (0 : ℝ) 1 :=
  ⟨C.α0.trans h1, h2.trans C.β1⟩

theorem zL_in : zL ∈ Icc α β := by
  have := C.zL_ge; have := C.zLR; have := C.zR_le; have := C.g0
  constructor <;> linarith

theorem zR_in : zR ∈ Icc α β := by
  have := C.zL_ge; have := C.zLR; have := C.zR_le; have := C.g0
  constructor <;> linarith

theorem kb_nonneg : 0 ≤ R * √(n : ℝ) / (β - α) := by
  have := C.u_pos; have := C.ℓ_pos; have := C.R1; positivity

theorem kap_mul {t L : ℝ} (h : |t| ≤ L) : |kap n X c α β * t| ≤ R * √n / (β - α) * L := by
  rw [abs_mul]
  exact mul_le_mul C.kap_le h (abs_nonneg _) C.kb_nonneg

theorem ε₀u : 0 ≤ ε₀ * √(n : ℝ) := by have := C.u_pos; have := C.ε₀0; positivity

theorem u_le : ε₀ * √(n : ℝ) ≤ R * √n := by
  have := C.u_pos; have := C.ε₀1; have := C.R1; nlinarith

/-- The deviation at the left end of the zone. -/
theorem D_le : |kdev X α β (at' X zL)| ≤ 3 * R * √n := by
  have hzL := C.zL_in
  have k := kdev_sub (c := c) (X := X) (α := α) (β := β) C.hf (at' X α) (at' X zL)
  rw [kdev_left, sub_zero] at k
  have d := C.glob _ (at_mem (C.mem01 le_rfl C.lt.le)) _ (at_mem (C.mem01 hzL.1 hzL.2))
    (by simp only [at']; linarith [C.zL_ge, C.g0])
  have f1 := C.flow_le zL hzL
  have f0 := C.flow_lo α ⟨le_rfl, by linarith [C.g0]⟩
  have kp := C.kap_mul (t := zL - α) (L := β - α)
    (by rw [abs_of_nonneg (by linarith [hzL.1])]; linarith [hzL.2])
  rw [div_mul_cancel₀ _ C.ℓ_pos.ne'] at kp
  simp only [at'] at k d kp ⊢
  rw [k, f0]
  have := C.Bm_le'; have := C.u_le
  have := abs_sub (dv f n (α, below X α) (zL, below X zL) + (flow f n c zL - F₀))
    (kap n X c α β * (zL - α))
  have := abs_add_le (dv f n (α, below X α) (zL, below X zL)) (flow f n c zL - F₀)
  linarith

/-- In the zone `kdev` stays close to its value at the left end of the zone. -/
theorem kdev_zone (hz : z ∈ knots (Icc 0 1) X) (h1 : zL ≤ z.1) (h2 : z.1 ≤ zR) :
    |kdev X α β z - kdev X α β (at' X zL)| ≤ 4 * (ε₀ * √n) := by
  have hzL := C.zL_in; have hzR := C.zR_in
  have k := kdev_close (c := c) (α := α) (β := β) C.hf (fun i => (C.no i).2.1) hz
    (C.mem01 hzL.1 hzL.2) C.zone h1 h2 le_rfl C.zLR C.ε₀u
  have f1 := C.flow_le z.1 ⟨hzL.1.trans h1, h2.trans hzR.2⟩
  have f2 := C.flow_le zL hzL
  have kp := C.kap_le
  have hw : |z.1 - zL| ≤ 2 * half := by
    rw [abs_of_nonneg (by linarith)]; have := C.zR_eq; have := C.zL_eq; linarith
  have e1 : R * √n / (β - α) * (2 * half) ≤ ε₀ * √n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ C.ℓ_pos]
    have := mul_le_mul_of_nonneg_left C.narrow C.u_pos.le
    nlinarith
  have e2 := mul_le_mul kp hw (abs_nonneg _) C.kb_nonneg
  have := abs_sub_le (flow f n c z.1) F₀ (flow f n c zL)
  rw [abs_sub_comm F₀] at this
  have := C.Bm_le'
  linarith

/-- Near the left end `kdev` is small. -/
theorem kdev_lo {A : ℝ} (hz : z ∈ knots (Icc 0 1) X) (h1 : α - g ≤ z.1) (h2 : z.1 ≤ α + g)
    (hA : |flow f n c z.1 - F₀| ≤ A) :
    |kdev X α β z| ≤ ε₁ * √n + A + R * √n / (β - α) * g := by
  have k := kdev_close (c := c) (α := α) (β := β) C.hf (fun i => (C.no i).1) hz
    (C.mem01 le_rfl C.lt.le) C.left₁ h1 h2 (by linarith [C.g0]) (by linarith [C.g0])
    (by have := C.u_pos; have := C.ε₁0; positivity)
  rw [kdev_left, sub_zero, C.flow_lo α ⟨le_rfl, by linarith [C.g0]⟩] at k
  have kp := C.kap_mul (t := z.1 - α) (L := g) (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [abs_mul] at kp
  linarith

/-- Near the right end `kdev` is small. -/
theorem kdev_hi {A : ℝ} (hz : z ∈ knots (Icc 0 1) X) (h1 : β - g ≤ z.1) (h2 : z.1 ≤ β + g)
    (hA : |flow f n c z.1 - F₀| ≤ A) :
    |kdev X α β z| ≤ ε₁ * √n + A + R * √n / (β - α) * g := by
  have k := kdev_close (c := c) (α := α) (β := β) C.hf (fun i => (C.no i).2.2.2) hz
    (C.mem01 C.lt.le le_rfl) C.right₁ h1 h2 (by linarith [C.g0]) (by linarith [C.g0])
    (by have := C.u_pos; have := C.ε₁0; positivity)
  rw [kdev_right C.lt, sub_zero, C.flow_hi β ⟨by linarith [C.g0], le_rfl⟩] at k
  have kp := C.kap_mul (t := z.1 - β) (L := g) (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [abs_mul] at kp
  linarith

/-- In the zone `lev` jumps little. -/
theorem lev_zone (hz : z ∈ knots (Icc 0 1) X) (hz' : z' ∈ knots (Icc 0 1) X)
    (h1 : zL ≤ z.1) (h2 : z.1 ≤ z'.1) (h3 : z'.1 ≤ zR) :
    |lev n c z' - lev n c z| ≤ 3 * (ε₀ * √n) := by
  have hzL := C.zL_in; have hzR := C.zR_in
  rcases h2.lt_or_eq with h | h
  · rw [lev_sub C.hf]
    have d := C.zone z hz z' hz' h1 h h3
    have f1 := C.flow_le z.1 ⟨hzL.1.trans h1, by linarith [hzR.2]⟩
    have f2 := C.flow_le z'.1 ⟨by linarith [hzL.1], h3.trans hzR.2⟩
    have := abs_add_le (dv f n z z') (flow f n c z'.1 - flow f n c z.1)
    have := abs_sub_le (flow f n c z'.1) F₀ (flow f n c z.1)
    rw [abs_sub_comm F₀] at this
    have := C.Bm_le'
    linarith
  · obtain ⟨-, a1, a2⟩ := hz
    obtain ⟨-, b1, b2⟩ := hz'
    rw [← h] at b1 b2
    have u := TameBins.FlatPiece.upto_le_succ C.hX z.1
    have e : lev n c z' - lev n c z = (z'.2 : ℝ) - z.2 := by unfold lev; rw [h]; ring
    rw [e, abs_le]
    have : (z'.2 : ℝ) ≤ z.2 + 1 := by exact_mod_cast (b2.trans u).trans (by omega)
    have : (z.2 : ℝ) ≤ z'.2 + 1 := by exact_mod_cast (a2.trans u).trans (by omega)
    have := C.one; have := C.ε₀u
    constructor <;> linarith

/-- The number of observations is close to `n p`. -/
theorem m_near : |(m : ℝ) - n * p| ≤ R * √n := by
  rw [C.p_eq, ← mul_assoc, C.m_eq]
  exact C.glob _ (at_mem (C.mem01 le_rfl C.lt.le)) _ (at_mem (C.mem01 C.lt.le le_rfl)) C.lt

theorem Ru_le : R * √n ≤ ε₀ * n * p / 2 := by
  have := C.many; have := C.u_pos; have := C.R1
  have : R * √n ≤ R ^ 3 * √n := by
    apply mul_le_mul_of_nonneg_right _ C.u_pos.le
    have : 1 ≤ R ^ 2 := by nlinarith
    nlinarith
  linarith

theorem np_pos : 0 < (n : ℝ) * p := by
  rw [C.p_eq]; have := C.ℓ_pos; have := C.c_lo
  have : (0 : ℝ) < n := by exact_mod_cast C.hn
  positivity

theorem m_low : (n : ℝ) * p / 2 ≤ m := by
  have := C.m_near; have := C.Ru_le; have := C.ε₀1; have := C.np_pos
  rw [abs_le] at *; nlinarith

/-- The count error near the ends of the frame. -/
theorem E_le : 2 * (ε₀ * √n + δ / g * (R * √n + Bm)) ≤ 4 * (ε₀ * √n) := by
  have hu := C.u_pos
  have : δ / g * (R * √n + Bm) ≤ ε₀ * √n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ C.g0]
    have := mul_le_mul_of_nonneg_left C.δε hu.le
    have := C.Bm_le'; have := C.ε₀1; have := C.ε₀0
    have hb : δ * Bm ≤ δ * √n := mul_le_mul_of_nonneg_left (by nlinarith) C.δ0.le
    nlinarith
  linarith

theorem Bm_w : Bm / (half / 2) ≤ ε₀ * √n := by
  rw [div_le_iff₀ (by linarith [C.half_pos])]; exact C.Bm_le

end Ctx

end TwoNormal.Decide
