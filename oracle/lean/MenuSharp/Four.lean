module

public import PhiFinite.LossSq
import Mathlib.Tactic

/-! # The four functions theorem for normal walks

If f₁(p) f₂(q) ≤ f₃(max(p,q)) f₄(min(p,q)) for all paths p, q, then the same holds for the means,
for walks that start at x, y, max(x,y) and min(x,y). This is the theorem of Ahlswede and Daykin,
first for one real variable (`four_one`), then step by step along the walk (`walk_four`). All
comparisons of conditioned walks in this folder come from it. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

theorem four_num {a b c d : ℝ≥0∞} (h1 : a ≤ c) (h2 : b ≤ c) (h : a*b ≤ c*d) : a + b ≤ c + d := by
  rcases eq_or_ne c ⊤ with rfl | hc
  · simp
  rcases eq_or_ne d ⊤ with rfl | hd
  · simp
  lift c to NNReal using hc
  lift d to NNReal using hd
  lift a to NNReal using ne_top_of_le_ne_top ENNReal.coe_ne_top h1
  lift b to NNReal using ne_top_of_le_ne_top ENNReal.coe_ne_top h2
  norm_cast at *
  have h1 : (a:ℝ) ≤ c := h1
  have h2 : (b:ℝ) ≤ c := h2
  have h : (a:ℝ)*b ≤ c*d := h
  suffices (a:ℝ) + b ≤ c + d from this
  rcases (c.2).eq_or_lt with h0 | h0
  · have h0 : (c:ℝ) = 0 := h0.symm
    have := d.2
    have : (0:ℝ) ≤ d := d.2
    linarith
  · have h0 : (0:ℝ) < c := h0
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

/-- The theorem for one variable. -/
theorem four_one {μ : Measure ℝ} [SFinite μ] {f₁ f₂ f₃ f₄ : ℝ → ℝ≥0∞} (h1 : Measurable f₁)
    (h2 : Measurable f₂) (h3 : Measurable f₃) (h4 : Measurable f₄)
    (H : ∀ x y, f₁ x * f₂ y ≤ f₃ (x ⊔ y) * f₄ (x ⊓ y)) :
    (∫⁻ x, f₁ x ∂μ) * ∫⁻ x, f₂ x ∂μ ≤ (∫⁻ x, f₃ x ∂μ) * ∫⁻ x, f₄ x ∂μ := by
  have key {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
      2 * ((∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ) = ∫⁻ x, ∫⁻ y, (f x * g y + f y * g x) ∂μ ∂μ := by
    have e (x : ℝ) : ∫⁻ y, (f x * g y + f y * g x) ∂μ =
        f x * ∫⁻ y, g y ∂μ + (∫⁻ y, f y ∂μ) * g x := by
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ hg, lintegral_mul_const _ hf]
    simp only [e]
    rw [lintegral_add_left (by fun_prop), lintegral_mul_const _ hf, lintegral_const_mul _ hg,
      two_mul]
  have h : ∀ x y, f₁ x * f₂ y + f₁ y * f₂ x ≤ f₃ x * f₄ y + f₃ y * f₄ x := by
    have h' : ∀ x y, x ≤ y → f₁ x * f₂ y + f₁ y * f₂ x ≤ f₃ y * f₄ x + f₃ x * f₄ y :=
      fun x y hxy => by
        have a1 := H x y
        have a2 := H y x
        have a3 := H x x
        have a4 := H y y
        simp only [sup_idem, inf_idem, sup_eq_right.2 hxy, inf_eq_left.2 hxy, sup_eq_left.2 hxy,
          inf_eq_right.2 hxy] at a1 a2 a3 a4
        refine four_num a1 a2 ?_
        calc f₁ x * f₂ y * (f₁ y * f₂ x) = f₁ x * f₂ x * (f₁ y * f₂ y) := by ring
          _ ≤ f₃ x * f₄ x * (f₃ y * f₄ y) := mul_le_mul' a3 a4
          _ = _ := by ring
    intro x y
    rcases le_total x y with hxy | hxy
    · rw [add_comm (f₃ x * _)]; exact h' x y hxy
    · rw [add_comm (f₁ x * _)]; exact h' y x hxy
  have h5 : 2 * ((∫⁻ x, f₁ x ∂μ) * ∫⁻ x, f₂ x ∂μ) ≤ 2 * ((∫⁻ x, f₃ x ∂μ) * ∫⁻ x, f₄ x ∂μ) := by
    rw [key h1 h2, key h3 h4]
    exact lintegral_mono fun x => lintegral_mono fun y => h x y
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h5

/-- The density of a normal step from x to y. -/
def stepDens (x y : ℝ) : ℝ≥0∞ := gaussianPDF 0 1 (y - x)

theorem stepDens_measurable (x : ℝ) : Measurable (stepDens x) := by
  unfold stepDens; fun_prop

theorem stepDens_four (x y a b : ℝ) :
    stepDens x a * stepDens y b ≤ stepDens (x ⊔ y) (a ⊔ b) * stepDens (x ⊓ y) (a ⊓ b) := by
  unfold stepDens gaussianPDF gaussianPDFReal
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e (c u v : ℝ) : c * Real.exp u * (c * Real.exp v) = c * c * Real.exp (u + v) := by
    rw [Real.exp_add]; ring
  rw [e, e]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  simp only [NNReal.coe_one, sub_zero]
  rcases le_total x y with h | h <;> rcases le_total a b with h' | h' <;>
    simp only [sup_eq_left.2, sup_eq_right.2, inf_eq_left.2, inf_eq_right.2, h, h'] <;>
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]

theorem step_mean (x : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (x + z) ∂gaussianReal 0 1 = ∫⁻ y, stepDens x y * f y := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  have h := lintegral_add_left_eq_self (μ := (volume : Measure ℝ))
    (fun y => stepDens x y * f y) x
  rw [← h]
  simp [stepDens]

/-- The positions of the walk from x with the steps z. -/
def pos (x : ℝ) (z : ℕ → ℝ) (i : ℕ) : ℝ := x + MeshExcess.psum z i

/-- The path that is at x at the time 0 and then follows p. -/
def cons (x : ℝ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | i+1 => p i

@[fun_prop] theorem pos_measurable : Measurable fun q : ℝ × (ℕ → ℝ) => pos q.1 q.2 := by
  unfold pos MeshExcess.psum; fun_prop

@[fun_prop] theorem cons_measurable : Measurable fun q : ℝ × (ℕ → ℝ) => cons q.1 q.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  cases i <;> simp only [cons] <;> fun_prop

theorem cons_sup (x y : ℝ) (p q : ℕ → ℝ) : cons x p ⊔ cons y q = cons (x ⊔ y) (p ⊔ q) := by
  ext i; cases i <;> rfl

theorem cons_inf (x y : ℝ) (p q : ℕ → ℝ) : cons x p ⊓ cons y q = cons (x ⊓ y) (p ⊓ q) := by
  ext i; cases i <;> rfl

theorem pos_glue (x : ℝ) (g h : ℕ → ℝ) :
    pos x (PriceLimit.glue 1 (g, h)) = cons x (pos (x + g 0) h) := by
  ext i
  cases i with
  | zero => simp [pos, cons, MeshExcess.psum]
  | succ i =>
    have := glue_high 1 g h i
    rw [add_comm 1 i] at this
    simp only [pos, cons, this]
    simp [MeshExcess.psum]; ring

theorem gauss_coord (l : ℕ) : gaussLaw.map (fun g => g l) = gaussianReal 0 1 :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) l).map_eq

/-- The mean over the first step, then over the rest. -/
theorem walk_split (x : ℝ) {f : (ℕ → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (pos x z) ∂gaussLaw =
      ∫⁻ y, stepDens x y * ∫⁻ z, f (cons x (pos y z)) ∂gaussLaw := by
  have hm : Measurable fun y => ∫⁻ z, f (cons x (pos y z)) ∂gaussLaw := by
    refine Measurable.lintegral_prod_right' (f := fun q : ℝ × (ℕ → ℝ) => f (cons x (pos q.1 q.2))) ?_
    fun_prop
  rw [glue_mean (by fun_prop : Measurable fun z => f (pos x z)) 1, ← step_mean x hm,
    ← gauss_coord 0, lintegral_map (by fun_prop) (by fun_prop)]
  simp only [pos_glue]

/-- f depends on the positions at the times 0, …, n only. -/
def Upto' (n : ℕ) (f : (ℕ → ℝ) → ℝ≥0∞) : Prop :=
  ∀ p q : ℕ → ℝ, (∀ i ≤ n, p i = q i) → f p = f q

/-- **The four functions theorem for normal walks.** -/
theorem walk_four (n : ℕ) : ∀ {f₁ f₂ f₃ f₄ : (ℕ → ℝ) → ℝ≥0∞}, Measurable f₁ → Measurable f₂ →
    Measurable f₃ → Measurable f₄ → Upto' n f₁ → Upto' n f₂ → Upto' n f₃ → Upto' n f₄ →
    (∀ p q, f₁ p * f₂ q ≤ f₃ (p ⊔ q) * f₄ (p ⊓ q)) → ∀ x y : ℝ,
    (∫⁻ z, f₁ (pos x z) ∂gaussLaw) * ∫⁻ z, f₂ (pos y z) ∂gaussLaw ≤
      (∫⁻ z, f₃ (pos (x ⊔ y) z) ∂gaussLaw) * ∫⁻ z, f₄ (pos (x ⊓ y) z) ∂gaussLaw := by
  have : IsProbabilityMeasure gaussLaw := by unfold gaussLaw; infer_instance
  induction n with
  | zero =>
    intro f₁ f₂ f₃ f₄ _ _ _ _ u1 u2 u3 u4 H x y
    have e {f : (ℕ → ℝ) → ℝ≥0∞} (u : Upto' 0 f) (x : ℝ) :
        ∫⁻ z, f (pos x z) ∂gaussLaw = f fun _ => x := by
      have (z : ℕ → ℝ) : f (pos x z) = f fun _ => x := u _ _ fun i hi => by
        rw [Nat.le_zero.1 hi]; simp [pos, MeshExcess.psum]
      simp [this]
    rw [e u1, e u2, e u3, e u4]
    exact H _ _
  | succ n ih =>
    intro f₁ f₂ f₃ f₄ m1 m2 m3 m4 u1 u2 u3 u4 H x y
    rw [walk_split x m1, walk_split y m2, walk_split _ m3, walk_split _ m4]
    have hm {f : (ℕ → ℝ) → ℝ≥0∞} (hf : Measurable f) (x : ℝ) :
        Measurable fun y => stepDens x y * ∫⁻ z, f (cons x (pos y z)) ∂gaussLaw := by
      refine (stepDens_measurable x).mul (Measurable.lintegral_prod_right'
        (f := fun q : ℝ × (ℕ → ℝ) => f (cons x (pos q.1 q.2))) (by fun_prop))
    have hu {f : (ℕ → ℝ) → ℝ≥0∞} (u : Upto' (n+1) f) (x : ℝ) : Upto' n fun p => f (cons x p) :=
      fun p q h => u _ _ fun i hi => by
        cases i with
        | zero => rfl
        | succ i => exact h i (by omega)
    refine four_one (hm m1 x) (hm m2 y) (hm m3 _) (hm m4 _) fun a b => ?_
    have h1 := ih (f₁ := fun p => f₁ (cons x p)) (f₂ := fun p => f₂ (cons y p))
      (f₃ := fun p => f₃ (cons (x ⊔ y) p)) (f₄ := fun p => f₄ (cons (x ⊓ y) p))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (hu u1 x) (hu u2 y) (hu u3 _)
      (hu u4 _) (fun p q => by rw [← cons_sup, ← cons_inf]; exact H _ _) a b
    calc _ = stepDens x a * stepDens y b * ((∫⁻ z, f₁ (cons x (pos a z)) ∂gaussLaw) *
          ∫⁻ z, f₂ (cons y (pos b z)) ∂gaussLaw) := by ring
      _ ≤ _ := mul_le_mul' (stepDens_four x y a b) h1
      _ = _ := by ring

end OracleCount.MenuSharp
