module

public import MenuSharp.Cond
import Mathlib.Tactic

/-! # Two independent walks that stay nonnegative

The facts of `Cond` for a function of two walks, with any weight of the two ends. Seen from its
highest point a walk has this form on both sides, see `Argmax`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

theorem num_mono {n : ℕ} {Φ Ψ : (ℕ → ℝ) → ℝ≥0∞} (h : ∀ p, Φ p ≤ Ψ p) : num n Φ ≤ num n Ψ :=
  lintegral_mono fun _ => mul_le_mul' le_rfl (h _)

theorem cmean_mono {n : ℕ} {Φ Ψ : (ℕ → ℝ) → ℝ≥0∞} (h : ∀ p, Φ p ≤ Ψ p) :
    cmean n Φ ≤ cmean n Ψ := ENNReal.div_le_div_right (num_mono h) _

theorem cmean_const (n : ℕ) (c : ℝ≥0∞) : cmean n (fun _ => c) = c := by
  have h : Measurable fun z => ab n (pos 0 z) := (ab_measurable n).comp (pos_meas 0)
  rw [cmean, num, lintegral_mul_const _ h, ← up_eq, mul_comm]
  exact ENNReal.mul_div_cancel_right (up_ne n) (up_top n)

theorem cmean_le {n : ℕ} {Φ : (ℕ → ℝ) → ℝ≥0∞} {T : ℝ≥0∞} (h : ∀ p, Φ p ≤ T) : cmean n Φ ≤ T :=
  (cmean_mono h).trans (cmean_const n T).le

theorem cmean_add_const (n : ℕ) {Φ : (ℕ → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) (c : ℝ≥0∞) :
    cmean n (fun p => Φ p + c) = cmean n Φ + c := by
  conv_rhs => rw [← cmean_const n c]
  rw [cmean, cmean, cmean, ← ENNReal.add_div]
  congr 1
  simp only [num, mul_add]
  exact lintegral_add_left (((ab_measurable n).comp (pos_meas 0)).mul (hΦ.comp (pos_meas 0))) _

theorem cmean_right {α : Type*} [MeasurableSpace α] (n : ℕ) {Φ : α → (ℕ → ℝ) → ℝ≥0∞}
    (hΦ : Measurable fun q : α × (ℕ → ℝ) => Φ q.1 q.2) : Measurable fun p => cmean n (Φ p) := by
  refine Measurable.div_const ?_ _
  refine Measurable.lintegral_prod_right'
    (f := fun q : α × (ℕ → ℝ) => ab n (pos 0 q.2) * Φ q.1 (pos 0 q.2)) ?_
  have h1 : Measurable fun q : α × (ℕ → ℝ) => pos 0 q.2 := (pos_meas 0).comp measurable_snd
  have h2 : Measurable fun q : α × (ℕ → ℝ) => (q.1, pos 0 q.2) := measurable_fst.prodMk h1
  exact ((ab_measurable n).comp h1).mul (hΦ.comp h2)

/-- The conditional mean over two independent walks. -/
def cmean2 (a b : ℕ) (Φ : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞) : ℝ≥0∞ := cmean a fun p => cmean b (Φ p)

/-- The mean over two independent walks that stay nonnegative. -/
def two (a b : ℕ) (Φ : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z, ab a (pos 0 z) * ∫⁻ z', ab b (pos 0 z') * Φ (pos 0 z) (pos 0 z') ∂gaussLaw ∂gaussLaw

theorem two_eq (a b : ℕ) (Φ : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞)
    (hΦ : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => Φ q.1 q.2) :
    two a b Φ = up a * up b * cmean2 a b Φ := by
  have h1 (p : ℕ → ℝ) : num b (Φ p) = up b * cmean b (Φ p) :=
    (ENNReal.mul_div_cancel (up_ne b) (up_top b)).symm
  have h2 : Measurable fun z => ab a (pos 0 z) * cmean b (Φ (pos 0 z)) :=
    ((ab_measurable a).comp (pos_meas 0)).mul ((cmean_right b hΦ).comp (pos_meas 0))
  calc two a b Φ = ∫⁻ z, up b * (ab a (pos 0 z) * cmean b (Φ (pos 0 z))) ∂gaussLaw := by
        refine lintegral_congr fun z => ?_
        change _ * num b (Φ (pos 0 z)) = _
        rw [h1]; ring
    _ = up b * num a (fun p => cmean b (Φ p)) := lintegral_const_mul _ h2
    _ = up a * up b * cmean2 a b Φ := by
        rw [cmean2, cmean, mul_right_comm, ENNReal.mul_div_cancel (up_ne a) (up_top a), mul_comm]

/-- **Two sides, from below**, for every weight of the two ends. -/
theorem two_lower (n : ℕ) {T : ℝ≥0∞} (hT : T ≠ ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m m', m₀ ≤ m → m₀ ≤ m' → ∀ (Φ : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞),
      Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) => Φ q.1 q.2) → (∀ p, Upto' n (Φ p)) →
      (∀ q, Upto' n fun p => Φ p q) → (∀ p, Monotone (Φ p)) → (∀ q, Monotone fun p => Φ p q) →
      (∀ p q, Φ p q ≤ T) → ∀ w : ℝ → ℝ → ℝ≥0∞, Measurable (fun q : ℝ × ℝ => w q.1 q.2) →
        cmean2 n n Φ * two (n+m) (n+m') (fun p q => w (p (n+m)) (q (n+m'))) ≤
          two (n+m) (n+m') (fun p q => w (p (n+m)) (q (n+m')) * Φ p q) +
            2 * ε * two (n+m) (n+m') (fun p q => w (p (n+m)) (q (n+m'))) := by
  obtain ⟨m₀, h0, H⟩ := cond_lower n hT hε
  refine ⟨m₀, h0, fun m m' hm hm' Φ hΦ u1 u2 mo1 mo2 hb w hw => ?_⟩
  have hw1 (x : ℝ) : Measurable (w x) := hw.comp measurable_prodMk_left
  let W : ℝ → ℝ≥0∞ := fun x => endFn (n+m') (w x) 0
  have hW : Measurable W := by
    refine Measurable.lintegral_prod_right'
      (f := fun q : ℝ × (ℕ → ℝ) => ab (n+m') (pos 0 q.2) * w q.1 (pos 0 q.2 (n+m'))) ?_
    have h2 : Measurable fun q : ℝ × (ℕ → ℝ) => (q.1, pos 0 q.2 (n+m')) :=
      measurable_fst.prodMk ((pos_at_meas 0 _).comp measurable_snd)
    exact (((ab_measurable _).comp (pos_meas 0)).comp measurable_snd).mul (hw.comp h2)
  let G : (ℕ → ℝ) → ℝ≥0∞ := fun p => cmean n (Φ p)
  have hG : Measurable G := cmean_right n hΦ
  have hE : two (n+m) (n+m') (fun p q => w (p (n+m)) (q (n+m'))) = endFn (n+m) W 0 := rfl
  let I : (ℕ → ℝ) → ℝ≥0∞ := fun p => ∫⁻ z', ab (n+m') (pos 0 z') *
    w (p (n+m)) (pos 0 z' (n+m')) * Φ p (pos 0 z') ∂gaussLaw
  have hin (p : ℕ → ℝ) : W (p (n+m)) * G p ≤ I p + ε * W (p (n+m)) := by
    rw [mul_comm]
    exact H m' hm' (Φ p) (hΦ.comp measurable_prodMk_left) (u1 p) (mo1 p) (hb p) _ (hw1 _)
  have hout := H m hm G hG (fun p q h => by
      have : Φ p = Φ q := funext fun r => u2 r p q h
      simp only [G, this])
    (fun p q h => cmean_mono fun r => mo2 r h) (fun p => cmean_le (hb p)) W hW
  have hWp : Measurable fun z => ab (n+m) (pos 0 z) * W (pos 0 z (n+m)) :=
    ((ab_measurable _).comp (pos_meas 0)).mul (hW.comp (pos_at_meas 0 _))
  rw [hE]
  calc cmean n G * endFn (n+m) W 0
      ≤ (∫⁻ z, ab (n+m) (pos 0 z) * W (pos 0 z (n+m)) * G (pos 0 z) ∂gaussLaw) +
          ε * endFn (n+m) W 0 := hout
    _ ≤ (∫⁻ z, ab (n+m) (pos 0 z) * I (pos 0 z) + ε * (ab (n+m) (pos 0 z) * W (pos 0 z (n+m)))
          ∂gaussLaw) + ε * endFn (n+m) W 0 := by
        refine add_le_add_left (lintegral_mono fun z => ?_) _
        calc _ = ab (n+m) (pos 0 z) * (W (pos 0 z (n+m)) * G (pos 0 z)) := mul_assoc _ _ _
          _ ≤ ab (n+m) (pos 0 z) * (I (pos 0 z) + ε * W (pos 0 z (n+m))) :=
            mul_le_mul' le_rfl (hin _)
          _ = _ := by ring
    _ = (∫⁻ z, ab (n+m) (pos 0 z) * I (pos 0 z) ∂gaussLaw) + 2 * ε * endFn (n+m) W 0 := by
        rw [lintegral_add_right _ (hWp.const_mul ε), lintegral_const_mul _ hWp]
        change _ + ε * endFn (n+m) W 0 + _ = _
        ring
    _ = _ := by
        congr 1
        refine lintegral_congr fun z => ?_
        simp only [I, mul_assoc]

/-- **Two sides, from above**: longer walks change little. -/
theorem two_upper (J : ℕ) {T : ℝ≥0∞} (hT : T ≠ ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ k₀, J ≤ k₀ ∧ ∀ k, k₀ ≤ k → ∀ a b, k ≤ a → k ≤ b → ∀ (Φ : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞),
      Measurable (fun q : (ℕ → ℝ) × (ℕ → ℝ) => Φ q.1 q.2) → (∀ p, Upto' J (Φ p)) →
      (∀ q, Upto' J fun p => Φ p q) → (∀ p q, Φ p q ≤ T) →
        cmean2 a b Φ ≤ cmean2 k k Φ + 2 * ε := by
  obtain ⟨k₀, hJ, H⟩ := cond_upper J hT hε
  refine ⟨k₀, hJ, fun k hk a b ha hb Φ hΦ u1 u2 hbd => ?_⟩
  have hG : Measurable fun p => cmean k (Φ p) := cmean_right k hΦ
  calc cmean2 a b Φ ≤ cmean a (fun p => cmean k (Φ p) + ε) := cmean_mono fun p =>
        H k hk b hb (Φ p) (hΦ.comp measurable_prodMk_left) (u1 p) (hbd p)
    _ = cmean a (fun p => cmean k (Φ p)) + ε := cmean_add_const a hG ε
    _ ≤ (cmean k (fun p => cmean k (Φ p)) + ε) + ε := by
        gcongr
        refine H k hk a ha _ hG (fun p q h => ?_) fun p => cmean_le (hbd p)
        have : Φ p = Φ q := funext fun r => u2 r p q h
        simp only [this]
    _ = _ := by rw [cmean2]; ring

end OracleCount.MenuSharp
