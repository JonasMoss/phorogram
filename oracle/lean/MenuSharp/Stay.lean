module

public import MenuSharp.Four
import Mathlib.Tactic

/-! # Walks that stay nonnegative, with a weight at the end

`ab n p` is 1 if p is nonnegative at the times 0, …, n. `endFn m w x` is the mean of a weight w of
the position after m steps from x, on the walks that stay nonnegative. `endFn_mono`: it is
exp(-x²/2m) times an increasing function of x, for every w. This is seen on the bridge: with a fixed
end v ≥ 0 the density is a multiple of exp(xv/m - x²/2m), and a higher start helps to stay
nonnegative. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

instance : IsProbabilityMeasure gaussLaw := by unfold gaussLaw; infer_instance

/-- The path p is nonnegative at the times 0, …, n. -/
def Abv (n : ℕ) (p : ℕ → ℝ) : Prop := ∀ i ≤ n, 0 ≤ p i

theorem abv_measurable (n : ℕ) : MeasurableSet {p : ℕ → ℝ | Abv n p} := by
  simp only [Abv, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le measurable_const (measurable_pi_apply i)

/-- Its indicator. -/
def ab (n : ℕ) : (ℕ → ℝ) → ℝ≥0∞ := {p | Abv n p}.indicator 1

@[fun_prop] theorem ab_measurable (n : ℕ) : Measurable (ab n) :=
  measurable_one.indicator (abv_measurable n)

theorem ab_of {n : ℕ} {p : ℕ → ℝ} (h : Abv n p) : ab n p = 1 := indicator_of_mem h _
theorem ab_not {n : ℕ} {p : ℕ → ℝ} (h : ¬ Abv n p) : ab n p = 0 := indicator_of_notMem h _

theorem ab_le_one (n : ℕ) (p : ℕ → ℝ) : ab n p ≤ 1 := by
  by_cases h : Abv n p
  · rw [ab_of h]
  · rw [ab_not h]; exact zero_le_one

theorem ab_upto (n : ℕ) : Upto' n (ab n) := fun p q h => by
  have : Abv n p ↔ Abv n q := forall₂_congr fun i hi => by rw [h i hi]
  by_cases hp : Abv n p
  · rw [ab_of hp, ab_of (this.1 hp)]
  · rw [ab_not hp, ab_not (fun h => hp (this.2 h))]

/-- The indicators satisfy the condition of the four functions theorem. -/
theorem ab_four {m n : ℕ} (p q : ℕ → ℝ) :
    ab n p * ab m q ≤ ab n (p ⊔ q) * ab m (p ⊓ q) ∨ n < m := by
  rcases lt_or_ge n m with h | h
  · exact .inr h
  left
  by_cases hp : Abv n p
  · by_cases hq : Abv m q
    · have h1 : Abv n (p ⊔ q) := fun i hi => (hp i hi).trans le_sup_left
      have h2 : Abv m (p ⊓ q) := fun i hi => le_inf (hp i (hi.trans h)) (hq i hi)
      rw [ab_of hp, ab_of hq, ab_of h1, ab_of h2]
    · simp [ab_not hq]
  · simp [ab_not hp]

theorem ab_four' {m n : ℕ} (h : m ≤ n) (p q : ℕ → ℝ) :
    ab n p * ab m q ≤ ab n (p ⊔ q) * ab m (p ⊓ q) :=
  (ab_four p q).resolve_right (by omega)

/-- The first n steps and then m steps. -/
theorem ab_glue (n m : ℕ) (x : ℝ) (g h : ℕ → ℝ) :
    ab (n+m) (pos x (PriceLimit.glue n (g, h))) = ab n (pos x g) * ab m (pos (pos x g n) h) := by
  have e1 (i : ℕ) (hi : i ≤ n) : pos x (PriceLimit.glue n (g, h)) i = pos x g i := by
    simp only [pos, glue_low n g h hi]
  have e2 (i : ℕ) : pos x (PriceLimit.glue n (g, h)) (n+i) = pos (pos x g n) h i := by
    simp only [pos, glue_high n g h i]; ring
  by_cases h1 : Abv n (pos x g)
  · by_cases h2 : Abv m (pos (pos x g n) h)
    · rw [ab_of h1, ab_of h2, ab_of, one_mul]
      intro i hi
      rcases le_total i n with h3 | h3
      · rw [e1 i h3]; exact h1 i h3
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h3
        rw [e2]; exact h2 k (by omega)
    · rw [ab_not h2, ab_not, mul_zero]
      exact fun h3 => h2 fun i hi => e2 i ▸ h3 (n+i) (by omega)
  · rw [ab_not h1, ab_not, zero_mul]
    exact fun h3 => h1 fun i hi => e1 i hi ▸ h3 i (by omega)

/-- The mean of the weight w of the end, on the walks from x that stay nonnegative. -/
def endFn (m : ℕ) (w : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ h, ab m (pos x h) * w (pos x h m) ∂gaussLaw

theorem pos_coord (i : ℕ) : Measurable fun q : ℝ × (ℕ → ℝ) => pos q.1 q.2 i :=
  (measurable_pi_apply i).comp pos_measurable

theorem endFn_measurable (m : ℕ) {w : ℝ → ℝ≥0∞} (hw : Measurable w) : Measurable (endFn m w) := by
  refine Measurable.lintegral_prod_right'
    (f := fun q : ℝ × (ℕ → ℝ) => ab m (pos q.1 q.2) * w (pos q.1 q.2 m)) ?_
  exact ((ab_measurable m).comp pos_measurable).mul (hw.comp (pos_coord m))

/-- The mean over n+m steps, over the first n steps. -/
theorem stay_weight (n m : ℕ) (x : ℝ) {Φ : (ℕ → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) (hu : Upto' n Φ)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ z, ab (n+m) (pos x z) * w (pos x z (n+m)) * Φ (pos x z) ∂gaussLaw =
      ∫⁻ z, ab n (pos x z) * endFn m w (pos x z n) * Φ (pos x z) ∂gaussLaw := by
  have hp (x : ℝ) : Measurable (pos x) := pos_measurable.comp measurable_prodMk_left
  have hp' (x : ℝ) (i : ℕ) : Measurable fun z => pos x z i := (measurable_pi_apply i).comp (hp x)
  have hF : Measurable fun z => ab (n+m) (pos x z) * w (pos x z (n+m)) * Φ (pos x z) :=
    (((ab_measurable _).comp (hp x)).mul (hw.comp (hp' x _))).mul (hΦ.comp (hp x))
  rw [glue_mean hF n]
  refine lintegral_congr fun g => ?_
  have e2 (h : ℕ → ℝ) : pos x (PriceLimit.glue n (g, h)) (n+m) = pos (pos x g n) h m := by
    simp only [pos, glue_high n g h m]; ring
  have e3 (h : ℕ → ℝ) : Φ (pos x (PriceLimit.glue n (g, h))) = Φ (pos x g) :=
    hu _ _ fun i hi => by simp only [pos, glue_low n g h hi]
  have h1 : Measurable fun h => ab m (pos (pos x g n) h) * w (pos (pos x g n) h m) :=
    ((ab_measurable m).comp (hp _)).mul (hw.comp (hp' _ m))
  simp only [ab_glue, e2, e3, endFn, mul_assoc]
  simp only [← mul_assoc (ab m _)]
  rw [lintegral_const_mul _ (h1.mul_const _), lintegral_mul_const _ h1]

theorem gauss_total (m : ℕ) : gaussLaw.map (fun g => MeshExcess.psum g m) = gaussianReal 0 m := by
  have h := (gaussLaw_sum (Finset.range m)).map_eq
  rw [Finset.card_range] at h
  exact h

theorem total_mean {m : ℕ} (hm : 0 < m) {G : ℝ → ℝ≥0∞} (hG : Measurable G) (x : ℝ) :
    ∫⁻ g, G (MeshExcess.psum g m) ∂gaussLaw = ∫⁻ v : ℝ, gaussianPDF 0 m (v - x) * G (v - x) := by
  rw [← lintegral_map hG (MeshExcess.psum_measurable m), gauss_total,
    gaussianReal_of_var_ne_zero _ (by exact_mod_cast hm.ne'),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 m) hG,
    ← lintegral_sub_right_eq_self _ x]
  rfl

/-- The path from x with the total increment y, made from the walk h. -/
def tied (m : ℕ) (x y : ℝ) (h : ℕ → ℝ) (i : ℕ) : ℝ :=
  MeshExcess.psum h i + (x + (i:ℝ) * ((y - MeshExcess.psum h m)/m))

theorem tied_measurable (m : ℕ) (x : ℝ) :
    Measurable fun q : ℝ × (ℕ → ℝ) => tied m x q.1 q.2 := by
  refine measurable_pi_iff.2 fun i => ?_
  have h1 : Measurable fun q : ℝ × (ℕ → ℝ) => MeshExcess.psum q.2 i :=
    (MeshExcess.psum_measurable i).comp measurable_snd
  have h2 : Measurable fun q : ℝ × (ℕ → ℝ) => MeshExcess.psum q.2 m :=
    (MeshExcess.psum_measurable m).comp measurable_snd
  exact h1.add ((((measurable_fst.sub h2).div_const _).const_mul _).const_add _)

theorem pos_bend {m : ℕ} (hm : 0 < m) (x : ℝ) (g h : ℕ → ℝ) :
    (∀ i ≤ m, pos x (bend 0 m g h) i = tied m x (MeshExcess.psum g m) h i) ∧
      pos x (bend 0 m g h) m = x + MeshExcess.psum g m := by
  have hm0 : (m:ℝ) ≠ 0 := by positivity
  have h1 : ∀ i ≤ m, MeshExcess.psum (bend 0 m g h) i = MeshExcess.psum h i +
      (i:ℝ) * ((MeshExcess.psum g m - MeshExcess.psum h m)/m) := fun i hi => by
    have := bend_in 0 m g h hi
    rw [zero_add, zero_add, bridge_psum] at this
    rw [this]; simp [MeshExcess.psum]
  constructor
  · intro i hi
    rw [pos, h1 i hi, tied]; ring
  · rw [pos, h1 m le_rfl]; field_simp; ring

theorem swap_mean {F : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) =>
    F q.1 q.2) : ∫⁻ g, ∫⁻ h, F g h ∂gaussLaw ∂gaussLaw = ∫⁻ h, ∫⁻ g, F g h ∂gaussLaw ∂gaussLaw :=
  lintegral_lintegral_swap hF.aemeasurable

/-- The mean over the end v and a bridge. -/
theorem endFn_bridge {m : ℕ} (hm : 0 < m) {w : ℝ → ℝ≥0∞} (hw : Measurable w) (x : ℝ) :
    endFn m w x = ∫⁻ h, (∫⁻ v : ℝ, gaussianPDF 0 m (v - x) *
      (ab m (tied m x (v - x) h) * w v)) ∂gaussLaw := by
  have hp : Measurable (pos x) := pos_measurable.comp measurable_prodMk_left
  have hF : Measurable fun z => ab m (pos x z) * w (pos x z m) :=
    ((ab_measurable m).comp hp).mul (hw.comp ((measurable_pi_apply m).comp hp))
  have hG : Measurable fun q : ℝ × (ℕ → ℝ) => ab m (tied m x q.1 q.2) * w (x + q.1) :=
    ((ab_measurable m).comp (tied_measurable m x)).mul (by fun_prop)
  have e (g h : ℕ → ℝ) : ab m (pos x (bend 0 m g h)) * w (pos x (bend 0 m g h) m) =
      ab m (tied m x (MeshExcess.psum g m) h) * w (x + MeshExcess.psum g m) := by
    rw [(pos_bend hm x g h).2, ab_upto m _ _ (pos_bend hm x g h).1]
  have hG2 : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) =>
      ab m (tied m x (MeshExcess.psum q.1 m) q.2) * w (x + MeshExcess.psum q.1 m) := by
    have h1 : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => (MeshExcess.psum q.1 m, q.2) :=
      ((MeshExcess.psum_measurable m).comp measurable_fst).prodMk measurable_snd
    have h2 := hG.comp h1
    exact h2
  have e2 := swap_mean (F := fun g h => ab m (tied m x (MeshExcess.psum g m) h) *
    w (x + MeshExcess.psum g m)) hG2
  have e3 : endFn m w x = ∫⁻ g, ∫⁻ h, ab m (tied m x (MeshExcess.psum g m) h) *
    w (x + MeshExcess.psum g m) ∂gaussLaw ∂gaussLaw := by
    rw [endFn, fresh_mean hF m]
    simp only [e]
  rw [e3, e2]
  clear e2 e3
  apply lintegral_congr
  intro h
  have hG' : Measurable fun y => ab m (tied m x y h) * w (x + y) := by
    have h2 := hG.comp (measurable_prodMk_right (y := h))
    exact h2
  refine (total_mean hm hG' x).trans (lintegral_congr fun v => ?_)
  show _ * (_ * w (x + (v - x))) = _
  rw [add_sub_cancel]

/-- **The shape of `endFn`**: it is exp(-x²/2m) times an increasing function. -/
theorem endFn_mono {m : ℕ} (hm : 0 < m) {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    Monotone fun x => ENNReal.ofReal (Real.exp (x^2/(2*m))) * endFn m w x := by
  have hm0 : (0:ℝ) < m := by positivity
  intro x x' hx
  simp only [endFn_bridge hm hw]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun h => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun v => ?_
  simp only [← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  by_cases ha : Abv m (tied m x (v - x) h)
  · have hv : 0 ≤ v := by
      have := ha m le_rfl
      unfold tied at this
      field_simp at this; linarith
    have hb : Abv m (tied m x' (v - x') h) := fun i hi => by
      refine (ha i hi).trans ?_
      have h1 : (i:ℝ)/m ≤ 1 := by rw [div_le_one hm0]; exact_mod_cast hi
      have h2 : 0 ≤ (x'-x)*(1 - (i:ℝ)/m) := mul_nonneg (by linarith) (by linarith)
      have h3 : tied m x' (v - x') h i - tied m x (v - x) h i = (x'-x)*(1 - (i:ℝ)/m) := by
        unfold tied; field_simp; ring
      linarith
    rw [ab_of ha, ab_of hb]
    · refine mul_le_mul' ?_ le_rfl
      unfold gaussianPDF gaussianPDFReal
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e (y : ℝ) : Real.exp (y^2/(2*m)) * ((√(2*Real.pi*((m:NNReal):ℝ)))⁻¹ *
          Real.exp (-(v - y - 0)^2/(2*((m:NNReal):ℝ)))) = (√(2*Real.pi*m))⁻¹ *
            Real.exp (y*v/m - v^2/(2*m)) := by
        rw [NNReal.coe_natCast, mul_left_comm, ← Real.exp_add]; congr 2; field_simp; ring
      rw [e, e]
      gcongr
  · rw [ab_not ha]; simp

end OracleCount.MenuSharp
