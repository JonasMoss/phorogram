module

public import LineRisk.Chain

/-! # The sharp risk on the half-line: definitions

Densities are `HalfH1`: f and f' are square integrable on [0,∞), and f(0) > 0 is allowed. The values
of f at negative arguments play no role. Fits are `HalfFit`: finitely many disjoint finite bins in
[0,∞) that contain all observations. The histogram is zero elsewhere.

`cut f` is f on [0,∞) and zero elsewhere. With it the quantities here are those of the line. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HalfRisk
open LineRisk SharpRisk
variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins}

/-- Probability densities in H¹[0,∞). No condition on the value at 0, on zeros or on moments. -/
structure HalfH1 (f : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ x → 0 ≤ f x
  ac : ∀ b, 0 ≤ b → AbsolutelyContinuousOnInterval f 0 b
  total : ∫ x in Ici 0, f x = 1
  sq : IntegrableOn (fun x => f x ^ 2) (Ici 0)
  deriv_sq : IntegrableOn (fun x => deriv f x ^ 2) (Ici 0)

/-- The law with density f on [0,∞). -/
def halfLaw (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ici 0)).withDensity fun x => ENNReal.ofReal (f x)

/-- Finitely many disjoint finite bins in [0,∞) that contain all observations. -/
def HalfFit (X : Fin n → ℝ) (B : Bins) : Prop := LineFit X B ∧ ∀ e ∈ B, 0 ≤ e.1

/-- Integrated squared error on [0,∞). -/
def halfLoss (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) : ℝ :=
  ∫ x in Ici 0, (histogram X B x - f x)^2

/-- The smallest attainable loss at this sample. -/
def halfOracle (f : ℝ → ℝ) (X : Fin n → ℝ) : ℝ := ⨅ B : {B : Bins // HalfFit X B}, halfLoss f X B

/-- The limit of the scaled oracle risk. -/
def halfLimit (f : ℝ → ℝ) : ℝ := sharpC * ∫ x in Ici 0, (f x * |deriv f x|)^(2/3:ℝ)

/-- S contains 0. It leaves no gap longer than d in [0,K], and no gap longer than w in [0,∞). -/
structure HalfFine (S : Set ℝ) (d K w : ℝ) : Prop where
  zero : (0:ℝ) ∈ S
  middle : ∀ z, d ≤ z → z ≤ K → (S ∩ Icc (z-d) z).Nonempty
  line : ∀ z, w ≤ z → (S ∩ Icc (z-w) z).Nonempty

/-- B has knots in S and fits g within τ of the best such histogram. -/
def HalfKnotFit (g : ℝ → ℝ) (X : Fin n → ℝ) (S : Set ℝ) (τ : ℝ) (B : Bins) : Prop :=
  HalfFit X B ∧ KnotsIn S B ∧
    ∀ C, HalfFit X C → KnotsIn S C → halfLoss g X B ≤ halfLoss g X C + τ

/-- A pilot with integrated squared error o(n^{-2/3}) in mean. -/
structure HalfPilotRisk (f : ℝ → ℝ) (g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ) : Prop where
  l2 : ∀ n X, MemLp (g n X) 2 (volume.restrict (Ici 0))
  int : ∀ᶠ n in atTop, Integrable (fun X => ∫ x in Ici 0, (g n X x - f x)^2)
    (sampleLaw n (halfLaw f))
  lim : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
    ∫ X, (∫ x in Ici 0, (g n X x - f x)^2) ∂sampleLaw n (halfLaw f)) atTop (𝓝 0)

/-! ### The density cut off at 0 -/

/-- f on [0,∞) and zero elsewhere. -/
def cut (f : ℝ → ℝ) : ℝ → ℝ := (Ici (0:ℝ)).indicator f

theorem cut_eq {x : ℝ} (hx : 0 ≤ x) : cut f x = f x := indicator_of_mem (mem_Ici.mpr hx) f

theorem cut_neg {x : ℝ} (hx : x < 0) : cut f x = 0 := indicator_of_notMem (notMem_Ici.mpr hx) f

theorem cut_comp {α : Type*} [Zero α] (f : ℝ → ℝ) {u : ℝ → α} (hu : u 0 = 0) (x : ℝ) :
    u (cut f x) = (Ici (0:ℝ)).indicator (fun x => u (f x)) x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [cut_eq hx, indicator_of_mem (mem_Ici.mpr hx)]
  · rw [cut_neg hx, hu, indicator_of_notMem (notMem_Ici.mpr hx)]

theorem HalfH1.integrable (h : HalfH1 f) : IntegrableOn f (Ici 0) := by
  by_contra h0
  have h1 := h.total
  rw [integral_undef h0] at h1
  exact zero_ne_one h1

theorem HalfH1.density (h : HalfH1 f) : SquareDensity (cut f) where
  nonneg x := indicator_nonneg (fun x hx => h.nonneg x hx) x
  integrable := h.integrable.integrable_indicator measurableSet_Ici
  total := (integral_indicator measurableSet_Ici).trans h.total
  sq := (h.sq.integrable_indicator measurableSet_Ici).congr
    (Eventually.of_forall fun x => (cut_comp f (u := fun y => y^2) (by simp) x).symm)

theorem halfLaw_eq (f : ℝ → ℝ) : halfLaw f = tailLaw (cut f) := by
  rw [halfLaw, tailLaw, ← withDensity_indicator measurableSet_Ici]
  exact congrArg _ (funext fun x => (cut_comp f (u := ENNReal.ofReal) ENNReal.ofReal_zero x).symm)

theorem halfFit_iff : HalfFit X B ↔ LineFit X B ∧ KnotsIn (Ici 0) B :=
  and_congr_right fun h => forall₂_congr fun e he =>
    ⟨fun h0 => ⟨h0, h0.trans (h.proper e he).le⟩, fun h0 => h0.1⟩

/-- For bins in [0,∞) the loss is the loss on the line, since the histogram is zero below 0. -/
theorem halfLoss_cut (f : ℝ → ℝ) (X : Fin n → ℝ) (h : ∀ e ∈ B, 0 ≤ e.1) :
    halfLoss f X B = lineLoss (cut f) X B := by
  rw [halfLoss, lineLoss, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  rcases le_or_gt 0 x with hx | hx
  · simp only [cut_eq hx]; exact indicator_of_mem (mem_Ici.mpr hx) _
  · have h0 : histogram X B x = 0 :=
      histogram_eq_zero fun e he hxe => (hx.trans_le (h e he)).not_ge hxe.1
    simp only [cut_neg hx, h0, sub_zero]
    rw [indicator_of_notMem (notMem_Ici.mpr hx)]; ring

theorem halfLoss_eq (f : ℝ → ℝ) (h : HalfFit X B) : halfLoss f X B = lineLoss (cut f) X B :=
  halfLoss_cut f X h.2

/-- The oracle on [0,∞) is the best fit on the line with knots in [0,∞). -/
theorem halfOracle_eq (f : ℝ → ℝ) (X : Fin n → ℝ) :
    halfOracle f X = lineKnotLoss (cut f) X (Ici 0) :=
  Equiv.iInf_congr (Equiv.subtypeEquivRight fun _ => halfFit_iff) fun B =>
    (halfLoss_eq f B.2).symm

theorem halfLoss_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) : 0 ≤ halfLoss f X B :=
  integral_nonneg fun _ => sq_nonneg _

theorem halfOracle_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) : 0 ≤ halfOracle f X :=
  Real.iInf_nonneg fun _ => halfLoss_nonneg _ _ _

theorem halfOracle_le (f : ℝ → ℝ) (h : HalfFit X B) : halfOracle f X ≤ halfLoss f X B :=
  ciInf_le ⟨0, by rintro _ ⟨C, rfl⟩; exact halfLoss_nonneg f X C⟩
    (⟨B, h⟩ : {B : Bins // HalfFit X B})

end OracleCount.HalfRisk
