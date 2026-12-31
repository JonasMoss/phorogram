module
public import GridCounts.ConeLoss
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A local derivative bound suffices for a common knot

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Outside [A,B], continue
the two targets along the reference slope. Subtracting the reference line
reduces this continuation to extending a Lipschitz function by constants.
All edge costs and all centred increments on the interval stay unchanged.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {A B s a b : ℝ} {f q M Y : ℝ → ℝ} {S : Set ℝ} {price : ℝ}

/-- No differentiability at either endpoint is required. -/
structure SlopeOn (A B s : ℝ) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Icc A B)
  diff : DifferentiableOn ℝ f (Ioo A B)
  close : ∀ z ∈ Ioo A B, |deriv f z - s| ≤ 1/10^27

private theorem SlopeOn.secant_lt (h : SlopeOn A B s f) (ha : a ∈ Icc A B)
    (hb : b ∈ Icc A B) (hab : a < b) :
    |f b - f a - s*(b-a)| ≤ |b-a|/10^27 := by
  obtain ⟨z,hz,e⟩ := exists_deriv_eq_slope f hab
    (h.cont.mono (Icc_subset_Icc ha.1 hb.2)) (h.diff.mono (Ioo_subset_Ioo ha.1 hb.2))
  have hc := h.close z (Ioo_subset_Ioo ha.1 hb.2 hz)
  have eq : f b - f a - s*(b-a) = (deriv f z - s)*(b-a) := by
    rw [sub_mul, e, div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
  rw [eq, abs_mul]
  exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans_eq (by ring)

theorem SlopeOn.secant (h : SlopeOn A B s f) (ha : a ∈ Icc A B)
    (hb : b ∈ Icc A B) :
    |f b - f a - s*(b-a)| ≤ |b-a|/10^27 := by
  rcases lt_trichotomy a b with hab|rfl|hba
  · exact h.secant_lt ha hb hab
  · simp
  · rw [show f b - f a - s*(b-a) = -(f a - f b - s*(a-b)) by ring,
      abs_neg, abs_sub_comm b a]
    exact h.secant_lt hb ha hba

def clampSite (A B x : ℝ) : ℝ := min (max x A) B

private theorem clamp_mem (hAB : A ≤ B) (x : ℝ) :
    clampSite A B x ∈ Icc A B :=
  ⟨le_min (le_max_right _ _) hAB, min_le_right _ _⟩

private theorem clamp_close : |clampSite A B b - clampSite A B a| ≤ |b-a| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (abs_max_sub_max_le_abs _ _ _) ?_)
  simp

/-- Extend at slope s from either endpoint. -/
def lineExtension (A B s : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  f (clampSite A B z) + s*(z - clampSite A B z)

theorem lineExtension_eq (s : ℝ) (f : ℝ → ℝ) (ha : a ∈ Icc A B) :
    lineExtension A B s f a = f a := by
  simp [lineExtension, clampSite, max_eq_left ha.1, min_eq_left ha.2]

/-- The extension is continuous on the entire line and has the global
secant estimate with the same tolerance as the original derivative. -/
theorem SlopeOn.extend (h : SlopeOn A B s f) (hAB : A ≤ B) :
    Continuous (lineExtension A B s f) ∧
    ∀ a b : ℝ, |lineExtension A B s f b - lineExtension A B s f a - s*(b-a)| ≤
      |b-a|/10^27 := by
  have hc : Continuous (clampSite A B) :=
    (continuous_id.max continuous_const).min continuous_const
  constructor
  · exact (h.cont.comp_continuous hc (clamp_mem hAB)).add
      (continuous_const.mul (continuous_id.sub hc))
  · intro a b
    rw [show lineExtension A B s f b - lineExtension A B s f a - s*(b-a) =
        f (clampSite A B b) - f (clampSite A B a) -
          s*(clampSite A B b - clampSite A B a) by unfold lineExtension; ring]
    exact (h.secant (clamp_mem hAB a) (clamp_mem hAB b)).trans
      (div_le_div_of_nonneg_right clamp_close (by norm_num))


theorem CentredOn.extend (h : CentredOn S M f Y) (sub : S ⊆ Icc A B) (s : ℝ) :
    CentredOn S M (lineExtension A B s f) Y := by
  intro a ha b hb hab
  rw [h _ ha _ hb hab]
  have eq : EqOn (lineExtension A B s f) f (uIcc a b) :=
    fun _ hz => lineExtension_eq s f (uIcc_subset_Icc (sub ha) (sub hb) hz)
  rw [intervalIntegral.integral_congr eq]

theorem CentredOn.extend_inter (h : CentredOn S M f Y) (A B s : ℝ) :
    CentredOn (S ∩ Icc A B) M (lineExtension A B s f) Y := by
  have h' : CentredOn (S ∩ Icc A B) M f Y := fun a ha b hb => h a ha.1 b hb.1
  exact h'.extend inter_subset_right s

theorem histogramFee_extend (M q : ℝ → ℝ) (s price : ℝ)
    (ha : a ∈ Icc A B) (hb : b ∈ Icc A B) :
    histogramFee M (lineExtension A B s q) price a b = histogramFee M q price a b := by
  unfold histogramFee
  refine congrArg (fun z => z + price) (intervalIntegral.integral_congr ?_)
  intro z hz
  dsimp only
  rw [lineExtension_eq s q (uIcc_subset_Icc ha hb hz)]

end OracleCount.GridCone
