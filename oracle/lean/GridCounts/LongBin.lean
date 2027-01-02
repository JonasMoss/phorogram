module
public import GridCounts.LongTests
import Mathlib.Tactic

/-! # Long bins meeting the interior of a steep interval

For oracle/notes/ratio-one-general.md, §2. One accuracy event suffices
for every steep interval, every fit and every tie. The target may be
chosen after observing the sample.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- The union over all steep intervals trimmed at both ends. -/
def SteepCore (f : ℝ → ℝ) (δ ζ : ℝ) : Set ℝ :=
  {t | ∃ A B, 0 ≤ A ∧ B ≤ 1 ∧ SteepOn A B δ f ∧ t ∈ Icc (A+ζ) (B-ζ)}

/-- Only the derivative of the error needs to be small away from the ends. -/
structure LongPilot (f q : ℝ → ℝ) (M ρ : ℝ) : Prop where
  globalBound : BoundedSlope 0 1 M (q-f)
  interior : BoundedSlope ρ (1-ρ) ρ (q-f)

theorem LongPilot.oracle {M ρ : ℝ} (f : ℝ → ℝ) (hM : 0 ≤ M) (hρ : 0 ≤ ρ) :
    LongPilot f f M ρ := by
  constructor
  · rw [sub_self]
    exact ⟨hM,continuousOn_const,differentiableOn_const _,fun _ _ => by simpa using hM⟩
  · rw [sub_self]
    exact ⟨hρ,continuousOn_const,differentiableOn_const _,fun _ _ => by simpa using hρ⟩

def NoLongBins (a h w δ ζ M ρ : ℝ) (F f : ℝ → ℝ) : Prop :=
  ∀ {q : ℝ → ℝ} {x : ℕ → ℝ} {j : ℕ}, LongPilot f q M ρ →
    BestPath (latticeSites a h) (histogramFee F q 0) x j →
    x '' Iic j ⊆ Icc 0 1 → ∀ i < j,
    (Icc (x i) (x (i+1)) ∩ SteepCore f δ ζ).Nonempty → x (i+1)-x i < 4*w

theorem long_bin_bound {M δ ζ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hζ : 0 < ζ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ζ/2 ∧ ρ ≤ δ/16 ∧
      ∀ {a h w : ℝ} {F f : ℝ → ℝ}, 0 < h → h ≤ w → w ≤ ρ →
        ContinuousOn f (Icc 0 1) → LongAccuracy a h w (δ/16*w) F f →
        NoLongBins a h w δ ζ M ρ F f := by
  let d := ζ/16
  have hd : 0 < d := by unfold d; positivity
  let ρ := min (1/2) (min d (min (δ/16) (min (d^2) (δ*d^2/(32*(4*M+2))))))
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ' : ρ ≤ 1/2 := min_le_left _ _
  have h₁ : ρ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : ρ ≤ δ/16 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : ρ ≤ min (d^2) (δ*d^2/(32*(4*M+2))) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have htrim : ρ ≤ ζ/2 := h₁.trans (by unfold d; linarith)
  refine ⟨ρ,hρ,htrim,h₂,?_⟩
  intro a h w F f hh hw hwρ hf hnoise q x j hq hx hsub i hi ht
  obtain ⟨t,ht,A,B,ha,hb,hs,ht'⟩ := ht
  have hu := (hsub (mem_image_of_mem x (show i ∈ Iic j from hi.le))).1
  have hv := (hsub (mem_image_of_mem x (show i+1 ∈ Iic j from hi))).2
  have test := hx.long_tests hi hu hv hf hq.globalBound.cont (hh.trans_le hw) hnoise
  by_cases hinside : A+ζ/2 ≤ x i ∧ x (i+1) ≤ B-ζ/2
  · obtain ⟨hl,hr⟩ := hinside
    exact test.inside hs hq.interior hh hw hδ h₂ (by linarith) (by linarith)
      (by linarith) (by linarith)
  have hover := long_grid_overlap hζ.le ht' ht hinside
  have hc := test.crossing hs hf hq.globalBound hq.interior hh hw (hwρ.trans h₁)
    hδ hρ.le hρ' hu hv (by unfold d; linarith)
  have hsmall := (le_div_iff₀ (by positivity : 0 < 32*(4*M+2))).mp (h₃.trans (min_le_right _ _))
  have hwidth := mul_le_mul_of_nonneg_left (hwρ.trans (h₃.trans (min_le_left _ _))) hδ.le
  exfalso
  linarith only [hc,hsmall,hwidth,mul_pos hδ (pow_pos hd 2)]

end OracleCount.GridCone
