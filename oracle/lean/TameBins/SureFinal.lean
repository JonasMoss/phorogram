module

public import TameBins.SureMain
public import TameBins.CriticalMain
import Mathlib.Tactic

/-!
# The contents law and the formula along almost every sequence, for an index between 1 and 3/2

`sure_low`: the contents law with failure probabilities that have a finite sum. `low_ae`: along almost
every sequence of observations the numbers of bins follow the formula. `tame_low_ae`: the same for
tame densities.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open TameBins.Profile TameBins.Profile.Tails TameBins.Sparse.Ends TameBins.Total


variable {ρ : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {q π : ℕ → ℝ}

/-- **The limit is known from the convergence in probability.** -/
theorem surely_center (hf : Density f) (hq : Summable q) (hπ : Summable π)
    (h : ∀ ε : ℝ, 0 < ε → Surely f D fun _ c => ∑' k, |share c (k + 1) - q k| ≤ ε)
    (h' : ∀ ε : ℝ, 0 < ε → Likely f D fun _ c => ∑' k, |share c (k + 1) - π k| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) : Surely f D fun _ c => ∑' k, |share c (k + 1) - π k| ≤ ε := by
  have hε3 : 0 < ε / 3 := by positivity
  have s (c : List ℕ) {a : ℕ → ℝ} (ha : Summable a) : Summable fun k => |share c (k + 1) - a k| :=
    ((Total.summable_share c).sub ha).abs
  have s' : Summable fun k => |q k - π k| := (hq.sub hπ).abs
  obtain ⟨n, hn⟩ := ((likely_of hf (h _ hε3).likely (h' _ hε3) (R := fun _ _ =>
    ∑' k, |q k - π k| ≤ 2 * (ε / 3)) (.of_forall fun n c h1 h2 => by
      have h3 : ∑' k, |q k - π k| ≤ ∑' k, (|share c (k + 1) - q k| + |share c (k + 1) - π k|) :=
        s'.tsum_le_tsum (fun k => by
          rw [abs_sub_comm (share c (k + 1)) (q k)]; exact abs_sub_le _ _ _) ((s c hq).add (s c hπ))
      rw [(s c hq).tsum_add (s c hπ)] at h3
      linarith)).eventually_lt_const one_pos).exists
  have := hf.prob_samples n
  have hc : ∑' k, |q k - π k| ≤ 2 * (ε / 3) := by
    by_contra hc
    have h1 : {X : Fin n → ℝ | ¬((best f D X).Nonempty ∧ ∀ c ∈ best f D X,
        ∑' k, |q k - π k| ≤ 2 * (ε / 3))} = univ :=
      eq_univ_of_forall fun X ⟨⟨c, hc1⟩, h2⟩ => hc (h2 c hc1)
    rw [h1, probReal_univ] at hn
    exact lt_irrefl _ hn
  refine (h _ hε3).mono hf (.of_forall fun n X hX => ⟨hX.1, fun c hc1 => ?_⟩)
  have h3 : ∑' k, |share c (k + 1) - π k| ≤ ∑' k, (|share c (k + 1) - q k| + |q k - π k|) :=
    (s c hπ).tsum_le_tsum (fun k => abs_sub_le _ _ _) ((s c hq).add s')
  rw [(s c hq).tsum_add s'] at h3
  linarith [hX.2 c hc1]

/-- **The contents law with a finite sum of the failure probabilities, for index in `(1, 3/2)`.** -/
theorem sure_low : SureContentsOn (Ioo 1 (3 / 2)) := by
  obtain ⟨π, h1, h2, h3, h4, h5⟩ := contents_law
  obtain ⟨ρ, hρ⟩ := profile_goal
  refine ⟨π, h1, h2, h3, h4, fun f D hf hl hD hs hi ε hε => ?_⟩
  obtain ⟨H, hH, hne, A, hA⟩ := exists_level hf hl hD hi.1 hi.2
  refine surely_center hf.density (low_scaled hρ hf hl hD hi.1 hi.2 hH hne hA).sum.summable
    (h1 _ hi.1.le).2.summable (fun ε hε => ?_) (h5 f D hf hl hD hs) hε
  exact (low_sure hρ hf hl hD hi.1 hi.2 hH hne hA (fun _ => rfl) hε).mono hf.density
    (.of_forall fun n X hX => ⟨hX.1, fun c hc => (hX.2 c hc).2⟩)

/-- The distance between the numbers of bins and the formula. -/
def gapTo (ρ : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (n : ℕ) (c : List ℕ) : ℝ :=
  |(c.length : ℝ) / mean ρ f n 0 - 1| +
    (∑' k, |(c.count (k + 1) : ℝ) - mean ρ f n (k + 1)|) / mean ρ f n 0

/-- **Along almost every sequence** the numbers of bins of all best histograms follow the formula. -/
theorem SureHolds.ae (hf : Density f) (h : SureHolds ρ f D) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => law f, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (best f D fun i : Fin n => ω i).Nonempty ∧
        ∀ c ∈ best f D fun i : Fin n => ω i, gapTo ρ f n c ≤ ε :=
  ae_tendsto hf fun ε hε => (h.2 _ (half_pos hε)).mono hf (.of_forall fun n X hX =>
    ⟨hX.1, fun c hc => by
      have := hX.2 c hc
      unfold gapTo; linarith [this.1, this.2]⟩)

theorem low_ae (hρ : IsProfile ρ) (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D)
    (h1 : 1 < index f) (h2 : index f < 3 / 2) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => law f, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (best f D fun i : Fin n => ω i).Nonempty ∧
        ∀ c ∈ best f D fun i : Fin n => ω i, gapTo ρ f n c ≤ ε :=
  (sure_holds hρ hf hl hD h1 h2).ae hf.density

/-- **The same for tame densities.** -/
theorem tame_low_ae.{u, v} (hρ : IsProfile ρ) (L : FirstOrder.Language.{u, v}) [L.Structure ℝ]
    (hL : OMinimal L) (he : DefinableFun L Real.exp) (hd : DefinableFun L f) (hf : Density f)
    (hD : IsDomain f D) (h1 : 1 < index f) (h2 : index f < 3 / 2) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℕ => law f, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (best f D fun i : Fin n => ω i).Nonempty ∧
        ∀ c ∈ best f D fun i : Fin n => ω i, gapTo ρ f n c ≤ ε :=
  low_ae hρ (tame_shape L hL f hd hf) (tame_logShape L hL he f hd hf) hD h1 h2

end TameBins.Sure
