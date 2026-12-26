module
public import Penalised.ErrorScore
import Mathlib.Tactic

/-! Data-only near-maximisation on the complete blocks of a positive patch. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {f : ℝ → ℝ} {a b c p ε η : ℝ} {w : ℕ → ℝ} {δ : ℕ → ℕ → ℝ}

def patchGrid (a b w : ℝ) (J : ℕ) (i : Fin (gridCount a b w J)) :=
  gridStart a w J i.val

def ScoreRiskOK {n k : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) (x : Fin k → ℝ)
    (w p : ℝ) (J : ℕ) (d L ε : ℝ) : Prop :=
  (∃ l, BlockMax X x w p J d l) ∧
  ∀ l, BlockMax X x w p J d l →
    |(n:ℝ)^(2/3:ℝ)*blockISE f X x w l - L| ≤ ε

theorem grid_risk_limit (hf : H1Density f) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hpos : ∀ y ∈ Icc a b, 0 < f y) (hc : 0<c) (hp : 0≤p)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c))
    (hd : ∀ d : ℝ, 0 < d → ∀ᶠ J in atTop, ∀ᶠ n in atTop, 0 < δ J n ∧ w n * δ J n ≤ d)
    (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ n : ℕ in atTop, (iidLaw (densLaw f) n).real
      {X | ¬ScoreRiskOK f X (patchGrid a b (w n) J) (w n) p J (δ J n)
        (patchLoss f a b c p/c) ε} ≤ η := by
  have hcont : ContinuousOn f (Icc a b) := hf.ac.continuousOn.mono (by
    rw [uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb)
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hcont
  obtain ⟨d,hd',h⟩ := block_risk_limit hf ha hb hc hp (hpos y hy) hw he hη
  filter_upwards [h,hd d hd',eventually_gt_atTop 0] with J hJ hδ hj
  let x := fun n => patchGrid a b (w n) J
  have hx : CoversPatch a b w J x := grid_cover hab hc hj hw
  have hx' : PositiveCover f a b (f y) w J x := by
    refine ⟨hx,?_⟩
    filter_upwards [hx.1,width_window hc zero_lt_one hw] with n hg hn i
    have := hn.2.1
    exact hm ⟨hg.1 i,(le_add_of_nonneg_right (by positivity : 0 ≤ w n*J)).trans (hg.2.1 i)⟩
  filter_upwards [hJ hx',hδ,hx.1,width_window hc zero_lt_one hw] with n hn hd₀ hg hw₀
  have := hf.prob
  have : IsProbabilityMeasure (iidLaw (densLaw f) n) := by unfold iidLaw; infer_instance
  refine le_trans (measureReal_mono ?_) hn
  intro X hbad hok
  apply hbad
  have hiff := fun (l : Fin (gridCount a b (w n) J) → List Bin) =>
    blockMax_iff (X := X) (x := x n) (l := l) (p := p) (d := δ J n) (J := J)
      hf hw₀.2.1 (fun i => ha.trans (hg.1 i)) (fun i => (hg.2.1 i).trans hb)
  obtain ⟨l,hl⟩ := blockNear_exists (f := f) (x := x n) (J := J) X p hw₀.2.1
    (mul_pos hw₀.2.1 hd₀.1)
  refine ⟨⟨l,(hiff l).mpr hl⟩,fun m hmax => ?_⟩
  have hnear := (hiff m).mp hmax
  exact hok m ⟨hnear.1,hnear.2.trans (by gcongr; exact hd₀.2)⟩

theorem positive_grid_risk (hf : H1Density f) (hpos : ∀ y ∈ Icc (0:ℝ) 1, 0 < f y)
    (hc : 0<c) (hp : 0≤p)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c))
    {D : ℝ} (hD : 0 < D) (he : 0 < ε) (hη : 0 < η) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ n : ℕ in atTop, (iidLaw (densLaw f) n).real
      {X | ¬ScoreRiskOK f X (fullGrid (w n) J) (w n) p J D (miseConstant f c p) ε} ≤ η := by
  refine grid_risk_limit (δ := fun _ _ => D) hf le_rfl zero_le_one le_rfl hpos hc hp hw ?_ he hη
  intro d hd
  filter_upwards with J
  filter_upwards [width_window hc (div_pos hd hD) hw] with n hn
  exact ⟨hD,(le_div_iff₀ hD).mp hn.2.2.1⟩

end OracleCount.Penalised.Local
