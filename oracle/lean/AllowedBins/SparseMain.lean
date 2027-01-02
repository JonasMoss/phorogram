module
public import AllowedBins.Sparse
public import AllowedBins.Example
import Mathlib.Tactic

/-! **Below width log n / n every fixed price fails for least squares**, for balanced trees and
finite menus. The loss of the chosen histogram is larger than every power n^(-δ). -/
open Set MeasureTheory Real Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins
open Penalised CutTree SharpRisk GeneralPilot
open scoped Classical

variable {f : ℝ → ℝ} {n : ℕ}

namespace CutTree

theorem Prunes.trans {s t u : CutTree} (h1 : Prunes s t) (h2 : Prunes t u) : Prunes s u := by
  induction h2 generalizing s with
  | stop u => cases h1; exact .stop u
  | keep p _ _ a b =>
    cases h1 with
    | stop => exact .stop _
    | keep _ c d => exact .keep p (a c) (b d)

theorem Prunes.uses {s t : CutTree} (h : Prunes s t) {S : ℝ × ℝ → Set ℝ} {l r : ℝ}
    (ht : t.Uses S l r) : s.Uses S l r := by
  induction h generalizing l r with
  | stop => trivial
  | keep p _ _ a b => exact ⟨ht.1, a ht.2.1, b ht.2.2⟩

end CutTree

/-- Two ways to charge for bins: the same for every bin, or the sum of H_I (1 - N_I/n), which is
proportional to the heights. -/
inductive Charge | perBin | perHeight

/-- The cost of the bins B. It is multiplied by the price. -/
def Charge.cost : Charge → {n : ℕ} → (Fin n → ℝ) → Bins → ℝ
  | .perBin, _, _, B => B.card
  | .perHeight, _, X, B => weight X B

theorem mass_le_one (X : Fin n → ℝ) (x y : ℝ) : sampleMass X x y ≤ 1 := by
  rw [sampleMass_card]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)

theorem height_nonneg {B : Bins} (hB : FreePartition B) (X : Fin n → ℝ) {e : ℝ × ℝ} (he : e ∈ B) :
    0 ≤ sampleHeight X e.1 e.2 :=
  div_nonneg (mass_nonneg X _ _) (sub_pos.2 (hB.proper e he).2.1).le

theorem Charge.nonneg (c : Charge) (X : Fin n → ℝ) {B : Bins} (hB : FreePartition B) :
    0 ≤ c.cost X B := by
  cases c with
  | perBin => exact Nat.cast_nonneg _
  | perHeight =>
    refine Finset.sum_nonneg fun e he => ?_
    exact mul_nonneg (height_nonneg hB X he) (sub_nonneg.2 (mass_le_one X _ _))

theorem Charge.le (c : Charge) (X : Fin n → ℝ) {B : Bins} (hB : FreePartition B) :
    c.cost X B ≤ 1*∑ e ∈ B, (1+sampleHeight X e.1 e.2) := by
  rw [one_mul]
  cases c with
  | perBin =>
    change (B.card:ℝ) ≤ _
    rw [← mul_one (B.card:ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun e he => by linarith [height_nonneg hB X he]
  | perHeight =>
    refine Finset.sum_le_sum fun e he => ?_
    nlinarith [height_nonneg hB X he, mass_nonneg X e.1 e.2]

/-- B is a nearly best tree with offered cuts, or a nearly best pruning of a fully grown tree. -/
def Chosen (c : Charge) (price w : ℝ) (X : Fin n → ℝ) (S : ℝ × ℝ → Set ℝ) (B : Bins) : Prop :=
  NearBest .squares price (c.cost X) X (treeMenu S w) B ∨
    ∃ t, Grown S w t ∧ NearBest .squares price (c.cost X) X (prunings t) B

/-- **Least squares needs a least width of order log n / n.** Let f be in H¹ and bounded away from
zero, let w_n = o(log n / n), and fix any price and any δ > 0. Every bin is offered at least one cut,
and all offered cuts leave the share η on both sides. For all large n, with probability at least
1 - 1/n, the loss is at least n^(-δ) for all offers, all fully grown trees and all nearly best
choices at once. -/
theorem sparse_fails (hf : H1Density f) {m : ℝ} (hm : 0 < m) (hfm : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x)
    {η price δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/2) (c : Charge) (hp : 0 ≤ price) (hδ : 0 < δ)
    {w : ℕ → ℝ} (hw : Tendsto (fun n : ℕ => n*w n/log n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      1-1/n ≤ (sampleLaw f n).real E ∧ ∀ X ∈ E, ∀ S : ℝ × ℝ → Set ℝ,
        (∀ e, (S e).Nonempty ∧ S e ⊆ Icc η (1-η)) → ∀ B, Chosen c price (w n) X S B →
          (n:ℝ)^(-δ) ≤ histLoss f X B := by
  have := hf.prob
  have hev : ∀ᶠ n : ℕ in atTop, w n ≤ 1 := by
    have h1 := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).eventually_le_const (zero_lt_one (α := ℝ))
    filter_upwards [hw.eventually_le_const one_pos, h1, eventually_gt_atTop 1] with n h2 h3 hn
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hl : 0 < log (n:ℝ) := log_pos (by exact_mod_cast hn)
    simp only [Function.comp_apply, id] at h3
    rw [div_le_one hl] at h2
    rw [div_le_one hn'] at h3
    exact le_of_mul_le_mul_left (by linarith) hn'
  filter_upwards [sparse_event hf hm hfm hη hη1 zero_le_one hp
    (show 0 < min (δ/3) (1/8) by positivity) (min_le_right _ _) hw, hev, eventually_ge_atTop 1]
    with n ⟨E, hE, hEp, h⟩ hw1 hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have : IsProbabilityMeasure (sampleLaw f n) := by unfold sampleLaw; infer_instance
  refine ⟨Eᶜ, hE.compl, ?_, fun X hX S hS B hB => ?_⟩
  · rw [probReal_compl_eq_one_sub hE]; linarith
  have hend : (n:ℝ)^(-δ) ≤ (n:ℝ)^(-(3*min (δ/3) (1/8))) :=
    rpow_le_rpow_of_exponent_le hn1 (by linarith [min_le_left (δ/3) (1/8)])
  refine hend.trans ?_
  set v := floorAt w n with hv
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) (le_max_right (w n) (1/(n:ℝ)))
  have hv1 : v ≤ 1 := max_le hw1 ((div_le_one hn').2 hn1)
  have hwv : w n ≤ v := le_max_left _ _
  have hηv : η*(v/η) = v := mul_div_cancel₀ _ hη.ne'
  have hall (t : CutTree) (ht : t.Balanced η) :
      FreePartition (t.bins 0 1) ∧ 0 ≤ c.cost X (t.bins 0 1) :=
    ⟨bins_free hη ht, c.nonneg X (bins_free hη ht)⟩
  rcases hB with hB | ⟨t, ht, hB⟩
  · obtain ⟨t, h1, h2⟩ := exists_even hη hη1 hS (τ := v/η) (by positivity) zero_lt_one
      (by rw [hηv, sub_zero]; exact hv1)
    rw [hηv] at h2
    have hb := h1.balanced fun e => (hS e).2
    refine h X hX (c.cost X) (treeMenu S (w n)) t B hb h2 ⟨?_, fun s hs => ⟨⟨s, hs.uses h1, fun e he => ?_, rfl⟩,
      c.le X (hall s (hs.balanced hb)).1⟩⟩ hB
    · rintro _ ⟨s, k1, -, rfl⟩
      exact hall s (k1.balanced fun e => (hS e).2)
    · obtain ⟨g, hg, k1, k2⟩ := hs.covers hη hb zero_lt_one e he
      linarith [(h2 g hg).1]
  · have hb := ht.1.balanced fun e => (hS e).2
    obtain ⟨s, h1, h2⟩ := exists_trim (τ := v/η) hη hb zero_lt_one
      (by rw [hηv, sub_zero]; exact hv1) fun e he => by
        by_contra! hlt
        obtain ⟨p, hp⟩ := (hS e).1
        have hp' := (hS e).2 hp
        have h0 : 0 < e.2-e.1 := lt_trans (by positivity) hlt
        have h3 : w n ≤ η*(e.2-e.1) := by
          rw [div_lt_iff₀ hη] at hlt; linarith
        exact ht.2.2 e he p hp ⟨h3.trans (mul_le_mul_of_nonneg_right hp'.1 h0.le),
          h3.trans (mul_le_mul_of_nonneg_right (by linarith [hp'.2]) h0.le)⟩
    rw [hηv] at h2
    refine h X hX (c.cost X) (prunings t) s B (h1.balanced hb) h2 ⟨?_, fun q hq =>
      ⟨⟨q, hq.trans h1, rfl⟩, c.le X (hall q ((hq.trans h1).balanced hb)).1⟩⟩ hB
    rintro _ ⟨q, hq, rfl⟩
    exact hall q (hq.balanced hb)

/-- **The mean loss is larger than every power n^(-δ).** The integral is a lower integral, so
nothing is asked of the measurability of the rule. -/
theorem sparse_mean (hf : H1Density f) {m : ℝ} (hm : 0 < m) (hfm : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x)
    {η price δ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/2) (c : Charge) (hp : 0 ≤ price) (hδ : 0 < δ)
    {w : ℕ → ℝ} (hw : Tendsto (fun n : ℕ => n*w n/log n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ (S : (Fin n → ℝ) → ℝ × ℝ → Set ℝ) (fit : (Fin n → ℝ) → Bins),
      (∀ X e, (S X e).Nonempty ∧ S X e ⊆ Icc η (1-η)) →
      (∀ X, Chosen c price (w n) X (S X) (fit X)) →
      ENNReal.ofReal ((n:ℝ)^(-δ)) ≤ ∫⁻ X, ENNReal.ofReal (histLoss f X (fit X)) ∂sampleLaw f n := by
  have := hf.prob
  filter_upwards [sparse_fails hf hm hfm hη hη1 c hp (half_pos hδ) hw,
    ((tendsto_rpow_atTop (half_pos hδ)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2,
    eventually_ge_atTop 2] with n ⟨E, hE, hEp, h⟩ h2 hn S fit hS hfit
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have : IsProbabilityMeasure (sampleLaw f n) := by unfold sampleLaw; infer_instance
  simp only [Function.comp_apply] at h2
  have h3 : (1:ℝ)/2 ≤ (sampleLaw f n).real E := by
    refine le_trans ?_ hEp
    have : (1:ℝ)/n ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hn2
    linarith
  calc ENNReal.ofReal ((n:ℝ)^(-δ)) ≤ ENNReal.ofReal ((n:ℝ)^(-(δ/2))*(sampleLaw f n).real E) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h4 : (n:ℝ)^(-δ)*(n:ℝ)^(δ/2) = (n:ℝ)^(-(δ/2)) := by rw [← rpow_add hn']; congr 1; ring
        have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (n:ℝ)^(-δ) by positivity)
        have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (n:ℝ)^(-(δ/2)) by positivity)
        linarith
    _ = ENNReal.ofReal ((n:ℝ)^(-(δ/2)))*sampleLaw f n E := by
        rw [ENNReal.ofReal_mul (by positivity), ofReal_measureReal]
    _ = ∫⁻ X in E, ENNReal.ofReal ((n:ℝ)^(-(δ/2))) ∂sampleLaw f n := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ X in E, ENNReal.ofReal (histLoss f X (fit X)) ∂sampleLaw f n :=
        setLIntegral_mono' hE fun X hX => ENNReal.ofReal_le_ofReal (h X hX (S X) (hS X) _ (hfit X))
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **The example.** For the density 1/2 + x, halving, bins of width at least 1/n and any price,
the best tree and the best pruning have mean loss at least n^(-δ) for every δ > 0. -/
theorem halving_fails {price δ : ℝ} (c : Charge) (hp : 0 ≤ price) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ fit : (Fin n → ℝ) → Bins,
      (∀ X, Chosen c price (1/n) X (fun _ => {1/2}) (fit X)) →
      ENNReal.ofReal ((n:ℝ)^(-δ)) ≤
        ∫⁻ X, ENNReal.ofReal (histLoss density X (fit X)) ∂sampleLaw density n := by
  have hw : Tendsto (fun n : ℕ => (n:ℝ)*(1/n)/log n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (log (n:ℝ))⁻¹) atTop (𝓝 0) := by
      simpa [Pi.inv_def] using log_top.inv_tendsto_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [mul_one_div_cancel hn', one_div]
  filter_upwards [sparse_mean density_h1 (m := 1/2) (by norm_num)
    (fun x hx => by unfold density; linarith [hx.1]) (η := 1/2) (by norm_num) le_rfl c hp hδ hw]
    with n h fit hfit
  exact h (fun _ _ => {1/2}) fit (fun _ _ => ⟨singleton_nonempty _, by norm_num⟩) hfit

end OracleCount.AllowedBins
