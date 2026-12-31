module

public import BrownianRange.Signs
public import BrownianRange.Overlap
public import BrownianRange.Price
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! # The mean of `price`

The larger of the two signs is their sum less the smaller one. So the mean of `price` is at most
(32/7 - π²/12 + 1/2)/H², up to the error of the grid. -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BrownianRange
open Penalised.Local (Path wiener wiener_brownian)
open Penalised.Extreme.Fast.ScanGaussian (advance advance_meas)
open Penalised.Extreme.Fast.ScanUnique (pastPath pastPath_meas pastPath_eq pastPath_future)

variable {D : Finset ℝ} {H T t d L : ℝ} {m n : ℕ}

theorem upE_neg_finite (hd : 0 < d) : ∀ᵐ W : Path ∂wiener, upE d (-W) ≠ ∞ := by
  have hm : MeasurableSet {W | upE d W = ∞} := upE_meas d (measurableSet_singleton _)
  have h := neg_mean (F := {W | upE d W = ∞}.indicator 1) (measurable_one.indicator hm)
    fun p q hpq => by
      have : upE d p = upE d q := by unfold upE; congr 1; funext s; rw [hpq s s.2]
      simp only [indicator, mem_ofPred_eq, this, Pi.one_apply]
  have hm' : MeasurableSet {W : Path | upE d (-W) = ∞} := hm.preimage continuous_neg.measurable
  have h2 := upE_finite hd
  rw [ae_iff] at h2 ⊢
  simp only [ne_eq, not_not] at h2 ⊢
  rw [lintegral_indicator_one hm, h2] at h
  rw [← h, ← lintegral_indicator_one hm']
  rfl

/-- The larger of the two signs. -/
def upper (D : Finset ℝ) (hD : D.Nonempty) (H : ℝ) (z : Path × Path) : ℝ :=
  max (best D hD H z.2 z.1) (best D hD H (-z.2) (-z.1))

theorem upper_meas (D : Finset ℝ) (hD : D.Nonempty) (H : ℝ) : Measurable (upper D hD H) :=
  (best_swap_meas D hD H).max (best_neg_meas D hD H)

theorem best_congr (hD : D.Nonempty) {p p' q q' : Path} (hp : ∀ t : ℝ, 0 ≤ t → p t = p' t)
    (hq : ∀ t : ℝ, 0 ≤ t → q t = q' t) : best D hD H p q = best D hD H p' q' := by
  unfold best; simp only [up_congr hp, up_congr hq]

private theorem neg_two {B : Path → Path → ℝ} (m1 : Measurable fun z : Path × Path => B z.2 z.1)
    (m2 : Measurable fun z : Path × Path => B (-z.2) (-z.1))
    (hc : ∀ p p' q q' : Path, (∀ t : ℝ, 0 ≤ t → p t = p' t) → (∀ t : ℝ, 0 ≤ t → q t = q' t) →
      B p q = B p' q') :
    ∫⁻ z : Path × Path, ENNReal.ofReal (B (-z.2) (-z.1)) ∂wiener.prod wiener =
      ∫⁻ z : Path × Path, ENNReal.ofReal (B z.2 z.1) ∂wiener.prod wiener := by
  have hm := m1.ennreal_ofReal
  rw [lintegral_prod _ m2.ennreal_ofReal.aemeasurable, lintegral_prod _ hm.aemeasurable]
  have h1 (q : Path) : ∫⁻ p, ENNReal.ofReal (B (-p) (-q)) ∂wiener =
      ∫⁻ p, ENNReal.ofReal (B p (-q)) ∂wiener :=
    neg_mean (F := fun p => ENNReal.ofReal (B p (-q)))
      (hm.comp (measurable_const.prodMk measurable_id)) fun p p' h => by
        rw [hc p p' (-q) (-q) h fun _ _ => rfl]
  simp only [h1]
  exact neg_mean (F := fun q => ∫⁻ p, ENNReal.ofReal (B p q) ∂wiener)
    hm.lintegral_prod_right' fun q q' h =>
      lintegral_congr fun p => by rw [hc p p q q' (fun _ _ => rfl) h]

private theorem sum_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (h : ∫⁻ z, ENNReal.ofReal (g z) ∂μ = ∫⁻ z, ENNReal.ofReal (f z) ∂μ) :
    ∫⁻ z, ENNReal.ofReal (max (f z) (g z)) ∂μ + ∫⁻ z, ENNReal.ofReal (min (f z) (g z)) ∂μ =
      ∫⁻ z, ENNReal.ofReal (f z) ∂μ + ∫⁻ z, ENNReal.ofReal (f z) ∂μ := by
  conv_rhs => enter [2]; rw [← h]
  rw [← lintegral_add_left (hf.max hg).ennreal_ofReal,
    ← lintegral_add_left hf.ennreal_ofReal]
  refine lintegral_congr fun z => ?_
  rcases le_total (f z) (g z) with h | h
  · rw [max_eq_right h, min_eq_left h, add_comm]
  · rw [max_eq_left h, min_eq_right h]

/-- The mean of the larger of the two signs. -/
theorem upper_mean (hm : 0 < m) (hmn : 2*m ≤ n) (hH : 0 < H) :
    ∫⁻ z, ENNReal.ofReal (upper (mid m n) (mid_nonempty hmn) H z) ∂wiener.prod wiener ≤
      ENNReal.ofReal ((2*(1/(1-(m:ℝ)/n)^2 + (1+1/(m:ℝ))^3 * (9/7)) - (π^2/12 - 1/2)) / H^2) := by
  have hD := mid_nonempty hmn
  have b1 := (best_swap_meas (mid m n) hD H).ennreal_ofReal
  have b2 := (best_neg_meas (mid m n) hD H).ennreal_ofReal
  have hlow : ENNReal.ofReal ((π^2/12 - 1/2)/H^2) ≤
      ∫⁻ z, ENNReal.ofReal (lower (mid m n) hD H z) ∂wiener.prod wiener := by
    refine le_trans ?_ (both_mean hD (fun d hd => mid_mem hm d hd) hH)
    have e (u v : ℝ) : ENNReal.ofReal (less H u v) = ENNReal.ofReal (1/(4*H^2)) *
        ENNReal.ofReal (min (-Real.log (u*v)) (-Real.log ((1-u)*(1-v)))^2) := by
      rw [← ENNReal.ofReal_mul (by positivity), less]
      congr 1; rw [div_pow]; ring
    simp only [e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (le_of_eq ?_) (mul_le_mul_right overlap_int _)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp; ring
  have hone : ∫⁻ z : Path × Path, ENNReal.ofReal (best (mid m n) hD H z.2 z.1) ∂wiener.prod wiener ≤
      ENNReal.ofReal ((1/(1-(m:ℝ)/n)^2 + (1+1/(m:ℝ))^3 * (9/7)) / H^2) := by
    rw [lintegral_prod _ b1.aemeasurable]
    exact best_mean hm hmn hH
  have hsum : ∫⁻ z, ENNReal.ofReal (upper (mid m n) hD H z) ∂wiener.prod wiener +
      ∫⁻ z, ENNReal.ofReal (lower (mid m n) hD H z) ∂wiener.prod wiener =
      ∫⁻ z : Path × Path, ENNReal.ofReal (best (mid m n) hD H z.2 z.1) ∂wiener.prod wiener +
      ∫⁻ z : Path × Path, ENNReal.ofReal (best (mid m n) hD H z.2 z.1) ∂wiener.prod wiener :=
    sum_two (best_swap_meas (mid m n) hD H) (best_neg_meas (mid m n) hD H)
      (neg_two (best_swap_meas (mid m n) hD H) (best_neg_meas (mid m n) hD H)
        fun _ _ _ _ h1 h2 => best_congr hD h1 h2)
  have h4 : 0 ≤ (π^2/12 - 1/2)/H^2 := div_nonneg (by nlinarith [Real.pi_gt_three]) (by positivity)
  have hr : (0:ℝ) < 1-(m:ℝ)/n := by
    have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [sub_pos, div_lt_one hn0]; exact_mod_cast (by omega : m < n)
  have h5 := (add_le_add_right hlow _).trans (hsum.le.trans (add_le_add hone hone))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at h5
  refine (ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top h5).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_sub _ h4]
  congr 1; ring

private theorem dmax_up {f : ℝ → ℝ} {W : Path} (hf : Continuous f) (hL : 0 ≤ L) (h : upE d W ≠ ∞)
    (he : ∀ s ∈ Icc 0 L, f s = W s) : dmax f d L ≤ up d W := by
  obtain ⟨s, hs, h1⟩ := dmax_attained hf d hL
  rw [h1, he s hs]; exact le_up h hs.1

private theorem dmax_congr {f g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (d : ℝ) (h : ∀ s ∈ Icc 0 L, f s = g s) :
    dmax f d L = dmax g d L := by
  unfold dmax
  congr 1
  refine image_congr fun x hx => ?_
  simp only [h (L*x) ⟨mul_nonneg hL hx.1, mul_le_of_le_one_right hL hx.2⟩]

/-- `half` for a past and a future that need not come from the same path. -/
private def pairHalf (D : Finset ℝ) (hD : D.Nonempty) (H T σ t : ℝ) (z : Path × Path) : ℝ :=
  least D hD (fun d => dmax (look σ t z.1) (d*H) t)
    (fun d => dmax (ahead σ 0 z.2) ((1-d)*H) (T-t)^2)

private theorem pairHalf_meas (hD : D.Nonempty) (H T σ t : ℝ) : Measurable (pairHalf D hD H T σ t) := by
  refine (least_continuous hD (A := fun (z : Path × Path) d => dmax (look σ t z.1) (d*H) t)
    (g := fun z d => dmax (ahead σ 0 z.2) ((1-d)*H) (T-t)^2) (fun d => ?_) fun d => ?_).measurable
  · refine dmax_continuous (F := fun (z : Path × Path) => look σ t z.1) ?_ continuous_const _
    unfold look Function.uncurry; fun_prop
  · refine (dmax_continuous (F := fun (z : Path × Path) => ahead σ 0 z.2) ?_ continuous_const _).pow 2
    unfold ahead Function.uncurry; fun_prop

private theorem half_pair (hD : D.Nonempty) (H σ : ℝ) (ht : 0 ≤ t) (htT : t ≤ T) (W : Path) :
    half D hD H T σ t W = pairHalf D hD H T σ t (pastPath t W, advance t W) := by
  have h1 (d : ℝ) : dmax (look σ t (pastPath t W)) d t = dmax (look σ t W) d t :=
    dmax_congr ht d fun s hs => by
      unfold look
      rw [pastPath_eq W ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩, pastPath_eq W ⟨ht, le_rfl⟩]
  have h2 (d : ℝ) : dmax (ahead σ 0 (advance t W)) d (T-t) = dmax (ahead σ t W) d (T-t) :=
    dmax_congr (sub_nonneg.2 htT) d fun s hs => by simp [ahead, advance, max_eq_left hs.1]
  simp only [half, pairHalf, h1, h2]

private theorem pairHalf_past (hD : D.Nonempty) (H σ : ℝ) (ht : 0 ≤ t) (W q : Path) :
    pairHalf D hD H T σ t (pastPath t W, q) = pairHalf D hD H T σ t (W, q) := by
  have h1 (d : ℝ) : dmax (look σ t (pastPath t W)) d t = dmax (look σ t W) d t :=
    dmax_congr ht d fun s hs => by
      unfold look
      rw [pastPath_eq W ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩, pastPath_eq W ⟨ht, le_rfl⟩]
  simp only [pairHalf, h1]

/-- The past seen backwards from t, as a Brownian motion on [0,∞). -/
private def back (t : ℝ) (s : ℝ≥0) (W : Path) : ℝ := W (t.toNNReal - s : ℝ≥0) - W (max s t.toNNReal : ℝ≥0)

private theorem back_brownian (t : ℝ) : IsBrownianReal (back t) wiener where
  toIsPreBrownianReal := reverse_brownian wiener_brownian.toIsPreBrownianReal t.toNNReal
  cont := Eventually.of_forall fun W => (W.continuous.comp (NNReal.continuous_coe.comp
      (continuous_const.sub continuous_id))).sub (W.continuous.comp (NNReal.continuous_coe.comp
      (continuous_id.max continuous_const)))

private theorem back_eq (ht : 0 ≤ t) (W : Path) {s : ℝ} (hs : s ∈ Icc 0 t) :
    back t s.toNNReal W = W (t-s) - W t := by
  have h1 : s.toNNReal ≤ t.toNNReal := Real.toNNReal_le_toNNReal hs.2
  simp only [back, max_eq_right h1, NNReal.coe_sub h1, Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ ht]

/-- **The mean of `price`** at a fixed time. -/
theorem price_upper (hD : D.Nonempty) (hD1 : ∀ d ∈ D, 0 < d ∧ d < 1) (hH : 0 < H)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    ∫⁻ W, ENNReal.ofReal (price D hD H T t W) ∂wiener ≤
      ∫⁻ z, ENNReal.ofReal (upper D hD H z) ∂wiener.prod wiener := by
  have hL := sub_nonneg.2 htT
  let F : Path × Path → ℝ≥0∞ := fun z => ENNReal.ofReal
    (max (pairHalf D hD H T 1 t z) (pairHalf D hD H T (-1) t z))
  have mF : Measurable F := ((pairHalf_meas hD H T 1 t).max (pairHalf_meas hD H T (-1) t)).ennreal_ofReal
  have hU := (upper_meas D hD H).ennreal_ofReal
  have hU' : Measurable fun p => ∫⁻ q, ENNReal.ofReal (upper D hD H (q,p)) ∂wiener :=
    hU.lintegral_prod_left'
  have mono {A A' B B' : ℝ → ℝ} (h1 : ∀ d ∈ D, 0 ≤ A d ∧ A d ≤ A' d) (h2 : ∀ d ∈ D, 0 ≤ B d ∧ B d ≤ B' d) :
      least D hD A (fun d => B d^2) ≤ least D hD A' fun d => B' d^2 := by
    refine (Finset.le_inf'_iff hD _).2 fun d hd => (Finset.inf'_le _ hd).trans ?_
    exact add_le_add (pow_le_pow_left₀ (h1 d hd).1 (h1 d hd).2 2) (pow_le_pow_left₀ (h2 d hd).1 (h2 d hd).2 2)
  calc ∫⁻ W, ENNReal.ofReal (price D hD H T t W) ∂wiener
      = ∫⁻ W, F (pastPath t W, advance t W) ∂wiener := by
        refine lintegral_congr fun W => ?_
        simp only [price, half_pair hD H _ ht htT]; rfl
    _ = ∫⁻ z, F z ∂((wiener.map (pastPath t)).prod wiener) := by
        rw [← (pastPath_future ht).map_eq,
          lintegral_map mF ((pastPath_meas t).prodMk (advance_meas t))]
    _ = ∫⁻ W, ∫⁻ q, F (pastPath t W, q) ∂wiener ∂wiener := by
        rw [lintegral_prod _ mF.aemeasurable, lintegral_map mF.lintegral_prod_right' (pastPath_meas t)]
    _ = ∫⁻ W, ∫⁻ q, F (W, q) ∂wiener ∂wiener := by simp only [F, pairHalf_past hD H _ ht]
    _ ≤ ∫⁻ W, ∫⁻ q, ENNReal.ofReal (upper D hD H (q, copy (back t) W)) ∂wiener ∂wiener := by
        have fin {G : Path → Prop} (hG : ∀ᵐ p ∂wiener, G p) : ∀ᵐ W ∂wiener, G (copy (back t) W) := by
          have h := Penalised.Local.scaledPath_map (back_brownian t) le_rfl one_pos
          rw [← h] at hG
          exact ae_of_ae_map (Penalised.Local.scaledPath_aemeasurable (back_brownian t) le_rfl one_pos) hG
        have f1 : ∀ᵐ p : Path ∂wiener, ∀ d ∈ D, upE (d*H) p ≠ ∞ ∧ upE (d*H) (-p) ≠ ∞ :=
          (ae_ball_iff D.countable_toSet).2 fun d hd => (upE_finite (mul_pos (hD1 d hd).1 hH)).and
            (upE_neg_finite (mul_pos (hD1 d hd).1 hH))
        have f2 : ∀ᵐ q : Path ∂wiener, ∀ d ∈ D, upE ((1-d)*H) q ≠ ∞ ∧ upE ((1-d)*H) (-q) ≠ ∞ :=
          (ae_ball_iff D.countable_toSet).2 fun d hd =>
            (upE_finite (mul_pos (sub_pos.2 (hD1 d hd).2) hH)).and
              (upE_neg_finite (mul_pos (sub_pos.2 (hD1 d hd).2) hH))
        refine lintegral_mono_ae ?_
        filter_upwards [fin f1, copy_eq' (back_brownian t)] with W hW hcp
        refine lintegral_mono_ae ?_
        filter_upwards [f2, start_zero] with q hq hq0
        refine ENNReal.ofReal_le_ofReal (max_le_max (mono (fun d hd => ⟨?_, ?_⟩) fun d hd => ⟨?_, ?_⟩)
          (mono (fun d hd => ⟨?_, ?_⟩) fun d hd => ⟨?_, ?_⟩))
        · exact dmax_nonneg (by unfold look; fun_prop) (by simp [look]) _ ht
        · refine dmax_up (by unfold look; fun_prop) ht (hW d hd).1 fun s hs => ?_
          rw [hcp s hs.1, back_eq ht W hs, back_eq ht W ⟨le_rfl, ht⟩]; simp [look]
        · exact dmax_nonneg (by unfold ahead; fun_prop) (by simp [ahead]) _ hL
        · refine dmax_up (by unfold ahead; fun_prop) hL (hq d hd).1 fun s hs => ?_
          simp [ahead, hq0]
        · exact dmax_nonneg (by unfold look; fun_prop) (by simp [look]) _ ht
        · refine dmax_up (by unfold look; fun_prop) ht (hW d hd).2 fun s hs => ?_
          rw [neg_apply, hcp s hs.1, back_eq ht W hs, back_eq ht W ⟨le_rfl, ht⟩]
          simp [look]
        · exact dmax_nonneg (by unfold ahead; fun_prop) (by simp [ahead]) _ hL
        · refine dmax_up (by unfold ahead; fun_prop) hL (hq d hd).2 fun s hs => ?_
          simp [ahead, hq0]
    _ = ∫⁻ p, ∫⁻ q, ENNReal.ofReal (upper D hD H (q, p)) ∂wiener ∂wiener :=
        copy_mean (back_brownian t) hU'
    _ = _ := (lintegral_prod_symm' _ hU).symm

end OracleCount.BrownianRange
