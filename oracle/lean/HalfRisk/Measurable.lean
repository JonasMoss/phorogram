module

public import HalfRisk.Extend

/-! # Measurable fits in [0,∞), and the oracle loss is integrable

Rounding every knot down to a multiple of 1/(m+1) keeps the knot 0, keeps the bin of each
observation for large m, and changes the loss arbitrarily little. So countably many fits suffice.
From these a near fit can be chosen measurably, and the oracle loss is a limit of its losses. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.HalfRisk
open LineRisk SharpRisk
variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins}

/-! ### Rational knots -/

/-- The largest multiple of 1/(m+1) that is at most t. -/
def down (m : ℕ) (t : ℝ) : ℚ := (⌊((m:ℝ)+1)*t⌋ : ℚ)/((m:ℚ)+1)

theorem down_cast (m : ℕ) (t : ℝ) : (down m t : ℝ) = (⌊((m:ℝ)+1)*t⌋ : ℝ)/((m:ℝ)+1) := by
  rw [down]; push_cast; rfl

theorem down_le (m : ℕ) (t : ℝ) : (down m t : ℝ) ≤ t := by
  rw [down_cast, div_le_iff₀ (by positivity), mul_comm t]; exact Int.floor_le _

theorem down_nonneg (m : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ (down m t : ℝ) := by
  rw [down_cast]
  have : (0:ℝ) ≤ ⌊((m:ℝ)+1)*t⌋ := by exact_mod_cast Int.floor_nonneg.mpr (by positivity)
  positivity

theorem down_mono (m : ℕ) {s t : ℝ} (hst : s ≤ t) : (down m s : ℝ) ≤ down m t := by
  rw [down_cast, down_cast]; gcongr

theorem down_tendsto (t : ℝ) : Tendsto (fun m => (down m t : ℝ)) atTop (𝓝 t) := by
  have h0 : Tendsto (fun m : ℕ => t - 1 / ((m : ℝ) + 1)) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun m => ?_)
    fun m => down_le m t
  have hm : (0:ℝ) < (m:ℝ)+1 := by positivity
  have h1 := (Int.lt_floor_add_one (((m:ℝ)+1)*t)).le
  simp only
  rw [down_cast, sub_le_iff_le_add, ← add_div, le_div_iff₀ hm]
  linarith

/-- For large m every observation keeps its bin. -/
theorem down_mem (x l r : ℝ) :
    ∀ᶠ m in atTop, (x ∈ Ico (down m l : ℝ) (down m r) ↔ x ∈ Ico l r) := by
  have h1 (y : ℝ) : ∀ᶠ m in atTop, (x < (down m y : ℝ) ↔ x < y) := by
    by_cases h : x < y
    · filter_upwards [(down_tendsto y).eventually_const_lt h] with m hm
      exact ⟨fun _ => h, fun _ => hm⟩
    · exact Eventually.of_forall fun m =>
        ⟨fun h2 => h2.trans_le (down_le m y), fun h2 => absurd h2 h⟩
  filter_upwards [h1 l, h1 r] with m hl hr
  rw [mem_Ico, mem_Ico, hr, ← not_lt, hl, not_lt]

/-- Rational knots suffice, also in [0,∞). -/
theorem HalfFit.exists_rational (h : HalfFit X B) (hf : Integrable f)
    (hf2 : Integrable fun x => f x ^ 2) {ε : ℝ} (hε : 0 < ε) : ∃ R : Finset (ℚ × ℚ),
      HalfFit X (ratBins R) ∧ lineLoss f X (ratBins R) < lineLoss f X B + ε := by
  classical
  have h1 : ∀ᶠ m in atTop, ∀ e ∈ B, ∀ i,
      (X i ∈ Ico (down m e.1 : ℝ) (down m e.2) ↔ X i ∈ Ico e.1 e.2) :=
    (Finset.eventually_all B).mpr fun e _ => eventually_all.mpr fun i => down_mem _ _ _
  have h2 : ∀ᶠ m in atTop, ∀ e ∈ B, (down m e.1 : ℝ) < down m e.2 :=
    (Finset.eventually_all B).mpr fun e he =>
      (down_tendsto e.1).eventually_lt (down_tendsto e.2) (h.1.proper e he)
  have hval : Tendsto (fun m => ∑ e ∈ B, binValue f X (down m e.1) (down m e.2)) atTop
      (𝓝 (∑ e ∈ B, binValue f X e.1 e.2)) := by
    refine tendsto_finsetSum B fun e he => ?_
    have hp := h.1.proper e he
    have hc0 := intervalIntegral.continuous_primitive
      (fun a b => hf.intervalIntegrable (a := a) (b := b)) 0
    have h2 := ((hc0.tendsto e.2).comp (down_tendsto e.2)).sub
      ((hc0.tendsto e.1).comp (down_tendsto e.1))
    have h3 := ((h2.const_mul (2 * sampleMass X e.1 e.2)).const_sub
      (sampleMass X e.1 e.2 ^ 2)).div ((down_tendsto e.2).sub (down_tendsto e.1))
        (sub_pos.mpr hp).ne'
    have hint (l r : ℝ) (hlr : l ≤ r) : ∫ t in Ico l r, f t =
        (∫ t in (0:ℝ)..r, f t) - ∫ t in (0:ℝ)..l, f t := by
      rw [intervalIntegral.integral_interval_sub_left hf.intervalIntegrable
        hf.intervalIntegrable, setIntegral_Ico_eq hlr]
    rw [binValue, hint _ _ hp.le]
    refine h3.congr' ?_
    filter_upwards [h1] with m hm
    have hmass : sampleMass X (down m e.1) (down m e.2) = sampleMass X e.1 e.2 := by
      rw [sampleMass_card, sampleMass_card]
      congr 2
      exact congrArg Finset.card (Finset.filter_congr fun i _ => hm e he i)
    rw [binValue, hmass, hint _ _ (down_mono m hp.le)]
    rfl
  obtain ⟨m, hm1, hm2, hm3⟩ := (h1.and (h2.and (hval.eventually_lt_const
    (show _ < (∑ e ∈ B, binValue f X e.1 e.2) + ε by linarith)))).exists
  have hbins : ratBins (B.image fun e => (down m e.1, down m e.2)) =
      B.image fun e => ((down m e.1 : ℝ), (down m e.2 : ℝ)) := by
    unfold ratBins; rw [Finset.image_image]; rfl
  have hfit : HalfFit X (ratBins (B.image fun e => (down m e.1, down m e.2))) := by
    rw [hbins]
    refine ⟨⟨fun e he => ?_, fun e he g hg => ?_, fun i => ?_⟩, fun e he => ?_⟩
    · obtain ⟨e, he', rfl⟩ := Finset.mem_image.mp he
      exact hm2 e he'
    · obtain ⟨e, he', rfl⟩ := Finset.mem_image.mp he
      obtain ⟨g, hg', rfl⟩ := Finset.mem_image.mp hg
      rcases h.1.sep e he' g hg' with h2 | h2 | h2
      · exact Or.inl (by rw [h2])
      · exact Or.inr (Or.inl (down_mono m h2))
      · exact Or.inr (Or.inr (down_mono m h2))
    · obtain ⟨e, he, hk⟩ := h.1.covers i
      exact ⟨_, Finset.mem_image_of_mem _ he, (hm1 e he i).mpr hk⟩
    · obtain ⟨e, he', rfl⟩ := Finset.mem_image.mp he
      exact down_nonneg m (h.2 e he')
  have hinj : InjOn (fun e : ℝ × ℝ => ((down m e.1 : ℝ), (down m e.2 : ℝ))) B := by
    intro e he g hg heg
    have e1 : (down m e.1 : ℝ) = down m g.1 := congrArg Prod.fst heg
    rcases h.1.sep e he g hg with h' | h' | h'
    · exact h'
    · exact absurd e1 ((hm2 e he).trans_le (down_mono m h')).ne
    · exact absurd e1 ((hm2 g hg).trans_le (down_mono m h')).ne'
  refine ⟨_, hfit, ?_⟩
  rw [hfit.1.loss_eq hf hf2, h.1.loss_eq hf hf2, hbins, Finset.sum_image hinj]
  linarith

/-! ### A measurable near fit -/

theorem exists_halfFit (hX : ∀ i, 0 ≤ X i) : ∃ B, HalfFit X B := by
  have hS : 0 ≤ ∑ k, |X k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  refine ⟨{(0, ∑ k, |X k| + 1)}, ⟨fun e he => ?_, fun e he g hg => Or.inl ?_, fun k =>
    ⟨_, Finset.mem_singleton_self _, hX k, ?_⟩⟩, fun e he => ?_⟩
  · rw [Finset.mem_singleton.mp he]; simp only; linarith
  · rw [Finset.mem_singleton.mp he, Finset.mem_singleton.mp hg]
  · have := Finset.single_le_sum (f := fun k => |X k|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ k)
    simp only at this ⊢
    linarith [le_abs_self (X k)]
  · rw [Finset.mem_singleton.mp he]

/-- **Measurable near fits in [0,∞).** For a target g that depends measurably on the sample there is
a rule B, a function of the sample only. On nonnegative samples it is within τ of the best fit in
[0,∞), and its loss for any fixed square integrable f is measurable. -/
theorem exists_measurable_half {g : (Fin n → ℝ) → ℝ → ℝ} (hf : ∀ X, Integrable (g X))
    (hf2 : ∀ X, Integrable fun x => g X x ^ 2) (h1 : Measurable fun X => ∫ x, g X x ^ 2)
    (h2 : ∀ l r, Measurable fun X => ∫ x in Ico l r, g X x) {τ : ℝ} (hτ : 0 < τ) :
    ∃ B : (Fin n → ℝ) → Bins, (∀ X, ∀ e ∈ B X, 0 ≤ e.1) ∧
      (∀ X, (∀ i, 0 ≤ X i) → HalfFit X (B X) ∧
        ∀ C, HalfFit X C → lineLoss (g X) X (B X) ≤ lineLoss (g X) X C + τ) ∧
      ∀ f : ℝ → ℝ, Integrable f → (Integrable fun x => f x ^ 2) →
        Measurable fun X => lineLoss f X (B X) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset (ℚ × ℚ))
  let V (X : Fin n → ℝ) (i : ℕ) : ℝ :=
    (∫ x, g X x ^ 2) + ∑ b ∈ ratBins (e i), binValue (g X) X b.1 b.2
  have hV (X) (i) (hX : HalfFit X (ratBins (e i))) : lineLoss (g X) X (ratBins (e i)) = V X i :=
    hX.1.loss_eq (hf X) (hf2 X)
  let q (X : Fin n → ℝ) (i : ℕ) : Prop := HalfFit X (ratBins (e i)) ∧
    ∀ j, HalfFit X (ratBins (e j)) → V X i ≤ V X j + τ/2
  let p (X : Fin n → ℝ) (i : ℕ) : Prop :=
    ((∀ k, 0 ≤ X k) ∧ q X i) ∨ (¬(∀ k, 0 ≤ X k) ∧ e i = ∅)
  have hp (X) : ∃ i, p X i := by
    by_cases hX : ∀ k, 0 ≤ X k
    · obtain ⟨B, hB⟩ := exists_halfFit hX
      obtain ⟨R, hR, -⟩ := hB.exists_rational (hf X) (hf2 X) one_pos
      obtain ⟨i₀, rfl⟩ := he R
      have : Nonempty {i // HalfFit X (ratBins (e i))} := ⟨⟨i₀, hR⟩⟩
      have hb : BddBelow (range fun i : {i // HalfFit X (ratBins (e i))} => V X i) :=
        ⟨0, by rintro _ ⟨i, rfl⟩; simp only; rw [← hV X i i.2]; exact lineLoss_nonneg _ _ _⟩
      obtain ⟨i, hi⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right
        (⨅ i : {i // HalfFit X (ratBins (e i))}, V X i) (half_pos hτ))
      exact ⟨i, Or.inl ⟨hX, i.2, fun j hj => hi.le.trans
        (add_le_add (ciInf_le hb ⟨j, hj⟩) le_rfl)⟩⟩
    · obtain ⟨i, hi⟩ := he ∅
      exact ⟨i, Or.inr ⟨hX, hi⟩⟩
  have hP : MeasurableSet {X : Fin n → ℝ | ∀ k, 0 ≤ X k} := by
    have : {X : Fin n → ℝ | ∀ k, 0 ≤ X k} = ⋂ k, {X | 0 ≤ X k} := by ext X; simp
    rw [this]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  have hH (i) : MeasurableSet {X : Fin n → ℝ | HalfFit X (ratBins (e i))} :=
    (measurableSet_lineFit _).inter (MeasurableSet.const _)
  have hVm (i) : Measurable fun X => V X i := measurable_lossSum h1 h2 _
  have hm (i) : MeasurableSet {X | p X i} := by
    have hu : {X | p X i} = ({X | ∀ k, 0 ≤ X k} ∩ ({X | HalfFit X (ratBins (e i))} ∩
        {X | ∀ j, HalfFit X (ratBins (e j)) → V X i ≤ V X j + τ/2})) ∪
        ({X | ∀ k, 0 ≤ X k}ᶜ ∩ {_X | e i = ∅}) := rfl
    rw [hu]
    refine (hP.inter ((hH i).inter ?_)).union (hP.compl.inter (MeasurableSet.const _))
    have : {X | ∀ j, HalfFit X (ratBins (e j)) → V X i ≤ V X j + τ/2} =
        ⋂ j, ({X | HalfFit X (ratBins (e j))}ᶜ ∪ {X | V X i ≤ V X j + τ/2}) := by
      ext X; simp [imp_iff_not_or]
    exact this ▸ MeasurableSet.iInter fun j => (hH j).compl.union
      (measurableSet_le (hVm i) ((hVm j).add_const _))
  have hN : Measurable fun X => Nat.find (hp X) := measurable_find hp hm
  have hempty : ratBins ∅ = ∅ := Finset.image_empty _
  refine ⟨fun X => ratBins (e (Nat.find (hp X))), fun X => ?_, fun X hX => ?_,
    fun f hf' hf2' => ?_⟩
  · rcases Nat.find_spec (hp X) with ⟨-, h, -⟩ | ⟨-, h⟩
    · exact h.2
    · simp only [h, hempty]; simp
  · obtain ⟨-, a, b⟩ := (Nat.find_spec (hp X)).resolve_right fun h => h.1 hX
    refine ⟨a, fun C hC => ?_⟩
    obtain ⟨R, hR, hR'⟩ := hC.exists_rational (hf X) (hf2 X) (half_pos hτ)
    obtain ⟨j, rfl⟩ := he R
    have h3 := b j hR
    rw [hV X j hR] at hR'
    rw [hV X _ a]
    linarith
  · let F : ℕ × (Fin n → ℝ) → ℝ := fun q =>
      (∫ x, f x ^ 2) + ∑ b ∈ ratBins (e q.1), binValue f q.2 b.1 b.2
    have hF : Measurable F := measurable_from_prod_countable_right fun i =>
      measurable_lossSum (g := fun _ => f) measurable_const (fun _ _ => measurable_const)
        (ratBins (e i))
    have heq : (fun X => lineLoss f X (ratBins (e (Nat.find (hp X))))) =
        fun X => F (Nat.find (hp X), X) := funext fun X => by
      rcases Nat.find_spec (hp X) with ⟨-, h, -⟩ | ⟨-, h⟩
      · exact h.1.loss_eq hf' hf2'
      · simp only [F, h, hempty, Finset.sum_empty, add_zero]
        rw [lineLoss]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp [histogram]
    rw [heq]
    exact hF.comp (hN.prodMk measurable_id)

/-! ### The oracle loss -/

/-- Almost every sample is positive. -/
theorem sample_pos (h : HalfH1 f) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw n (tailLaw (cut f)), ∀ i, 0 < X i := by
  have := h.density.prob
  have h1 : ∀ᵐ x ∂tailLaw (cut f), 0 < x := by
    have hm : Measurable (cut f) := by
      have h2 : cut f = (Ici (0:ℝ)).indicator (ext f) :=
        indicator_congr fun x hx => (ext_eq hx).symm
      rw [h2]; exact (ext_cont h).measurable.indicator measurableSet_Ici
    rw [tailLaw, ae_withDensity_iff hm.ennreal_ofReal]
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx h2
    by_contra h3
    exact h2 (by rw [cut_neg (lt_of_le_of_ne (not_lt.mp h3) hx), ENNReal.ofReal_zero])
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => tailLaw (cut f)) i).quasiMeasurePreserving.ae h1

theorem halfOracle_aesm (h : HalfH1 f) (n : ℕ) :
    AEStronglyMeasurable (halfOracle f (n := n)) (sampleLaw n (tailLaw (cut f))) := by
  have hd := h.density
  choose B hB0 hB hBm using fun k : ℕ => exists_measurable_half (n := n) (g := fun _ => cut f)
    (fun _ => hd.integrable) (fun _ => hd.sq) measurable_const (fun _ _ => measurable_const)
    (show (0:ℝ) < 1/((k:ℝ)+1) by positivity)
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun k X => lineLoss (cut f) X (B k X))
    (fun k => (hBm k _ hd.integrable hd.sq).aestronglyMeasurable) ?_
  filter_upwards [sample_pos h n] with X hX
  have hX0 (i) : 0 ≤ X i := (hX i).le
  obtain ⟨B₀, hB₀⟩ := exists_halfFit hX0
  have : Nonempty {B : Bins // HalfFit X B} := ⟨⟨B₀, hB₀⟩⟩
  have h1 : Tendsto (fun k : ℕ => halfOracle f X + 1/((k:ℝ)+1)) atTop (𝓝 (halfOracle f X)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (halfOracle f X)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun k => ?_) fun k => ?_
  · simp only
    rw [← halfLoss_eq f (hB k X hX0).1]
    exact halfOracle_le f (hB k X hX0).1
  · simp only
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun C => ?_
    rw [halfLoss_eq f C.2, sub_le_iff_le_add]
    exact (hB k X hX0).2 C C.2

/-- One very wide bin shows that the oracle loss is at most ∫ f². -/
theorem halfOracle_le_sq (h : HalfH1 f) (hX : ∀ i, 0 ≤ X i) :
    halfOracle f X ≤ ∫ x, cut f x ^ 2 := by
  let S := ∑ k, |X k|
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hfit (M : ℝ) (hM : S < M) : HalfFit X {(0, M)} := by
    refine ⟨⟨fun e he => ?_, fun e he g hg => Or.inl ?_, fun k =>
      ⟨_, Finset.mem_singleton_self _, hX k, ?_⟩⟩, fun e he => ?_⟩
    · rw [Finset.mem_singleton.mp he]; simp only; linarith
    · rw [Finset.mem_singleton.mp he, Finset.mem_singleton.mp hg]
    · have := Finset.single_le_sum (f := fun k => |X k|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ k)
      exact ((le_abs_self (X k)).trans this).trans_lt hM
    · rw [Finset.mem_singleton.mp he]
  have hb (M : ℝ) (hM : S < M) : halfOracle f X ≤ (∫ x, cut f x ^ 2) + 1/M := by
    refine (halfOracle_le f (hfit M hM)).trans ?_
    rw [halfLoss_eq f (hfit M hM), (hfit M hM).1.loss_eq h.density.integrable h.density.sq,
      Finset.sum_singleton]
    have hM0 : 0 < M := hS.trans_lt hM
    have h1 := sampleMass_nonneg X 0 M
    have h2 := sampleMass_le_one X 0 M
    have h3 : 0 ≤ ∫ t in Ico 0 M, cut f t := integral_nonneg h.density.nonneg
    unfold binValue
    simp only [sub_zero]
    gcongr
    nlinarith [mul_nonneg h1 h3]
  have hlim : Tendsto (fun M : ℝ => (∫ x, cut f x ^ 2) + 1/M) atTop (𝓝 (∫ x, cut f x ^ 2)) := by
    have : Tendsto (fun M : ℝ => 1/M) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using this.const_add (∫ x, cut f x ^ 2)
  exact ge_of_tendsto hlim ((eventually_gt_atTop S).mono hb)

/-- **The oracle loss is integrable.** -/
theorem halfOracle_integrable (h : HalfH1 f) (n : ℕ) :
    Integrable (halfOracle f (n := n)) (sampleLaw n (tailLaw (cut f))) := by
  have := h.density.prob
  have : IsProbabilityMeasure (sampleLaw n (tailLaw (cut f))) := by
    unfold sampleLaw; infer_instance
  refine Integrable.of_bound (halfOracle_aesm h n) (∫ x, cut f x ^ 2) ?_
  filter_upwards [sample_pos h n] with X hX
  rw [Real.norm_of_nonneg (halfOracle_nonneg f X)]
  exact halfOracle_le_sq h fun i => (hX i).le

end OracleCount.HalfRisk
