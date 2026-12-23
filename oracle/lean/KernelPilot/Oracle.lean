module

public import TailCounts.Attain
public import TailCounts.Force
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The oracle loss is measurable and at most ∫ f²

Moving every knot slightly to the left, to a rational number, keeps the bin of each observation and
changes the loss arbitrarily little. So the infimum over all fits is an infimum over countably many. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount

variable {n : ℕ} {X : Fin n → ℝ} {B : Bins} {f : ℝ → ℝ}

/-- A finite set of rational bins, read as real bins. -/
def ratBins (R : Finset (ℚ × ℚ)) : Bins := R.image fun e => ((e.1 : ℝ), (e.2 : ℝ))

theorem setIntegral_Ico_eq {l r : ℝ} (h : l ≤ r) : ∫ t in Ico l r, f t = ∫ t in l..r, f t := by
  rw [intervalIntegral.integral_of_le h, integral_Ico_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]

/-- Rational knots suffice. -/
theorem LineFit.exists_rational (h : LineFit X B) (hf : Integrable f)
    (hf2 : Integrable fun x => f x ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Finset (ℚ × ℚ), LineFit X (ratBins R) ∧ lineLoss f X (ratBins R) < lineLoss f X B + ε := by
  classical
  have hq (m : ℕ) (t : ℝ) : ∃ q : ℚ, t - 1 / ((m : ℝ) + 1) < q ∧ (q : ℝ) < t :=
    exists_rat_btwn (by have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
                        linarith)
  choose q hq1 hq2 using hq
  have hqt (t : ℝ) : Tendsto (fun m => (q m t : ℝ)) atTop (𝓝 t) := by
    have h0 : Tendsto (fun m : ℕ => t - 1 / ((m : ℝ) + 1)) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds
      (fun m => (hq1 m t).le) fun m => (hq2 m t).le
  -- observations and smaller knots stay on the same side
  have hside (s t : ℝ) (hst : s < t) : ∀ᶠ m in atTop, s < q m t :=
    (hqt t).eventually (lt_mem_nhds hst)
  let E : Finset ℝ := B.image Prod.fst ∪ B.image Prod.snd
  have hE1 (e) (he : e ∈ B) : e.1 ∈ E := Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
  have hE2 (e) (he : e ∈ B) : e.2 ∈ E := Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
  have ev1 : ∀ᶠ m in atTop, ∀ k, ∀ t ∈ E, X k < t → X k < q m t := by
    refine eventually_all.mpr fun k => (Finset.eventually_all E).mpr fun t _ => ?_
    by_cases hx : X k < t
    · filter_upwards [hside _ _ hx] with m hm _ using hm
    · exact Eventually.of_forall fun m h' => absurd h' hx
  have ev2 : ∀ᶠ m in atTop, ∀ s ∈ E, ∀ t ∈ E, s < t → (q m s : ℝ) < q m t := by
    refine (Finset.eventually_all E).mpr fun s _ => (Finset.eventually_all E).mpr fun t _ => ?_
    by_cases hx : s < t
    · filter_upwards [hside _ _ hx] with m hm _ using (hq2 m s).trans hm
    · exact Eventually.of_forall fun m h' => absurd h' hx
  let φ : ℕ → ℝ × ℝ → ℚ × ℚ := fun m e => (q m e.1, q m e.2)
  have hval (e) (he : e ∈ B) : Tendsto (fun m => binValue f X (q m e.1) (q m e.2)) atTop
      (𝓝 (binValue f X e.1 e.2)) := by
    have hp := h.proper e he
    have hmass : ∀ᶠ m in atTop, sampleMass X (q m e.1) (q m e.2) = sampleMass X e.1 e.2 := by
      filter_upwards [ev1] with m hm
      unfold sampleMass
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have a1 : (q m e.1 : ℝ) ≤ X k ↔ e.1 ≤ X k :=
        ⟨fun h' => not_lt.mp fun h'' => absurd (hm k _ (hE1 e he) h'') (not_lt.mpr h'),
          fun h' => (hq2 m e.1).le.trans h'⟩
      have a2 : X k < (q m e.2 : ℝ) ↔ X k < e.2 :=
        ⟨fun h' => h'.trans (hq2 m e.2), hm k _ (hE2 e he)⟩
      simp only [a1, a2]
    have hint : Tendsto (fun m => ∫ t in Ico (q m e.1 : ℝ) (q m e.2), f t) atTop
        (𝓝 (∫ t in Ico e.1 e.2, f t)) := by
      have hc := intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable (a := a) (b := b)) 0
      have h1 := ((hc.tendsto e.2).comp (hqt e.2)).sub ((hc.tendsto e.1).comp (hqt e.1))
      rw [intervalIntegral.integral_interval_sub_left hf.intervalIntegrable hf.intervalIntegrable,
        ← setIntegral_Ico_eq hp.le] at h1
      refine h1.congr' ?_
      filter_upwards [ev2] with m hm
      rw [setIntegral_Ico_eq (hm _ (hE1 e he) _ (hE2 e he) hp).le]
      exact intervalIntegral.integral_interval_sub_left hf.intervalIntegrable hf.intervalIntegrable
    have h2 := ((hint.const_mul (2 * sampleMass X e.1 e.2)).const_sub (sampleMass X e.1 e.2 ^ 2)).div
      ((hqt e.2).sub (hqt e.1)) (sub_pos.mpr hp).ne'
    refine h2.congr' ?_
    filter_upwards [hmass] with m hm
    unfold binValue; rw [hm]; rfl
  have hsum := tendsto_finsetSum B fun e he => hval e he
  have ev3 := hsum.eventually (gt_mem_nhds (show ∑ e ∈ B, binValue f X e.1 e.2 <
    ∑ e ∈ B, binValue f X e.1 e.2 + ε by linarith))
  obtain ⟨m, h1, h2, h3⟩ := (ev1.and (ev2.and ev3)).exists
  have hmono (s) (hs : s ∈ E) (t) (ht : t ∈ E) (hst : s ≤ t) : (q m s : ℝ) ≤ q m t := by
    rcases hst.lt_or_eq with h' | h'
    · exact (h2 s hs t ht h').le
    · rw [h']
  have hbins : ratBins (B.image (φ m)) = B.image fun e => ((q m e.1 : ℝ), (q m e.2 : ℝ)) := by
    unfold ratBins; rw [Finset.image_image]; rfl
  have hfit : LineFit X (ratBins (B.image (φ m))) := by
    rw [hbins]
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp he
      exact h2 _ (hE1 g hg) _ (hE2 g hg) (h.proper g hg)
    · intro e he e' he'
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨g', hg', rfl⟩ := Finset.mem_image.mp he'
      rcases h.sep g hg g' hg' with h' | h' | h'
      · exact Or.inl (by rw [h'])
      · exact Or.inr (Or.inl (hmono _ (hE2 g hg) _ (hE1 g' hg') h'))
      · exact Or.inr (Or.inr (hmono _ (hE2 g' hg') _ (hE1 g hg) h'))
    · intro k
      obtain ⟨e, he, hk⟩ := h.covers k
      exact ⟨_, Finset.mem_image_of_mem _ he, (hq2 m e.1).le.trans hk.1, h1 k _ (hE2 e he) hk.2⟩
  have hinj : InjOn (fun e : ℝ × ℝ => ((q m e.1 : ℝ), (q m e.2 : ℝ))) B := by
    intro e he g hg heg
    have e1 : (q m e.1 : ℝ) = q m g.1 := congrArg Prod.fst heg
    rcases h.sep e he g hg with h' | h' | h'
    · exact h'
    · exact absurd e1 (h2 _ (hE1 e he) _ (hE1 g hg) ((h.proper e he).trans_le h')).ne
    · exact absurd e1 (h2 _ (hE1 g hg) _ (hE1 e he) ((h.proper g hg).trans_le h')).ne'
  refine ⟨_, hfit, ?_⟩
  rw [hfit.loss_eq hf hf2, h.loss_eq hf hf2, hbins, Finset.sum_image hinj]
  linarith

theorem lineOracle_bdd (f : ℝ → ℝ) (X : Fin n → ℝ) :
    BddBelow (range fun C : {C : Bins // LineFit X C} => lineLoss f X C) :=
  ⟨0, by rintro _ ⟨C, rfl⟩; exact lineLoss_nonneg f X C⟩

/-- The oracle loss as a countable infimum. -/
theorem lineOracle_eq (hf : Integrable f) (hf2 : Integrable fun x => f x ^ 2) (X : Fin n → ℝ) :
    ENNReal.ofReal (lineOracle f X) = ⨅ R : Finset (ℚ × ℚ), ⨅ _ : LineFit X (ratBins R),
      ENNReal.ofReal ((∫ x, f x ^ 2) + ∑ e ∈ ratBins R, binValue f X e.1 e.2) := by
  refine le_antisymm (le_iInf₂ fun R hR => ?_) ?_
  · rw [← hR.loss_eq hf hf2]
    exact ENNReal.ofReal_le_ofReal (lineOracle_le f hR)
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hne : Nonempty {C : Bins // LineFit X C} := (exists_lineFit X).elim fun B hB => ⟨⟨B, hB⟩⟩
    have hε' : (0 : ℝ) < ε := hε
    obtain ⟨⟨B, hB⟩, hlt⟩ := exists_lt_of_ciInf_lt
      (show lineOracle f X < lineOracle f X + ε / 2 by linarith)
    obtain ⟨R, hR, hR'⟩ := hB.exists_rational hf hf2 (half_pos hε')
    refine (iInf₂_le R hR).trans ?_
    rw [← hR.loss_eq hf hf2, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_add (lineOracle_nonneg f X) hε'.le]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only at hlt
    linarith

theorem KernelPilot.measurable_sampleMass (l r : ℝ) :
    Measurable fun X : Fin n → ℝ => sampleMass X l r := by
  unfold sampleMass
  refine (Finset.measurable_fun_sum _ fun k _ => ?_).div_const _
  exact Measurable.ite ((measurableSet_le measurable_const (measurable_pi_apply k)).inter
    (measurableSet_lt (measurable_pi_apply k) measurable_const)) measurable_const measurable_const

theorem measurableSet_lineFit (B : Bins) : MeasurableSet {X : Fin n → ℝ | LineFit X B} := by
  by_cases hB : (∀ e ∈ B, e.1 < e.2) ∧ ∀ e ∈ B, ∀ g ∈ B, e = g ∨ e.2 ≤ g.1 ∨ g.2 ≤ e.1
  · have : {X : Fin n → ℝ | LineFit X B} = ⋂ k, ⋃ e ∈ B, {X | X k ∈ Ico e.1 e.2} := by
      ext X
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
      exact ⟨fun h => h.covers, fun h => ⟨hB.1, hB.2, h⟩⟩
    rw [this]
    exact MeasurableSet.iInter fun k => Finset.measurableSet_biUnion _ fun e _ =>
      (measurable_pi_apply k) measurableSet_Ico
  · have : {X : Fin n → ℝ | LineFit X B} = ∅ :=
      eq_empty_of_forall_notMem fun X h => hB ⟨h.proper, h.sep⟩
    rw [this]; exact MeasurableSet.empty

/-- The right side of the loss formula is measurable, also when the target depends on the sample. -/
theorem measurable_lossSum {g : (Fin n → ℝ) → ℝ → ℝ} (h1 : Measurable fun X => ∫ x, g X x ^ 2)
    (h2 : ∀ l r, Measurable fun X => ∫ x in Ico l r, g X x) (B : Bins) :
    Measurable fun X => (∫ x, g X x ^ 2) + ∑ e ∈ B, binValue (g X) X e.1 e.2 := by
  refine h1.add (Finset.measurable_fun_sum _ fun e _ => ?_)
  have := KernelPilot.measurable_sampleMass (n := n) e.1 e.2
  unfold binValue
  exact ((this.pow_const 2).sub ((this.const_mul 2).mul (h2 _ _))).div_const _

/-- **The oracle loss is a measurable function of the sample**, also for a target g that depends on
the sample. -/
theorem measurable_lineOracle' {g : (Fin n → ℝ) → ℝ → ℝ} (hf : ∀ X, Integrable (g X))
    (hf2 : ∀ X, Integrable fun x => g X x ^ 2) (h1 : Measurable fun X => ∫ x, g X x ^ 2)
    (h2 : ∀ l r, Measurable fun X => ∫ x in Ico l r, g X x) :
    Measurable fun X : Fin n → ℝ => lineOracle (g X) X := by
  have h : Measurable fun X : Fin n → ℝ => ENNReal.ofReal (lineOracle (g X) X) := by
    simp_rw [fun X => lineOracle_eq (hf X) (hf2 X) X]
    refine Measurable.iInf fun R => ?_
    have hv := (measurable_lossSum h1 h2 (ratBins R)).ennreal_ofReal
    classical
    have he : (fun X : Fin n → ℝ => ⨅ _ : LineFit X (ratBins R),
        ENNReal.ofReal ((∫ x, g X x ^ 2) + ∑ e ∈ ratBins R, binValue (g X) X e.1 e.2)) =
        fun X => if LineFit X (ratBins R) then
          ENNReal.ofReal ((∫ x, g X x ^ 2) + ∑ e ∈ ratBins R, binValue (g X) X e.1 e.2) else ∞ := by
      funext X
      by_cases hX : LineFit X (ratBins R) <;> simp [hX]
    rw [he]
    exact Measurable.ite (measurableSet_lineFit (ratBins R)) hv measurable_const
  have he : (fun X : Fin n → ℝ => lineOracle (g X) X) =
      fun X => (ENNReal.ofReal (lineOracle (g X) X)).toReal :=
    funext fun X => (ENNReal.toReal_ofReal (lineOracle_nonneg (g X) X)).symm
  rw [he]
  exact h.ennreal_toReal

theorem measurable_lineOracle (hf : Integrable f) (hf2 : Integrable fun x => f x ^ 2) :
    Measurable fun X : Fin n → ℝ => lineOracle f X :=
  measurable_lineOracle' (g := fun _ => f) (fun _ => hf) (fun _ => hf2) measurable_const
    fun _ _ => measurable_const

/-- **Measurable near-minimizers.** For a target g that depends measurably on the sample there is a
rule B, a function of the sample only, that is within τ of the infimum for g and whose loss for any
fixed square-integrable f is measurable. -/
theorem exists_measurable_fit {g : (Fin n → ℝ) → ℝ → ℝ} (hf : ∀ X, Integrable (g X))
    (hf2 : ∀ X, Integrable fun x => g X x ^ 2) (h1 : Measurable fun X => ∫ x, g X x ^ 2)
    (h2 : ∀ l r, Measurable fun X => ∫ x in Ico l r, g X x) {τ : ℝ} (hτ : 0 < τ) :
    ∃ B : (Fin n → ℝ) → Bins, (∀ X, LineNear (g X) X τ (B X)) ∧
      ∀ f : ℝ → ℝ, Integrable f → (Integrable fun x => f x ^ 2) →
        Measurable fun X => lineLoss f X (B X) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset (ℚ × ℚ))
  let p : (Fin n → ℝ) → ℕ → Prop := fun X i => LineFit X (ratBins (e i)) ∧
    (∫ x, g X x ^ 2) + ∑ b ∈ ratBins (e i), binValue (g X) X b.1 b.2 ≤ lineOracle (g X) X + τ
  have hp (X) : ∃ i, p X i := by
    have hne : Nonempty {C : Bins // LineFit X C} := (exists_lineFit X).elim fun B hB => ⟨⟨B, hB⟩⟩
    obtain ⟨⟨B, hB⟩, hlt⟩ := exists_lt_of_ciInf_lt
      (show lineOracle (g X) X < lineOracle (g X) X + τ / 2 by linarith)
    obtain ⟨R, hR, hR'⟩ := hB.exists_rational (hf X) (hf2 X) (half_pos hτ)
    obtain ⟨i, rfl⟩ := he R
    refine ⟨i, hR, ?_⟩
    rw [← hR.loss_eq (hf X) (hf2 X)]
    simp only at hlt
    linarith
  have hm (i) : MeasurableSet {X | p X i} :=
    (measurableSet_lineFit _).inter (measurableSet_le (measurable_lossSum h1 h2 _)
      ((measurable_lineOracle' hf hf2 h1 h2).add_const τ))
  have hN : Measurable fun X => Nat.find (hp X) := measurable_find hp hm
  refine ⟨fun X => ratBins (e (Nat.find (hp X))), fun X => ?_, fun f hf' hf2' => ?_⟩
  · obtain ⟨a, b⟩ := Nat.find_spec (hp X)
    rw [← a.loss_eq (hf X) (hf2 X)] at b
    exact ⟨a, fun C hC => b.trans (add_le_add (lineOracle_le _ hC) le_rfl)⟩
  · let F : ℕ × (Fin n → ℝ) → ℝ := fun q =>
      (∫ x, f x ^ 2) + ∑ b ∈ ratBins (e q.1), binValue f q.2 b.1 b.2
    have hF : Measurable F := measurable_from_prod_countable_right fun i =>
      measurable_lossSum (g := fun _ => f) measurable_const (fun _ _ => measurable_const) (ratBins (e i))
    have heq : (fun X => lineLoss f X (ratBins (e (Nat.find (hp X))))) =
        fun X => F (Nat.find (hp X), X) :=
      funext fun X => (Nat.find_spec (hp X)).1.loss_eq hf' hf2'
    rw [heq]
    exact hF.comp (hN.prodMk measurable_id)

/-- One very wide bin shows that the oracle loss is at most ∫ f². -/
theorem lineOracle_le_sq (hf : Integrable f) (hf2 : Integrable fun x => f x ^ 2)
    (h0 : ∀ x, 0 ≤ f x) (X : Fin n → ℝ) : lineOracle f X ≤ ∫ x, f x ^ 2 := by
  let S := ∑ k, |X k|
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hk (k) : |X k| ≤ S :=
    Finset.single_le_sum (f := fun k => |X k|) (fun i _ => abs_nonneg _) (Finset.mem_univ k)
  have hfit (M : ℝ) (hM : S < M) : LineFit X {(-M, M)} := by
    refine ⟨fun e he => ?_, fun e he g hg => Or.inl ?_, fun k => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩
    · rw [Finset.mem_singleton.mp he]; simp only; linarith
    · rw [Finset.mem_singleton.mp he, Finset.mem_singleton.mp hg]
    · have := abs_lt.mp ((hk k).trans_lt hM)
      exact ⟨this.1.le, this.2⟩
  have hb (M : ℝ) (hM : S < M) : lineOracle f X ≤ (∫ x, f x ^ 2) + 1 / (2 * M) := by
    refine (lineOracle_le f (hfit M hM)).trans ?_
    rw [(hfit M hM).loss_eq hf hf2, Finset.sum_singleton]
    have hM0 : 0 < M := hS.trans_lt hM
    have h1 := sampleMass_nonneg X (-M) M
    have h2 := sampleMass_le_one X (-M) M
    have h3 : 0 ≤ ∫ t in Ico (-M) M, f t := integral_nonneg h0
    unfold binValue
    simp only
    rw [show M - -M = 2 * M by ring]
    gcongr
    nlinarith [mul_nonneg h1 h3]
  have hlim : Tendsto (fun M : ℝ => (∫ x, f x ^ 2) + 1 / (2 * M)) atTop (𝓝 (∫ x, f x ^ 2)) := by
    have : Tendsto (fun M : ℝ => 1 / (2 * M)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
    simpa using this.const_add (∫ x, f x ^ 2)
  exact ge_of_tendsto hlim (by filter_upwards [eventually_gt_atTop S] with M hM using hb M hM)

end OracleCount
