module
public import Count.Replacement
public import Penalised.FastScore
public import Penalised.FastScanWinMeas
import Mathlib.Tactic

/-! Exterior scores for fits that omit all knots in an open interval. The
supremum is taken over real partitions, including cuts at the two endpoints.
Projection is used only on strict superlevels, so an optimizing partition
and a measurable rule for selecting one are both unnecessary. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.OuterSkip
open MeasureTheory Real Set

variable {n : ℕ} {w y b α z v t : ℝ} {D : Bins} {X : Fin n → ℝ}

def Fits (w y b : ℝ) (D : Bins) : Prop :=
  Valid w D ∧ ∃ e ∈ D, e.1 ≤ y ∧ b ≤ e.2

def best (w y b α z v : ℝ) (X : Fin n → ℝ) : ℝ :=
  sSup {s | ∃ D, Fits w y b D ∧ criterion α z X D / v^α = s}

theorem unit_fits (hw' : w ≤ 1) (hy : 0 ≤ y) (hb : b ≤ 1) : Fits w y b {(0,1)} :=
  ⟨⟨(unit_partition (G := 1) (by decide)).free, by simpa using hw'⟩,
    (0,1), by simp, hy, hb⟩

theorem Fits.no_knot (hD : Fits w y b D) (ht : t ∈ Ioo y b) : ¬ IsKnot D t := by
  obtain ⟨e,he,hl,hr⟩ := hD.2
  exact fun hk => (ht.2.trans_le hr).not_ge (hk e he (hl.trans_lt ht.1))

theorem fits_of_no_endpoint (hD : Valid w D) (hy : 0 ≤ y) (hyb : y < b) (hb : b ≤ 1)
    (h : ∀ e ∈ D, e.2 ∉ Ioo y b) : Fits w y b D := by
  obtain ⟨e,he,hye⟩ := hD.1.covers y ⟨hy,hyb.trans_le hb⟩
  exact ⟨hD,e,he,hye.1,le_of_not_gt fun hl => h e he ⟨hye.2,hl⟩⟩

theorem fits_of_no_knot (hD : Valid w D) (hy : 0 ≤ y) (hyb : y < b) (hb : b ≤ 1)
    (h : ∀ t ∈ Ioo y b, ¬ IsKnot D t) : Fits w y b D := by
  apply fits_of_no_endpoint hD hy hyb hb
  intro e he ht
  apply h e.2 ht
  intro d hd hlt
  rcases hD.1.sep d hd e he with rfl | h' | h'
  · exact le_rfl
  · exact h'.trans (hD.1.proper e he).2.1.le
  · exact (hlt.not_ge h').elim

/-- Uniform in every sample (even outside the support) and every valid
partition at this width. No mass or occupancy lower bound is required. -/
theorem score_bound (n : ℕ) (hw : 0 < w) (ha : 0 ≤ α) (z v : ℝ) :
    ∃ M : ℝ, ∀ (X : Fin n → ℝ) D, Valid w D → |criterion α z X D / v^α| ≤ M := by
  obtain ⟨a,_,ha'⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by positivity : (0:ℝ) ≤ 1/w)) (Bias.phi_cont ha).abs.continuousOn
  refine ⟨((n:ℝ) * |Bias.phi α a| + |z| * (1/w * (1/w)^α)) / |v^α|, fun X D hD => ?_⟩
  have hh (e) (he : e ∈ D) : sampleHeight X e.1 e.2 ∈ Icc 0 (1/w) := by
    have hd := hD.2 e he
    have hm := mass_bounds X e.1 e.2
    exact ⟨div_nonneg hm.1 (hw.le.trans hd),
      (div_le_div_of_nonneg_right hm.2 (hw.le.trans hd)).trans (one_div_le_one_div_of_le hw hd)⟩
  have hlen : ∑ e ∈ D, (e.2-e.1) = 1 := by
    simpa using sum_integral_eq hD.1 (intervalIntegrable_const (c := (1:ℝ)))
  have hcard : (D.card:ℝ) ≤ 1/w := by
    apply (le_div_iff₀ hw).mpr
    calc
      _ = ∑ _ ∈ D, w := by simp
      _ ≤ ∑ e ∈ D, (e.2-e.1) := Finset.sum_le_sum hD.2
      _ = 1 := hlen
  have hpen : |penalty α X D| ≤ 1/w * (1/w)^α := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ D, (1/w)^α := by
        refine Finset.sum_le_sum fun e he => ?_
        have hm := mass_bounds X e.1 e.2
        rw [abs_of_nonneg (mul_nonneg (rpow_nonneg (hh e he).1 α) (sub_nonneg.mpr hm.2))]
        exact (mul_le_of_le_one_right (rpow_nonneg (hh e he).1 α)
          (sub_le_self _ hm.1)).trans (rpow_le_rpow (hh e he).1 (hh e he).2 ha)
      _ = (D.card:ℝ) * (1/w)^α := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  rw [abs_div,criterion]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul z,abs_of_nonneg (Nat.cast_nonneg n)]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
    (mul_le_mul_of_nonneg_left hpen (abs_nonneg _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ e ∈ D, (e.2-e.1) * |Bias.phi α a| := by
      refine Finset.sum_le_sum fun e he => ?_
      have hl := hw.le.trans (hD.2 e he)
      rw [abs_mul,abs_of_nonneg hl]
      exact mul_le_mul_of_nonneg_left (ha' (hh e he)) hl
    _ = _ := by rw [← Finset.sum_mul,hlen,one_mul]

theorem le_best (hw : 0 < w) (ha : 0 ≤ α) (hD : Fits w y b D) :
    criterion α z X D / v^α ≤ best w y b α z v X := by
  obtain ⟨M,hM⟩ := score_bound n hw ha z v
  refine le_csSup ⟨M,?_⟩ ⟨D,hD,rfl⟩
  rintro s ⟨E,hE,rfl⟩
  exact (le_abs_self _).trans (hM X E hE.1)

theorem best_le (hw' : w ≤ 1) (hy : 0 ≤ y) (hb : b ≤ 1)
    (h : ∀ D, Fits w y b D → criterion α z X D / v^α ≤ t) :
    best w y b α z v X ≤ t := by
  refine csSup_le ⟨_,_,unit_fits hw' hy hb,rfl⟩ ?_
  rintro s ⟨D,hD,rfl⟩
  exact h D hD

theorem lt_best_iff (hw : 0 < w) (hw' : w ≤ 1) (hy : 0 ≤ y) (hb : b ≤ 1)
    (ha : 0 ≤ α) :
    t < best w y b α z v X ↔ ∃ D, Fits w y b D ∧ t < criterion α z X D / v^α := by
  constructor
  · intro h
    by_contra! hn
    exact h.not_ge (best_le hw' hy hb hn)
  · rintro ⟨D,hD,ht⟩
    exact ht.trans_le (le_best hw ha hD)

theorem best_bound (n : ℕ) (hw : 0 < w) (hw' : w ≤ 1) (hy : 0 ≤ y) (hb : b ≤ 1)
    (ha : 0 ≤ α) (z v : ℝ) :
    ∃ M : ℝ, ∀ X : Fin n → ℝ, |best w y b α z v X| ≤ M := by
  obtain ⟨M,hM⟩ := score_bound n hw ha z v
  have hu := unit_fits hw' hy hb
  refine ⟨M,fun X => abs_le.mpr ⟨?_,best_le hw' hy hb fun D hD =>
    (le_abs_self _).trans (hM X D hD.1)⟩⟩
  exact (abs_le.mp (hM X _ hu.1)).1.trans (le_best hw ha hu)

/-- In normalized units the skip value is bounded by the global fit
plus its deterministic optimization tolerance. -/
theorem best_le_near {δ : ℝ} (hw' : w ≤ 1) (hy : 0 ≤ y) (hb : b ≤ 1)
    (hv : 0 < v) (hD : NearMax w δ (criterion α z X) D) :
    best w y b α z v X ≤ criterion α z X D / v^α + δ / v^α := by
  rw [← add_div]
  exact best_le hw' hy hb fun E hE =>
    div_le_div_of_nonneg_right (hD.bound E hE.1) (rpow_nonneg hv.le α)

section Projection

variable {Code : Type*} [MeasurableSpace Code] [StandardBorelSpace Code]
  {decode : Code → Bins} {μ : Measure (Fin n → ℝ)}

/-- Measurable coding of all partitions suffices. In particular, no
regularity of the score at a moving sample cut is assumed. -/
theorem best_aemeasurable [SFinite μ] (hw : 0 < w) (hw' : w ≤ 1) (hy : 0 ≤ y)
    (hb : b ≤ 1) (ha : 0 ≤ α) (v : ℝ) (hs : Function.Surjective decode)
    (hf : MeasurableSet {p | Fits w y b (decode p)})
    (hm : Measurable fun q : (Fin n → ℝ) × Code => criterion α z q.1 (decode q.2)) :
    AEMeasurable (best w y b α z v) μ := by
  apply NullMeasurable.aemeasurable
  apply nullMeasurable_of_Ioi
  intro t
  let S := {q : (Fin n → ℝ) × Code |
    Fits w y b (decode q.2) ∧ t < criterion α z q.1 (decode q.2) / v^α}
  have hS : MeasurableSet S := (measurable_snd hf).inter
    (measurableSet_lt measurable_const (hm.div_const _))
  have he : (best w y b α z v) ⁻¹' Ioi t = {X | ∃ p, (X,p) ∈ S} := by
    ext X
    rw [mem_preimage,mem_Ioi,lt_best_iff hw hw' hy hb ha]
    constructor
    · rintro ⟨D,hD,ht⟩
      obtain ⟨p,rfl⟩ := hs D
      exact ⟨p,hD,ht⟩
    · rintro ⟨p,hp,ht⟩
      exact ⟨decode p,hp,ht⟩
  rw [he]
  exact ScanWinMeas.projects S hS

theorem best_modification [SFinite μ] (hw : 0 < w) (hw' : w ≤ 1) (hy : 0 ≤ y)
    (hb : b ≤ 1) (ha : 0 ≤ α) (v : ℝ) (hs : Function.Surjective decode)
    (hf : MeasurableSet {p | Fits w y b (decode p)})
    (hm : Measurable fun q : (Fin n → ℝ) × Code => criterion α z q.1 (decode q.2)) :
    ∃ F : (Fin n → ℝ) → ℝ, Measurable F ∧ best w y b α z v =ᵐ[μ] F := by
  have h := best_aemeasurable (μ := μ) hw hw' hy hb ha v hs hf hm
  exact ⟨h.mk _,h.measurable_mk,h.ae_eq_mk⟩

theorem best_integrable [IsFiniteMeasure μ] (hw : 0 < w) (hw' : w ≤ 1) (hy : 0 ≤ y)
    (hb : b ≤ 1) (ha : 0 ≤ α) (v : ℝ) (hs : Function.Surjective decode)
    (hf : MeasurableSet {p | Fits w y b (decode p)})
    (hm : Measurable fun q : (Fin n → ℝ) × Code => criterion α z q.1 (decode q.2)) :
    Integrable (best w y b α z v) μ := by
  obtain ⟨M,hM⟩ := best_bound n hw hw' hy hb ha z v
  exact (integrable_const M).mono'
    (best_aemeasurable hw hw' hy hb ha v hs hf hm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun X => by simpa only [Real.norm_eq_abs] using hM X)

end Projection
end OracleCount.Penalised.Extreme.Fast.OuterSkip
