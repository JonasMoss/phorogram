module
public import Penalised.FastSlopeSumScanCountMean
import Mathlib.Tactic

/-! From local event probabilities to normalized tile counts, for either direction of the scan inequalities. See oracle/notes/response-profile.md,
Two tests on interior short counts. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumScanCount
open Real Set MeasureTheory Filter Topology ShapeReplace SlopeSumRunScale
  SlopeSumBounds SlopeSumFit SlopeSumSelector SlopeSumScanCountBase SlopeSumScanCountIntegral SlopeSumScanCountMean
open scoped Classical

variable {n k : ℕ} {μ : Measure (Fin n → ℝ)} {f : ℝ → ℝ} {Y : Fin n → ℝ} {D : Bins}
  {x h L p δ R T M α γ w K c q v τ r y z u t a b B : ℝ}
  {E : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → Bins}
  {I J : Set ℝ} {m : Bool} {e d : ℝ × ℝ}


variable [IsFiniteMeasure μ] {m' : Bool} {A C : ℝ}

local notation "wins" => SlopeSumScanCountIntegral.window

local instance finiteWindow (x h L τ r : ℝ) :
    IsFiniteMeasure (volume.restrict (wins x h L τ r)) := by
  unfold SlopeSumScanCountIntegral.window
  infer_instance

/-- If every buffered window compares the two observed probabilities,
then the same comparison holds for the interior and total rates, weighted
by the volumes used on each side of the test. -/
theorem transfer (hs : Site n k f α γ w h L p v x)
    (hF : Pick μ f α γ w h L K p v q x c F)
    (hsep : ∀ᵐ Y ∂μ.restrict E, Separated f Y (F Y) h L p δ R T)
    (ht : h/L^6 < δ*h) (hτ : 0 < τ) (hτ' : τ ≤ δ) (hr : 0 ≤ r)
    (hM : r+τ ≤ M) (hR : R ≤ M)
    (hm : MeasurableSet I) (hI : I ⊆ Ioo 0 τ)
    (hm' : MeasurableSet J) (hJ : J ⊆ Ioo 0 τ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hb : ∀ y, x+r*h ≤ y → y+h*τ+r*h ≤ x+tileWidth h L →
      A*(μ.restrict E).real (EventRaw.event F (h/L^6) m y h I) ≤
        B*(μ.restrict E).real (EventRaw.event F (h/L^6) m' y h J) + C) :
    A*volume.real I * SlopeSumScanCountMean.rate μ E m h L (trim x h L M) F ≤
      B*volume.real J * SlopeSumScanCountMean.rate μ E m' h L univ F + C := by
  have hh := hs.safe.small.1
  have hL : 0 < L := by linarith only [hs.safe.level]
  have hM₀ := (add_nonneg hr hτ.le).trans hM
  let ν := volume.restrict (wins x h L τ r)
  let P := SlopeSumScanCountMean.mean μ E m h L (trim x h L M) F I
  let Q := SlopeSumScanCountMean.mean μ E m' h L univ F J
  have hi : Integrable P ν :=
    (samples_int hs hF m (show MeasurableSet (trim x h L M) from measurableSet_Ioo) hm ν E).integral_prod_left
  have hj := samples_int hs hF m' MeasurableSet.univ hm' ν E
  have hk : Integrable Q ν := hj.integral_prod_left
  have huv : (∫ y, A*P y ∂ν) ≤ ∫ y, B*Q y+C ∂ν := by
    refine integral_mono_ae (hi.const_mul A) ((hk.const_mul B).add (integrable_const _)) ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet (wins x h L τ r) from measurableSet_Icc),
      hj.prod_right_ae] with y hy hpost
    have h₁ := pre hF hsep hh ht hτ' hM₀ hR hm hI m y
    have h₂ := post (E := E) hF hh hm' m' y hpost
    exact (mul_le_mul_of_nonneg_left h₁ hA).trans
      ((hb y hy.1 (by linarith only [hy.2])).trans
        (add_le_add (mul_le_mul_of_nonneg_left h₂ hB) le_rfl))
  rw [integral_const_mul,integral_add (hk.const_mul B) (integrable_const _),
    integral_const_mul] at huv
  unfold ν P Q at huv
  rw [mean_eq hs hF hτ hm hI hM,setIntegral_const,smul_eq_mul] at huv
  apply le_of_mul_le_mul_left _ (show 0 < h*L^4 by positivity)
  linarith only [huv,mul_le_mul_of_nonneg_left (mean_le hs hF hτ hm' hJ m' r E) hB,
    mul_le_mul_of_nonneg_right (SlopeSumScanCountIntegral.window_le hh hτ hr x L) hC]

theorem marked_rate (μ : Measure (Fin n → ℝ)) (E : Set (Fin n → ℝ)) (x h L M : ℝ)
    (F : (Fin n → ℝ) → Bins) :
    SlopeSumScanCountMean.rate μ E true h L (trim x h L M) F =
      SlopeSumRunTrim.rate μ E x h L M F := by
  simp_rw [SlopeSumScanCountMean.rate,trim_true,SlopeSumRunTrim.rate]

theorem upper_restrict (hs : Site n k f α γ w h L p v x)
    (hF : Pick μ f α γ w h L K p v q x c F)
    (hsep : ∀ᵐ Y ∂μ.restrict E, Separated f Y (F Y) h L p δ R T)
    (ht : h/L^6 < δ*h) (hτ : 0 < τ) (hτ' : τ ≤ δ) (hr : 0 ≤ r)
    (hM : r+τ ≤ M) (hR : R ≤ M)
    (hm : MeasurableSet I) (hI : I ⊆ Ioo 0 τ) (hB : 0 ≤ B)
    (hb : ∀ y, x+r*h ≤ y → y+h*τ+r*h ≤ x+tileWidth h L →
      (μ.restrict E).real (EventMeas.marks F (h/L^6) y h I) ≤ B) :
    volume.real I * SlopeSumRunTrim.rate μ E x h L M F ≤ B := by
  have H := transfer (m := true) (m' := false) hs hF hsep ht hτ hτ' hr hM hR
    hm hI hm hI zero_le_one (le_refl (0:ℝ)) hB
  simp only [one_mul,zero_mul,zero_add,marked_rate] at H
  exact H hb

theorem upper (hs : Site n k f α γ w h L p v x)
    (hF : Pick μ f α γ w h L K p v q x c F)
    (hsep : ∀ᵐ Y ∂μ.restrict E, Separated f Y (F Y) h L p δ R T)
    (ht : h/L^6 < δ*h) (hτ : 0 < τ) (hτ' : τ ≤ δ) (hr : 0 ≤ r)
    (hM : r+τ ≤ M) (hR : R ≤ M)
    (hm : MeasurableSet I) (hI : I ⊆ Ioo 0 τ) (hB : 0 ≤ B)
    (hb : ∀ y, x+r*h ≤ y → y+h*τ+r*h ≤ x+tileWidth h L →
      μ.real (EventMeas.marks F (h/L^6) y h I) ≤ B) :
    volume.real I * SlopeSumRunTrim.rate μ E x h L M F ≤ B := by
  refine upper_restrict hs hF hsep ht hτ hτ' hr hM hR hm hI hB ?_
  intro y hl hu
  rw [measureReal_restrict_apply₀ ((EventMeas.marks_null hF.obs _ _ _ hm).mono Measure.restrict_le_self)]
  exact (measureReal_mono inter_subset_left).trans (hb y hl hu)

theorem grid (hs : Site n k f α γ w h L p v x)
    (hF : Pick μ f α γ w h L K p v q x c F)
    (hsep : ∀ᵐ Y ∂μ.restrict E, Separated f Y (F Y) h L p δ R T)
    (ht : h/L^6 < δ*h) (hτ : 0 < τ) (hτ' : τ ≤ δ) (hr : 0 ≤ r) (hR : R ≤ r)
    (hmargin : 0 < ScanMargin.margin L) (hvol : τ/2 ≤ volume.real (EventGrid.grid τ L))
    (hB : 0 ≤ B)
    (hb : ∀ y, x+r*h ≤ y → y+h*τ+r*h ≤ x+tileWidth h L →
      (μ.restrict E).real (EventMeas.marks F (h/L^6) y h (EventGrid.grid τ L)) ≤ B) :
    SlopeSumRunTrim.rate μ E x h L (r+τ) F ≤ (2/τ)*B := by
  have hL : 0 < L := by linarith only [hs.safe.level]
  have H := upper_restrict hs hF hsep ht hτ hτ' hr le_rfl
    (hR.trans (le_add_of_nonneg_right hτ.le)) (EventApply.measurable _ _)
    (EventGrid.subset hτ.le hL hmargin) hB hb
  have hn : 0 ≤ SlopeSumRunTrim.rate μ E x h L (r+τ) F :=
    div_nonneg (integral_nonneg fun _ => Nat.cast_nonneg _) (by positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ hτ]
  linarith only [H,mul_le_mul_of_nonneg_right hvol hn]

theorem room {V : ℕ → ℝ} (hL : Tendsto V atTop atTop) (ht : 0 < τ) :
    ∀ᶠ i in atTop, 0 < ScanMargin.margin (V i) ∧ τ/2 ≤ volume.real (EventGrid.grid τ (V i)) :=
  (ScanMargin.margin_positive hL).and
    ((EventGrid.volume_tendsto hL ht).eventually (le_mem_nhds (half_lt_self ht)))

end OracleCount.Penalised.Extreme.Fast.SlopeSumScanCount
