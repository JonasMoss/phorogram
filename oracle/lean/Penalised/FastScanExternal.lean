module
public import Penalised.FastScanReveal
import Mathlib.Tactic

/-! Independent auxiliary data may enter the event tested before the
scan. The same constants apply for any finite measure on those data. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanExternal
open MeasureTheory ProbabilityTheory Filter Topology Real Set
open ScanBlocks ScanEnvelope ScanReveal OracleCount.Penalised.Local

variable {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} {E : Set (Ω × View)}

def base (ht : 0 < T) (o : ℝ) (E : Set (Ω × View)) : Set (Ω × Path) :=
  {q | (q.1,seen ht o q.2) ∈ E}

def hits (ht : 0 < T) (L x o c B : ℝ) (E : Set (Ω × View)) :
    Set (Ω × Path × Path) :=
  {q | q.2 ∈ wins ht L x o c B (Prod.mk q.1 ⁻¹' E)}

theorem base_meas (ht : 0 < T) (o : ℝ) (he : MeasurableSet E) :
    MeasurableSet (base ht o E) :=
  (measurable_fst.prodMk ((seen_meas ht o).comp measurable_snd)) he

theorem hits_meas (ht : 0 < T) (L x o c B : ℝ) (he : MeasurableSet E) :
    MeasurableSet (hits ht L x o c B E) :=
  ((measurable_fst.prodMk ((seen_meas ht o).comp measurable_snd.fst)) he).inter
    ((((seen_meas ht o).snd.comp measurable_snd.fst).prodMk
      (((ScanOutside.core_meas o T).comp measurable_snd.fst).prodMk measurable_snd.snd))
        (ScanCell.event_meas ..))

variable {μ : Measure Ω} [IsFiniteMeasure μ]
variable {L x C B V : ℕ → ℝ} {c a b : ℝ}

omit [IsFiniteMeasure μ] in
private theorem prod_real {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsFiniteMeasure ν] {D : Set (Ω × Y)} (hd : MeasurableSet D) :
    (μ.prod ν).real D = ∫ d, ν.real (Prod.mk d ⁻¹' D) ∂μ := by
  rw [measureReal_def,Measure.prod_apply hd]
  exact (integral_toReal (measurable_measure_prodMk_left hd).aemeasurable
    (Eventually.of_forall fun _ => measure_lt_top _ _)).symm

omit [IsFiniteMeasure μ] in
theorem upper_all (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (hc : 0 < c)
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0)) (hconstant : 16*cStar/c^2 < b) :
    ∀ᶠ n in atTop, ∀ (μ : Measure Ω) [IsFiniteMeasure μ] (T o : ℝ) (ht : 0 < T),
      0 ≤ o → ∀ E : Set (Ω × View), MeasurableSet E →
      (∀ y ∈ E, good T (L n) (V n) y.2.2) →
      (μ.prod (wiener.prod wiener)).real (hits ht (L n) (x n) o (C n) (B n) E) ≤
        b * rare (x n) * (μ.prod wiener).real (base ht o E) := by
  filter_upwards [ScanReveal.upper hL hx hs hc hC hb hv hconstant] with n hn μ hμ T o ht ho E he hg
  have hh := hits_meas ht (L n) (x n) o (C n) (B n) he
  have he' := base_meas ht o he
  rw [prod_real hh,prod_real he',← integral_const_mul]
  refine integral_mono (Measure.integrable_measure_prodMk_left hh (measure_ne_top _ _))
    ((Measure.integrable_measure_prodMk_left he' (measure_ne_top _ _)).const_mul _) ?_
  exact fun d => hn _ _ ht ho _ (measurable_prodMk_left (x := d) he)
    (fun y hy => hg (d,y) hy)

theorem upper (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (hc : 0 < c)
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0)) (hconstant : 16*cStar/c^2 < b) :
    ∀ᶠ n in atTop, ∀ (T o : ℝ) (ht : 0 < T), 0 ≤ o → ∀ E : Set (Ω × View), MeasurableSet E →
      (∀ y ∈ E, good T (L n) (V n) y.2.2) →
      (μ.prod (wiener.prod wiener)).real (hits ht (L n) (x n) o (C n) (B n) E) ≤
        b * rare (x n) * (μ.prod wiener).real (base ht o E) :=
  (upper_all (Ω := Ω) hL hx hs hc hC hb hv hconstant).mono fun _ hn => hn μ

omit [IsFiniteMeasure μ] in
theorem lower_all (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (hc : 0 < c)
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0)) (hconstant : a < 16*cStar/c^2) :
    ∀ᶠ n in atTop, ∀ (μ : Measure Ω) [IsFiniteMeasure μ] (T o : ℝ) (ht : 0 < T),
      0 ≤ o → ∀ E : Set (Ω × View), MeasurableSet E →
      (∀ y ∈ E, inside T (L n) (B n) (V n) y.2.2) →
      a * rare (x n) * (μ.prod wiener).real (base ht o E) ≤
        (μ.prod (wiener.prod wiener)).real (hits ht (L n) (x n) o (C n) 0 E) := by
  filter_upwards [ScanReveal.lower hL hx hs hc hC hb hv hconstant] with n hn μ hμ T o ht ho E he hg
  have hh := hits_meas ht (L n) (x n) o (C n) 0 he
  have he' := base_meas ht o he
  rw [prod_real hh,prod_real he',← integral_const_mul]
  refine integral_mono ((Measure.integrable_measure_prodMk_left he' (measure_ne_top _ _)).const_mul _)
    (Measure.integrable_measure_prodMk_left hh (measure_ne_top _ _)) ?_
  exact fun d => hn _ _ ht ho _ (measurable_prodMk_left (x := d) he)
    (fun y hy => hg (d,y) hy)

theorem lower (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (hc : 0 < c)
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0)) (hconstant : a < 16*cStar/c^2) :
    ∀ᶠ n in atTop, ∀ (T o : ℝ) (ht : 0 < T), 0 ≤ o → ∀ E : Set (Ω × View), MeasurableSet E →
      (∀ y ∈ E, inside T (L n) (B n) (V n) y.2.2) →
      a * rare (x n) * (μ.prod wiener).real (base ht o E) ≤
        (μ.prod (wiener.prod wiener)).real (hits ht (L n) (x n) o (C n) 0 E) :=
  (lower_all (Ω := Ω) hL hx hs hc hC hb hv hconstant).mono fun _ hn => hn μ


/-- Measurable replacement from inside so every pointwise restriction
on the marks is preserved. -/
private theorem replace_event (ht : 0 < T) (L x o c B : ℝ)
    (he : NullMeasurableSet E (μ.prod (wiener.map (seen ht o)))) :
    ∃ F : Set (Ω × View), MeasurableSet F ∧ F ⊆ E ∧
      base ht o F =ᵐ[μ.prod wiener] base ht o E ∧
      hits ht L x o c B F =ᵐ[μ.prod (wiener.prod wiener)] hits ht L x o c B E := by
  let ν := μ.prod (wiener.map (seen ht o))
  let F := (toMeasurable ν Eᶜ)ᶜ
  have hs : F ⊆ E := fun y hy => by
    by_contra h
    exact hy (subset_toMeasurable ν Eᶜ h)
  have hmap : MeasurePreserving (seen ht o) wiener (wiener.map (seen ht o)) :=
    ⟨seen_meas ht o,rfl⟩
  have ha := (MeasurePreserving.id μ).prod hmap
  have hb : base ht o F =ᵐ[μ.prod wiener] base ht o E :=
    ha.quasiMeasurePreserving.preimage_ae_eq he.compl_toMeasurable_compl_ae_eq
  refine ⟨F,(measurableSet_toMeasurable ..).compl,hs,hb,?_⟩
  have hfst : MeasurePreserving Prod.fst (wiener.prod wiener) wiener :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  have hp := ((MeasurePreserving.id μ).prod hfst).quasiMeasurePreserving.preimage_ae_eq hb
  filter_upwards [hp] with q hq
  have hi : (q.1,seen ht o q.2.1) ∈ F ↔ (q.1,seen ht o q.2.1) ∈ E := hq
  exact and_congr_left' hi

theorem base_nullMeas (ht : 0 < T) (o : ℝ)
    (he : NullMeasurableSet E (μ.prod (wiener.map (seen ht o)))) :
    NullMeasurableSet (base ht o E) (μ.prod wiener) := by
  obtain ⟨_,hf,_,hb,_⟩ := replace_event ht 0 0 o 0 0 he
  exact (base_meas ht o hf).nullMeasurableSet.congr hb

theorem hits_nullMeas (ht : 0 < T) (L x o c B : ℝ)
    (he : NullMeasurableSet E (μ.prod (wiener.map (seen ht o)))) :
    NullMeasurableSet (hits ht L x o c B E) (μ.prod (wiener.prod wiener)) := by
  obtain ⟨_,hf,_,_,hh⟩ := replace_event ht L x o c B he
  exact (hits_meas ht L x o c B hf).nullMeasurableSet.congr hh

omit [IsFiniteMeasure μ] in
theorem upper_null_all (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (hc : 0 < c)
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0)) (hconstant : 16*cStar/c^2 < b) :
    ∀ᶠ n in atTop, ∀ (μ : Measure Ω) [IsFiniteMeasure μ] (T o : ℝ) (ht : 0 < T),
      0 ≤ o → ∀ E : Set (Ω × View),
      NullMeasurableSet E (μ.prod (wiener.map (seen ht o))) →
      (∀ y ∈ E, good T (L n) (V n) y.2.2) →
      (μ.prod (wiener.prod wiener)).real (hits ht (L n) (x n) o (C n) (B n) E) ≤
        b * rare (x n) * (μ.prod wiener).real (base ht o E) := by
  filter_upwards [upper_all (Ω := Ω) hL hx hs hc hC hb hv hconstant]
    with n hn μ hμ T o ht ho E he hg
  obtain ⟨F,hf,hsub,hb',hh⟩ := replace_event ht (L n) (x n) o (C n) (B n) he
  rw [← measureReal_congr hb',← measureReal_congr hh]
  exact hn μ T o ht ho F hf fun y hy => hg y (hsub hy)

theorem upper_null (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (hc : 0 < c)
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0)) (hconstant : 16*cStar/c^2 < b) :
    ∀ᶠ n in atTop, ∀ (T o : ℝ) (ht : 0 < T), 0 ≤ o → ∀ E : Set (Ω × View),
      NullMeasurableSet E (μ.prod (wiener.map (seen ht o))) →
      (∀ y ∈ E, good T (L n) (V n) y.2.2) →
      (μ.prod (wiener.prod wiener)).real (hits ht (L n) (x n) o (C n) (B n) E) ≤
        b * rare (x n) * (μ.prod wiener).real (base ht o E) :=
  (upper_null_all (Ω := Ω) hL hx hs hc hC hb hv hconstant).mono fun _ hn => hn μ

omit [IsFiniteMeasure μ] in
theorem lower_null_all (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (hc : 0 < c)
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0)) (hconstant : a < 16*cStar/c^2) :
    ∀ᶠ n in atTop, ∀ (μ : Measure Ω) [IsFiniteMeasure μ] (T o : ℝ) (ht : 0 < T),
      0 ≤ o → ∀ E : Set (Ω × View),
      NullMeasurableSet E (μ.prod (wiener.map (seen ht o))) →
      (∀ y ∈ E, inside T (L n) (B n) (V n) y.2.2) →
      a * rare (x n) * (μ.prod wiener).real (base ht o E) ≤
        (μ.prod (wiener.prod wiener)).real (hits ht (L n) (x n) o (C n) 0 E) := by
  filter_upwards [lower_all (Ω := Ω) hL hx hs hc hC hb hv hconstant]
    with n hn μ hμ T o ht ho E he hg
  obtain ⟨F,hf,hsub,hb',hh⟩ := replace_event ht (L n) (x n) o (C n) 0 he
  rw [← measureReal_congr hb',← measureReal_congr hh]
  exact hn μ T o ht ho F hf fun y hy => hg y (hsub hy)

theorem lower_null (hL : Tendsto L atTop atTop) (hx : Tendsto x atTop atTop)
    (hs : Tendsto (fun n => x n / L n) atTop (𝓝 0)) (hc : 0 < c)
    (hC : Tendsto C atTop (𝓝 c)) (hb : Tendsto B atTop atTop)
    (hv : Tendsto (fun n => V n / B n) atTop (𝓝 0)) (hconstant : a < 16*cStar/c^2) :
    ∀ᶠ n in atTop, ∀ (T o : ℝ) (ht : 0 < T), 0 ≤ o → ∀ E : Set (Ω × View),
      NullMeasurableSet E (μ.prod (wiener.map (seen ht o))) →
      (∀ y ∈ E, inside T (L n) (B n) (V n) y.2.2) →
      a * rare (x n) * (μ.prod wiener).real (base ht o E) ≤
        (μ.prod (wiener.prod wiener)).real (hits ht (L n) (x n) o (C n) 0 E) :=
  (lower_null_all (Ω := Ω) hL hx hs hc hC hb hv hconstant).mono fun _ hn => hn μ

end OracleCount.Penalised.Extreme.Fast.ScanExternal
