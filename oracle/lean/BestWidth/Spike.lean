module
public import BestWidth.GoodBlock
public import Penalised.Translate
import Mathlib.Tactic

/-! Quantitative translation by a hinge at any time up to 24, as in Penalised/Translate.lean, and by a triangle. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

private theorem endpoint_density {A M : ℝ} (ha : 0 ≤ A) {r : ℝ≥0}
    (hr : 0 < r) (hr' : (r:ℝ) ≤ 24) {m : ℝ} (hm : |m| ≤ M) {x : ℝ} (hx : |x| ≤ A) :
    ENNReal.ofReal (Real.exp (-(A*M + 12*M^2))) * gaussianPDF 0 r x ≤
      gaussianPDF (0-m*r) r x := by
  unfold gaussianPDF
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  unfold gaussianPDFReal
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hr₀ : (0:ℝ) < r := hr
  have hp : x*m ≤ A*M :=
    (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have hsq : m^2 ≤ M^2 := by
    rw [← sq_abs m]
    gcongr
  have hk : m^2 * (r:ℝ) ≤ M^2 * 24 := by gcongr
  rw [show -(x - (0 - m * (r:ℝ))) ^ 2 / (2 * (r:ℝ)) =
      -(x - 0)^2 / (2*(r:ℝ)) - x*m - m^2*(r:ℝ)/2 by field_simp; ring]
  linarith

private theorem endpoint_shift {A M : ℝ} (ha : 0 ≤ A) {r : ℝ≥0}
    (hr : 0 < r) (hr' : (r:ℝ) ≤ 24) {m : ℝ} (hm : |m| ≤ M)
    (s : Set ℝ) (hs : MeasurableSet s) (hb : ∀ x ∈ s, |x| ≤ A) :
    ENNReal.ofReal (Real.exp (-(A*M + 12*M^2))) * gaussianReal 0 r s ≤
      gaussianReal 0 r ((fun x => x - m*r) ⁻¹' s) := by
  rw [← Measure.map_apply (show Measurable (fun x : ℝ => x - m*r) by fun_prop) hs,
    gaussianReal_map_sub_const, gaussianReal_apply _ hr.ne', gaussianReal_apply _ hr.ne',
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  exact endpoint_density ha hr hr' hm (hb x hx)

private def bridgePart (r : ℝ) (W : Path) := W - (W r / r) • probe r

private theorem pair_law {r : ℝ≥0} (hr : 0 < r) :
    wiener.map (fun W => (bridgePart r W, W r)) =
      (wiener.map (bridgePart r)).prod (gaussianReal 0 r) := by
  have hr' : (0:ℝ) < r := hr
  have hf : Measurable (bridgePart r) := by
    apply Continuous.measurable
    unfold bridgePart
    fun_prop
  have hg : Measurable (fun W : Path => W r) := ContinuousMap.measurable_eval _
  have hi : IndepFun (bridgePart r) (fun W : Path => W r) wiener := by
    have hi' := (bridge_independent hr').comp measurable_id
      (show Measurable (fun x : ℝ => x * r) by fun_prop)
    simp only [Function.comp_def, id_eq, div_mul_cancel₀ _ hr'.ne'] at hi'
    exact hi'
  have hl : wiener.map (fun W : Path => W r) = gaussianReal 0 r :=
    (wiener_brownian.toIsPreBrownianReal.hasLaw_eval r).map_eq
  rw [IndepFun.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable hi, hl]

private def restore (r : ℝ) (z : Path × ℝ) : Path :=
  z.1 + (z.2 / r) • probe r

private theorem product_lower {A M : ℝ} (ha : 0 ≤ A) {r : ℝ≥0}
    (hr : 0 < r) (hr' : (r:ℝ) ≤ 24) {m : ℝ} (hm : |m| ≤ M)
    (s : Set (Path × ℝ)) (hs : MeasurableSet s) (hb : ∀ z ∈ s, |z.2| ≤ A) (ν : Measure Path) :
    ENNReal.ofReal (Real.exp (-(A*M + 12*M^2))) * (ν.prod (gaussianReal 0 r)) s ≤
      (ν.prod (gaussianReal 0 r)) ((fun z => (z.1, z.2 - m*r)) ⁻¹' s) := by
  have ht : Measurable (fun z : Path × ℝ => (z.1, z.2 - m*r)) := by fun_prop
  rw [Measure.prod_apply hs, Measure.prod_apply (hs.preimage ht),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro W
  exact endpoint_shift ha hr hr' hm (Prod.mk W ⁻¹' s)
    (hs.preimage (measurable_const.prodMk measurable_id)) (fun x hx => hb (W,x) hx)

/-- Adding a multiple of min(x,r) changes probabilities by a bounded factor. -/
theorem probe_far (A M : ℝ) (ha : 0 ≤ A) (_hm : 0 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ r m : ℝ, 0 < r → r ≤ 24 → |m| ≤ M →
      ∀ E : Set Path, MeasurableSet E → (∀ W ∈ E, |W r| ≤ A) →
        c * wiener.real E ≤ wiener.real ((fun W : Path => W + m • probe r) '' E) := by
  refine ⟨_, Real.exp_pos (-(A*M + 12*M^2)), ?_⟩
  intro r m h₀ h₁ h₂ E he hE
  have hr : 0 < r := h₀
  let u : ℝ≥0 := ⟨r,hr.le⟩
  let s := restore r ⁻¹' E ∩ {z : Path × ℝ | |z.2| ≤ A}
  have hs : MeasurableSet s := by
    have hR : Measurable (restore r) := by
      apply Continuous.measurable
      unfold restore
      fun_prop
    exact (he.preimage hR).inter (measurableSet_le (by fun_prop) measurable_const)
  have h := product_lower ha (r := u) hr h₁ h₂ s hs (fun z hz => hz.2) (wiener.map (bridgePart r))
  let f := fun W : Path => (bridgePart r W, W r)
  have hf : Measurable f := by
    apply Continuous.measurable
    unfold f bridgePart
    fun_prop
  have ht : Measurable (fun z : Path × ℝ => (z.1, z.2 - m*(u:ℝ))) := by fun_prop
  have hl : wiener.map f = (wiener.map (bridgePart r)).prod (gaussianReal 0 u) :=
    pair_law (r := u) hr
  rw [← hl, Measure.map_apply hf hs, Measure.map_apply hf (hs.preimage ht)] at h
  have pre : f ⁻¹' s = E := by
    ext W
    change restore r (f W) ∈ E ∧ |W r| ≤ A ↔ W ∈ E
    simp only [restore, f, bridgePart, sub_add_cancel]
    exact ⟨And.left,fun hw => ⟨hw,hE W hw⟩⟩
  rw [pre] at h
  have incl : f ⁻¹' ((fun z : Path × ℝ => (z.1,z.2-m*r)) ⁻¹' s) ⊆
      (fun W : Path => W + m • probe r) '' E := by
    intro W hW
    refine ⟨restore r (bridgePart r W,W r-m*r),hW.1,?_⟩
    simp only [restore,bridgePart,sub_div,mul_div_cancel_right₀ _ hr.ne',sub_smul]
    abel
  have hh := ENNReal.toReal_mono (measure_ne_top wiener _) (h.trans (measure_mono incl))
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] using hh

/-- A triangle of height one and half-width 1/4. -/
def spike (c x : ℝ) : ℝ := max (1-4*|x-c|) 0

/-- Add a triangle of height m at c. -/
def addSpike (c m : ℝ) (W : Path) : Path :=
  W+(-(4*m)) • probe (c-1/4)+(8*m) • probe c+(-(4*m)) • probe (c+1/4)

theorem addSpike_eq (c m : ℝ) (W : Path) {x : ℝ} (hx : 0 ≤ x) : addSpike c m W x = W x+m*spike c x := by
  have he : spike c x = -4*min x (c-1/4)+8*min x c-4*min x (c+1/4) := by unfold spike; grind
  simp [addSpike,probe,max_eq_left hx,he]
  ring

/-- The path stays within A up to time 24. -/
def farBand (A : ℝ) : Set Path := {W | ∀ t ∈ Icc (0:ℝ) 24, |W t| ≤ A}

private theorem far_step {A B r m : ℝ} {W : Path} (hW : W ∈ farBand A) (hr : 0 < r) (hr' : r ≤ 24) (hm : |m| ≤ B) :
    W+m • probe r ∈ farBand (A+24*B) := by
  intro x hx
  have h : |probe r x| ≤ 24 := by
    simp only [probe,ContinuousMap.coe_mk,max_eq_left hx.1]
    rw [abs_of_nonneg (le_min hx.1 hr.le)]
    exact (min_le_right _ _).trans hr'
  change |W x+m*probe r x| ≤ _
  refine (abs_add_le _ _).trans (add_le_add (hW x hx) ?_)
  rw [abs_mul,mul_comm 24]
  exact mul_le_mul hm h (abs_nonneg _) ((abs_nonneg _).trans hm)

theorem spike_shift {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ k : ℝ, 0 < k ∧ ∀ c m : ℝ, 1 ≤ c → c ≤ 23 → |m| ≤ B → ∀ E : Set Path, MeasurableSet E → E ⊆ farBand A →
      k*wiener.real E ≤ wiener.real (addSpike c m '' E) ∧ MeasurableSet (addSpike c m '' E) ∧
        addSpike c m '' E ⊆ farBand (A+576*B) := by
  obtain ⟨k,hk,h⟩ := probe_far (A+384*B) (8*B) (by positivity) (by positivity)
  refine ⟨k*(k*k),by positivity,?_⟩
  intro c m h1 h2 hm E hE hEA
  have a1 : |-(4*m)| ≤ 8*B := by rw [abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]; linarith [abs_nonneg m]
  have a2 : |8*m| ≤ 8*B := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 8)]; linarith
  let f (r z : ℝ) (W : Path) := W+z • probe r
  have hf {S : Set Path} (hS : MeasurableSet S) (r z : ℝ) : MeasurableSet (f r z '' S) :=
    (MeasurableEquiv.addRight (z • probe r)).measurableSet_image.mpr hS
  have mono {a b : ℝ} (hab : a ≤ b) {S : Set Path} (hS : S ⊆ farBand a) : S ⊆ farBand b :=
    fun W hW t ht => (hS hW t ht).trans hab
  have s1 : f (c-1/4) (-(4*m)) '' E ⊆ farBand (A+24*(8*B)) := by
    rintro _ ⟨W,hW,rfl⟩; exact far_step (hEA hW) (by linarith) (by linarith) a1
  have s2 : f c (8*m) '' (f (c-1/4) (-(4*m)) '' E) ⊆ farBand (A+24*(8*B)+24*(8*B)) := by
    rintro _ ⟨W,hW,rfl⟩; exact far_step (s1 hW) (by linarith) (by linarith) a2
  have s3 : f (c+1/4) (-(4*m)) '' (f c (8*m) '' (f (c-1/4) (-(4*m)) '' E)) ⊆ farBand (A+24*(8*B)+24*(8*B)+24*(8*B)) := by
    rintro _ ⟨W,hW,rfl⟩; exact far_step (s2 hW) (by linarith) (by linarith) a1
  have m1 := hf hE (c-1/4) (-(4*m))
  have m2 := hf m1 c (8*m)
  have m3 := hf m2 (c+1/4) (-(4*m))
  have g1 := h (c-1/4) (-(4*m)) (by linarith) (by linarith) a1 E hE
    fun W hW => (hEA hW _ ⟨by linarith,by linarith⟩).trans (by linarith)
  have g2 := h c (8*m) (by linarith) (by linarith) a2 _ m1
    fun W hW => (s1 hW _ ⟨by linarith,by linarith⟩).trans (by linarith)
  have g3 := h (c+1/4) (-(4*m)) (by linarith) (by linarith) a1 _ m2
    fun W hW => (s2 hW _ ⟨by linarith,by linarith⟩).trans (by linarith)
  have e : addSpike c m '' E = f (c+1/4) (-(4*m)) '' (f c (8*m) '' (f (c-1/4) (-(4*m)) '' E)) := by
    rw [image_image,image_image]; rfl
  rw [e]
  refine ⟨?_,m3,mono (by linarith) s3⟩
  rw [mul_assoc,mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left g1 hk.le).trans g2) hk.le).trans g3

end OracleCount.BestWidth
