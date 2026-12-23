module

public import PhiFinite.LevelErr
public import PhiFinite.LevOutside
import Mathlib.Tactic

/-! # The means over all levels of one window

9.7(b) of `oracle/notes/phi-law-finite.md`, integrated over the kink sizes u in (s, U). For each
fixed u the level is a function of the outside, so `level_err` applies. A window is firm, or near,
or does not reach the level. If it is firm, then the loss does not depend on the level. So the loss
over the level differs from the loss in the firm windows only on the near ones (`level_lint`).
`level_means` is the integral over u, by Tonelli. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

variable {δ h T x y : ℝ} {a N : ℕ} {m : (ℕ → ℝ) → ℝ}

theorem gap_nonneg (a N : ℕ) (g : ℕ → ℝ) : 0 ≤ gap a N g := loss_nonneg _ _ _ _

theorem gap_measurable (a N : ℕ) : Measurable (gap a N) :=
  (loss_meas 0 0 _).comp (steps_measurable a)

theorem highEven_measurable (a N : ℕ) : Measurable (highEven a N) :=
  (topPar_measurable 0 0 _).comp (steps_measurable a)

theorem gap_integrable (a : ℕ) (hN : 0 < N) : Integrable (gap a N) gaussLaw := by
  obtain ⟨C, -, h1⟩ := osc_four
  have h2 : Integrable (fun s => 1 + (osc N s)^4) gaussLaw :=
    (integrable_const _).add (h1 N hN).1
  refine (steps_int h2 a).1.mono' (gap_measurable a N).aestronglyMeasurable
    (ae_of_all _ fun g => ?_)
  rw [Real.norm_of_nonneg (gap_nonneg a N g)]
  have h3 : gap a N g ≤ osc N (stepsFrom a g) := gap_le_osc N _
  nlinarith [sq_nonneg (osc N (stepsFrom a g)^2-1), sq_nonneg (osc N (stepsFrom a g)-1)]

/-- The lower integral over a set of paths. -/
theorem gap_lint (hN : 0 < N) {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
    ∫⁻ g, ENNReal.ofReal (A.indicator (gap a N) g) ∂gaussLaw =
      ENNReal.ofReal (∫ g, A.indicator (gap a N) g ∂gaussLaw) :=
  (ofReal_integral_eq_lintegral_ofReal ((gap_integrable a hN).indicator hA)
    (ae_of_all _ fun g => indicator_nonneg (fun g _ => gap_nonneg a N g) g)).symm

/-- One level. -/
theorem level_lint (hN : 0 < N) (hh : 0 ≤ h) (hδ : 0 < δ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : Measurable m) (hm0 : ∀ g, 0 ≤ m g) (H : LevelErr δ h T x y a N m) :
    let live := gaussLaw.real {g | m g < high a N g}
    (∫⁻ g, ENNReal.ofReal ({g | m g ≤ high a N g + h ∧ highEven a N g ≤ m g + h}.indicator
      (fun _ => 1) g) ∂gaussLaw ≤ ENNReal.ofReal (y*(N*δ))) ∧
    (∫⁻ g, ENNReal.ofReal ({g | m g ≤ high a N g + h}.indicator (gap a N) g) ∂gaussLaw ≤
      ENNReal.ofReal (gammaTwo * live) + ENNReal.ofReal (2*y*(N*δ))) ∧
    (ENNReal.ofReal (gammaTwo * live) ≤ ∫⁻ g, ENNReal.ofReal
      ({g | m g + h < highEven a N g}.indicator (gap a N) g) ∂gaussLaw +
        ENNReal.ofReal (2*y*(N*δ))) ∧
    ∫⁻ g, ENNReal.ofReal ({g | m g + h < highEven a N g ∧ T < gap a N g}.indicator
      (gap a N) g) ∂gaussLaw ≤ ENNReal.ofReal (x * live) + ENNReal.ofReal (y*(N*δ)) := by
  intro live
  obtain ⟨h1, h2, h3, h4⟩ := H
  have hz : 0 ≤ y*(N*δ) := by positivity
  have hl : 0 ≤ live := measureReal_nonneg
  have hg := gammaTwo_pos
  have ms := steps_measurable a
  have mhi : Measurable (high a N) := (top_measurable 0 _).comp ms
  have mev := highEven_measurable a N
  let near : Set (ℕ → ℝ) := {g | m g ≤ high a N g + h ∧ highEven a N g ≤ m g + h}
  have mnear : MeasurableSet near := (measurableSet_le hm (mhi.add_const h)).inter
    (measurableSet_le mev (hm.add_const h))
  have mA : MeasurableSet {g | m g ≤ high a N g + h} := measurableSet_le hm (mhi.add_const h)
  have mF : MeasurableSet {g | m g + h < highEven a N g} := measurableSet_lt (hm.add_const h) mev
  have mT : MeasurableSet {g | m g + h < highEven a N g ∧ T < gap a N g} :=
    mF.inter (measurableSet_lt measurable_const (gap_measurable a N))
  have hge (g : ℕ → ℝ) : highEven a N g ≤ high a N g := topPar_le_top _ _ _ _
  let V (g : ℕ → ℝ) : ℝ := loss 0 (m g) (stepsFrom a g) (N-1)
  have hV0 (g : ℕ → ℝ) : 0 ≤ V g := loss_nonneg _ _ _ _
  have hV (g : ℕ → ℝ) : V g ≤ gap a N g := loss_anti 0 (hm0 g) _ _
  have mV : Measurable V := (loss_measurable 0 (N-1)).comp (hm.prodMk ms)
  have iV : Integrable V gaussLaw := (gap_integrable a hN).mono' mV.aestronglyMeasurable
    (ae_of_all _ fun g => by rw [Real.norm_of_nonneg (hV0 g)]; exact hV g)
  have ind {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
      Integrable (fun g => A.indicator (gap a N) g) gaussLaw := (gap_integrable a hN).indicator hA
  have h1' := abs_le.1 h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e (g : ℕ → ℝ) : ENNReal.ofReal (near.indicator (fun _ => 1) g) = near.indicator 1 g := by
      by_cases h5 : g ∈ near
      · rw [indicator_of_mem h5, indicator_of_mem h5, ENNReal.ofReal_one]; rfl
      · rw [indicator_of_notMem h5, indicator_of_notMem h5, ENNReal.ofReal_zero]
    change ∫⁻ g, ENNReal.ofReal (near.indicator (fun _ => 1) g) ∂gaussLaw ≤ _
    simp only [e]
    rw [lintegral_indicator_one mnear, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal h2
  · rw [gap_lint hN mA, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : ∫ g, {g | m g ≤ high a N g + h}.indicator (gap a N) g ∂gaussLaw ≤
        ∫ g, (V g + near.indicator (gap a N) g) ∂gaussLaw := by
      refine integral_mono (ind mA) (iV.add (ind mnear)) fun g => ?_
      change {g | m g ≤ high a N g + h}.indicator (gap a N) g ≤ V g + near.indicator (gap a N) g
      by_cases h6 : m g ≤ high a N g + h
      · rw [indicator_of_mem (show g ∈ {g | m g ≤ high a N g + h} from h6)]
        by_cases h7 : highEven a N g ≤ m g + h
        · rw [indicator_of_mem (show g ∈ near from ⟨h6, h7⟩)]
          linarith [hV0 g]
        · have h8 : V g = gap a N g := loss_level (hm0 g) (by
            change m g ≤ highEven a N g; linarith)
          rw [h8]
          exact le_add_of_nonneg_right (indicator_nonneg (fun g _ => gap_nonneg a N g) g)
      · rw [indicator_of_notMem (show g ∉ {g | m g ≤ high a N g + h} from h6)]
        exact add_nonneg (hV0 g) (indicator_nonneg (fun g _ => gap_nonneg a N g) g)
    rw [integral_add iV (ind mnear)] at h5
    linarith [h1'.2]
  · have i0 : 0 ≤ ∫ g, {g | m g + h < highEven a N g}.indicator (gap a N) g ∂gaussLaw :=
      integral_nonneg fun g => indicator_nonneg (fun g _ => gap_nonneg a N g) g
    rw [gap_lint hN mF, ← ENNReal.ofReal_add i0 (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : ∫ g, V g ∂gaussLaw ≤ ∫ g, ({g | m g + h < highEven a N g}.indicator (gap a N) g +
        near.indicator (gap a N) g) ∂gaussLaw := by
      refine integral_mono iV ((ind mF).add (ind mnear)) fun g => ?_
      change V g ≤ {g | m g + h < highEven a N g}.indicator (gap a N) g +
        near.indicator (gap a N) g
      have n1 : 0 ≤ near.indicator (gap a N) g :=
        indicator_nonneg (fun g _ => gap_nonneg a N g) g
      by_cases h6 : m g + h < highEven a N g
      · rw [indicator_of_mem (show g ∈ {g | m g + h < highEven a N g} from h6)]
        linarith [hV g]
      · rw [indicator_of_notMem (show g ∉ {g | m g + h < highEven a N g} from h6), zero_add]
        by_cases h7 : m g < high a N g
        · rw [indicator_of_mem (show g ∈ near from ⟨by linarith, not_lt.1 h6⟩)]
          exact hV g
        · have h8 : V g = 0 := loss_dead fun h9 => h7 ((live_high (hm0 g) _ _).1 h9)
          rw [h8]; exact n1
    rw [integral_add (ind mF) (ind mnear)] at h5
    linarith [h1'.1]
  · rw [gap_lint hN mT, ← ENNReal.ofReal_add (by positivity) hz]
    exact ENNReal.ofReal_le_ofReal h4

/-- Tonelli for a set of pairs (u, g). -/
theorem level_swap {A : Set (ℝ × (ℕ → ℝ))} (hA : MeasurableSet A) {D : (ℕ → ℝ) → ℝ}
    (hD : Measurable D) (s U : ℝ) :
    ∫⁻ g, (∫⁻ u in Ioo s U, ENNReal.ofReal ({u | (u, g) ∈ A}.indicator (fun _ => D g) u))
      ∂gaussLaw = ∫⁻ u in Ioo s U, (∫⁻ g, ENNReal.ofReal ({g | (u, g) ∈ A}.indicator D g)
        ∂gaussLaw) := by
  have h1 : Measurable fun p : (ℕ → ℝ) × ℝ =>
      ENNReal.ofReal (A.indicator (fun q => D q.2) (p.2, p.1)) :=
    (((hD.comp measurable_snd).indicator hA).comp measurable_swap).ennreal_ofReal
  exact lintegral_lintegral_swap h1.aemeasurable

theorem const_lint {s U z : ℝ} (hz : 0 ≤ z) :
    ∫⁻ _u in Ioo s U, ENNReal.ofReal z = ENNReal.ofReal (z*(U-s)) := by
  rw [setLIntegral_const, Real.volume_Ioo, ENNReal.ofReal_mul hz]

/-- `level_lint` over all levels, for any family of levels. -/
theorem level_over {l : ℝ → (ℕ → ℝ) → ℝ} {s U y' : ℝ} (hN : 0 < N) (hh : 0 ≤ h) (hδ : 0 < δ)
    (hx : 0 ≤ x) (hy' : 0 ≤ y') (hsU : s < U) (hyy : 2*y'*(U-s) ≤ y)
    (ml : Measurable fun p : ℝ × (ℕ → ℝ) => l p.1 p.2) (hl : ∀ u g, 0 ≤ l u g)
    (H : ∀ u ∈ Ioo s U, LevelErr δ h T x y' a N (l u)) :
    let J := ∫ u in s..U, gaussLaw.real {g | l u g < high a N g}
    (∫⁻ g, volume {u | u ∈ Ioo s U ∧ l u g ≤ high a N g + h ∧
        highEven a N g ≤ l u g + h} ∂gaussLaw ≤ ENNReal.ofReal (y * (N*δ))) ∧
    (∫⁻ g, (∫⁻ u in Ioo s U, ENNReal.ofReal ({u | l u g ≤ high a N g + h}.indicator
        (fun _ => gap a N g) u)) ∂gaussLaw ≤ ENNReal.ofReal (gammaTwo * J + y * (N*δ))) ∧
    (ENNReal.ofReal (gammaTwo * J - y * (N*δ)) ≤ ∫⁻ g, (∫⁻ u in Ioo s U, ENNReal.ofReal
        ({u | l u g + h < highEven a N g}.indicator (fun _ => gap a N g) u)) ∂gaussLaw) ∧
    (∫⁻ g, (∫⁻ u in Ioo s U, ENNReal.ofReal ({u | l u g + h < highEven a N g ∧
        T < gap a N g}.indicator (fun _ => gap a N g) u)) ∂gaussLaw ≤
          ENNReal.ofReal (x * J + y * (N*δ))) := by
  intro J
  have hUs : 0 < U - s := by linarith
  have hy : 0 ≤ y := (mul_nonneg (by positivity) hUs.le).trans hyy
  have L (u : ℝ) (hu : u ∈ Ioo s U) := level_lint hN hh hδ hx hy'
    (ml.comp measurable_prodMk_left) (hl u) (H u hu)
  -- the mean over u of the probability to pass
  let P (u : ℝ) : ℝ := gaussLaw.real {g | l u g < high a N g}
  have mhi : Measurable fun p : ℝ × (ℕ → ℝ) => high a N p.2 :=
    ((top_measurable 0 _).comp (steps_measurable a)).comp measurable_snd
  have mev : Measurable fun p : ℝ × (ℕ → ℝ) => highEven a N p.2 :=
    (highEven_measurable a N).comp measurable_snd
  have mP : Measurable P := (measurable_measure_prodMk_left (ν := gaussLaw)
    (measurableSet_lt ml mhi)).ennreal_toReal
  have hP (u : ℝ) : 0 ≤ P u := measureReal_nonneg
  have iP : IntegrableOn P (Ioo s U) := by
    refine Integrable.of_bound mP.aestronglyMeasurable 1 (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (hP u)]; exact measureReal_le_one
  have hJ : J = ∫ u in Ioo s U, P u := by
    rw [← integral_Ioc_eq_integral_Ioo]; exact intervalIntegral.integral_of_le hsU.le
  have hJ0 : 0 ≤ J := by rw [hJ]; exact integral_nonneg hP
  have PJ {t : ℝ} (ht : 0 ≤ t) :
      ∫⁻ u in Ioo s U, ENNReal.ofReal (t * P u) = ENNReal.ofReal (t*J) := by
    rw [hJ, ← integral_const_mul]
    exact (ofReal_integral_eq_lintegral_ofReal (iP.const_mul t)
      (ae_of_all _ fun u => mul_nonneg ht (hP u))).symm
  have hd : 0 ≤ N*δ := by positivity
  have hg := gammaTwo_pos
  have mPt (t : ℝ) : Measurable fun u => ENNReal.ofReal (t * P u) := (mP.const_mul t).ennreal_ofReal
  have c1 : ENNReal.ofReal (y'*(N*δ)*(U-s)) ≤ ENNReal.ofReal (y*(N*δ)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    calc y'*(N*δ)*(U-s) = y'*(U-s)*(N*δ) := by ring
      _ ≤ y*(N*δ) := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hy' hUs.le]) hd
  have c2 : ENNReal.ofReal (2*y'*(N*δ)*(U-s)) ≤ ENNReal.ofReal (y*(N*δ)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    calc 2*y'*(N*δ)*(U-s) = 2*y'*(U-s)*(N*δ) := by ring
      _ ≤ y*(N*δ) := mul_le_mul_of_nonneg_right hyy hd
  have mA : MeasurableSet {p : ℝ × (ℕ → ℝ) | l p.1 p.2 ≤ high a N p.2 + h} :=
    measurableSet_le ml (mhi.add_const h)
  have mF : MeasurableSet {p : ℝ × (ℕ → ℝ) | l p.1 p.2 + h < highEven a N p.2} :=
    measurableSet_lt (ml.add_const h) mev
  have mE : MeasurableSet {p : ℝ × (ℕ → ℝ) | highEven a N p.2 ≤ l p.1 p.2 + h} :=
    measurableSet_le mev (ml.add_const h)
  have mT : MeasurableSet {p : ℝ × (ℕ → ℝ) | T < gap a N p.2} :=
    measurableSet_lt measurable_const ((gap_measurable a N).comp measurable_snd)
  have mg := gap_measurable a N
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e (g : ℕ → ℝ) : volume {u | u ∈ Ioo s U ∧ l u g ≤ high a N g + h ∧
        highEven a N g ≤ l u g + h} = ∫⁻ u in Ioo s U, ENNReal.ofReal
          ({u | l u g ≤ high a N g + h ∧ highEven a N g ≤ l u g + h}.indicator
            (fun _ => 1) u) := by
      let B : Set ℝ := {u | l u g ≤ high a N g + h ∧ highEven a N g ≤ l u g + h}
      have mB : MeasurableSet B := measurable_prodMk_right (mA.inter mE)
      have e1 (u : ℝ) : ENNReal.ofReal (B.indicator (fun _ => 1) u) = B.indicator 1 u := by
        by_cases h5 : u ∈ B
        · rw [indicator_of_mem h5, indicator_of_mem h5, ENNReal.ofReal_one]; rfl
        · rw [indicator_of_notMem h5, indicator_of_notMem h5, ENNReal.ofReal_zero]
      change _ = ∫⁻ u in Ioo s U, ENNReal.ofReal (B.indicator (fun _ => 1) u)
      simp only [e1]
      rw [lintegral_indicator_one mB, Measure.restrict_apply mB, inter_comm]
      rfl
    simp only [e]
    refine (level_swap (mA.inter mE) (D := fun _ => 1) measurable_const s U).trans_le ?_
    refine (setLIntegral_mono measurable_const fun u hu => (L u hu).1).trans ?_
    rw [const_lint (by positivity)]
    exact c1
  · refine (level_swap mA mg s U).trans_le ?_
    refine (setLIntegral_mono ((mPt _).add_const _) fun u hu => (L u hu).2.1).trans ?_
    rw [lintegral_add_left (mPt _), PJ hg.le, const_lint (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add le_rfl c2
  · refine le_trans ?_ (level_swap mF mg s U).ge
    rw [ENNReal.ofReal_sub _ (by positivity), tsub_le_iff_right, ← PJ hg.le]
    refine (setLIntegral_mono' measurableSet_Ioo fun u hu => (L u hu).2.2.1).trans ?_
    rw [lintegral_add_right _ measurable_const, const_lint (by positivity)]
    exact add_le_add le_rfl c2
  · refine (level_swap (mF.inter mT) mg s U).trans_le ?_
    refine (setLIntegral_mono ((mPt _).add_const _) fun u hu => (L u hu).2.2.2).trans ?_
    rw [lintegral_add_left (mPt _), PJ hx, const_lint (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add le_rfl c1

theorem level_slice {l : ℝ → (ℕ → ℝ) → ℝ} (ml : Measurable fun p : ℝ × (ℕ → ℝ) => l p.1 p.2)
    (u : ℝ) : Measurable (l u) := ml.comp measurable_prodMk_left

/-- **The means of `level_err` over the levels of all u in (s, U)**, for one window. -/
theorem level_means : ∀ x : ℝ, 0 < x → ∃ T : ℝ, 0 < T ∧ ∀ e ρ s U Y h K w : ℝ, 0 < e → e ≤ 1 →
    0 < s → s < U → 1 ≤ Y → 1 ≤ h → 0 < K → 0 < w → ∀ y : ℝ, 0 < y → ∃ N₀ : ℕ, ∀ N : ℕ,
    N₀ ≤ N → 0 < N → Even N → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (M c : ℕ) (S : Set ℕ), 0 < δ →
      δ ≤ δ₀ → Even M → (c+1)*N ≤ M → (∀ k ∈ S, Odd k) →
      (∀ g, Quiet δ Y (c*N) g → LevelUnder δ e ρ s U Y h K w S (c*N) N M g) →
      let l := fun u g => lev δ e ρ Y S (c*N) N M u g
      let J := ∫ u in s..U, gaussLaw.real {g | l u g < high (c*N) N g}
      (∫⁻ g, volume {u | u ∈ Ioo s U ∧ l u g ≤ high (c*N) N g + h ∧
          highEven (c*N) N g ≤ l u g + h} ∂gaussLaw ≤ ENNReal.ofReal (y * (N*δ))) ∧
      (∫⁻ g, (∫⁻ u in Ioo s U, ENNReal.ofReal ({u | l u g ≤ high (c*N) N g + h}.indicator
          (fun _ => gap (c*N) N g) u)) ∂gaussLaw ≤ ENNReal.ofReal (gammaTwo * J + y * (N*δ))) ∧
      (ENNReal.ofReal (gammaTwo * J - y * (N*δ)) ≤ ∫⁻ g, (∫⁻ u in Ioo s U, ENNReal.ofReal
          ({u | Firm δ e ρ Y h S (c*N) N M u g}.indicator (fun _ => gap (c*N) N g) u)) ∂gaussLaw) ∧
      (∫⁻ g, (∫⁻ u in Ioo s U, ENNReal.ofReal ({u | Firm δ e ρ Y h S (c*N) N M u g ∧
          T < gap (c*N) N g}.indicator (fun _ => gap (c*N) N g) u)) ∂gaussLaw ≤
            ENNReal.ofReal (x * J + y * (N*δ))) := by
  intro x hx
  obtain ⟨T, hT, H⟩ := level_err x hx
  refine ⟨T, hT, fun e ρ s U Y h K w he he1 hs hsU hY hh hK hw y hy => ?_⟩
  have hUs : 0 < U - s := by linarith
  obtain ⟨y', hy', hyy⟩ : ∃ y' : ℝ, 0 < y' ∧ 2*y'*(U-s) ≤ y :=
    ⟨y/(2*(U-s)), by positivity, le_of_eq (by field_simp)⟩
  obtain ⟨N₀, H⟩ := H K w h Y hK hw hh hY y' hy'
  refine ⟨N₀, fun N hN₀ hN hN2 => ?_⟩
  obtain ⟨δ₀, hδ₀, H⟩ := H N hN₀ hN hN2
  refine ⟨δ₀, hδ₀, fun δ M c S hδ hδ' hM hc hS hU => ?_⟩
  have ml := lev_measurable hδ he ρ Y S (c*N) N M
  have h0 := fun u g => lev_nonneg hδ e ρ Y S (c*N) N M u g
  exact level_over (l := fun u g => lev δ e ρ Y S (c*N) N M u g) hN (by linarith) hδ hx.le hy'.le
    hsU hyy ml h0 fun u hu => H δ (c*N) _ hδ hδ' (hN2.mul_left c)
      (level_slice (l := fun u g => lev δ e ρ Y S (c*N) N M u g) ml u) (h0 u)
      (fun g g' => lev_bend hδ he ρ Y hS hN hN2 hM hc u g g') fun g hg => hU g hg u hu

end OracleCount.PhiFinite
