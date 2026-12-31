import WindowCuts.Frame
import WindowCuts.GreedyPath

/-! # The greedy tree against the greedy tree that cuts at the middle -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts
open Penalised.Local (Path wiener)

variable {ε l s r t : ℝ} {a c e : Path → ℝ}

/-- The noise of one bin may be drawn afresh. -/
theorem fresh {b : ℝ} (h : 4*b < r) (hs : 0 ≤ s) (hb : 0 ≤ b) {F : Path → ℝ} (hF : Integrable F wiener) :
    Integrable (fun W => ∫ z, F (redraw s r b (W, z)) ∂nor) wiener ∧
      ∫ W, F W ∂wiener = ∫ W, ∫ z, F (redraw s r b (W, z)) ∂nor ∂wiener := by
  have law := redraw_law h hs hb
  have i : Integrable (fun p => F (redraw s r b p)) (wiener.prod nor) := law.integrable_comp_of_integrable hF
  refine ⟨i.integral_prod_left, ?_⟩
  have e := integral_map (φ := redraw s r b) (f := F) law.measurable.aemeasurable (by rw [law.map_eq]; exact hF.aestronglyMeasurable)
  rw [law.map_eq] at e
  rw [← integral_prod _ i, e]

/-- The greedy cut of the random bin. -/
def gfrac (ε : ℝ) (a c : Path → ℝ) (W : Path) : ℝ := knownFrac ε W (a W) (c W)

/-- The cost of the first cut when what is below it costs t. -/
def gstep (ε t : ℝ) (a c : Path → ℝ) (W : Path) : ℝ :=
  stepCost (half (c W-a W) (gfrac ε a c W)) ((c W-a W)^3/12) t (noi W (a W) (c W) (gfrac ε a c W))

/-- The same for the middle cut of a bin of length r. -/
def mstep (r t : ℝ) : ℝ := ∫ z, stepCost (√(r^3)/4) (r^3/12) t z ∂nor

/-- A factor. -/
structure Factor (s r b : ℝ) (e : Path → ℝ) : Prop where
  m : Measurable e
  b : Blind s r b e
  n : ∀ W, 0 ≤ e W
  o : ∀ W, e W ≤ 1

theorem Factor.int {b : ℝ} (E : Factor s r b e) : Integrable e wiener :=
  (integrable_const 1).mono' E.m.aestronglyMeasurable (ae_of_all _ fun W => by rw [Real.norm_of_nonneg (E.n W)]; exact E.o W)

theorem Factor.mul {b : ℝ} (E : Factor s r b e) {f : Path → ℝ} (hf : Integrable f wiener) : Integrable (fun W => e W*f W) wiener :=
  hf.bdd_mul (c := 1) E.m.aestronglyMeasurable (ae_of_all _ fun W => by rw [Real.norm_of_nonneg (E.n W)]; exact E.o W)

/-- Multiplying an inequality by a factor. -/
theorem Factor.le {b : ℝ} (E : Factor s r b e) {f g : Path → ℝ} (hf : Integrable f wiener) (hg : Integrable g wiener)
    (hg0 : ∀ W, 0 ≤ g W) {C x y : ℝ} (h : ∀ W, f W + x ≤ y + C*g W) :
    ∫ W, e W*f W ∂wiener + x*∫ W, e W ∂wiener ≤ y*∫ W, e W ∂wiener + C*∫ W, g W ∂wiener ∨ C < 0 := by
  rcases lt_or_ge C 0 with hC | hC
  · exact Or.inr hC
  left
  have i1 := (E.mul hf).add (E.int.const_mul x)
  have i2 := (E.int.const_mul y).add (hg.const_mul C)
  have := integral_mono i1 i2 fun W => by
    have h1 := mul_le_mul_of_nonneg_left (h W) (E.n W)
    have h2 := mul_le_mul_of_nonneg_right (E.o W) (mul_nonneg hC (hg0 W))
    simp only [Pi.add_apply]
    linarith
  have j1 := integral_add (E.mul hf) (E.int.const_mul x)
  have j2 := integral_add (E.int.const_mul y) (hg.const_mul C)
  simp only [Pi.add_apply] at this j1 j2
  rw [j1, j2, integral_const_mul, integral_const_mul, integral_const_mul] at this
  exact this

theorem small_nonneg (h0 : 0 ≤ ε) (hr : 0 ≤ r) (A : ℝ) : 0 ≤ small ε r A := by unfold small; positivity
theorem rough_nonneg (h0 : 0 ≤ ε) (hr : 0 ≤ r) (A : ℝ) : 0 ≤ rough ε r A := by unfold rough; positivity

section
variable (h0 : 0 < ε) (h1 : ε ≤ 1/8) (hr : 256*ε*l ≤ r) (l0 : 0 < l) (H : Frame ε l s r a c) (E : Factor s r (4*ε*l) e)
include h0 h1 hr l0 H

theorem gfrac_win (W : Path) : gfrac ε a c W ∈ win ε :=
  (known_spec W.continuous (H.lt h0 h1 hr l0 W) h0.le (by linarith)).1

theorem gfrac_meas : Measurable (gfrac ε a c) :=
  known_meas h0.le (by linarith) measurable_id H.am H.cm (H.lt h0 h1 hr l0)

theorem Frame.len (W : Path) : 0 < (c W-a W)^3 ∧ (c W-a W)^3 ≤ 2*r^3 :=
  have C := (H.near h0 h1 hr l0 W).cubes (H.cl W).rl
  ⟨C.2.2, C.2.1⟩

theorem gstep_int (ht : 0 ≤ t) : Integrable (gstep ε t a c) wiener := by
  have mq := gfrac_meas h0 h1 hr l0 H
  have m1 : Measurable fun W : Path => noi W (a W) (c W) (gfrac ε a c W) := noi_meas measurable_id H.am H.cm mq
  have m2 : Measurable fun W : Path => half (c W-a W) (gfrac ε a c W) := half_meas H.am H.cm mq
  have m3 : Measurable (gstep ε t a c) := by
    have := H.am; have := H.cm
    exact Measurable.ite (measurableSet_lt (m1.pow_const 2) (m2.pow_const 2)) ((m1.pow_const 2).add_const t) (by fun_prop)
  refine (integrable_const (2*r^3+t)).mono' m3.aestronglyMeasurable (ae_of_all _ fun W => ?_)
  have L := H.len h0 h1 hr l0 W
  have hw := win_sub (by linarith) (gfrac_win h0 h1 hr l0 H W)
  have hh := half_sq (H.lt h0 h1 hr l0 W) hw
  have q1 : gfrac ε a c W*(1-gfrac ε a c W) ≤ 1 := by nlinarith [sq_nonneg (2*gfrac ε a c W-1)]
  have q2 : (c W-a W)^3*(gfrac ε a c W*(1-gfrac ε a c W)) ≤ (c W-a W)^3*1 := mul_le_mul_of_nonneg_left q1 L.1.le
  unfold gstep stepCost
  split_ifs with hz
  · rw [Real.norm_of_nonneg (by positivity)]; linarith
  · rw [Real.norm_of_nonneg (by linarith)]; linarith

include E

/-- One node in the mean. -/
theorem greedy_node (hs : 0 ≤ s) (hl : r ≤ l) (ht : 0 ≤ t) (ht1 : t ≤ r^3/48) :
    (∀ g : Path → ℝ, Integrable g wiener → (∃ j ∈ win ε, ∀ W, g W ≤ spared ε s r (4*ε*l) (a W) (c W) j W) →
      ∫ W, e W*gstep ε t a c W ∂wiener + ∫ W, e W*g W ∂wiener ≤ mstep r t*∫ W, e W ∂wiener + con l*ε) ∧
    mstep r t*∫ W, e W ∂wiener ≤ ∫ W, e W*gstep ε t a c W ∂wiener + con l*(ε+r^2*√ε) := by
  have b0 : 0 < 4*ε*l := by positivity
  have b4 : 4*(4*ε*l) < r := by linarith
  have r0 : 0 < r := by linarith
  have gi := gstep_int h0 h1 hr l0 H ht
  have F1 := fresh b4 hs b0.le gi
  have F2 := fresh b4 hs b0.le (E.mul gi)
  have same (W : Path) (z : ℝ) : gstep ε t a c (redraw s r (4*ε*l) (W, z)) = greedyStep ε s r (4*ε*l) (a W) (c W) t W z := by
    simp only [gstep, gfrac, greedyStep, best, H.ab.redraw b4 b0.le, H.cb.redraw b4 b0.le]
  have eq : ∫ W, e W*gstep ε t a c W ∂wiener = ∫ W, e W*∫ z, greedyStep ε s r (4*ε*l) (a W) (c W) t W z ∂nor ∂wiener := by
    rw [F2.2]; congr 1; ext W
    simp only [E.b.redraw b4 b0.le, same, integral_const_mul]
  have ig : Integrable (fun W => ∫ z, greedyStep ε s r (4*ε*l) (a W) (c W) t W z ∂nor) wiener := by
    simpa only [same] using F1.1
  have er := errors h0 (by linarith) hs hl l0 hr
  have bp := (big_pos l0).le
  constructor
  · rintro g hg ⟨j, hj, hgj⟩
    have k := E.le (f := fun W => ∫ z, greedyStep ε s r (4*ε*l) (a W) (c W) t W z ∂nor + g W) (ig.add hg) er.1
      (fun W => small_nonneg h0.le r0.le _) (C := big l) (x := 0) (y := mstep r t) (fun W => by
        have := greedy_path (H.near h0 h1 hr l0 W) h0 hl ht ht1 hj W
        have := hgj W
        unfold mstep; linarith)
    have k := k.resolve_right (not_lt.mpr bp)
    simp only [mul_add] at k
    rw [integral_add (E.mul ig) (E.mul hg)] at k
    rw [eq]; linarith [er.2.2.1]
  · have k := E.le (f := fun W => -∫ z, greedyStep ε s r (4*ε*l) (a W) (c W) t W z ∂nor) ig.neg (er.1.add er.2.1)
      (fun W => add_nonneg (small_nonneg h0.le r0.le _) (rough_nonneg h0.le r0.le _)) (C := big l) (x := mstep r t) (y := 0) (fun W => by
        have := greedy_path_low (H.near h0 h1 hr l0 W) h0 hl ht ht1 W
        simp only [Pi.add_apply]; unfold mstep; linarith)
    have k := k.resolve_right (not_lt.mpr bp)
    have j := integral_add er.1 er.2.1
    simp only [Pi.add_apply, mul_neg] at k
    rw [j, integral_neg] at k
    rw [eq]; linarith [er.2.2.1, er.2.2.2]

end

/-- The middle tree. -/
theorem mstep_rest (hr : 0 ≤ r) (d : ℕ) : mstep r (2*restMean d (r/2)) = restMean (d+1) r := by
  have q0 : 0 ≤ √(r^3)/4 := by positivity
  have q2 : (√(r^3)/4)^2 = r^3/16 := by rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
  rw [restMean_succ d hr q0 q2.symm]
  set h := √(r^3)/4
  set S := {z : ℝ | z^2 < h^2}
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have hsq : Integrable (fun z : ℝ => z^2) nor := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have e1 (z : ℝ) : stepCost h (r^3/12) (2*restMean d (r/2)) z =
      S.indicator (fun z => z^2 + 2*restMean d (r/2)) z + Sᶜ.indicator (fun _ => r^3/12) z := by
    unfold stepCost
    by_cases hz : z^2 < h^2
    · rw [ite_eq_left hz, indicator_of_mem (show z ∈ S from hz), indicator_of_notMem (by simpa using show z ∈ S from hz), add_zero]
    · rw [ite_eq_right hz, indicator_of_notMem (show z ∉ S from hz), indicator_of_mem (show z ∈ Sᶜ from hz), zero_add]
  unfold mstep
  have e2 := funext e1
  rw [e2]
  have j1 : Integrable (fun z : ℝ => z^2 + 2*restMean d (r/2)) nor := hsq.add (integrable_const _)
  rw [integral_add (j1.indicator hS) ((integrable_const _).indicator hS.compl), integral_indicator hS,
    integral_indicator hS.compl, integral_add hsq.integrableOn (integrable_const _).integrableOn, small_sq q0,
    setIntegral_const, setIntegral_const, probReal_compl_eq_one_sub hS, small_prob q0]
  simp only [smul_eq_mul]; ring

end OracleCount.RandomCuts.WindowCuts
