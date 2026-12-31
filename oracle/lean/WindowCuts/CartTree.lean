import WindowCuts.Frame
import WindowCuts.GreedyTree

/-! # One node of the data tree in the mean -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts
open Penalised.Local (Path wiener)

variable {ε l s r t : ℝ} {a c D : Path → ℝ} {d : ℕ}

theorem bdd_int {T : Type*} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ] {f : T → ℝ} (hf : Measurable f) {C : ℝ}
    (h : ∀ x, 0 ≤ f x ∧ f x ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h x).1]; exact (h x).2)

/-- The cut that looks best in the data. -/
def dfrac (ε : ℝ) (a c : Path → ℝ) (W : Path) : ℝ := dataFrac ε W (a W) (c W)

/-- The noise at this cut. -/
def dnoi (ε : ℝ) (a c : Path → ℝ) (W : Path) : ℝ := noi W (a W) (c W) (dfrac ε a c W)

/-- The new cut. -/
def dcut (ε : ℝ) (a c : Path → ℝ) (W : Path) : ℝ := place (a W) (c W) (dfrac ε a c W)

/-- The pruned tree of a random bin. -/
def dtree (ε : ℝ) (d : ℕ) (a c : Path → ℝ) (W : Path) : ℝ := trim ε W d (a W) (c W)

/-- The cost, at most D, of one bin when what is below the cut costs t. -/
def dstep (ε : ℝ) (a c D : Path → ℝ) (t : ℝ) (W : Path) : ℝ := capStep (D W) ((c W-a W)^3/12) t (dnoi ε a c W)

/-- The cap. -/
structure Cap (s r b : ℝ) (D : Path → ℝ) : Prop where
  m : Measurable D
  b : Blind s r b D
  n : ∀ W, 0 ≤ D W

theorem capStep_mem {D B t y : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) (ht : 0 ≤ t) : 0 ≤ capStep D B t y ∧ capStep D B t y ≤ B :=
  ⟨le_min hD (le_min hB (by positivity)), (min_le_right _ _).trans (min_le_left _ _)⟩

variable (h0 : 0 < ε) (h1 : ε ≤ 1/8) (hr : 256*ε*l ≤ r) (l0 : 0 < l) (H : Frame ε l s r a c)
include h0 h1 hr l0 H

theorem dfrac_win (W : Path) : dfrac ε a c W ∈ win ε :=
  (data_spec W.continuous (H.lt h0 h1 hr l0 W) h0.le (by linarith)).1

theorem dfrac_meas : Measurable (dfrac ε a c) :=
  data_meas h0.le (by linarith) measurable_id H.am H.cm (H.lt h0 h1 hr l0)

theorem dnoi_meas : Measurable (dnoi ε a c) := noi_meas measurable_id H.am H.cm (dfrac_meas h0 h1 hr l0 H)

theorem dnoi_keen : Keen s r (4*ε*l) (dnoi ε a c) :=
  H.noi_keen h0 h1 hr l0 (H.data_keen h0 h1 hr l0) (dfrac_win h0 h1 hr l0 H)

theorem Frame.dkids : Frame ε l s (r/2) a (dcut ε a c) ∧ Frame ε l (s+r/2) (r/2) (dcut ε a c) c :=
  H.kids h0 h1 hr l0 (dfrac_meas h0 h1 hr l0 H) (H.data_keen h0 h1 hr l0) (dfrac_win h0 h1 hr l0 H)

theorem dcut_in (W : Path) : dcut ε a c W ∈ Ioo (a W) (c W) := win_in (H.lt h0 h1 hr l0 W) (by linarith) (dfrac_win h0 h1 hr l0 H W)

theorem dtree_meas (d : ℕ) : Measurable (dtree ε d a c) :=
  trim_meas h0.le (by linarith) d (W := fun W : Path => W) measurable_id H.am H.cm (H.lt h0 h1 hr l0)

theorem dtree_mem (d : ℕ) (W : Path) : 0 ≤ dtree ε d a c W ∧ dtree ε d a c W ≤ r^3 := by
  have k := trim_mem h0.le (by linarith) W.continuous d (H.lt h0 h1 hr l0 W)
  have L := H.len h0 h1 hr l0 W
  exact ⟨k.1, k.2.trans (by linarith)⟩

theorem dstep_int (hD : Cap s r (4*ε*l) D) (ht : 0 ≤ t) : Integrable (dstep ε a c D t) wiener := by
  have m1 := dnoi_meas h0 h1 hr l0 H
  refine bdd_int (C := r^3) ?_ fun W => ?_
  · have := H.am; have := H.cm; have := hD.m
    unfold dstep capStep; fun_prop
  · have L := H.len h0 h1 hr l0 W
    have k := capStep_mem (y := dnoi ε a c W) (hD.n W) (by linarith : 0 ≤ (c W-a W)^3/12) ht
    exact ⟨k.1, k.2.trans (by linarith)⟩

/-- **One node in the mean.** -/
theorem cart_node (hs : 0 ≤ s) (hl : r ≤ l) (hD : Cap s r (4*ε*l) D) (ht : 0 ≤ t) :
    (∀ g : Path → ℝ, Integrable g wiener → (∃ j ∈ win ε, ∀ W, g W ≤ won ε s r (4*ε*l) (a W) (c W) (D W) t j W) →
      ∫ W, ∫ z, capStep (D W) (r^3/12) t z ∂nor ∂wiener + ∫ W, g W ∂wiener ≤ ∫ W, dstep ε a c D t W ∂wiener + con l*ε) ∧
    ∫ W, dstep ε a c D t W ∂wiener ≤ ∫ W, ∫ z, capStep (D W) (r^3/12) t z ∂nor ∂wiener + con l*(ε+r^2*√ε) := by
  have b0 : 0 < 4*ε*l := by positivity
  have b4 : 4*(4*ε*l) < r := by linarith
  have r0 : 0 < r := by linarith
  have F := fresh b4 hs b0.le (dstep_int h0 h1 hr l0 H hD ht)
  have same (W : Path) (z : ℝ) : dstep ε a c D t (redraw s r (4*ε*l) (W, z)) = capStep (D W) ((c W-a W)^3/12) t
      (noi (redraw s r (4*ε*l) (W, z)) (a W) (c W) (pick ε s r (4*ε*l) (a W) (c W) W z)) := by
    simp only [dstep, dnoi, dfrac, pick, H.ab.redraw b4 b0.le, H.cb.redraw b4 b0.le, hD.b.redraw b4 b0.le]
  simp only [same] at F
  have er := errors h0 (by linarith) hs hl l0 hr
  have im : Integrable (fun W => ∫ z, capStep (D W) (r^3/12) t z ∂nor) wiener := by
    have m : Measurable fun p : Path × ℝ => capStep (D p.1) (r^3/12) t p.2 := by have := hD.m; unfold capStep; fun_prop
    exact (bdd_int (μ := wiener.prod nor) m fun p => capStep_mem (hD.n p.1) (by positivity) ht).integral_prod_left
  rw [F.2]
  constructor
  · rintro g hg ⟨j, hj, hgj⟩
    have k := integral_mono (im.add hg) (F.1.add (er.1.const_mul (big l))) fun W => by
      have := cart_path (H.near h0 h1 hr l0 W) h0 hl ht (hD.n W) hj W
      have := hgj W
      simp only [Pi.add_apply]; linarith
    have j1 := integral_add im hg
    have j2 := integral_add F.1 (er.1.const_mul (big l))
    simp only [Pi.add_apply] at k
    rw [j1, j2, integral_const_mul] at k
    linarith [er.2.2.1]
  · have k := integral_mono F.1 (im.add ((er.1.add er.2.1).const_mul (big l))) fun W => by
      have := cart_path_up (H.near h0 h1 hr l0 W) h0 hl ht (hD.n W) W
      simp only [Pi.add_apply]; linarith
    have j1 := integral_add im ((er.1.add er.2.1).const_mul (big l))
    have j2 := integral_add er.1 er.2.1
    simp only [Pi.add_apply] at k j1
    rw [j1, integral_const_mul, j2] at k
    linarith [er.2.2.1, er.2.2.2]

end OracleCount.RandomCuts.WindowCuts
