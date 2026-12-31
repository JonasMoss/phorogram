import WindowCuts.GreedyTree

/-! # The whole greedy tree against the tree that cuts at the middle -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts
open Penalised.Local (Path wiener)

variable {ε l s r : ℝ} {a c e : Path → ℝ} {d : ℕ}

/-- The tree of a random bin. -/
def gtree (ε : ℝ) (d : ℕ) (a c : Path → ℝ) (W : Path) : ℝ := slim ε W d (a W) (c W)

/-- The factor for the bins below: e where the bin is cut, 0 elsewhere. -/
def made (ε : ℝ) (a c e : Path → ℝ) (W : Path) : ℝ :=
  if noi W (a W) (c W) (gfrac ε a c W)^2 < half (c W-a W) (gfrac ε a c W)^2 then e W else 0

/-- The new cut. -/
def gcut (ε : ℝ) (a c : Path → ℝ) (W : Path) : ℝ := place (a W) (c W) (gfrac ε a c W)

section
variable (h0 : 0 < ε) (h1 : ε ≤ 1/8) (hr : 256*ε*l ≤ r) (l0 : 0 < l) (H : Frame ε l s r a c) (E : Factor s r (4*ε*l) e)
include h0 h1 hr l0 H

theorem Frame.gkids : Frame ε l s (r/2) a (gcut ε a c) ∧ Frame ε l (s+r/2) (r/2) (gcut ε a c) c :=
  H.kids h0 h1 hr l0 (gfrac_meas h0 h1 hr l0 H) (H.known_keen h0 h1 hr l0) (gfrac_win h0 h1 hr l0 H)

theorem gtree_int (d : ℕ) : Integrable (gtree ε d a c) wiener := by
  have m := slim_meas h0.le (by linarith) d (W := fun W : Path => W) measurable_id H.am H.cm (H.lt h0 h1 hr l0)
  refine (integrable_const (r^3)).mono' m.aestronglyMeasurable (ae_of_all _ fun W => ?_)
  have k := slim_mem h0.le (by linarith) W.continuous d (H.lt h0 h1 hr l0 W)
  have L := H.len h0 h1 hr l0 W
  rw [Real.norm_of_nonneg (show 0 ≤ gtree ε d a c W from k.1)]; change slim _ _ _ _ _ ≤ _; linarith

include E

theorem Factor.made : Factor s (r/2) (4*ε*l) (made ε a c e) ∧ Factor (s+r/2) (r/2) (4*ε*l) (made ε a c e) := by
  have b0 : 0 < 4*ε*l := by positivity
  have b4 : 4*(4*ε*l) ≤ r := by linarith
  have mq := gfrac_meas h0 h1 hr l0 H
  have m : Measurable (WindowCuts.made ε a c e) :=
    Measurable.ite (measurableSet_lt ((noi_meas measurable_id H.am H.cm mq).pow_const 2) ((half_meas H.am H.cm mq).pow_const 2))
      E.m measurable_const
  have k : Keen s r (4*ε*l) (WindowCuts.made ε a c e) := fun W V h => by
    have k1 := H.noi_keen h0 h1 hr l0 (H.known_keen h0 h1 hr l0) (gfrac_win h0 h1 hr l0 H) W V h
    have k2 := H.half_keen h0 h1 hr l0 (H.known_keen h0 h1 hr l0) W V h
    have k3 := E.b.keen W V h
    beta_reduce at k1 k2
    unfold WindowCuts.made gfrac
    rw [k1, k2, k3]
  have n W : 0 ≤ WindowCuts.made ε a c e W := by unfold WindowCuts.made; split_ifs; exacts [E.n W, le_rfl]
  have o W : WindowCuts.made ε a c e W ≤ 1 := by unfold WindowCuts.made; split_ifs; exacts [E.o W, zero_le_one]
  exact ⟨⟨m, k.left b4 b0.le, n, o⟩, ⟨m, k.right b4 b0.le, n, o⟩⟩

/-- The two trees below the cut may be replaced by their means. -/
theorem greedy_swap (d : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) : ∫ W, e W*gtree ε (d+1) a c W ∂wiener = ∫ W, e W*gstep ε (2*ρ) a c W ∂wiener +
    (∫ W, made ε a c e W*gtree ε d a (gcut ε a c) W ∂wiener - ρ*∫ W, made ε a c e W ∂wiener) +
    (∫ W, made ε a c e W*gtree ε d (gcut ε a c) c W ∂wiener - ρ*∫ W, made ε a c e W ∂wiener) := by
  have K := H.gkids h0 h1 hr l0
  have M := E.made h0 h1 hr l0 H
  have r0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  -- the bins below are still long compared with the window
  have near2 {s' : ℝ} {a' c' : Path → ℝ} (K : Frame ε l s' (r/2) a' c') : Integrable (gtree ε d a' c') wiener := by
    have lt (W : Path) : a' W < c' W := by
      have k1 := abs_le.mp (K.cl W).ha
      have k2 := abs_le.mp (K.cl W).hc
      have : 0 < ε*r := by positivity
      linarith
    have m := slim_meas h0.le (by linarith) d (W := fun W : Path => W) measurable_id K.am K.cm lt
    refine (integrable_const (r^3)).mono' m.aestronglyMeasurable (ae_of_all _ fun W => ?_)
    have k := slim_mem h0.le (by linarith) W.continuous d (lt W)
    have k1 := abs_le.mp (K.cl W).ha
    have k2 := abs_le.mp (K.cl W).hc
    have : 0 < ε*r := by positivity
    have le : c' W-a' W ≤ r := by linarith
    have := sub_pos.mpr (lt W)
    have : (c' W-a' W)^3 ≤ r^3 := by gcongr
    have : 0 < r^3 := by positivity
    rw [Real.norm_of_nonneg (show 0 ≤ gtree ε d a' c' W from k.1)]
    exact k.2.trans (by linarith)
  have i1 := M.1.mul (near2 K.1)
  have i2 := M.2.mul (near2 K.2)
  have i0 := E.mul (gstep_int h0 h1 hr l0 H (by positivity : 0 ≤ 2*ρ))
  have im := M.1.int.const_mul ρ
  have pt (W : Path) : e W*gtree ε (d+1) a c W = e W*gstep ε (2*ρ) a c W +
      (made ε a c e W*gtree ε d a (gcut ε a c) W - ρ*made ε a c e W) + (made ε a c e W*gtree ε d (gcut ε a c) c W - ρ*made ε a c e W) := by
    by_cases h : noi W (a W) (c W) (knownFrac ε W (a W) (c W))^2 < half (c W-a W) (knownFrac ε W (a W) (c W))^2
    · have s1 : gtree ε (d+1) a c W = _ := ite_eq_left h
      have s2 : gstep ε (2*ρ) a c W = _ := ite_eq_left h
      have s3 : made ε a c e W = _ := ite_eq_left h
      rw [s1, s2, s3]; simp only [gtree, gcut, gfrac]; ring
    · have s1 : gtree ε (d+1) a c W = _ := ite_eq_right h
      have s2 : gstep ε (2*ρ) a c W = _ := ite_eq_right h
      have s3 : made ε a c e W = _ := ite_eq_right h
      rw [s1, s2, s3]; ring
  rw [funext pt]
  have j1 := integral_add (i0.add (i1.sub im)) (i2.sub im)
  have j2 := integral_add i0 (i1.sub im)
  have j3 := integral_sub i1 im
  have j4 := integral_sub i2 im
  simp only [Pi.add_apply, Pi.sub_apply] at j1 j2 j3 j4
  rw [j1, j2, j3, j4, integral_const_mul]

end

theorem restMean_mem (hr : 0 ≤ r) (d : ℕ) : 0 ≤ restMean d r ∧ restMean d r ≤ r^3/12 := by
  refine ⟨integral_nonneg fun Z => (rest_mem d hr).1, ?_⟩
  refine (integral_mono (rest_int d hr) (integrable_const _) fun Z => (rest_mem d hr).2).trans_eq ?_
  simp

/-- **The greedy tree with a window of width ε costs about as much as the one that cuts at the middle.**
One bound is of order ε, the other of order √ε for the long bins. -/
theorem greedy_all (h0 : 0 < ε) (h1 : ε ≤ 1/8) (l0 : 0 < l) (d : ℕ) : ∀ {s r : ℝ} {a c e : Path → ℝ}, 256*ε*l*2^d ≤ r → r ≤ l →
    0 ≤ s → Frame ε l s r a c → Factor s r (4*ε*l) e →
    ∫ W, e W*gtree ε d a c W ∂wiener ≤ restMean d r*∫ W, e W ∂wiener + con l*((2^(d+1)-1)*ε) ∧
    restMean d r*∫ W, e W ∂wiener ≤ ∫ W, e W*gtree ε d a c W ∂wiener + con l*((2^(d+1)-1)*ε+2*r^2*√ε) := by
  have K0 := con_pos l0
  induction d with
  | zero =>
    intro s r a c e hr hl hs H E
    rw [pow_zero, mul_one] at hr
    have r0 : 0 < r := lt_of_lt_of_le (by positivity) hr
    have gi := gtree_int h0 h1 hr l0 H 0
    have em : ∫ W, e W ∂wiener ≤ 1 := by
      have := integral_mono E.int (integrable_const (1:ℝ)) E.o
      simpa using this
    have e0 : 0 ≤ ∫ W, e W ∂wiener := integral_nonneg E.n
    have rm : restMean 0 r = r^3/12 := by simp [restMean, rest]
    have cu W := abs_le.mp (((H.near h0 h1 hr l0 W).cubes hl).1)
    have cn : 32*ε*(1+l)^3 ≤ con l*ε := by
      have := big_pos l0
      have := mov_pos
      have : 0 ≤ big l*(2+2*mov*(1+l))*ε := by positivity
      unfold con; linarith
    have p0 : 0 ≤ 32*ε*(1+l)^3 := by positivity
    have k1 := E.le (g := fun _ => 1) gi (integrable_const _) (fun _ => zero_le_one) (C := con l*ε) (x := 0) (y := r^3/12) (fun W => by
      have := cu W; simp only [gtree, slim]; linarith)
    have k2 := E.le (f := fun W => -gtree ε 0 a c W) (g := fun _ => 1) gi.neg (integrable_const _) (fun _ => zero_le_one) (C := con l*ε) (x := r^3/12) (y := 0) (fun W => by
      have := cu W; simp only [gtree, slim]; linarith)
    have cp : ¬ con l*ε < 0 := not_lt.mpr (by positivity)
    have k1 := k1.resolve_right cp
    have k2 := k2.resolve_right cp
    simp only [integral_const, probReal_univ, one_smul, mul_neg, integral_neg] at k1 k2
    have : 0 ≤ con l*(2*r^2*√ε) := by positivity
    rw [rm]
    constructor
    · linarith
    · linarith
  | succ d ih =>
    intro s r a c e hr hl hs H E
    have r0 : 0 < r := lt_of_lt_of_le (by positivity) hr
    have hr1 : 256*ε*l*2^d ≤ r/2 := by rw [pow_succ] at hr; linarith
    have hr0 : 256*ε*l ≤ r := by
      have : (1:ℝ) ≤ 2^(d+1) := one_le_pow₀ (by norm_num)
      exact (le_mul_of_one_le_right (by positivity) this).trans hr
    have K := H.gkids h0 h1 hr0 l0
    have M := E.made h0 h1 hr0 l0 H
    have R := restMean_mem (by positivity : 0 ≤ r/2) d
    have i1 := ih hr1 (by linarith) hs K.1 M.1
    have i2 := ih hr1 (by linarith) (by linarith) K.2 M.2
    have N := greedy_node (t := 2*restMean d (r/2)) h0 h1 hr0 l0 H E hs hl (by linarith) (by
      have : (r/2)^3 = r^3/8 := by ring
      linarith)
    have hm : (1/2:ℝ) ∈ win ε := by constructor <;> linarith
    have N1 := N.1 (fun _ => 0) (integrable_const _) ⟨1/2, hm, fun W => integral_nonneg fun z =>
      (save_mem (by positivity) (by positivity) _ _ _ z).1⟩
    simp only [mul_zero, integral_const, smul_zero, add_zero] at N1
    have sw := greedy_swap h0 h1 hr0 l0 H E d (restMean d (r/2)) R.1
    rw [mstep_rest r0.le] at N N1
    rw [sw]
    have x1 : con l*((2^(d+1+1)-1)*ε) = 2*(con l*((2^(d+1)-1)*ε)) + con l*ε := by ring
    have x2 : con l*((2^(d+1+1)-1)*ε+2*r^2*√ε) = 2*(con l*((2^(d+1)-1)*ε+2*(r/2)^2*√ε)) + con l*(ε+r^2*√ε) := by ring
    rw [x1, x2]
    exact ⟨by linarith [i1.1, i2.1], by linarith [i1.2, i2.2, N.2]⟩

end OracleCount.RandomCuts.WindowCuts
