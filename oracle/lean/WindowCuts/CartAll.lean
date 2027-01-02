import WindowCuts.CartTree

/-! # The whole pruned data tree against the pruned tree that cuts at the middle -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts
open Penalised.Local (Path wiener)

variable {ε l s r t : ℝ} {a c D : Path → ℝ} {d : ℕ}

/-- The least cost of a pruning of the tree that cuts at the middle, from the noises at the cuts, without the
noise of the whole interval. -/
def keep : ℕ → Tree ℝ → ℝ → ℝ
  | 0, _, l => l^3/12
  | d+1, Z, l => min (l^3/12) ((Z [])^2 + keep d (below false Z) (l/2) + keep d (below true Z) (l/2))

theorem keep_mem (d : ℕ) : ∀ {Z : Tree ℝ} {l}, 0 ≤ l → 0 ≤ keep d Z l ∧ keep d Z l ≤ l^3/12 := by
  induction d with
  | zero => intro Z l h; exact ⟨by rw [keep]; positivity, le_rfl⟩
  | succ d ih =>
    intro Z l h
    have h1 := ih (Z := below false Z) (l := l/2) (by positivity)
    have h2 := ih (Z := below true Z) (l := l/2) (by positivity)
    rw [keep]
    exact ⟨le_min (by positivity) (by linarith [sq_nonneg (Z []), h1.1, h2.1]), min_le_left _ _⟩

@[fun_prop] theorem keep_meas (d : ℕ) (l : ℝ) : Measurable fun Z => keep d Z l := by
  induction d generalizing l with
  | zero => exact measurable_const
  | succ d ih =>
    have h0 : Measurable fun Z : Tree ℝ => (Z [])^2 := (measurable_pi_apply []).pow_const 2
    exact Measurable.min measurable_const ((h0.add ((ih _).comp (below_meas false))).add ((ih _).comp (below_meas true)))

/-- The mean cost of the middle tree, if one may also pay D. -/
def capped (d : ℕ) (r D : ℝ) : ℝ := ∫ Z, min D (keep d Z r) ∂treeLaw nor

theorem capped_meas (d : ℕ) (r : ℝ) : Measurable (capped d r) := by
  have m : Measurable fun p : ℝ × Tree ℝ => min p.1 (keep d p.2 r) :=
    measurable_fst.min ((keep_meas d r).comp measurable_snd)
  exact m.stronglyMeasurable.integral_prod_right'.measurable

theorem capped_mem (hr : 0 ≤ r) {D : ℝ} (hD : 0 ≤ D) (d : ℕ) : 0 ≤ capped d r D ∧ capped d r D ≤ r^3/12 := by
  have k Z : 0 ≤ min D (keep d Z r) ∧ min D (keep d Z r) ≤ r^3/12 :=
    ⟨le_min hD (keep_mem d hr).1, (min_le_right _ _).trans (keep_mem d hr).2⟩
  refine ⟨integral_nonneg fun Z => (k Z).1, ?_⟩
  have := integral_mono (μ := treeLaw nor) (bdd_int (measurable_const.min (keep_meas d r)) k) (integrable_const _) fun Z => (k Z).2
  exact this.trans_eq (by simp)

/-- One subtree is pulled out of the minimum. -/
theorem pull {D x T : ℝ} (hT : 0 ≤ T) : min D (x+T) = min D x + min (max (D-x) 0) T := by
  rcases le_total D x with h | h
  · rw [min_eq_left h, min_eq_left (by linarith), max_eq_right (by linarith), min_eq_left hT, add_zero]
  · rw [min_eq_right h, max_eq_left (by linarith), ← min_add_add_left]; congr 1; ring

/-- The statement for depth d. -/
def Good (ε l : ℝ) (d : ℕ) (r e1 e2 : ℝ) : Prop := ∀ {s : ℝ} {a c D : Path → ℝ}, 0 ≤ s → Frame ε l s r a c → Cap s r (4*ε*l) D →
  ∫ W, capped d r (D W) ∂wiener ≤ ∫ W, min (D W) (dtree ε d a c W) ∂wiener + e1 ∧
  ∫ W, min (D W) (dtree ε d a c W) ∂wiener ≤ ∫ W, capped d r (D W) ∂wiener + e2

/-- What two middle trees cost together. -/
def two (d : ℕ) (r : ℝ) (q : Tree ℝ × Tree ℝ) : ℝ := keep d q.1 (r/2) + keep d q.2 (r/2)

theorem two_meas (d : ℕ) (r : ℝ) : Measurable (two d r) :=
  ((keep_meas _ _).comp measurable_fst).add ((keep_meas _ _).comp measurable_snd)

theorem two_nonneg (hr : 0 ≤ r) (d : ℕ) (q : Tree ℝ × Tree ℝ) : 0 ≤ two d r q :=
  add_nonneg (keep_mem d (by positivity)).1 (keep_mem d (by positivity)).1

section
variable (h0 : 0 < ε) (h1 : ε ≤ 1/8) (hr : 512*ε*l ≤ r) (l0 : 0 < l) (H : Frame ε l s r a c)
include h0 h1 hr l0 H

/-- Both trees below the cut may be replaced by fresh middle trees. -/
theorem cart_swap (hs : 0 ≤ s) (hD : Cap s r (4*ε*l) D) {e1 e2 : ℝ} (ih : Good ε l d (r/2) e1 e2) :
    ∫ q, ∫ W, dstep ε a c D (two d r q) W ∂wiener ∂(treeLaw nor).prod (treeLaw nor) ≤ ∫ W, min (D W) (dtree ε (d+1) a c W) ∂wiener + 2*e1 ∧
    ∫ W, min (D W) (dtree ε (d+1) a c W) ∂wiener ≤ ∫ q, ∫ W, dstep ε a c D (two d r q) W ∂wiener ∂(treeLaw nor).prod (treeLaw nor) + 2*e2 := by
  have b0 : 0 < 4*ε*l := by positivity
  have hr' : 256*ε*l ≤ r := by linarith
  have hr2 : 256*ε*l ≤ r/2 := by linarith
  have b4 : 4*(4*ε*l) ≤ r := by linarith
  have r0 : 0 < r := by linarith
  have r2 : 0 ≤ r/2 := by linarith
  have K := H.dkids h0 h1 hr' l0
  have mn := dnoi_meas h0 h1 hr' l0 H
  have kn := dnoi_keen h0 h1 hr' l0 H
  have mT1 := dtree_meas h0 h1 hr2 l0 K.1 d
  have mT2 := dtree_meas h0 h1 hr2 l0 K.2 d
  have T1 := dtree_mem h0 h1 hr2 l0 K.1 d
  have T2 := dtree_mem h0 h1 hr2 l0 K.2 d
  have bT2 : Blind s (r/2) (4*ε*l) (dtree ε d (dcut ε a c) c) :=
    H.trim_right h0 h1 hr' l0 (H.data_keen h0 h1 hr' l0) (dfrac_win h0 h1 hr' l0 H) d
  -- the cap of the whole bin
  set P : Path → ℝ := fun W => min (D W) ((c W-a W)^3/12)
  have mP : Measurable P := by have := H.am; have := H.cm; have := hD.m; simp only [P]; fun_prop
  have L W := H.len h0 h1 hr' l0 W
  have P0 W : 0 ≤ P W ∧ P W ≤ r^3 := ⟨le_min (hD.n W) (by linarith [L W]), (min_le_right _ _).trans (by linarith [L W])⟩
  have kP : Keen s r (4*ε*l) P := fun W V h => by
    simp only [P]; rw [hD.b.keen W V h, H.ab.keen W V h, H.cb.keen W V h]
  set N : Path → ℝ := fun W => dnoi ε a c W^2
  have mN : Measurable N := mn.pow_const 2
  have N0 W : 0 ≤ N W := sq_nonneg _
  have kN : Keen s r (4*ε*l) N := fun W V h => by simp only [N]; rw [kn W V h]
  -- the three costs
  set X : Path → ℝ := fun W => N W + dtree ε d (dcut ε a c) c W
  have mX : Measurable X := mN.add mT2
  have X0 W : 0 ≤ X W := add_nonneg (N0 W) (T2 W).1
  have full W : min (D W) (dtree ε (d+1) a c W) = min (P W) (X W + dtree ε d a (dcut ε a c) W) := by
    change min _ (min _ _) = _
    rw [← min_assoc]; congr 1; simp only [X, N, dnoi, dtree, dcut, dfrac]; ring
  have low {f : Path → ℝ} (mf : Measurable f) (f0 : ∀ W, 0 ≤ f W) : Integrable (fun W => min (P W) (f W)) wiener :=
    bdd_int (C := r^3) (mP.min mf) fun W => ⟨le_min (P0 W).1 (f0 W), (min_le_left _ _).trans (P0 W).2⟩
  have cint {f : Path → ℝ} (mf : Measurable f) (f0 : ∀ W, 0 ≤ f W) : Integrable (fun W => capped d (r/2) (f W)) wiener :=
    bdd_int ((capped_meas d (r/2)).comp mf) fun W => capped_mem r2 (f0 W) d
  have part {f : Path → ℝ} (mf : Measurable f) (f0 : ∀ W, 0 ≤ f W) {T : Path → ℝ} (mT : Measurable T) (hT : ∀ W, 0 ≤ T W ∧ T W ≤ (r/2)^3) :
      Integrable (fun W => min (f W) (T W)) wiener :=
    bdd_int (C := (r/2)^3) (mf.min mT) fun W => ⟨le_min (f0 W) (hT W).1, (min_le_right _ _).trans (hT W).2⟩
  -- pull a fresh tree back into the minimum
  have back {f : Path → ℝ} (mf : Measurable f) (f0 : ∀ W, 0 ≤ f W) :
      ∫ W, min (P W) (f W) ∂wiener + ∫ W, capped d (r/2) (max (P W-f W) 0) ∂wiener =
        ∫ Z, ∫ W, min (P W) (f W + keep d Z (r/2)) ∂wiener ∂treeLaw nor := by
    have m : Measurable fun p : Path × Tree ℝ => min (P p.1) (f p.1 + keep d p.2 (r/2)) := by fun_prop
    have i : Integrable (Function.uncurry fun (W : Path) (Z : Tree ℝ) => min (P W) (f W + keep d Z (r/2))) (wiener.prod (treeLaw nor)) :=
      bdd_int (C := r^3) m fun p => ⟨le_min (P0 _).1 (add_nonneg (f0 _) (keep_mem d r2).1), (min_le_left _ _).trans (P0 _).2⟩
    rw [← integral_integral_swap i, ← integral_add (low mf f0) (cint (by fun_prop) fun W => le_max_right _ _)]
    congr 1; ext W
    have : ∀ Z, min (P W) (f W + keep d Z (r/2)) = min (P W) (f W) + min (max (P W-f W) 0) (keep d Z (r/2)) :=
      fun Z => pull (keep_mem d r2).1
    simp only [this]
    rw [integral_add (integrable_const _) (bdd_int (C := (r/2)^3/12) (measurable_const.min (keep_meas d _)) fun Z =>
      ⟨le_min (le_max_right _ _) (keep_mem d r2).1, (min_le_right _ _).trans (keep_mem d r2).2⟩), integral_const, probReal_univ, one_smul, capped]
  -- first the left tree
  have D1 : Cap s (r/2) (4*ε*l) fun W => max (P W-X W) 0 := ⟨by fun_prop, fun W V h => by
    simp only [X]; rw [kP.left b4 b0.le W V h, kN.left b4 b0.le W V h, bT2 W V h], fun W => le_max_right _ _⟩
  have S1 := ih hs K.1 D1
  have f1 : ∫ W, min (D W) (dtree ε (d+1) a c W) ∂wiener = ∫ W, min (P W) (X W) ∂wiener +
      ∫ W, min (max (P W-X W) 0) (dtree ε d a (dcut ε a c) W) ∂wiener := by
    rw [← integral_add (low mX X0) (part D1.m D1.n mT1 T1)]
    congr 1; ext W; rw [full, pull (T1 W).1]
  have b1 := back mX X0
  -- then the right tree
  have step2 (Z : Tree ℝ) : ∫ W, min (P W) (X W + keep d Z (r/2)) ∂wiener = ∫ W, min (P W) (N W + keep d Z (r/2)) ∂wiener +
      ∫ W, min (max (P W-(N W + keep d Z (r/2))) 0) (dtree ε d (dcut ε a c) c W) ∂wiener := by
    have k0 := (keep_mem d (Z := Z) r2).1
    rw [← integral_add (low (mN.add_const _) fun W => add_nonneg (N0 W) k0) (part (by fun_prop) (fun W => le_max_right _ _) mT2 T2)]
    congr 1; ext W; rw [← pull (T2 W).1]; congr 1; simp only [X]; ring
  have S2 (Z : Tree ℝ) := ih (by linarith : 0 ≤ s+r/2) K.2 (D := fun W => max (P W-(N W + keep d Z (r/2))) 0) ⟨by fun_prop,
    fun W V h => by rw [kP.right b4 b0.le W V h, kN.right b4 b0.le W V h], fun W => le_max_right _ _⟩
  have b2 (Z : Tree ℝ) := back (f := fun W => N W + keep d Z (r/2)) (mN.add_const _) fun W => add_nonneg (N0 W) (keep_mem d r2).1
  set F : Tree ℝ × Tree ℝ → ℝ := fun q => ∫ W, dstep ε a c D (two d r q) W ∂wiener
  have eF (Z Y : Tree ℝ) : F (Z, Y) = ∫ W, min (P W) (N W + keep d Z (r/2) + keep d Y (r/2)) ∂wiener := by
    simp only [F]; congr 1; ext W
    simp only [dstep, capStep, two, P, N]; rw [← min_assoc, add_assoc]
  have iF : Integrable F ((treeLaw nor).prod (treeLaw nor)) := by
    have m : Measurable fun p : (Tree ℝ × Tree ℝ) × Path => dstep ε a c D (two d r p.1) p.2 := by
      have := H.am; have := H.cm; have := hD.m; have := two_meas d r
      unfold dstep capStep; fun_prop
    exact (bdd_int (C := r^3) (μ := ((treeLaw nor).prod (treeLaw nor)).prod wiener) m fun p => by
      have k := capStep_mem (y := dnoi ε a c p.2) (hD.n p.2) (by linarith [L p.2] : 0 ≤ (c p.2-a p.2)^3/12) (two_nonneg r0.le d p.1)
      exact ⟨k.1, k.2.trans (by linarith [L p.2])⟩).integral_prod_left
  have iF1 := iF.integral_prod_left
  have eq : ∫ q, F q ∂(treeLaw nor).prod (treeLaw nor) = ∫ Z, ∫ Y, F (Z, Y) ∂treeLaw nor ∂treeLaw nor := integral_prod _ iF
  have iG : Integrable (fun Z => ∫ W, min (P W) (X W + keep d Z (r/2)) ∂wiener) (treeLaw nor) := by
    have m : Measurable fun p : Tree ℝ × Path => min (P p.2) (X p.2 + keep d p.1 (r/2)) := by fun_prop
    exact (bdd_int (C := r^3) (μ := (treeLaw nor).prod wiener) m fun p =>
      ⟨le_min (P0 _).1 (add_nonneg (X0 _) (keep_mem d r2).1), (min_le_left _ _).trans (P0 _).2⟩).integral_prod_left
  have lo (Z : Tree ℝ) : ∫ Y, F (Z, Y) ∂treeLaw nor ≤ ∫ W, min (P W) (X W + keep d Z (r/2)) ∂wiener + e1 := by
    simp only [eF]; rw [← b2 Z, step2 Z]; linarith [(S2 Z).1]
  have hi (Z : Tree ℝ) : ∫ W, min (P W) (X W + keep d Z (r/2)) ∂wiener ≤ ∫ Y, F (Z, Y) ∂treeLaw nor + e2 := by
    simp only [eF]; rw [← b2 Z, step2 Z]; linarith [(S2 Z).2]
  have m1 := integral_mono iF1 (iG.add (integrable_const e1)) lo
  have m2 := integral_mono iG (iF1.add (integrable_const e2)) hi
  have j1 := integral_add iG (integrable_const e1)
  have j2 := integral_add iF1 (integrable_const e2)
  rw [integral_const, probReal_univ, one_smul] at j1 j2
  simp only [Pi.add_apply] at m1 m2
  rw [j1] at m1
  rw [j2] at m2
  rw [eq, f1]
  exact ⟨by linarith [S1.1], by linarith [S1.2]⟩

end

/-- The middle tree in the mean. -/
theorem capped_succ (hr : 0 ≤ r) (d : ℕ) (hm : Measurable D) (hD : ∀ W, 0 ≤ D W) : ∫ W, capped (d+1) r (D W) ∂wiener =
    ∫ q, ∫ W, ∫ z, capStep (D W) (r^3/12) (two d r q) z ∂nor ∂wiener ∂(treeLaw nor).prod (treeLaw nor) := by
  have r3 : 0 ≤ r^3/12 := by positivity
  have mt := two_meas d r
  have e (W : Path) : capped (d+1) r (D W) = ∫ q, ∫ z, capStep (D W) (r^3/12) (two d r q) z ∂nor ∂(treeLaw nor).prod (treeLaw nor) := by
    have h1 := integral_map (μ := nor.prod ((treeLaw nor).prod (treeLaw nor))) join_meas.aemeasurable
      (f := fun Z => min (D W) (keep (d+1) Z r)) ((measurable_const.min (keep_meas (d+1) r)).aestronglyMeasurable)
    rw [(split nor).map_eq] at h1
    have m : Measurable fun p : ℝ × Tree ℝ × Tree ℝ => capStep (D W) (r^3/12) (two d r p.2) p.1 := by unfold capStep; fun_prop
    have i : Integrable (Function.uncurry fun (z : ℝ) (q : Tree ℝ × Tree ℝ) => capStep (D W) (r^3/12) (two d r q) z) (nor.prod ((treeLaw nor).prod (treeLaw nor))) :=
      bdd_int m fun p => capStep_mem (hD W) r3 (two_nonneg hr d p.2)
    rw [← integral_integral_swap i, integral_integral i, capped, h1]
    congr 1; ext p
    simp only [keep, join_root, join_false, join_true, capStep, two, add_assoc]
  simp only [e]
  have m : Measurable fun p : (Path × Tree ℝ × Tree ℝ) × ℝ => capStep (D p.1.1) (r^3/12) (two d r p.1.2) p.2 := by unfold capStep; fun_prop
  have i := (bdd_int (μ := (wiener.prod ((treeLaw nor).prod (treeLaw nor))).prod nor) m fun p =>
    capStep_mem (hD p.1.1) r3 (two_nonneg hr d p.1.2)).integral_prod_left
  exact integral_integral_swap i

/-- **The pruned data tree with a window of width ε costs about as much as the pruned middle tree.** One bound
is of order ε, the other of order √ε for the long bins. -/
theorem cart_all (h0 : 0 < ε) (h1 : ε ≤ 1/8) (l0 : 0 < l) (d : ℕ) : ∀ {r : ℝ}, 256*ε*l*2^d ≤ r → r ≤ l →
    Good ε l d r (con l*((2^(d+1)-1)*ε)) (con l*((2^(d+1)-1)*ε+2*r^2*√ε)) := by
  have K0 := con_pos l0
  induction d with
  | zero =>
    intro r hr hl s a c D hs H hD
    rw [pow_zero, mul_one] at hr
    have r0 : 0 < r := lt_of_lt_of_le (by positivity) hr
    have cu W := abs_le.mp (((H.near h0 h1 hr l0 W).cubes hl).1)
    have cn : 32*ε*(1+l)^3 ≤ con l*ε := by
      have := big_pos l0
      have := mov_pos
      have : 0 ≤ big l*(2+2*mov*(1+l))*ε := by positivity
      unfold con; linarith
    have p0 : 0 ≤ 32*ε*(1+l)^3 := by positivity
    have pp : 0 ≤ con l*(2*r^2*√ε) := by positivity
    have i1 : Integrable (fun W => capped 0 r (D W)) wiener :=
      bdd_int ((capped_meas 0 r).comp hD.m) fun W => capped_mem r0.le (hD.n W) 0
    have T := dtree_mem h0 h1 hr l0 H 0
    have i2 : Integrable (fun W => min (D W) (dtree ε 0 a c W)) wiener :=
      bdd_int (C := r^3) (hD.m.min (dtree_meas h0 h1 hr l0 H 0)) fun W => ⟨le_min (hD.n W) (T W).1, (min_le_right _ _).trans (T W).2⟩
    have e W : capped 0 r (D W) = min (D W) (r^3/12) := by simp [capped, keep]
    have k1 := integral_mono i1 (i2.add (integrable_const (con l*ε))) fun W => by
      simp only [Pi.add_apply]; rw [e, ← min_add_add_right]
      refine min_le_min (by linarith) ?_
      have := cu W; change _ ≤ (c W-a W)^3/12 + _; linarith
    have k2 := integral_mono i2 (i1.add (integrable_const (con l*ε))) fun W => by
      simp only [Pi.add_apply]; rw [e, ← min_add_add_right]
      refine min_le_min (by linarith) ?_
      have := cu W; change (c W-a W)^3/12 ≤ _; linarith
    have j1 := integral_add i2 (integrable_const (con l*ε))
    have j2 := integral_add i1 (integrable_const (con l*ε))
    rw [integral_const, probReal_univ, one_smul] at j1 j2
    simp only [Pi.add_apply] at k1 k2
    rw [j1] at k1
    rw [j2] at k2
    have x1 : con l*((2^(0+1)-1)*ε) = con l*ε := by ring
    have x2 : con l*((2^(0+1)-1)*ε+2*r^2*√ε) = con l*ε + con l*(2*r^2*√ε) := by ring
    rw [x1, x2]
    exact ⟨k1, k2.trans (by linarith)⟩
  | succ d ih =>
    intro r hr hl s a c D hs H hD
    have r0 : 0 < r := lt_of_lt_of_le (by positivity) hr
    have hr1 : 256*ε*l*2^d ≤ r/2 := by rw [pow_succ] at hr; linarith
    have hr2 : 512*ε*l ≤ r := by
      have : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
      have : 256*ε*l ≤ 256*ε*l*2^d := le_mul_of_one_le_right (by positivity) this
      linarith
    have hr0 : 256*ε*l ≤ r := by have : 0 < ε*l := by positivity
                                 linarith
    have sw := cart_swap h0 h1 hr2 l0 H hs hD (ih hr1 (by linarith))
    have r3 : 0 ≤ r^3/12 := by positivity
    have mt := two_meas d r
    have hm : (1/2:ℝ) ∈ win ε := by constructor <;> linarith
    have N q := cart_node h0 h1 hr0 l0 H hs hl hD (two_nonneg r0.le d q)
    have i1 : Integrable (fun q => ∫ W, ∫ z, capStep (D W) (r^3/12) (two d r q) z ∂nor ∂wiener) ((treeLaw nor).prod (treeLaw nor)) := by
      have m : Measurable fun p : ((Tree ℝ × Tree ℝ) × Path) × ℝ => capStep (D p.1.2) (r^3/12) (two d r p.1.1) p.2 := by
        have := hD.m; unfold capStep; fun_prop
      exact (bdd_int (μ := (((treeLaw nor).prod (treeLaw nor)).prod wiener).prod nor) m fun p =>
        capStep_mem (hD.n p.1.2) r3 (two_nonneg r0.le d p.1.1)).integral_prod_left.integral_prod_left
    have L W := H.len h0 h1 hr0 l0 W
    have i2 : Integrable (fun q => ∫ W, dstep ε a c D (two d r q) W ∂wiener) ((treeLaw nor).prod (treeLaw nor)) := by
      have m : Measurable fun p : (Tree ℝ × Tree ℝ) × Path => dstep ε a c D (two d r p.1) p.2 := by
        have := H.am; have := H.cm; have := hD.m; have := dnoi_meas h0 h1 hr0 l0 H
        unfold dstep capStep; fun_prop
      exact (bdd_int (C := r^3) (μ := ((treeLaw nor).prod (treeLaw nor)).prod wiener) m fun p => by
        have k := capStep_mem (y := dnoi ε a c p.2) (hD.n p.2) (by linarith [L p.2] : 0 ≤ (c p.2-a p.2)^3/12) (two_nonneg r0.le d p.1)
        exact ⟨k.1, k.2.trans (by linarith [L p.2])⟩).integral_prod_left
    have n1 q := (N q).1 (fun _ => 0) (integrable_const _) ⟨1/2, hm, fun W => integral_nonneg fun z =>
      ((H.near h0 h1 hr0 l0 W).node W).gain_nonneg hm z⟩
    simp only [integral_const, smul_zero, add_zero] at n1
    have k1 := integral_mono i1 (i2.add (integrable_const (con l*ε))) n1
    have k2 := integral_mono i2 (i1.add (integrable_const (con l*(ε+r^2*√ε)))) fun q => (N q).2
    have j1 := integral_add i2 (integrable_const (con l*ε))
    have j2 := integral_add i1 (integrable_const (con l*(ε+r^2*√ε)))
    rw [integral_const, probReal_univ, one_smul] at j1 j2
    simp only [Pi.add_apply] at k1 k2
    rw [j1] at k1
    rw [j2] at k2
    rw [capped_succ r0.le d hD.m hD.n]
    have x1 : con l*((2^(d+1+1)-1)*ε) = 2*(con l*((2^(d+1)-1)*ε)) + con l*ε := by ring
    have x2 : con l*((2^(d+1+1)-1)*ε+2*r^2*√ε) = 2*(con l*((2^(d+1)-1)*ε+2*(r/2)^2*√ε)) + con l*(ε+r^2*√ε) := by ring
    rw [x1, x2]
    exact ⟨by linarith [sw.1], by linarith [sw.2]⟩

end OracleCount.RandomCuts.WindowCuts
