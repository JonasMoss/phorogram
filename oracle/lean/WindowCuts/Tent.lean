import RandomCuts.Haar
import RandomCuts.Chance
import Penalised.FastWienerClock
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! # One noise variable of a Brownian path, drawn afresh

For a bin [s,s+r] take the normalized difference ξ of the increments of the path over its two halves, but leave
out short pieces of length b at the ends and at the middle. The path is W = ξh + W' with a fixed tent h, and ξ
is standard normal and independent of W'. The tent is zero outside the bin and near its ends, and constant near
the middle. So replacing ξ by a fresh normal variable (`redraw`) preserves the law of W. It changes nothing
outside the bin or near its ends, and shifts the path near the middle by a constant. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts
open Penalised.Local (Path wiener wiener_brownian)
open BrownianRange (eval_L2 eval_cov Lin)

variable {s r b x t : ℝ}

/-- The increment over the left half minus that over the right half, normalized, without short pieces. -/
def xi (s r b : ℝ) (W : ℝ → ℝ) : ℝ :=
  ((W (s+r/2-b) - W (s+b)) - (W (s+r-b) - W (s+r/2+b)))/√(r-4*b)

/-- The covariance of the path with `xi`. -/
def tent (s r b : ℝ) : Path :=
  ⟨fun x => ((min x (s+r/2-b) - min x (s+b)) - (min x (s+r-b) - min x (s+r/2+b)))/√(r-4*b), by fun_prop⟩

theorem tent_out (h : 4*b < r) (hx : x ≤ s+b ∨ s+r-b ≤ x) (hb : 0 ≤ b) : tent s r b x = 0 := by
  change (_ : ℝ)/_ = 0
  rcases hx with hx | hx
  · rw [min_eq_left (by linarith), min_eq_left hx, min_eq_left (by linarith), min_eq_left (by linarith)]; simp
  · rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right hx, min_eq_right (by linarith)]
    rw [div_eq_zero_iff]; left; ring

/-- The height of the tent. -/
theorem tent_mid (h : 4*b < r) (hb : 0 ≤ b) (h1 : s+r/2-b ≤ x) (h2 : x ≤ s+r/2+b) : tent s r b x = √(r-4*b)/2 := by
  change (_ : ℝ)/_ = _
  have : 0 < r-4*b := by linarith
  rw [min_eq_right h1, min_eq_right (by linarith), min_eq_left (by linarith), min_eq_left h2, div_eq_div_iff
    (Real.sqrt_pos.mpr this).ne' two_ne_zero, Real.mul_self_sqrt this.le]
  ring

/-- Replace `xi` by z. -/
def redraw (s r b : ℝ) (p : Path × ℝ) : Path := p.1 + (p.2 - xi s r b p.1) • tent s r b

theorem redraw_apply (p : Path × ℝ) (x : ℝ) : redraw s r b p x = p.1 x + (p.2 - xi s r b p.1)*tent s r b x := rfl

theorem xi_meas : Measurable fun W : Path => xi s r b W := by unfold xi; fun_prop

theorem redraw_meas : Measurable (redraw s r b) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun x => ?_
  simp only [redraw_apply]
  have h1 : Measurable fun p : Path × ℝ => p.1 x := (ContinuousMap.measurable_eval x).comp measurable_fst
  have h2 : Measurable fun p : Path × ℝ => xi s r b p.1 := xi_meas.comp measurable_fst
  exact h1.add ((measurable_snd.sub h2).mul_const _)

theorem eval_zero (ht : 0 ≤ t) : ∫ W : Path, W t ∂wiener = 0 := by
  have := wiener_brownian.toIsPreBrownianReal.integral_eval t.toNNReal
  simpa [Real.coe_toNNReal _ ht] using this

theorem xi_cov (h : 4*b < r) (hs : 0 ≤ s) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    ∫ W : Path, W t * xi s r b W ∂wiener = tent s r b t := by
  have p1 : 0 ≤ s+r/2-b := by linarith
  have p2 : 0 ≤ s+b := by linarith
  have p3 : 0 ≤ s+r-b := by linarith
  have p4 : 0 ≤ s+r/2+b := by linarith
  have i {u : ℝ} (hu : 0 ≤ u) : Integrable (fun W : Path => W t * W u) wiener := (eval_L2 ht).integrable_mul (eval_L2 hu)
  have e : (fun W : Path => W t * xi s r b W) = fun W : Path =>
      ((W t * W (s+r/2-b) - W t * W (s+b)) - (W t * W (s+r-b) - W t * W (s+r/2+b)))/√(r-4*b) := by
    ext W; unfold xi; ring
  have j1 := integral_sub (i p1) (i p2)
  have j2 := integral_sub (i p3) (i p4)
  have j3 := integral_sub ((i p1).sub (i p2)) ((i p3).sub (i p4))
  simp only [Pi.sub_apply] at j3
  rw [e, integral_div, j3, j1, j2, eval_cov ht p1, eval_cov ht p2, eval_cov ht p3, eval_cov ht p4]; rfl

theorem xi_L2 (h : 4*b < r) (hs : 0 ≤ s) (hb : 0 ≤ b) : MemLp (fun W : Path => xi s r b W) 2 wiener := by
  have e : (fun W : Path => xi s r b W) = fun W : Path => (√(r-4*b))⁻¹ *
      ((W (s+r/2-b) - W (s+b)) - (W (s+r-b) - W (s+r/2+b))) := by ext W; unfold xi; ring
  rw [e]
  exact (((eval_L2 (by linarith)).sub (eval_L2 (by linarith))).sub
    ((eval_L2 (by linarith)).sub (eval_L2 (by linarith)))).const_mul _

theorem xi_zero (h : 4*b < r) (hs : 0 ≤ s) (hb : 0 ≤ b) : ∫ W : Path, xi s r b W ∂wiener = 0 := by
  have i {u : ℝ} (hu : 0 ≤ u) : Integrable (fun W : Path => W u) wiener := (eval_L2 hu).integrable one_le_two
  have p1 : 0 ≤ s+r/2-b := by linarith
  have p2 : 0 ≤ s+b := by linarith
  have p3 : 0 ≤ s+r-b := by linarith
  have p4 : 0 ≤ s+r/2+b := by linarith
  unfold xi
  have j1 := integral_sub (i p1) (i p2)
  have j2 := integral_sub (i p3) (i p4)
  have j3 := integral_sub ((i p1).sub (i p2)) ((i p3).sub (i p4))
  simp only [Pi.sub_apply] at j3
  rw [integral_div, j3, j1, j2, eval_zero p1, eval_zero p2, eval_zero p3, eval_zero p4]; simp

theorem xi_one (h : 4*b < r) (hs : 0 ≤ s) (hb : 0 ≤ b) : ∫ W : Path, xi s r b W * xi s r b W ∂wiener = 1 := by
  have p1 : 0 ≤ s+r/2-b := by linarith
  have p2 : 0 ≤ s+b := by linarith
  have p3 : 0 ≤ s+r-b := by linarith
  have p4 : 0 ≤ s+r/2+b := by linarith
  have q : 0 < r-4*b := by linarith
  have i {u : ℝ} (hu : 0 ≤ u) : Integrable (fun W : Path => W u * xi s r b W) wiener :=
    (eval_L2 hu).integrable_mul (xi_L2 h hs hb)
  have e : (fun W : Path => xi s r b W * xi s r b W) = fun W : Path =>
      ((W (s+r/2-b) * xi s r b W - W (s+b) * xi s r b W) -
        (W (s+r-b) * xi s r b W - W (s+r/2+b) * xi s r b W))/√(r-4*b) := by
    ext W
    have : xi s r b W * xi s r b W = ((W (s+r/2-b) - W (s+b)) - (W (s+r-b) - W (s+r/2+b)))/√(r-4*b) * xi s r b W := rfl
    rw [this]; ring
  have j1 := integral_sub (i p1) (i p2)
  have j2 := integral_sub (i p3) (i p4)
  have j3 := integral_sub ((i p1).sub (i p2)) ((i p3).sub (i p4))
  simp only [Pi.sub_apply] at j3
  rw [e, integral_div, j3, j1, j2, xi_cov h hs hb p1, xi_cov h hs hb p2, xi_cov h hs hb p3, xi_cov h hs hb p4,
    tent_mid (x := s+r/2-b) h hb (by linarith) (by linarith), tent_mid (x := s+r/2+b) h hb (by linarith) (by linarith),
    tent_out (x := s+b) h (Or.inl le_rfl) hb, tent_out (x := s+r-b) h (Or.inr le_rfl) hb]
  rw [div_eq_one_iff_eq (Real.sqrt_pos.mpr q).ne']; ring

/-- Before time zero nothing happens. -/
theorem flat_left : ∀ᵐ W : Path ∂wiener, ∀ x, W x = W (max x 0) := by
  have h := Penalised.Extreme.Fast.WienerClock.law le_rfl one_pos
  have hs : MeasurableSet {W : Path | ∀ q : ℚ, W q = W (max (q:ℝ) 0)} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun q => measurableSet_eq_fun (ContinuousMap.measurable_eval _) (ContinuousMap.measurable_eval _)
  have h1 : ∀ᵐ W : Path ∂wiener, ∀ q : ℚ, W q = W (max (q:ℝ) 0) := by
    rw [← h.map_eq, ae_map_iff h.measurable.aemeasurable hs]
    exact ae_of_all _ fun W q => by simp [Penalised.Extreme.Fast.WienerClock.look]
  filter_upwards [h1] with W hW x
  have : (fun x : ℝ => W x) = fun x => W (max x 0) :=
    Rat.denseRange_cast.equalizer W.continuous (by fun_prop) (funext hW)
  exact congrFun this x

theorem xi_law (h : 4*b < r) (hs : 0 ≤ s) (hb : 0 ≤ b) : wiener.map (fun W : Path => xi s r b W) = nor := by
  have hl : Lin fun W : Path => xi s r b W := by
    have e : (fun W : Path => xi s r b W) = fun W : Path => (√(r-4*b))⁻¹ * ((W (s+r/2-b) + (-1)*W (s+b)) +
        ((-1)*W (s+r-b) + W (s+r/2+b))) := by ext W; unfold xi; ring
    rw [e]
    exact (((Lin.eval (by linarith)).add ((Lin.eval (by linarith)).mul _)).add
      (((Lin.eval (by linarith)).mul _).add (Lin.eval (by linarith)))).mul _
  rw [hl.law, xi_one h hs hb]; simp

/-- Finite combinations of values of the path are Gaussian. -/
theorem combos {T : Type*} {k : ℕ} (u : T → Fin k → ℝ≥0) (c : T → Fin k → ℝ) :
    IsGaussianProcess (fun (i : T) (W : Path) => ∑ j, c i j * W (u i j)) wiener := by
  classical
  refine wiener_brownian.toIsPreBrownianReal.isGaussianProcess.of_isGaussianProcess fun i =>
    ⟨Finset.univ.image (u i), ∑ j, c i j • ContinuousLinearMap.proj (R := ℝ)
      ⟨u i j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩, fun W => ?_⟩
  simp [Finset.restrict]

/-- **The path without the tent is independent of `xi`.** -/
theorem tent_indep (h : 4*b < r) (hs : 0 ≤ s) (hb : 0 ≤ b) :
    IndepFun (fun (W : Path) (x : ℝ) => W (max x 0) - xi s r b W * tent s r b x) (fun W : Path => xi s r b W) wiener := by
  have p1 : 0 ≤ s+r/2-b := by linarith
  have p2 : 0 ≤ s+b := by linarith
  have p3 : 0 ≤ s+r-b := by linarith
  have p4 : 0 ≤ s+r/2+b := by linarith
  have gp : IsGaussianProcess (Sum.elim (fun (x : ℝ) (W : Path) => W (max x 0) - xi s r b W * tent s r b x)
      (fun (_ : Unit) (W : Path) => xi s r b W)) wiener := by
    let pts : Fin 5 → ℝ≥0 := ![0, ⟨_, p1⟩, ⟨_, p2⟩, ⟨_, p3⟩, ⟨_, p4⟩]
    let co : ℝ → Fin 5 → ℝ := fun d => ![0, d/√(r-4*b), -d/√(r-4*b), -d/√(r-4*b), d/√(r-4*b)]
    have g := combos (T := ℝ ⊕ Unit) (k := 5)
      (Sum.elim (fun x => ![⟨max x 0, le_max_right _ _⟩, ⟨_, p1⟩, ⟨_, p2⟩, ⟨_, p3⟩, ⟨_, p4⟩]) fun _ => pts)
      (Sum.elim (fun x => ![1, -tent s r b x/√(r-4*b), tent s r b x/√(r-4*b), tent s r b x/√(r-4*b), -tent s r b x/√(r-4*b)])
        fun _ => co 1)
    convert g using 2 with i
    funext W
    rcases i with x | _
    · simp only [Sum.elim_inl, Fin.sum_univ_five]
      change W (max x 0) - xi s r b W * tent s r b x = 1*W (max x 0) + (-tent s r b x/√(r-4*b))*W (s+r/2-b) +
        (tent s r b x/√(r-4*b))*W (s+b) + (tent s r b x/√(r-4*b))*W (s+r-b) + (-tent s r b x/√(r-4*b))*W (s+r/2+b)
      rw [xi]; ring
    · simp only [Sum.elim_inr, Fin.sum_univ_five]
      change xi s r b W = 0*W 0 + (1/√(r-4*b))*W (s+r/2-b) +
        (-1/√(r-4*b))*W (s+b) + (-1/√(r-4*b))*W (s+r-b) + (1/√(r-4*b))*W (s+r/2+b)
      rw [xi]; ring
  have hx (x : ℝ) : MemLp (fun W : Path => W (max x 0) - xi s r b W * tent s r b x) 2 wiener :=
    (eval_L2 (le_max_right _ _)).sub ((xi_L2 h hs hb).mul_const _)
  have ind := gp.indepFun_of_covariance_eq_zero (fun x => (hx x).aestronglyMeasurable.aemeasurable)
    (fun _ => xi_meas.aemeasurable) fun x _ => by
      rw [covariance_eq_sub (hx x) (xi_L2 h hs hb), xi_zero h hs hb, mul_zero, sub_zero]
      have x0 := le_max_right x 0
      have e : ∀ W : Path, ((fun W : Path => W (max x 0) - xi s r b W * tent s r b x) * fun W : Path => xi s r b W) W =
          W (max x 0) * xi s r b W - tent s r b x * (xi s r b W * xi s r b W) := fun W => by
        simp only [Pi.mul_apply]; ring
      simp only [e]
      have jj := integral_sub ((eval_L2 x0).integrable_mul (xi_L2 h hs hb))
        (((xi_L2 h hs hb).integrable_mul (xi_L2 h hs hb)).const_mul (tent s r b x))
      simp only [Pi.mul_apply] at jj
      rw [jj, integral_const_mul, xi_one h hs hb,
        xi_cov h hs hb x0]
      rcases le_total 0 x with hx0 | hx0
      · rw [max_eq_left hx0]; ring
      · rw [max_eq_right hx0, tent_out h (Or.inl (by linarith)) hb, tent_out h (Or.inl (by linarith)) hb]; ring
  exact ind.comp measurable_id (measurable_pi_apply ())

/-- **A fresh draw of `xi` preserves the law of the path.** -/
theorem redraw_law (h : 4*b < r) (hs : 0 ≤ s) (hb : 0 ≤ b) :
    MeasurePreserving (redraw s r b) (wiener.prod nor) wiener := by
  refine ⟨redraw_meas, ?_⟩
  let V : Path → Path := fun W => ⟨fun x => W (max x 0) - xi s r b W * tent s r b x, by fun_prop⟩
  have mV : Measurable V := ContinuousMap.measurable_iff_eval.mpr fun x =>
    (ContinuousMap.measurable_eval _).sub (xi_meas.mul_const _)
  have ind : IndepFun V (fun W : Path => xi s r b W) wiener := by
    have h0 := tent_indep h hs hb
    rw [IndepFun_iff_Indep] at h0 ⊢
    have hc : (inferInstance : MeasurableSpace Path) = MeasurableSpace.comap (fun (W : Path) (x : ℝ) => W x) inferInstance := by
      rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
      change _ = MeasurableSpace.comap _ (⨆ t : ℝ, MeasurableSpace.comap (fun b : ℝ → ℝ => b t) inferInstance)
      rw [MeasurableSpace.comap_iSup]
      simp only [MeasurableSpace.comap_comp]; rfl
    have : MeasurableSpace.comap V inferInstance =
        MeasurableSpace.comap (fun (W : Path) (x : ℝ) => W (max x 0) - xi s r b W * tent s r b x) inferInstance := by
      rw [hc, MeasurableSpace.comap_comp]; rfl
    rw [this]; exact h0
  have pair := (indepFun_iff_map_prod_eq_prod_map_map mV.aemeasurable xi_meas.aemeasurable).mp ind
  rw [xi_law h hs hb] at pair
  let add : Path × ℝ → Path := fun p => p.1 + p.2 • tent s r b
  have mA : Measurable add := ContinuousMap.measurable_iff_eval.mpr fun x =>
    ((ContinuousMap.measurable_eval x).comp measurable_fst).add (measurable_snd.mul_const _)
  have e1 : wiener.map (fun W => add (V W, xi s r b W)) = wiener := by
    refine (Measure.map_congr ?_).trans Measure.map_id
    filter_upwards [flat_left] with W hW
    ext x
    change W (max x 0) - xi s r b W * tent s r b x + xi s r b W * tent s r b x = W x
    rw [hW x]; ring
  have e2 : (wiener.prod nor).map (redraw s r b) = (wiener.prod nor).map (fun p => add (V p.1, p.2)) := by
    refine Measure.map_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae flat_left] with p hp
    ext x
    change p.1 x + (p.2 - xi s r b p.1)*tent s r b x = p.1 (max x 0) - xi s r b p.1 * tent s r b x + p.2 * tent s r b x
    rw [← hp x]; ring
  have e3 : (wiener.prod nor).map (fun p => add (V p.1, p.2)) = ((wiener.map V).prod nor).map add := by
    have := (MeasurePreserving.prod (⟨mV, rfl⟩ : MeasurePreserving V wiener (wiener.map V)) (MeasurePreserving.id nor)).map_eq
    rw [← this, Measure.map_map mA (by fun_prop)]; rfl
  rw [e2, e3, ← pair, Measure.map_map mA (mV.prodMk xi_meas)]
  exact e1

end OracleCount.RandomCuts.WindowCuts
