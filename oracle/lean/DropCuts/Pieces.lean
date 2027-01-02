module
public import DropCuts.Basic
public import Penalised.FastWienerClock
public import Penalised.FastScanCompact
import Mathlib.Tactic

/-! Pieces of the path over disjoint intervals of any length are independent, and a piece of width 8d
has a large increment with probability at least c(1+w)³exp(-w²/2). -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.DropCuts
open Penalised.Local BestWidth
open Penalised.Extreme.Fast.WienerClock (look law amp)
open Penalised.Extreme.Fast.ScanCompact (signed signed_meas symmetry positive_scan)

variable {W : Path} {s : ℝ}

/-- The increments of W on [js,(j+1)s], held fixed after that. -/
def piece (s : ℝ) (j : ℕ) (W : Path) : Path :=
  ⟨fun x => W (j*s+min (max x 0) s)-W (j*s),by fun_prop⟩

theorem piece_eq (W : Path) (j : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ s) : piece s j W x = W (j*s+x)-W (j*s) := by
  change W (j*s+min (max x 0) s)-_ = _
  rw [max_eq_left h0,min_eq_left h1]

theorem piece_measurable (s : ℝ) (j : ℕ) : Measurable (piece s j) :=
  ContinuousMap.measurable_iff_eval.mpr fun t => by
    change Measurable fun W : Path => W _-W _
    exact (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)

private def future (a : ℝ≥0) (W : Path) (t : ℝ≥0) := W (a+t : ℝ≥0) - W a
private def past (a : ℝ≥0) (W : Path) (t : Iic a) := W t.val

private theorem piece_future (hs : 0 ≤ s) (i : ℕ) :
    Measurable[MeasurableSpace.comap (future (i*s.toNNReal)) inferInstance] (piece s i) := by
  have hm : Measurable[MeasurableSpace.comap (future (i*s.toNNReal)) inferInstance]
      (future (i*s.toNNReal)) := measurable_iff_comap_le.mpr le_rfl
  let : MeasurableSpace Path := MeasurableSpace.comap (future (i*s.toNNReal)) inferInstance
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  have h0 : 0 ≤ min (max t 0) s := le_min (le_max_right _ _) hs
  have he : (fun W => piece s i W t) = fun W => future (i*s.toNNReal) W (min (max t 0) s).toNNReal := by
    ext W
    have e : ((i*s.toNNReal+(min (max t 0) s).toNNReal : ℝ≥0):ℝ) = i*s+min (max t 0) s := by
      rw [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_natCast,Real.coe_toNNReal _ hs,Real.coe_toNNReal _ h0]
    have e' : ((i*s.toNNReal : ℝ≥0):ℝ) = i*s := by
      rw [NNReal.coe_mul,NNReal.coe_natCast,Real.coe_toNNReal _ hs]
    change _ = W _-W _
    rw [e,e']; rfl
  rw [he]
  exact (measurable_pi_apply _).comp hm

private theorem piece_past (hs : 0 ≤ s) {i j : ℕ} (h : j < i) :
    Measurable[MeasurableSpace.comap (past (i*s.toNNReal)) inferInstance] (piece s j) := by
  have hm : Measurable[MeasurableSpace.comap (past (i*s.toNNReal)) inferInstance]
      (past (i*s.toNNReal)) := measurable_iff_comap_le.mpr le_rfl
  let : MeasurableSpace Path := MeasurableSpace.comap (past (i*s.toNNReal)) inferInstance
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  have h0 : 0 ≤ min (max t 0) s := le_min (le_max_right _ _) hs
  have h1 : ((j:ℝ)+1)*s ≤ i*s := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hs
  have h2 : min (max t 0) s ≤ s := min_le_right _ _
  have h3 : (0:ℝ) ≤ j*s := by positivity
  let b : Iic (i*s.toNNReal : ℝ≥0) := ⟨⟨j*s,h3⟩,by
    change j*s ≤ ((i*s.toNNReal : ℝ≥0):ℝ)
    rw [NNReal.coe_mul,NNReal.coe_natCast,Real.coe_toNNReal _ hs]; linarith⟩
  let c : Iic (i*s.toNNReal : ℝ≥0) := ⟨⟨j*s+min (max t 0) s,add_nonneg h3 h0⟩,by
    change j*s+min (max t 0) s ≤ ((i*s.toNNReal : ℝ≥0):ℝ)
    rw [NNReal.coe_mul,NNReal.coe_natCast,Real.coe_toNNReal _ hs]; linarith⟩
  have he : (fun W => piece s j W t) =
      fun W => past (i*s.toNNReal) W c-past (i*s.toNNReal) W b := rfl
  rw [he]
  exact ((measurable_pi_apply c).comp hm).sub ((measurable_pi_apply b).comp hm)

/-- Events in different pieces are independent. -/
theorem pieces_independent (hs : 0 ≤ s) {E : ℕ → Set Path} (hE : ∀ i, MeasurableSet (E i)) :
    iIndepSet (fun i => piece s i ⁻¹' E i) wiener := by
  refine (iIndepSet_iff_meas_biInter (fun i => (piece_measurable s i) (hE i))).mpr ?_
  intro t
  induction t using Finset.induction_on_max with
  | empty => simp
  | insert i t h ih =>
    have hi : i ∉ t := fun h' => (h i h').false
    rw [Finset.set_biInter_insert,Finset.prod_insert hi,← ih]
    have hind : IndepFun (future (i*s.toNNReal)) (past (i*s.toNNReal)) wiener :=
      wiener_brownian.toIsPreBrownianReal.indepFun_shift _
    refine (Indep_iff _ _ _).mp ((IndepFun_iff_Indep _ _ _).mp hind) _ _
      (piece_future hs i (hE i)) ?_
    exact MeasurableSet.biInter t.countable_toSet (fun j hj => piece_past hs (h j hj) (hE j))

/-- The probability that all of some pieces are in E. -/
theorem all_pieces (hs : 0 ≤ s) {E : Set Path} (hE : MeasurableSet E) {η : ℝ}
    (h : ∀ i, wiener.real (piece s i ⁻¹' E) ≤ η) (t : Finset ℕ) :
    wiener.real {W | ∀ i ∈ t, piece s i W ∈ E} ≤ η^t.card := by
  have e : {W | ∀ i ∈ t, piece s i W ∈ E} = ⋂ i ∈ t, piece s i ⁻¹' E := by ext; simp
  rw [e,measureReal_def,(iIndepSet_iff_meas_biInter
    (fun i => (piece_measurable s i) hE)).mp (pieces_independent hs fun _ => hE) t,
    ENNReal.toReal_prod,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun i _ => h i

/-! ### Large increments -/

theorem signed_sigma {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (w : ℝ) :
    wiener.real (signed σ 2 w) = wiener.real (signed 1 2 w) := by
  rcases hσ with rfl|rfl
  · rfl
  · exact symmetry 2 w

theorem signed_anti {w w' : ℝ} (h : w ≤ w') : signed 1 2 w' ⊆ signed 1 2 w := by
  rintro W ⟨s,d,h1,h2,h3,h4,h5⟩
  exact ⟨s,d,h1,h2,h3,h4,(mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans_lt h5⟩

/-- The chance of a large increment, from the exact limit for large w. -/
theorem jump_chance : ∃ c > 0, ∀ w : ℝ, 0 ≤ w →
    c*((1+w)^3*Real.exp (-(w^2/2))) ≤ wiener.real (signed 1 2 w) := by
  have h := positive_scan (M := 2) (by norm_num)
  have h1 := h.eventually_const_lt (show (1/4:ℝ) < 2^2*(1-1/2)/4 by norm_num)
  obtain ⟨w0,h2⟩ := eventually_atTop.mp ((eventually_ge_atTop (1:ℝ)).and h1)
  have hw0 : 1 ≤ w0 := (h2 w0 le_rfl).1
  have big (w : ℝ) (hw : w0 ≤ w) : 1/160*((1+w)^3*Real.exp (-(w^2/2))) ≤ wiener.real (signed 1 2 w) := by
    obtain ⟨h3,h4⟩ := h2 w hw
    have hp : 0 < (√(2*Real.pi))⁻¹*Real.exp (-(w^2/2))*w^3 := by positivity
    have e : Penalised.Extreme.Fast.ScanCompact.scale w = (√(2*Real.pi))⁻¹*Real.exp (-(w^2/2))*w^3 := by
      have : w ≠ 0 := by positivity
      simp only [Penalised.Extreme.Fast.ScanCompact.scale,Penalised.Extreme.Fast.ScanCover.prefactor]
      rw [show -(w^2)/2 = -(w^2/2) by ring]
      field_simp
    rw [e,lt_div_iff₀ hp] at h4
    have h5 : (1/5:ℝ) ≤ (√(2*Real.pi))⁻¹ := by
      rw [one_div]
      refine inv_anti₀ (by positivity) (Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩)
      linarith [Real.pi_le_four]
    have h6 : (1+w)^3 ≤ 8*w^3 := by
      calc (1+w)^3 ≤ (2*w)^3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        _ = _ := by ring
    have h7 := Real.exp_pos (-(w^2/2))
    calc 1/160*((1+w)^3*Real.exp (-(w^2/2))) ≤ 1/160*(8*w^3*Real.exp (-(w^2/2))) := by gcongr
      _ = 1/4*(1/5*Real.exp (-(w^2/2))*w^3) := by ring
      _ ≤ 1/4*((√(2*Real.pi))⁻¹*Real.exp (-(w^2/2))*w^3) := by gcongr
      _ ≤ _ := h4.le
  have q0 : 0 < wiener.real (signed 1 2 w0) := lt_of_lt_of_le (by positivity) (big w0 le_rfl)
  refine ⟨min (1/160) (wiener.real (signed 1 2 w0)/(1+w0)^3),by positivity,fun w hw => ?_⟩
  have hpos : 0 ≤ (1+w)^3*Real.exp (-(w^2/2)) := by positivity
  rcases le_total w0 w with h|h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hpos).trans (big w h)
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos).trans ?_
    refine le_trans ?_ (measureReal_mono (signed_anti h))
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    gcongr
    calc (1+w)^3*Real.exp (-(w^2/2)) ≤ (1+w0)^3*1 := by
          gcongr
          exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg w])
      _ = _ := mul_one _

end OracleCount.DropCuts
