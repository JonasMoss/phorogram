module

public import PseudoRegular.PathBestLimit
public import PriceLimit.Sure
import Mathlib.Tactic

/-! # A common unit-grid bound for the two path optima -/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open AlmostSure SharpRisk SharpCount.Mesh

variable {L s : ℝ} {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ}

theorem pathBest_le_bins (r : Bool) (hs : 0 ≤ s) (w : ℝ → ℝ) (hL : 0 ≤ L) :
    pathBest r s w L ≤ pathBest false s w L := by
  have := pathPart_nonempty hL
  refine le_ciInf fun b => (pathBest_le r hs w b.2).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) hs)
  cases r
  · exact le_rfl
  exact runs_le_card _

private theorem steps_le (g : ℕ → ℝ) (d s : ℝ) (m : ℕ) :
    opt (fun i j => modelCost 1 1 d g i j + s) m ≤
      (∑ i ∈ Finset.range m, g i ^ 2) + m * (d^3/12 + s) := by
  induction m with
  | zero => simp [opt_zero]
  | succ n ih =>
    have h := opt_le (fun i j => modelCost 1 1 d g i j + s) (Nat.lt_succ_self n)
    have he : modelCost 1 1 d g n (n+1) = d^3/12 + g n ^ 2 := by simp [modelCost]
    rw [Finset.sum_range_succ,Nat.cast_succ]
    rw [he] at h
    linarith

def pathGridSquares (L : ℝ) (m : ℕ) (w : ℝ → ℝ) :=
  ∑ i ∈ Finset.range m, extendGrid (gridNoise m (pathRescale L w)) i ^ 2

theorem pathBest_grid_bound (r : Bool) (hs : 0 ≤ s) (w : ℝ → ℝ) (hL : 1 ≤ L) :
    pathBest r s w L ≤ pathGridSquares L ⌊L⌋₊ w + L * (2/3 + s) := by
  have hpos := zero_lt_one.trans_le hL
  have hm := Nat.floor_pos.mpr hL
  apply (pathBest_le_bins r hs w hpos.le).trans
  rw [pathBest_unit false s hpos]
  apply (pathUnit_bin_le_grid hs hpos.le hm _).trans
  rw [binGrid_opt s _ hm]
  apply (steps_le _ _ _ _).trans
  have hm' : 1 ≤ (⌊L⌋₊:ℝ) := by exact_mod_cast hm
  have hd : L/⌊L⌋₊ ≤ 2 := (div_le_iff₀ (by positivity)).mpr
    (by linarith [Nat.lt_floor_add_one L])
  refine add_le_add le_rfl (mul_le_mul (Nat.floor_le hpos.le) (add_le_add ?_ le_rfl)
    (by positivity) hpos.le)
  linarith [pow_le_pow_left₀ (show 0 ≤ L / ⌊L⌋₊ by positivity) hd 3]

theorem pathGridSquares_law (h : IsBrownianReal W P) (hL : 0 < L) (hm : 0 < m) :
    IdentDistrib (fun ω => pathGridSquares L m (fun t => W t.toNNReal ω))
      (fun g : ℕ → ℝ => ∑ i ∈ Finset.range m, g i ^ 2) P gaussLaw := by
  let Y := fun g : ℕ → ℝ => fun i : Fin m => g i
  let X := fun ω => gridNoise m (pathRescale L (fun t => W t.toNNReal ω))
  have hY : Measurable Y := Measurable.of_eval fun _ => measurable_pi_apply _
  have hx := gridLaw_rescale h hL m hm
  have hi : IdentDistrib X Y P gaussLaw :=
    ⟨hx.aemeasurable,hY.aemeasurable,hx.map_eq.trans (gaussLaw_fin _).symm⟩
  let F := fun v : Fin m → ℝ => ∑ i ∈ Finset.range m, extendGrid v i ^ 2
  have hf : Measurable F := by
    refine Finset.measurable_sum _ fun i _ => ?_
    unfold extendGrid
    split <;> fun_prop
  have he : (fun g : ℕ → ℝ => ∑ i ∈ Finset.range m, g i ^ 2) = F ∘ Y := by
    funext g
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [extendGrid,dite_eq_left (Finset.mem_range.mp hi)]
  rw [he]
  exact hi.comp hf

theorem pathGridSquares_memLp (h : IsBrownianReal W P) (hL : 0 < L) (hm : 0 < m) :
    MemLp (fun ω => pathGridSquares L m (fun t => W t.toNNReal ω)) 2 P := by
  apply (pathGridSquares_law h hL hm).symm.memLp_snd
  exact memLp_finsetSum _ fun i _ => PriceLimit.sq_memLp i

theorem pathGridSquares_moment (h : IsBrownianReal W P) (hL : 0 < L) (hm : 0 < m) :
    (∫ ω, pathGridSquares L m (fun t => W t.toNNReal ω) ^ 2 ∂P) ≤ fourth * m ^ 2 := by
  have hi := (pathGridSquares_law h hL hm).comp (show Measurable (fun x : ℝ => x^2) by fun_prop)
  refine hi.integral_eq.trans_le ?_
  have hm' : MemLp (fun g : ℕ → ℝ => ∑ i ∈ Finset.range m, g i ^ 2) 2 gaussLaw :=
    memLp_finsetSum _ fun i _ => PriceLimit.sq_memLp i
  have h4 : Integrable (fun g : ℕ → ℝ => ∑ i ∈ Finset.range m, g i ^ 4) gaussLaw :=
    integrable_finsetSum _ fun i _ => PriceLimit.four_integrable i
  refine (integral_mono hm'.integrable_sq (h4.const_mul (m:ℝ)) (fun g => ?_)).trans ?_
  · have hsum := sq_sum_le_card_mul_sum_sq (s := Finset.range m) (f := fun i => g i ^ 2)
    simpa only [Finset.card_range,← pow_mul] using hsum
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => PriceLimit.four_integrable i)]
  simp only [PriceLimit.four_mean,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem pathBest_memLp (h : IsBrownianReal W P) (r : Bool) (hs : 0 ≤ s) (hL : 1 ≤ L) :
    MemLp (fun ω => pathBest r s (fun t => W t.toNNReal ω) L) 2 P := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hpos := zero_lt_one.trans_le hL
  have hg := pathGridSquares_memLp h hpos (Nat.floor_pos.mpr hL)
  refine (hg.add (memLp_const (L*(2/3+s)))).mono'
    (pathBest_aestronglyMeasurable h r hs L) (Eventually.of_forall fun ω => ?_)
  rw [norm_of_nonneg (pathBest_nonneg r hs _ hpos.le)]
  exact pathBest_grid_bound r hs _ hL

theorem pathBest_sq_moment (h : IsBrownianReal W P) (r : Bool)
    (hs : 0 ≤ s) (hL : 1 ≤ L) :
    (∫ ω, pathBest r s (fun t => W t.toNNReal ω) L ^ 2 ∂P) ≤
      2 * (fourth + (2/3 + s)^2) * L^2 := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have hpos := zero_lt_one.trans_le hL
  have hm := Nat.floor_pos.mpr hL
  let Y := fun ω => pathGridSquares L ⌊L⌋₊ (fun t => W t.toNNReal ω)
  let c := L*(2/3+s)
  have hi : Integrable (fun ω => Y ω ^ 2) P := (pathGridSquares_memLp h hpos hm).integrable_sq
  have h1 : ∀ ω, pathBest r s (fun t => W t.toNNReal ω) L ^ 2 ≤
      2 * (Y ω ^ 2 + c ^ 2) := by
    intro ω
    have h2 : pathBest r s (fun t => W t.toNNReal ω) L ≤ Y ω + c :=
      pathBest_grid_bound r hs _ hL
    exact (pow_le_pow_left₀ (pathBest_nonneg r hs _ hpos.le) h2 2).trans
      (by nlinarith [sq_nonneg (Y ω - c)])
  refine (integral_mono (pathBest_memLp h r hs hL).integrable_sq
    ((hi.add (integrable_const (c^2))).const_mul 2) h1).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hi (integrable_const _),integral_const,
    probReal_univ,one_smul]
  have h3 : (∫ ω, Y ω ^ 2 ∂P) ≤ fourth * L ^ 2 :=
    (pathGridSquares_moment h hpos hm).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hpos.le) 2)
        fourth_nonneg)
  unfold c
  linarith

/-- One exceptional event suffices for both charges simultaneously at all
prices in the unit interval. Outside it there is room for a unit error. -/
theorem pathBest_high_prob (h : IsBrownianReal W P) (hL : 3 ≤ L) :
    P.real {ω | ∃ (r : Bool) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      4*L < pathBest r s (fun t => W t.toNNReal ω) L + 1} ≤ fourth / ⌊L⌋₊ := by
  have := (h.hasLaw_eval 0).isProbabilityMeasure
  have h1 : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have hm := Nat.floor_pos.mpr h1
  let Y := fun ω => pathGridSquares L ⌊L⌋₊ (fun t => W t.toNNReal ω)
  refine le_trans (measureReal_mono
    (μ := P) (s₂ := Y ⁻¹' Ici (2*(⌊L⌋₊:ℝ))) ?_) ?_
  · rintro ω ⟨r,s,hs,hs',he⟩
    have hy : pathBest r s (fun t => W t.toNNReal ω) L ≤ Y ω + L*(2/3+s) :=
      pathBest_grid_bound r hs _ h1
    change 2*(⌊L⌋₊:ℝ) ≤ Y ω
    nlinarith [Nat.floor_le hp.le]
  have hy := (pathGridSquares_law h hp hm).measure_mem_eq
    (measurableSet_Ici (a := 2*(⌊L⌋₊:ℝ)))
  unfold Y
  rw [measureReal_def,hy]
  exact PriceLimit.squares_le hm

theorem pathBest_high_prob_tendsto (h : IsBrownianReal W P) :
    Tendsto (fun L : ℝ => P.real {ω | ∃ (r : Bool) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      4*L < pathBest r s (fun t => W t.toNNReal ω) L + 1}) atTop (𝓝 0) := by
  have hf : Tendsto (fun L : ℝ => ⌊L⌋₊) atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [eventually_ge_atTop (n:ℝ)] with L hL
    exact Nat.le_floor hL
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_div_atTop_nhds_zero_nat fourth).comp hf)
    (Eventually.of_forall fun _ => measureReal_nonneg)
    ((eventually_ge_atTop 3).mono fun _ hL => pathBest_high_prob h hL)

theorem pathBest_sq_moment_uniform (h : IsBrownianReal W P) (r : Bool)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hL : 1 ≤ L) :
    (∫ ω, pathBest r s (fun t => W t.toNNReal ω) L ^ 2 ∂P) ≤
      2 * (fourth + 3) * L^2 := by
  refine (pathBest_sq_moment h r hs hL).trans ?_
  gcongr
  nlinarith

end OracleCount.PseudoRegular
