import RandomCuts.Haar
import RandomCuts.Chance

/-! # Greedy splitting when only the middle is allowed

This is greedy splitting of the Brownian model with one candidate per bin, which is always the middle.
A bin of length l is cut if Z² < l³/16 for a standard normal Z. The Z of all bins are independent, so
the mean cost satisfies a recursion in l and l/2. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.RandomCuts
open Penalised.Local (Path wiener wiener_brownian)
variable {w : ℝ → ℝ} {a c l t : ℝ}

/-- The only candidate is the middle. -/
def halves : Tree (Fin 1 → ℝ) := fun _ _ => 1/2

theorem halves_inside : Inside halves := fun _ _ => by constructor <;> norm_num [halves]

/-- The mean cost on [0,l] of greedy splitting that may only cut at the middle, and does so exactly
if that lowers the cost. -/
def midCost (l : ℝ) : ℝ := ∫ W : Path, final W halves 0 l ∂wiener

/-- The cuts as numbers. -/
def halfCut : Tree ℝ := fun _ => 1/2

theorem halfCut_in : In halfCut := fun _ => by constructor <;> norm_num [halfCut]

/-- The cost after d rounds without the noise of the whole interval, from the noise at the cuts. -/
def rest : ℕ → Tree ℝ → ℝ → ℝ
  | 0, _, l => l^3/12
  | d+1, Z, l => if (Z [])^2 < l^3/16 then rest d (below false Z) (l/2) + rest d (below true Z) (l/2) + (Z [])^2
      else l^3/12

theorem greedy_rest (d : ℕ) : ∀ {a c}, a < c → greedy w d halves a c =
    (w c - w a)^2/(c-a) + rest d (fun v => noiseAt w v halfCut a c) (c-a) := by
  induction d with
  | zero => intro a c _; rw [greedy, cost, rest, add_comm]
  | succ d ih =>
    intro a c h
    have hp := place_mem h (p := 1/2) (by constructor <;> norm_num)
    have hm : place a c (1/2) = (a+c)/2 := by unfold place; ring
    have hz := zed_sq (w := w) hp.1 hp.2
    have ha := after_eq (w := w) (a := a) (c := c) (p := 1/2)
    have hb : ∀ i, Best w a c (halves []) i ↔ zed w a c (place a c (1/2))^2 < (c-a)^3/16 := by
      intro i
      have : ∀ j : Fin 1, after w a c (place a c (halves [] j)) = after w a c (place a c (1/2)) := fun _ => rfl
      simp only [Best, this, le_refl, implies_true, and_true, ha, hz]
      constructor <;> intro h <;> linarith
    have hr : noiseAt w [] halfCut a c = zed w a c (place a c (1/2)) := rfl
    have e1 : c - place a c (1/2) = (c-a)/2 := by rw [hm]; ring
    have e2 : place a c (1/2) - a = (c-a)/2 := by rw [hm]; ring
    rw [greedy, rest]
    simp only [hr]
    rcases atBest_cases (Best w a c (halves [])) with ⟨i, hi, e⟩ | ⟨hn, e⟩ <;> rw [e]
    · rw [ite_eq_left ((hb i).mp hi)]
      have i1 := ih hp.1
      have i2 := ih hp.2
      change greedy w d halves a (place a c (1/2)) + greedy w d halves (place a c (1/2)) c = _
      rw [i1, i2, hz, bump, e1, e2]
      change _ = _ + (rest d (fun v => noiseAt w v halfCut a (place a c (1/2))) _ +
        rest d (fun v => noiseAt w v halfCut (place a c (1/2)) c) _ + _)
      ring
    · rw [ite_eq_right fun h => hn 0 ((hb 0).mpr h), cost]; ring

theorem rest_mem (d : ℕ) : ∀ {Z : Tree ℝ} {l}, 0 ≤ l → 0 ≤ rest d Z l ∧ rest d Z l ≤ l^3/12 := by
  induction d with
  | zero => intro Z l h; exact ⟨by rw [rest]; positivity, le_rfl⟩
  | succ d ih =>
    intro Z l h
    have h1 := ih (Z := below false Z) (l := l/2) (by positivity)
    have h2 := ih (Z := below true Z) (l := l/2) (by positivity)
    have h3 := sq_nonneg (Z [])
    rw [rest]
    split_ifs with hz
    · constructor
      · linarith [h1.1, h2.1]
      · have : (l/2)^3 = l^3/8 := by ring
        linarith [h1.2, h2.2]
    · exact ⟨by positivity, le_rfl⟩

theorem rest_meas (d : ℕ) (l : ℝ) : Measurable fun Z => rest d Z l := by
  induction d generalizing l with
  | zero => exact measurable_const
  | succ d ih =>
    have h0 : Measurable fun Z : Tree ℝ => (Z [])^2 := (measurable_pi_apply []).pow_const 2
    exact Measurable.ite (measurableSet_lt h0 measurable_const)
      ((((ih _).comp (below_meas false)).add ((ih _).comp (below_meas true))).add h0) measurable_const

theorem rest_int (d : ℕ) (hl : 0 ≤ l) : Integrable (fun Z => rest d Z l) (treeLaw nor) :=
  (integrable_const (l^3/12)).mono' (rest_meas d l).aestronglyMeasurable (ae_of_all _ fun Z => by
    rw [Real.norm_of_nonneg (rest_mem d hl).1]; exact (rest_mem d hl).2)

/-- The mean of `rest`. -/
def restMean (d : ℕ) (l : ℝ) : ℝ := ∫ Z, rest d Z l ∂treeLaw nor

/-- The probability that |Z| ≤ t. -/
def prob (t : ℝ) : ℝ := nor.real (Icc (-t) t)

theorem small_set (ht : 0 ≤ t) : {z : ℝ | z^2 < t^2} = Ioo (-t) t := by
  ext z
  rw [mem_ofPred_eq, sq_lt_sq, abs_of_nonneg ht, abs_lt]; rfl

theorem dens_deriv (z : ℝ) : HasDerivAt (fun z => -(z * dens z)) (z^2 * dens z - dens z) z := by
  have h1 : HasDerivAt dens (-z * dens z) z := by
    rw [show dens = fun x => (√(2*Real.pi))⁻¹ * Real.exp (-(x^2/2)) from funext dens_eq]
    have := (((hasDerivAt_pow 2 z).div_const 2).neg.exp).const_mul (√(2*Real.pi))⁻¹
    refine this.congr_deriv ?_
    norm_num; ring
  refine ((hasDerivAt_id z).mul h1).neg.congr_deriv ?_
  simp only [id]; ring

/-- The noise of the cuts that are made. -/
theorem small_sq (ht : 0 ≤ t) : ∫ z in {z : ℝ | z^2 < t^2}, z^2 ∂nor = prob t - 2*t*dens t := by
  have hc : Continuous fun z => z^2 * dens z := by have := dens_cont; fun_prop
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -t) (b := t) (fun z _ => dens_deriv z)
    ((hc.sub dens_cont).intervalIntegrable _ _)
  have e : dens (-t) = dens t := by rw [dens_eq, dens_eq, neg_sq]
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (dens_cont.intervalIntegrable _ _),
    ← nor_Icc (by linarith), e] at h1
  have h2 : ∫ z in {z : ℝ | z^2 < t^2}, z^2 ∂nor = ∫ z in (-t)..t, z^2 * dens z := by
    rw [small_set ht, ← integral_indicator measurableSet_Ioo, integral_gaussianReal_eq_integral_smul one_ne_zero,
      intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases h : z ∈ Ioo (-t) t
    · simp only [indicator_of_mem h, smul_eq_mul]; ring
    · simp only [indicator_of_notMem h, smul_zero]
  rw [h2]; unfold prob; linarith

theorem small_prob (ht : 0 ≤ t) : nor.real {z : ℝ | z^2 < t^2} = prob t := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [small_set ht, prob, measureReal_def, measureReal_def, measure_congr Ioo_ae_eq_Icc]

/-- The recursion for finitely many rounds. -/
theorem restMean_succ (d : ℕ) (hl : 0 ≤ l) (ht : 0 ≤ t) (h : l^3/16 = t^2) : restMean (d+1) l =
    (1 - prob t)*(l^3/12) + 2*prob t*restMean d (l/2) + (prob t - 2*t*dens t) := by
  set S := {z : ℝ | z^2 < t^2}
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have hsq : Integrable (fun z : ℝ => z^2) nor := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hl2 : 0 ≤ l/2 := by positivity
  have hi := rest_int d hl2
  have i0 : Integrable (fun p : ℝ × Tree ℝ × Tree ℝ => rest (d+1) (join p) l) (nor.prod ((treeLaw nor).prod (treeLaw nor))) :=
    (split nor).integrable_comp_of_integrable (rest_int (d+1) hl)
  have e0 : restMean (d+1) l = ∫ p, rest (d+1) (join p) l ∂nor.prod ((treeLaw nor).prod (treeLaw nor)) := by
    have h1 := integral_map (μ := nor.prod ((treeLaw nor).prod (treeLaw nor))) join_meas.aemeasurable
      (rest_meas (d+1) l).aestronglyMeasurable
    rwa [(split nor).map_eq] at h1
  have e1 (z : ℝ) : ∫ q : Tree ℝ × Tree ℝ, rest (d+1) (join (z, q)) l ∂(treeLaw nor).prod (treeLaw nor) =
      S.indicator (fun z => 2*restMean d (l/2) + z^2) z + Sᶜ.indicator (fun _ => l^3/12) z := by
    by_cases hz : z^2 < t^2
    · have hz' : z ∈ S := hz
      have j1 : Integrable (fun q : Tree ℝ × Tree ℝ => rest d q.1 (l/2)) ((treeLaw nor).prod (treeLaw nor)) := hi.comp_fst _
      have j2 : Integrable (fun q : Tree ℝ × Tree ℝ => rest d q.2 (l/2)) ((treeLaw nor).prod (treeLaw nor)) := hi.comp_snd _
      have j3 : Integrable (fun q : Tree ℝ × Tree ℝ => rest d q.1 (l/2) + rest d q.2 (l/2)) ((treeLaw nor).prod (treeLaw nor)) :=
        j1.add j2
      have k1 := integral_fun_fst (μ := treeLaw nor) (ν := treeLaw nor) fun Z => rest d Z (l/2)
      have k2 := integral_fun_snd (μ := treeLaw nor) (ν := treeLaw nor) fun Z => rest d Z (l/2)
      rw [probReal_univ, one_smul] at k1 k2
      simp only [rest, join_root, join_false, join_true, h, ite_eq_left hz]
      rw [indicator_of_mem hz', indicator_of_notMem (by simpa using hz'), integral_add j3 (integrable_const _),
        integral_add j1 j2, k1, k2, integral_const, probReal_univ, one_smul, restMean]
      ring
    · have hz' : z ∉ S := hz
      simp only [rest, join_root, h, ite_eq_right hz]
      rw [indicator_of_notMem hz', indicator_of_mem (show z ∈ Sᶜ from hz'), integral_const, probReal_univ, one_smul, zero_add]
  rw [e0, integral_prod _ i0]
  simp only [e1]
  have j1 : Integrable (fun z : ℝ => 2*restMean d (l/2) + z^2) nor := (integrable_const _).add hsq
  rw [integral_add (j1.indicator hS) ((integrable_const _).indicator hS.compl), integral_indicator hS,
    integral_indicator hS.compl, integral_add (integrable_const _).integrableOn hsq.integrableOn, small_sq ht,
    setIntegral_const, setIntegral_const, probReal_compl_eq_one_sub hS, small_prob ht]
  simp only [smul_eq_mul]; ring

theorem greedy_mean (d : ℕ) (hl : 0 < l) : Integrable (fun W : Path => greedy W d halves 0 l) wiener ∧
    ∫ W : Path, greedy W d halves 0 l ∂wiener = 1 + restMean d l := by
  have h0 := inc_sq le_rfl hl
  have law := noise_law halfCut_in le_rfl hl
  have i2 : Integrable (fun W : Path => rest d (fun v => noiseAt W v halfCut 0 l) (l-0)) wiener := by
    rw [sub_zero]; exact law.integrable_comp_of_integrable (rest_int d hl.le)
  have e2 : ∫ W : Path, rest d (fun v => noiseAt W v halfCut 0 l) (l-0) ∂wiener = restMean d l := by
    have hm := (rest_meas d l).aestronglyMeasurable (μ := treeLaw nor)
    have e : restMean d l = ∫ Z, rest d Z l ∂PricedTree.noise := rfl
    rw [sub_zero, e, ← law.map_eq]
    exact (integral_map law.measurable.aemeasurable (rest_meas d l).aestronglyMeasurable).symm
  simp only [greedy_rest d hl]
  exact ⟨h0.1.add i2, by rw [integral_add h0.1 i2, h0.2, e2]⟩

theorem mid_tendsto (hl : 0 < l) : Tendsto (fun d => 1 + restMean d l) atTop (𝓝 (midCost l)) := by
  have h := tendsto_integral_of_dominated_convergence (μ := wiener) (F := fun d (W : Path) => greedy W d halves 0 l)
    (f := fun W : Path => final W halves 0 l) (fun W => cost W 0 l) (fun d => (greedy_mean d hl).1.aestronglyMeasurable)
    (greedy_mean 0 hl).1 (fun d => ae_of_all _ fun W => ?_)
    (ae_of_all _ fun W => final_tendsto halves_inside hl)
  · simp only [(greedy_mean _ hl).2] at h; exact h
  · rw [Real.norm_of_nonneg (greedy_nonneg d halves_inside hl)]
    exact antitone_nat_of_succ_le (f := fun d => greedy W d halves 0 l) (fun d => greedy_succ d halves 0 l) (Nat.zero_le d)

theorem mid_mem (hl : 0 < l) : 1 ≤ midCost l ∧ midCost l ≤ 1 + l^3/12 := by
  have h (d : ℕ) : 0 ≤ restMean d l ∧ restMean d l ≤ l^3/12 := by
    refine ⟨integral_nonneg fun Z => (rest_mem d hl.le).1, ?_⟩
    refine (integral_mono (rest_int d hl.le) (integrable_const _) fun Z => (rest_mem d hl.le).2).trans_eq ?_
    simp
  exact ⟨ge_of_tendsto' (mid_tendsto hl) fun d => by linarith [(h d).1],
    le_of_tendsto' (mid_tendsto hl) fun d => by linarith [(h d).2]⟩

/-- **The recursion for the mean cost.** -/
theorem mid_step (hl : 0 < l) (ht : 0 ≤ t) (h : l^3/16 = t^2) : midCost l =
    1 + (1 - prob t)*(l^3/12) + 2*prob t*(midCost (l/2) - 1) + (prob t - 2*t*dens t) := by
  refine tendsto_nhds_unique ((mid_tendsto hl).comp (tendsto_add_atTop_nat 1)) ?_
  have h1 := ((((mid_tendsto (half_pos hl)).sub_const 1).const_mul (2*prob t)).const_add
    (1 + (1 - prob t)*(l^3/12))).add_const (prob t - 2*t*dens t)
  refine h1.congr fun d => ?_
  simp only [Function.comp, restMean_succ d hl.le ht h]; ring

end OracleCount.RandomCuts
