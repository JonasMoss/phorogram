import MenuOrder.NearStep

/-! # Allowed knots near a grid with few cells

`coarse_menu`: one fixed partition, with one allowed knot near every grid point, has a mean loss of at most
3Fn/N² + 2N, after multiplication with n. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral GridH1

variable {f f' : ℝ → ℝ} {n N : ℕ} {S : Set ℝ} {p : ℕ → ℝ}

/-- Bins between the places p 0 < p 1 < ... -/
theorem places_patch (h : Dens f f') (X : Fin n → ℝ) (M : ℕ) (hp : ∀ i < M, p i < p (i+1))
    (hS : ∀ i ≤ M, p i ∈ S) :
    ∃ C, Patch (· ∈ S) (p 0) (p M) C ∧ lossOf f X C ≤ ∑ i ∈ Finset.range M,
      ((p (i+1) - p i)^2*(∫ x in p i..p (i+1), f' x ^ 2) +
        massErr f X (p i) (p (i+1))^2/(p (i+1) - p i)) := by
  induction M with
  | zero => exact ⟨∅, ⟨by simp, by simp, by simp, by simp⟩, by simp [lossOf]⟩
  | succ M ih =>
    obtain ⟨C, hC, hl⟩ := ih (fun i hi => hp i (by omega)) (fun i hi => hS i (by omega))
    have hlt := hp M (by omega)
    have hs := Patch.singleton (allowed := (· ∈ S)) hlt (hS M (by omega)) (hS _ le_rfl)
    have h0 : p 0 ≤ p M := by
      have : ∀ i ≤ M, p 0 ≤ p i := fun i hi => by
        induction i with
        | zero => exact le_rfl
        | succ i ih => exact (ih (by omega)).trans (hp i (by omega)).le
      exact this M le_rfl
    refine ⟨_, hC.append hs h0 hlt.le, ?_⟩
    rw [hC.lossOf_append hs, Finset.sum_range_succ]
    refine add_le_add hl ?_
    simpa [lossOf] using h.loss_le (X := X) hlt

theorem massErr_int (hD : Dens f f') (hn : 0 < n) {l r : ℝ} (h0 : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    Integrable (fun X => massErr f X l r^2) (iidLaw (densLaw f) n) := by
  have hprob := hD.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine Integrable.of_bound ((GridH1.measurable_massErr f n l r).pow_const 2).aestronglyMeasurable 1
    (ae_of_all _ fun X => ?_)
  have h1 := dev_bound hD hn h0 hlr hr X
  rw [dev, abs_mul, abs_of_pos hn'] at h1
  have h2 : |massErr f X l r| ≤ 1 := le_of_mul_le_mul_left (by linarith) hn'
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) h2

/-- **Few cells.** -/
theorem coarse_menu (hD : Dens f f') (hn : 0 < n) (hN : 0 < N) (h0 : (0:ℝ) ∈ S) (h1 : (1:ℝ) ∈ S)
    (hS : ∀ k : ℕ, 0 < k → k < N → ∃ p : ℝ, |p - k| ≤ 1/4 ∧ p/N ∈ S) :
    n * ∫ X, knotLoss f X S ∂iidLaw (densLaw f) n ≤ 3 * top f' * (n/(N:ℝ)^2) + 2*N := by
  have hprob := hD.prob
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨ρ, h2, h3, hρ, hρS⟩ := exists_moves hN h0 h1 hS
  set p : ℕ → ℝ := fun k => ρ k / N with hp
  have p0 : p 0 = 0 := by rw [hp]; simp [h2]
  have pN : p N = 1 := by simp only [hp]; rw [h3, div_self hN'.ne']
  have gap (i : ℕ) (hi : i < N) : 1/(2*N) ≤ p (i+1) - p i ∧ p (i+1) - p i ≤ 3/(2*N) := by
    have a := abs_le.1 (hρ i hi.le)
    have b := abs_le.1 (hρ (i+1) hi)
    push_cast at b
    have e : p (i+1) - p i = (ρ (i+1) - ρ i)/N := by simp only [hp]; ring
    rw [e]
    constructor
    · rw [div_le_div_iff₀ (by positivity) hN']; nlinarith
    · rw [div_le_div_iff₀ hN' (by positivity)]; nlinarith
  have hlt (i : ℕ) (hi : i < N) : p i < p (i+1) := by
    have := (gap i hi).1
    have : 0 < 1/(2*(N:ℝ)) := by positivity
    linarith
  have pos : ∀ i ≤ N, 0 ≤ p i := fun i hi => by
    induction i with
    | zero => exact p0.ge
    | succ i ih => exact (ih (by omega)).trans (hlt i hi).le
  have le1 : ∀ j, ∀ i, i + j = N → p i ≤ 1 := fun j => by
    induction j with
    | zero => intro i hi; rw [show i = N by omega, pN]
    | succ j ih => intro i hi; exact (hlt i (by omega)).le.trans (ih (i+1) (by omega))
  have le1' (i : ℕ) (hi : i ≤ N) : p i ≤ 1 := le1 (N-i) i (by omega)
  set P := iidLaw (densLaw f) n
  let U (X : Fin n → ℝ) : ℝ := ∑ i ∈ Finset.range N, ((3/(2*(N:ℝ)))^2*(∫ x in p i..p (i+1), f' x ^ 2) +
    2*N*massErr f X (p i) (p (i+1))^2)
  have hle (X : Fin n → ℝ) : knotLoss f X S ≤ U X := by
    obtain ⟨C, hC, hl⟩ := places_patch hD X N hlt hρS
    rw [p0, pN] at hC
    have hP : PartitionOn (· ∈ S) C := ⟨hC.proper, hC.knots, hC.sep, hC.covers⟩
    refine (knotLoss_le f X hP).trans ?_
    rw [hP.histLoss_cont X hD.cont]
    refine hl.trans (Finset.sum_le_sum fun i hi => ?_)
    obtain ⟨g1, g2⟩ := gap i (Finset.mem_range.1 hi)
    have g0 : 0 < p (i+1) - p i := lt_of_lt_of_le (by positivity) g1
    refine add_le_add ?_ ?_
    · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ g0.le g2 2)
        (intervalIntegral.integral_nonneg (hlt i (Finset.mem_range.1 hi)).le fun _ _ => sq_nonneg _)
    · rw [div_le_iff₀ g0]
      have h5 : 1 ≤ 2*N*(p (i+1) - p i) := by
        have := mul_le_mul_of_nonneg_left g1 (show 0 ≤ 2*(N:ℝ) by positivity)
        rwa [mul_one_div, div_self (by positivity)] at this
      nlinarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg (massErr f X (p i) (p (i+1))))]
  have iM (i : ℕ) (hi : i ∈ Finset.range N) : Integrable (fun X => massErr f X (p i) (p (i+1))^2) P := by
    have hi := Finset.mem_range.1 hi
    exact massErr_int hD hn (pos i hi.le) (hlt i hi).le (le1' _ hi)
  have iV (i : ℕ) (hi : i ∈ Finset.range N) : Integrable (fun X => (3/(2*(N:ℝ)))^2*(∫ x in p i..p (i+1), f' x ^ 2) +
      2*N*massErr f X (p i) (p (i+1))^2) P := (integrable_const _).add ((iM i hi).const_mul _)
  have iU : Integrable U P := integrable_finsetSum _ iV
  have h4 := integral_mono_of_nonneg (μ := P) (ae_of_all _ fun X => SampleMenu.knotLoss_nonneg f X S) iU
    (ae_of_all _ hle)
  have h5 : ∫ X, U X ∂P ≤ (3/(2*(N:ℝ)))^2 * (∫ x in (0:ℝ)..1, f' x ^ 2) + 2*N*(1/n) := by
    rw [show ∫ X, U X ∂P = _ from integral_finsetSum _ iV]
    have e1 : ∀ i ∈ Finset.range N, ∫ X, ((3/(2*(N:ℝ)))^2*(∫ x in p i..p (i+1), f' x ^ 2) +
        2*N*massErr f X (p i) (p (i+1))^2) ∂P ≤ (3/(2*(N:ℝ)))^2*(∫ x in p i..p (i+1), f' x ^ 2) +
        2*N/n*(prim f (p (i+1)) - prim f (p i)) := fun i hi => by
      rw [integral_add (integrable_const _) ((iM i hi).const_mul _),
        integral_const_mul (2*(N:ℝ)) fun X => massErr f X (p i) (p (i+1))^2]
      have hi := Finset.mem_range.1 hi
      rw [mass_var_eq hD hn (pos i hi.le) (hlt i hi).le (le1' _ hi)]
      simp only [integral_const, probReal_univ, one_smul]
      refine add_le_add le_rfl ?_
      have : 0 ≤ prim f (p (i+1)) - prim f (p i) := sub_nonneg.2 (hD.mono (hlt i hi).le)
      calc _ = 2*N/n*((prim f (p (i+1)) - prim f (p i))*(1-(prim f (p (i+1)) - prim f (p i)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    refine (Finset.sum_le_sum e1).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub (fun i => prim f (p i)),
      intervalIntegral.sum_integral_adjacent_intervals fun i _ => hD.sq _ _, p0, pN, hD.prim_one, prim_zero]
    ring
  have h6 : ∫ x in (0:ℝ)..1, f' x ^ 2 ≤ top f' := by unfold top; linarith
  have h7 := energy_nonneg f'
  calc _ ≤ n * ((3/(2*(N:ℝ)))^2 * top f' + 2*N*(1/n)) := by
        refine mul_le_mul_of_nonneg_left (h4.trans (h5.trans ?_)) hn'.le
        gcongr
    _ = 9/4 * (top f' * (n/(N:ℝ)^2)) + 2*N := by field_simp; ring
    _ ≤ _ := by
        have : 0 ≤ top f' * (n/(N:ℝ)^2) := by have := top_ge f'; positivity
        linarith

end OracleCount.MenuOrder
