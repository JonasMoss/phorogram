module

public import GridH1.CurveCells
public import GridH1.Counts
public import H1Counts.Compete
public import H1Counts.Upper

/-! # The energy of a minimizer on the grid

`fit_curve` turns the fit of any partition into a curve of energy n loss/inf f that agrees with the
centered count at the knots. `grid_cheap` is a partition on the grid with about n^{1/3} bins of
almost equal length, and its loss bounds the energy of the minimizer, in mean by a constant times
n^{1/3}. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {lam T : ℝ} {n G : ℕ} {X : Fin n → ℝ} {B : Bins}

theorem PosDens.spot (h : PosDens f g lam) : ∃ hi, Spot f lam hi 0 1 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image h.cont.continuousOn
  exact ⟨M, le_rfl, one_pos, le_rfl, h.pos, fun x _ => h.low x,
    fun x hx => hM (mem_image_of_mem f hx)⟩

theorem before_times (h : PosDens f g lam) (X : Fin n → ℝ) (hn : 0 < n) (x : ℝ) :
    before (times f X) (prim f x) = n*leftCDF X x := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (∑ i, if prim f (X i) < prim f x then (1:ℝ) else 0) = _
  simp only [h.strict.lt_iff_lt, leftCDF]
  field_simp

/-- The fit as a curve in probability time. -/
theorem fit_curve (h : PosDens f g lam) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) {allowed : ℝ → Prop} (hB : PartitionOn allowed B) :
    ∃ v : ℝ → ℝ, HasEnergyOn v 0 1 (n*lossOf f X B/lam) ∧ ∀ e ∈ B,
      √(n:ℝ)*v (prim f e.1) = before (times f X) (prim f e.1) - (n:ℝ)*prim f e.1 := by
  obtain ⟨hi, s⟩ := h.spot
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  refine ⟨fun t => curve f X B T 0 1 (T*t)/√T, ?_, fun e he => ?_⟩
  · have hu := s.curve_energy (X := X) h.toDens hT hn hB le_rfl zero_le_one le_rfl
    rw [prim_zero, h.prim_one, mul_zero, mul_one] at hu
    have e1 : ∫ z in (0:ℝ)..1, (histogram X B z - f z)^2 = lossOf f X B := hB.histLoss_cont X h.cont
    rw [e1] at hu
    have hu' : HasEnergyOn (curve f X B T 0 1) 0 (0+T) (n*lossOf f X B/lam) := by simpa using hu
    simpa using hu'.rescale hT 0
  · have hL : e.1 ∈ Icc (0:ℝ) 1 := by
      obtain ⟨h₁, h₂, h₃⟩ := hB.proper _ he
      exact ⟨h₁, h₂.le.trans h₃⟩
    have hsf : √(n:ℝ) = T*√T := by
      rw [hn, show T^3 = T^2*T by ring, sqrt_mul (sq_nonneg _), sqrt_sq hT.le]
    simp only
    rw [before_times h X (by exact_mod_cast hn0), s.curve_eq h.toDens hT hL,
      hB.integral_eq_fittedCDF (fun i => (hX i).1.le) he ⟨le_rfl, (hB.proper _ he).2.1.le⟩,
      fittedCDF, sub_self, zero_mul, add_zero, hsf]
    have : √T ≠ 0 := (sqrt_pos.mpr hT).ne'
    field_simp
    rw [hn]; ring

theorem measurable_massErr (f : ℝ → ℝ) (n : ℕ) (l r : ℝ) :
    Measurable fun X : Fin n → ℝ => massErr f X l r := by
  unfold massErr sampleMass
  refine ((Finset.measurable_sum _ fun i _ => ?_).div_const _).sub_const _
  exact Measurable.ite (measurable_pi_apply i measurableSet_Ico) measurable_const measurable_const

/-- Bins between the grid points a 0 < a 1 < ... -/
theorem knots_patch (h : Dens f g) (X : Fin n → ℝ) (hG : 0 < G) {a : ℕ → ℕ} (N : ℕ)
    (ha : ∀ i < N, a i < a (i+1)) (haG : ∀ i ≤ N, a i ≤ G) :
    ∃ C, Patch (OnGrid G) ((a 0:ℝ)/G) ((a N:ℝ)/G) C ∧ lossOf f X C ≤ ∑ i ∈ Finset.range N,
      (((a (i+1):ℝ)/G - (a i:ℝ)/G)^2*(∫ x in (a i:ℝ)/G..(a (i+1):ℝ)/G, g x ^ 2) +
        massErr f X ((a i:ℝ)/G) ((a (i+1):ℝ)/G)^2/((a (i+1):ℝ)/G - (a i:ℝ)/G)) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  induction N with
  | zero => exact ⟨∅, ⟨by simp, by simp, by simp, by simp⟩, by simp [lossOf]⟩
  | succ N ih =>
    obtain ⟨C, hC, hl⟩ := ih (fun i hi => ha i (by omega)) (fun i hi => haG i (by omega))
    have hlt : (a N:ℝ)/G < (a (N+1):ℝ)/G :=
      div_lt_div_of_pos_right (by exact_mod_cast ha N (by omega)) hG'
    have hs := Patch.singleton (allowed := OnGrid G) hlt ⟨a N, haG N (by omega), rfl⟩
      ⟨a (N+1), haG _ le_rfl, rfl⟩
    have h0 : (a 0:ℝ)/G ≤ (a N:ℝ)/G := by
      refine div_le_div_of_nonneg_right ?_ hG'.le
      have : ∀ i ≤ N, a 0 ≤ a i := fun i hi => by
        induction i with
        | zero => exact le_rfl
        | succ i ih => exact (ih (by omega)).trans (ha i (by omega)).le
      exact_mod_cast this N le_rfl
    refine ⟨_, hC.append hs h0 hlt.le, ?_⟩
    rw [hC.lossOf_append hs, Finset.sum_range_succ]
    refine add_le_add hl ?_
    simpa [lossOf] using h.loss_le (X := X) hlt

/-- A partition on the grid with small loss. -/
theorem grid_cheap_all (h : Dens f g) (hT : 1 ≤ T) (hn : (n:ℝ) = T^3) (hG : T ≤ G) :
    ∃ D : (Fin n → ℝ) → ℝ, Measurable D ∧ (∀ X, 0 ≤ D X) ∧ Integrable D (iidLaw (densLaw f) n) ∧
      (∫ X, D X ∂iidLaw (densLaw f) n) ≤ (4*(∫ x in (0:ℝ)..1, g x ^ 2) + 4)*T ∧
      ∀ X, ∃ C, PartitionOn (OnGrid G) C ∧ (n:ℝ)*lossOf f X C ≤ D X := by
  have := h.prob
  have hT0 : 0 < T := by linarith
  have hn' : (0:ℝ) < n := by rw [hn]; positivity
  have hn0 : 0 < n := by exact_mod_cast hn'
  have hG' : (0:ℝ) < G := by linarith
  have hG0 : 0 < G := by exact_mod_cast hG'
  set N := ⌈T⌉₊
  have hN1 : T ≤ N := Nat.le_ceil T
  have hN2 : (N:ℝ) ≤ 2*T := by have := Nat.ceil_lt_add_one hT0.le; linarith
  have hN' : (0:ℝ) < N := by linarith
  have hN0 : 0 < N := by exact_mod_cast hN'
  have hNG : N ≤ G := Nat.ceil_le.mpr hG
  let a (i : ℕ) : ℕ := i*G/N
  let Γ := ∫ x in (0:ℝ)..1, g x ^ 2
  have hΓ : 0 ≤ Γ := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have ha0 : (a 0:ℝ)/G = 0 := by simp [a]
  have haN : (a N:ℝ)/G = 1 := by
    simp only [a]; rw [Nat.mul_div_cancel_left _ hN0, div_self hG'.ne']
  have hq : 1 ≤ G/N := (Nat.one_le_div_iff hN0).mpr hNG
  have hgap1 (i : ℕ) : a i + G/N ≤ a (i+1) := by
    simp only [a]; rw [add_mul, one_mul]; exact Nat.div_add_div_le_add_div
  have hgap2 (i : ℕ) : (a (i+1):ℝ) - a i ≤ 2*(G/N) := by
    have h1 : (a (i+1):ℝ) ≤ ((i+1:ℕ)*G:ℕ)/(N:ℝ) := Nat.cast_div_le
    have h2 : ((i*G:ℕ):ℝ)/N < a i + 1 := by
      rw [div_lt_iff₀ hN']
      have := Nat.lt_div_mul_add (a := i*G) hN0
      have h3 : ((i*G:ℕ):ℝ) < (a i*N+N:ℕ) := by exact_mod_cast this
      push_cast at h3 ⊢; linarith
    have h3 : (1:ℝ) ≤ G/N := by rw [le_div_iff₀ hN']; exact_mod_cast by simpa using hNG
    have h4 : (((i+1:ℕ)*G:ℕ):ℝ)/N = ((i*G:ℕ):ℝ)/N + G/N := by push_cast; ring
    linarith
  have hgap3 (i : ℕ) : (G:ℝ)/N/2 ≤ (a (i+1):ℝ) - a i := by
    have h1 : ((a i + G/N:ℕ):ℝ) ≤ a (i+1) := by exact_mod_cast hgap1 i
    have h2 : (G:ℝ)/N < ((G/N:ℕ):ℝ) + 1 := by
      rw [div_lt_iff₀ hN']
      have h3 : (G:ℝ) < (G/N*N+N:ℕ) := by exact_mod_cast Nat.lt_div_mul_add (a := G) hN0
      push_cast at h3 ⊢; linarith
    have h3 : (1:ℝ) ≤ ((G/N:ℕ):ℝ) := by exact_mod_cast hq
    push_cast at h1
    linarith
  have hmono : ∀ i < N, a i < a (i+1) := fun i _ => by have := hgap1 i; omega
  have hle : ∀ i ≤ N, a i ≤ G := fun i hi => by
    simp only [a]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right G hi)
  let x (i : ℕ) : ℝ := (a i:ℝ)/G
  have hx0 (i) : 0 ≤ x i := by positivity
  have hx1 (i) (hi : i ≤ N) : x i ≤ 1 := (div_le_one hG').mpr (by exact_mod_cast hle i hi)
  have hxl (i) : 1/(2*(N:ℝ)) ≤ x (i+1) - x i := by
    rw [← sub_div, le_div_iff₀ hG']
    refine le_of_eq_of_le ?_ (hgap3 i); field_simp
  have hxu (i) : x (i+1) - x i ≤ 2/N := by
    rw [← sub_div, div_le_iff₀ hG']
    refine (hgap2 i).trans_eq ?_; field_simp
  have hx2 (i) : x i ≤ x (i+1) := by
    have := hxl i; have : 0 ≤ 1/(2*(N:ℝ)) := by positivity
    linarith
  let D (X : Fin n → ℝ) : ℝ :=
    n*((2/N)^2*Γ + ∑ i ∈ Finset.range N, massErr f X (x i) (x (i+1))^2*(2*N))
  have hv (i) (hi : i ∈ Finset.range N) :=
    h.mass_var hn0 (hx0 i) (hx2 i) (hx1 (i+1) (Finset.mem_range.mp hi))
  have hs : Integrable (fun X : Fin n → ℝ => ∑ i ∈ Finset.range N,
      massErr f X (x i) (x (i+1))^2*(2*N)) (iidLaw (densLaw f) n) :=
    integrable_finsetSum _ fun i hi => (hv i hi).1.mul_const _
  refine ⟨D, ?_, fun X => by positivity, ((integrable_const _).add hs).const_mul _, ?_,
    fun X => ?_⟩
  · refine (measurable_const.add (Finset.measurable_sum _ fun i _ => ?_)).const_mul _
    exact ((measurable_massErr f n _ _).pow_const 2).mul_const _
  · unfold D
    rw [integral_const_mul, integral_add (integrable_const _) hs, integral_const, probReal_univ,
      one_smul, integral_finsetSum _ fun i hi => (hv i hi).1.mul_const _]
    have h1 : (∑ i ∈ Finset.range N, ∫ X, massErr f X (x i) (x (i+1))^2*(2*N)
        ∂iidLaw (densLaw f) n) ≤ 2*(N:ℝ)/n := by
      have h2 : ∀ i ∈ Finset.range N, (∫ X, massErr f X (x i) (x (i+1))^2*(2*N)
          ∂iidLaw (densLaw f) n) ≤ (prim f (x (i+1)) - prim f (x i))*(2*N/n) := by
        intro i hi
        rw [integral_mul_const]
        refine (mul_le_mul_of_nonneg_right (hv i hi).2 (by positivity)).trans_eq ?_
        ring
      refine (Finset.sum_le_sum h2).trans_eq ?_
      rw [← Finset.sum_mul, Finset.sum_range_sub (fun i : ℕ => prim f (x i))]
      simp only [x, ha0, haN]
      rw [h.prim_one, prim_zero, sub_zero, one_mul]
    have h3 := mul_le_mul_of_nonneg_left h1 hn'.le
    rw [mul_div_cancel₀ _ hn'.ne'] at h3
    have h4 : (n:ℝ)*((2/N)^2*Γ) ≤ 4*Γ*T := by
      calc (n:ℝ)*((2/N)^2*Γ) ≤ (n:ℝ)*((2/T)^2*Γ) := by gcongr
        _ = _ := by rw [hn]; field_simp; ring
    rw [mul_add]
    change _ ≤ (4*Γ+4)*T
    linarith
  · obtain ⟨C, hC, hl⟩ := knots_patch h X hG0 N hmono hle
    rw [ha0, haN] at hC
    refine ⟨C, ⟨hC.proper, hC.knots, hC.sep, hC.covers⟩, mul_le_mul_of_nonneg_left ?_ hn'.le⟩
    refine hl.trans ?_
    have e : Γ = ∑ i ∈ Finset.range N, ∫ z in x i..x (i+1), g z ^ 2 := by
      rw [intervalIntegral.sum_integral_adjacent_intervals fun i _ => h.sq _ _]
      simp only [x, ha0, haN]; rfl
    rw [e, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
    · have i0 : 0 ≤ ∫ z in x i..x (i+1), g z ^ 2 :=
        intervalIntegral.integral_nonneg_of_forall (hx2 i) fun _ => sq_nonneg _
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr (hx2 i)) (hxu i) 2) i0
    · rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← one_div]
      have := one_div_le_one_div_of_le (by positivity) (hxl i)
      simpa using this

theorem grid_cheap (h : Dens f g) (hT : 1 ≤ T) (hn : (n:ℝ) = T^3) (hG : 2*T ≤ G) :
    ∃ D : (Fin n → ℝ) → ℝ, Measurable D ∧ (∀ X, 0 ≤ D X) ∧ Integrable D (iidLaw (densLaw f) n) ∧
      (∫ X, D X ∂iidLaw (densLaw f) n) ≤ (4*(∫ x in (0:ℝ)..1, g x ^ 2) + 4)*T ∧
      ∀ X, ∃ C, PartitionOn (OnGrid G) C ∧ (n:ℝ)*lossOf f X C ≤ D X :=
  grid_cheap_all h hT hn (by linarith)

end OracleCount.GridH1
