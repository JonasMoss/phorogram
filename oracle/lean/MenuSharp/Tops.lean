module

public import PhiFinite.LossDom
public import PhiFinite.LossEnd
public import MenuLower.Group
public import EqualSpacing.Main
import EqualSpacing.Range
import Mathlib.Tactic

/-! # The mean maximum of a normal walk

`top_mean`: the mean maximum of n normal steps is (2π)^(-1/2) Σ 1/√k. `top_limit`: it is
√(2n/π) - K₀ + o(1), with K₀ = γ₂/(√2-1). `meanMax_top`: the mean maximum of `EqualSpacing` for the
paths used here. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

/-- The constant γ₂/(√2-1), the loss at a peak for sparse points in units of their distance. -/
def peakLoss : ℝ := gammaTwo/(√2-1)

theorem root_two : 1 < √2 := by
  rw [Real.lt_sqrt zero_le_one]; norm_num

theorem peakLoss_pos : 0 < peakLoss := div_pos gammaTwo_pos (sub_pos.2 root_two)

/-- The mean maximum of n steps. -/
def meanTop (n : ℕ) : ℝ := halfMean * ∑ k ∈ Finset.range n, 1/√((k:ℝ)+1)

theorem psum_pos_mean {k : ℕ} (hk : 0 < k) :
    (∫ g, max 0 (MeshExcess.psum g k) ∂gaussLaw)/k = halfMean * (1/√(k:ℝ)) := by
  have h := pos_term (psum_measurable k) (psum_law k) 0 hk
  simp only [zero_mul, zero_add] at h
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  rw [h, posMean_zero (by positivity), NNReal.coe_natCast, mul_comm]
  congr 1
  rw [div_eq_div_iff hk0.ne' (Real.sqrt_pos.2 hk0).ne', one_mul, Real.mul_self_sqrt hk0.le]

theorem gauss_exch (n : ℕ) : Exch n gaussLaw := by
  have h := free_exch 0 n
  simpa using h

theorem top_mean (n : ℕ) : ∫ g, top 0 g n ∂gaussLaw = meanTop n := by
  rw [(gauss_exch n).mean_top, meanTop, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [psum_pos_mean k.succ_pos]; push_cast; rfl

theorem top_int (n : ℕ) : Integrable (fun g => top 0 g n) gaussLaw := (gauss_exch n).top_int

theorem meanTop_nonneg (n : ℕ) : 0 ≤ meanTop n :=
  mul_nonneg halfMean_pos.le (Finset.sum_nonneg fun _ _ => by positivity)

/-- 2√n minus the sum of the roots. -/
def rootGap (n : ℕ) : ℝ := 2*√(n:ℝ) - ∑ k ∈ Finset.range n, 1/√((k:ℝ)+1)

theorem root_step (n : ℕ) : 1/√((n:ℝ)+1) ≤ 2*(√((n:ℝ)+1) - √n) ∧
    2*(√((n:ℝ)+1+1) - √((n:ℝ)+1)) ≤ 1/√((n:ℝ)+1) := by
  have h1 : 0 < √((n:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
  have h2 : √(n:ℝ) ≤ √((n:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
  have h3 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ n)
  have h4 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ (n:ℝ)+1)
  have h5 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ (n:ℝ)+1+1)
  have h6 : √((n:ℝ)+1) ≤ √((n:ℝ)+1+1) := Real.sqrt_le_sqrt (by linarith)
  constructor
  · rw [div_le_iff₀ h1]; nlinarith [Real.sqrt_nonneg (n:ℝ)]
  · rw [le_div_iff₀ h1]; nlinarith

theorem rootGap_mono : Monotone rootGap := by
  refine monotone_nat_of_le_succ fun n => ?_
  have := (root_step n).1
  rw [rootGap, rootGap, Finset.sum_range_succ]; push_cast; linarith

theorem rootGap_le (n : ℕ) : 0 ≤ rootGap n ∧ rootGap n ≤ 2 := by
  constructor
  · have := rootGap_mono (Nat.zero_le n)
    simpa [rootGap] using this
  · have h (n : ℕ) : 2*√((n:ℝ)+1) - ∑ k ∈ Finset.range n, 1/√((k:ℝ)+1) ≤ 2 := by
      induction n with
      | zero => simp
      | succ n ih =>
        have := (root_step n).2
        rw [Finset.sum_range_succ]; push_cast; linarith
    have h2 : √(n:ℝ) ≤ √((n:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
    have := h n
    unfold rootGap; linarith

theorem alt_roots (n : ℕ) : ∑ k ∈ Finset.range (2*n), (-1:ℝ)^k/√((k:ℝ)+1) =
    (√2-1)*(2*√(n:ℝ)) - rootGap (2*n) + √2*rootGap n - (√2-1)*(2*√(n:ℝ)) := by
  have h (n : ℕ) : ∑ k ∈ Finset.range (2*n), (-1:ℝ)^k/√((k:ℝ)+1) =
      ∑ k ∈ Finset.range (2*n), 1/√((k:ℝ)+1) - √2*∑ k ∈ Finset.range n, 1/√((k:ℝ)+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ _ (2*n+1), Finset.sum_range_succ _ (2*n), Finset.sum_range_succ _ n]
      have h1 : √(((2*n+1 : ℕ):ℝ)+1) = √2*√((n:ℝ)+1) := by
        rw [← Real.sqrt_mul (by norm_num)]; congr 1; push_cast; ring
      have h2 : 0 < √((n:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
      have h3 : √2*√2 = 2 := Real.mul_self_sqrt (by norm_num)
      have h4 : √2*(1/√((n:ℝ)+1)) = 2/(√2*√((n:ℝ)+1)) := by
        have : 0 < √2 := by positivity
        field_simp; linarith
      rw [mul_add, h4, h1, pow_succ, pow_mul]
      ring
  have h5 : √((2*n : ℕ):ℝ) = √2*√(n:ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]; push_cast; rfl
  rw [h, rootGap, rootGap, h5]; ring

/-- **The constant term of the mean maximum.** -/
theorem top_limit : Tendsto (fun n : ℕ => halfMean*(2*√(n:ℝ)) - meanTop n) atTop
    (𝓝 peakLoss) := by
  obtain ⟨l, hl⟩ : ∃ l, Tendsto rootGap atTop (𝓝 l) :=
    ⟨_, tendsto_atTop_ciSup rootGap_mono ⟨2, by rintro _ ⟨n, rfl⟩; exact (rootGap_le n).2⟩⟩
  have h2n : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => (by omega : n ≤ 2*n)) tendsto_id
  have h1 : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (2*n), (-1:ℝ)^k/√((k:ℝ)+1))/√(2*Real.pi))
      atTop (𝓝 gammaTwo) := gammaTwo_tendsto.comp h2n
  have h2 : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (2*n), (-1:ℝ)^k/√((k:ℝ)+1))/√(2*Real.pi))
      atTop (𝓝 ((√2*l - l)/√(2*Real.pi))) := by
    refine (((hl.const_mul (√2)).sub (hl.comp h2n)).div_const _).congr fun n => ?_
    rw [alt_roots]; simp only [Function.comp]; ring
  have h3 := tendsto_nhds_unique h1 h2
  have h4 : halfMean*l = peakLoss := by
    have h5 : √2-1 ≠ 0 := (sub_pos.2 root_two).ne'
    rw [peakLoss, h3, halfMean]; field_simp
  rw [← h4]
  refine (hl.const_mul halfMean).congr fun n => ?_
  rw [rootGap, meanTop]; ring

theorem top_bound (n : ℕ) : |halfMean*(2*√(n:ℝ)) - meanTop n| ≤ 2 := by
  have h := rootGap_le n
  have e : halfMean*(2*√(n:ℝ)) - meanTop n = halfMean*rootGap n := by rw [rootGap, meanTop]; ring
  have h1 := halfMean_pos
  have h2 := halfMean_le
  rw [e, abs_of_nonneg (mul_nonneg h1.le h.1)]
  nlinarith

/-- The first m coordinates of the path. -/
theorem first_law (m : ℕ) :
    gaussLaw.map (fun g (j : Fin m) => g j) = EqualSpacing.noise m := by
  have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => gaussianReal 0 1)
    (f := fun j : Fin m => (j:ℕ)) Fin.val_injective
  rw [EqualSpacing.noise, ← Measure.infinitePi_eq_pi]
  exact h

theorem walk_psum (γ z : ℕ → ℝ) {m : ℕ} (k : Fin (m+1)) :
    EqualSpacing.walk (fun j : Fin m => γ j) (fun j => z j) k =
      MeshExcess.psum (fun l => √(γ l) * z l) k := by
  induction k using Fin.induction with
  | zero => simp [EqualSpacing.walk, MeshExcess.psum]
  | succ k ih =>
    unfold EqualSpacing.walk at ih ⊢
    rw [Fin.partialSum_succ, ih, Fin.val_succ, Fin.val_castSucc]
    exact (Finset.sum_range_succ _ _).symm

theorem top_walk (γ z : ℕ → ℝ) (m : ℕ) : EqualSpacing.top (fun j : Fin m => γ j) (fun j => z j) =
    top 0 (fun l => √(γ l) * z l) m := by
  refine le_antisymm (ciSup_le fun k => ?_) ((top_le fun j hj => ?_))
  · rw [walk_psum]; exact le_top (Nat.lt_succ_iff.1 k.isLt)
  · have := EqualSpacing.walk_le_top (g := fun j : Fin m => γ j) (z := fun j => z j)
      ⟨j, Nat.lt_succ_iff.2 hj⟩
    rwa [walk_psum] at this

/-- The mean maximum of `EqualSpacing`, on the paths used here. -/
theorem meanMax_top (γ : ℕ → ℝ) (m : ℕ) : EqualSpacing.meanMax (fun j : Fin m => γ j) =
    ∫ z, top 0 (fun l => √(γ l) * z l) m ∂gaussLaw := by
  have h : EqualSpacing.meanMax (fun j : Fin m => γ j) =
      ∫ z, EqualSpacing.top (fun j : Fin m => γ j) z ∂EqualSpacing.noise m := rfl
  have hm : Measurable fun (g : ℕ → ℝ) (j : Fin m) => g j :=
    measurable_pi_iff.2 fun j => measurable_pi_apply (j:ℕ)
  rw [h, ← first_law, integral_map hm.aemeasurable
    (EqualSpacing.measurable_top _).aestronglyMeasurable]
  simp only [top_walk]

theorem top_smul {c : ℝ} (hc : 0 ≤ c) (s : ℕ → ℝ) (m : ℕ) :
    top 0 (fun l => c * s l) m = c * top 0 s m := by
  have h (j : ℕ) : MeshExcess.psum (fun l => c * s l) j = c * MeshExcess.psum s j :=
    (Finset.mul_sum _ _ _).symm
  refine le_antisymm (top_le fun j hj => ?_) ?_
  · rw [h]; exact mul_le_mul_of_nonneg_left (le_top hj) hc
  · obtain ⟨j, hj, h1⟩ := exists_top s m
    rw [h1, ← h]; exact le_top hj

/-- Equal gaps. -/
theorem meanMax_equal {b : ℝ} (m : ℕ) :
    EqualSpacing.meanMax (fun _ : Fin m => b) = √b * meanTop m := by
  rw [meanMax_top (fun _ => b), ← top_mean, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun z => top_smul (Real.sqrt_nonneg _) z m)

/-- The mean maximum over the places q 0, …, q m of one walk. -/
theorem meanMax_places {q : ℕ → ℕ} (hq : StrictMono q) (m : ℕ) :
    EqualSpacing.meanMax (fun j : Fin m => ((q (j+1) - q j : ℕ) : ℝ)) =
      ∫ f, top 0 (fun l => MeshExcess.psum f (q (l+1)) - MeshExcess.psum f (q l)) m ∂gaussLaw := by
  rw [meanMax_top (fun l => ((q (l+1) - q l : ℕ) : ℝ))]
  have hm : Measurable fun z : ℕ → ℝ => top 0 (fun l => √((q (l+1) - q l : ℕ):ℝ) * z l) m :=
    (top_measurable 0 m).comp (by fun_prop)
  conv_lhs => rw [← MenuLower.gaussLaw_gap hq]
  rw [integral_map (MenuLower.gapSum_measurable q).aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun f => ?_)
  dsimp only
  congr 1
  funext l
  have hl := hq (Nat.lt_succ_self l)
  have h0 : (0:ℝ) < ((q (l+1) - q l : ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hl
  rw [MenuLower.gapSum, mul_inv_cancel_left₀ (Real.sqrt_pos.2 h0).ne', MeshExcess.psum,
    MeshExcess.psum, ← Finset.sum_Ico_eq_sub _ hl.le, Finset.sum_Ico_eq_sum_range, Finset.sum_range]

end OracleCount.MenuSharp
