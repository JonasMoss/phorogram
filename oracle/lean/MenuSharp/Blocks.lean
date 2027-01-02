module

public import MenuSharp.Argmax
public import PhiFinite.CellsSpread
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-! # The noise inside the cells

A fine walk with k steps in each coarse cell is a coarse walk plus a noise inside the cells, which
is zero at the coarse points. The noise is independent of the coarse walk (`noise_fresh`): it can be
taken from a second fine walk. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

/-- The fine places of the coarse cell c. -/
def blk (k c : ℕ) : Finset ℕ := Finset.Ico (k*c) (k*c+k)

/-- The steps of f' with the sums over the cells taken from f. -/
def refresh (k : ℕ) (f f' : ℕ → ℝ) (l : ℕ) : ℝ :=
  f' l + (setSum (blk k (l/k)) f - setSum (blk k (l/k)) f')/k

theorem setSum_measurable (A : Finset ℕ) : Measurable (setSum A) :=
  Finset.measurable_sum A fun i _ => measurable_pi_apply i

theorem refresh_measurable (k : ℕ) :
    Measurable fun x : (ℕ → ℝ) × (ℕ → ℝ) => refresh k x.1 x.2 := by
  refine measurable_pi_iff.2 fun l => ?_
  have h1 : Measurable fun x : (ℕ → ℝ) × (ℕ → ℝ) => setSum (blk k (l/k)) x.1 :=
    (setSum_measurable _).comp measurable_fst
  have h2 : Measurable fun x : (ℕ → ℝ) × (ℕ → ℝ) => setSum (blk k (l/k)) x.2 :=
    (setSum_measurable _).comp measurable_snd
  exact ((measurable_pi_apply l).comp measurable_snd).add ((h1.sub h2).div_const _)

theorem mem_blk {k : ℕ} (hk : 0 < k) {l c : ℕ} : l ∈ blk k c ↔ l/k = c := by
  rw [blk, Finset.mem_Ico, Nat.div_eq_iff hk]
  constructor
  · intro h; rw [mul_comm k c] at h; omega
  · intro h; rw [mul_comm k c]; omega

theorem blk_card (k c : ℕ) : (blk k c).card = k := by simp [blk]

/-- **The inside of all cells is new.** -/
theorem refresh_law {k : ℕ} (hk : 0 < k) :
    MeasurePreserving (fun x : (ℕ → ℝ) × (ℕ → ℝ) => refresh k x.1 x.2)
      (gaussLaw.prod gaussLaw) gaussLaw := by
  refine ⟨refresh_measurable k, ?_⟩
  rw [← gauss_split, Measure.map_map (refresh_measurable k) (by fun_prop)]
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  let V (l : ℕ) := (blk k (l/k)).image fun i => 2*i
  let W (l : ℕ) := (blk k (l/k)).image fun i => 2*i+1
  let c : ℝ := (k:ℝ)⁻¹
  let Z (l : ℕ) (ω : ℕ → ℝ) : ℝ := setSum {2*l+1} ω + (c*setSum (V l) ω - c*setSum (W l) ω)
  have e : ((fun x : (ℕ → ℝ) × (ℕ → ℝ) => refresh k x.1 x.2) ∘
      fun ω => (fun l => ω (2*l), fun l => ω (2*l+1))) = fun ω l => Z l ω := by
    funext ω l
    have h1 : setSum (V l) ω = setSum (blk k (l/k)) fun l => ω (2*l) := by
      simp only [setSum, V]; rw [Finset.sum_image fun i _ j _ h => by simpa using h]
    have h2 : setSum (W l) ω = setSum (blk k (l/k)) fun l => ω (2*l+1) := by
      simp only [setSum, W]; rw [Finset.sum_image fun i _ j _ h => by simpa using h]
    have h3 : setSum {2*l+1} ω = ω (2*l+1) := by simp [setSum]
    simp only [Function.comp, Z, refresh, h1, h2, h3, c]
    ring
  rw [e]
  have hS := setSum_measurable
  have m1 (l : ℕ) := setSum_memLp {2*l+1}
  have m3 (l : ℕ) := (setSum_memLp (V l)).const_mul c
  have m4 (l : ℕ) := (setSum_memLp (W l)).const_mul c
  have m2 (l : ℕ) : MemLp (fun ω => c*setSum (V l) ω - c*setSum (W l) ω) 2 gaussLaw :=
    (m3 l).sub (m4 l)
  refine gauss_family (fun l => (hS _).add (((hS _).const_mul _).sub ((hS _).const_mul _)))
    ?_ (fun l => ?_) fun l j => ?_
  · refine setSum_process.of_isGaussianProcess fun l => ⟨{{2*l+1}, V l, W l},
      ContinuousLinearMap.proj (R := ℝ) ⟨{2*l+1}, by simp⟩ +
        (c • ContinuousLinearMap.proj (R := ℝ) ⟨V l, by simp⟩ -
          c • ContinuousLinearMap.proj (R := ℝ) ⟨W l, by simp⟩), fun ω => rfl⟩
  · simp only [Z]
    rw [integral_add ((m1 l).integrable one_le_two) ((m2 l).integrable one_le_two),
      integral_sub ((m3 l).integrable one_le_two) ((m4 l).integrable one_le_two),
      integral_const_mul, integral_const_mul, setSum_mean, setSum_mean, setSum_mean]
    ring
  · have hVW (l j : ℕ) : V l ∩ W j = ∅ := by
      ext i; simp only [V, W, Finset.mem_inter, Finset.mem_image, Finset.notMem_empty, iff_false]
      rintro ⟨⟨x, -, rfl⟩, y, -, h⟩; omega
    have hWV (l j : ℕ) : W l ∩ V j = ∅ := by rw [Finset.inter_comm, hVW]
    have hpV (l j : ℕ) : {2*l+1} ∩ V j = ∅ := by
      refine Finset.singleton_inter_of_notMem fun h => ?_
      obtain ⟨x, hx, h⟩ := Finset.mem_image.mp h
      omega
    have hVp (l j : ℕ) : V l ∩ {2*j+1} = ∅ := by rw [Finset.inter_comm, hpV]
    have hpW (l j : ℕ) : ((({2*l+1} ∩ W j).card : ℕ) : ℝ) = if l/k = j/k then 1 else 0 := by
      split_ifs with h
      · rw [Finset.singleton_inter_of_mem, Finset.card_singleton]; · simp
        exact Finset.mem_image.2 ⟨l, (mem_blk hk).2 h, rfl⟩
      · rw [Finset.singleton_inter_of_notMem]; · simp
        intro h1
        obtain ⟨x, hx, h2⟩ := Finset.mem_image.1 h1
        have : x = l := by omega
        subst this
        exact h ((mem_blk hk).1 hx)
    have hWp (l j : ℕ) : (((W l ∩ {2*j+1}).card : ℕ) : ℝ) = if l/k = j/k then 1 else 0 := by
      rw [Finset.inter_comm, hpW]; simp only [eq_comm]
    have hp (l j : ℕ) : ((({2*l+1} ∩ {2*j+1} : Finset ℕ).card : ℕ) : ℝ) =
        if l = j then 1 else 0 := by
      split_ifs with h
      · simp [h]
      · rw [Finset.singleton_inter_of_notMem (by simpa using h)]; simp
    have hb (l j : ℕ) (a : ℕ → ℕ) (ha : Function.Injective a) :
        ((((blk k (l/k)).image a ∩ (blk k (j/k)).image a).card : ℕ) : ℝ) =
          if l/k = j/k then (k:ℝ) else 0 := by
      split_ifs with h
      · rw [h, Finset.inter_self, Finset.card_image_of_injective _ ha, blk_card]
      · have : (blk k (l/k)).image a ∩ (blk k (j/k)).image a = ∅ := by
          ext i
          simp only [Finset.mem_inter, Finset.mem_image, Finset.notMem_empty, iff_false]
          rintro ⟨⟨x, hx, rfl⟩, y, hy, h1⟩
          have := ha h1
          subst this
          exact h (((mem_blk hk).1 hx).symm.trans ((mem_blk hk).1 hy))
        rw [this]; simp
    have hVV (l j : ℕ) := hb l j (fun i => 2*i) fun x y h => by simpa using h
    have hWW (l j : ℕ) := hb l j (fun i => 2*i+1) fun x y h => by simpa using h
    have eZ (l : ℕ) : Z l = setSum {2*l+1} + (c • setSum (V l) - c • setSum (W l)) := rfl
    have q1 := setSum_memLp
    have q2 (A : Finset ℕ) : MemLp (c • setSum A) 2 gaussLaw := (q1 A).const_smul _
    have q3 (l : ℕ) := (q2 (V l)).sub (q2 (W l))
    have k1 (A : Finset ℕ) : cov[setSum A, Z j; gaussLaw] = ((A ∩ {2*j+1}).card : ℝ) +
        (c*((A ∩ V j).card : ℝ) - c*((A ∩ W j).card : ℝ)) := by
      rw [eZ, covariance_add_right (q1 _) (q1 _) (q3 j), covariance_sub_right (q1 _) (q2 _)
        (q2 _), covariance_smul_right, covariance_smul_right, setSum_cov, setSum_cov, setSum_cov]
    have hZ : MemLp (Z j) 2 gaussLaw := (q1 _).add (q3 j)
    rw [eZ l, covariance_add_left (q1 _) (q3 l) hZ, covariance_sub_left (q2 _) (q2 _) hZ,
      covariance_smul_left, covariance_smul_left, k1, k1, k1, hp, hpW, hWp, hpV, hVp, hVW, hWV,
      hVV, hWW]
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
    by_cases h : l = j
    · subst h; simp only [ite_true, c]; field_simp; ring
    · by_cases h2 : l/k = j/k
      · simp only [h, h2, ite_true, ite_false, c]; field_simp; ring
      · simp [h, h2]

end OracleCount.MenuSharp
