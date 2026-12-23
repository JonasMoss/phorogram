module

public import PhiFinite.LossDefs
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import GridGeneral.BestSplit
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Tactic

/-! # The inside of a window is a new bridge

`window_fresh`: replace the inside of a window by the bridge of a new path with the same increment.
The law of the path does not change. For the proof the two paths are the even and the odd places of
one normal sequence. The new steps are linear in it, with mean 0, variance 1 and covariance 0, so
they are a normal sequence again (`gauss_family`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-- Jointly normal variables with mean 0, variance 1 and covariance 0. -/
theorem gauss_family {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hm : ∀ l, Measurable (Z l)) (hG : IsGaussianProcess Z P)
    (h0 : ∀ l, ∫ ω, Z l ω ∂P = 0) (hc : ∀ l k, cov[Z l, Z k; P] = if l = k then 1 else 0) :
    P.map (fun ω l => Z l ω) = gaussLaw := by
  have hI : iIndepFun Z P := by
    refine iIndepFun_iff_finset.mpr fun I => ?_
    exact (hG.hasGaussianLaw I).iIndepFun_of_covariance_eq_zero fun i j hij => by
      have := hc i j
      rw [ite_eq_right fun h => hij (Subtype.ext h)] at this
      exact this
  rw [hI.map_fun_eq_infinitePi_map hm, gaussLaw]
  congr 1
  funext l
  rw [(hG.hasGaussianLaw_eval l).map_eq_gaussianReal, h0 l,
    ← covariance_self (hm l).aemeasurable, hc l l, ite_eq_left rfl, Real.toNNReal_one]

/-- The coordinates of a normal sequence are a normal process. -/
theorem coord_process : IsGaussianProcess (fun (l : ℕ) (ω : ℕ → ℝ) => ω l) gaussLaw := by
  refine ⟨fun I => ?_⟩
  have hI : iIndepFun (fun (l : ℕ) (ω : ℕ → ℝ) => ω l) gaussLaw :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h1 (l : ℕ) : HasLaw (fun ω : ℕ → ℝ => ω l) (gaussianReal 0 1) gaussLaw :=
    ⟨(measurable_pi_apply l).aemeasurable, Measure.infinitePi_map_eval _ l⟩
  exact iIndepFun.hasGaussianLaw (X := fun (i : I) (ω : ℕ → ℝ) => ω i)
    (fun i => (h1 i).hasGaussianLaw) (hI.precomp (g := ((↑) : I → ℕ)) Subtype.val_injective)

/-- The sum over a finite set of places. -/
def setSum (A : Finset ℕ) (ω : ℕ → ℝ) : ℝ := ∑ i ∈ A, ω i

theorem setSum_process : IsGaussianProcess setSum gaussLaw :=
  coord_process.of_isGaussianProcess fun A =>
    ⟨A, { toFun x := ∑ i, x i
          map_add' x y := by simp [Finset.sum_add_distrib]
          map_smul' c x := by simp [Finset.mul_sum] }, fun ω => (Finset.sum_coe_sort A ω).symm⟩

theorem setSum_memLp (A : Finset ℕ) : MemLp (setSum A) 2 gaussLaw :=
  (memLp_two_iff_integrable_sq
    (Finset.measurable_sum A fun i _ => measurable_pi_apply i).aestronglyMeasurable).mpr
      (gaussLaw_sum_sq_integrable A)

theorem setSum_mean (A : Finset ℕ) : ∫ ω, setSum A ω ∂gaussLaw = 0 := by
  have h := gaussLaw_sum A
  rw [show (fun ω => setSum A ω) = fun ω => id (∑ i ∈ A, ω i) from rfl,
    ← integral_map (f := id) h.aemeasurable (by fun_prop), h.map_eq]
  exact integral_id_gaussianReal

theorem setSum_cov (A B : Finset ℕ) : cov[setSum A, setSum B; gaussLaw] = ((A ∩ B).card : ℝ) := by
  have hs (l : ℕ) : (fun ω : ℕ → ℝ => ω l) = setSum {l} := by ext ω; simp [setSum]
  have h2 (l : ℕ) : MemLp (fun ω : ℕ → ℝ => ω l) 2 gaussLaw := by
    rw [hs]; exact setSum_memLp _
  have hI : iIndepFun (fun (l : ℕ) (ω : ℕ → ℝ) => ω l) gaussLaw :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h1 (i j : ℕ) : cov[fun ω : ℕ → ℝ => ω i, fun ω => ω j; gaussLaw] =
      if i = j then 1 else 0 := by
    split_ifs with h
    · subst h
      rw [covariance_self (measurable_pi_apply i).aemeasurable,
        variance_of_integral_eq_zero (measurable_pi_apply i).aemeasurable
          (by rw [hs]; exact setSum_mean _)]
      have := gaussLaw_sum_sq {i}
      simpa using this
    · exact (hI.indepFun h).covariance_eq_zero (h2 i) (h2 j)
  have e (C : Finset ℕ) : setSum C = fun ω => ∑ i ∈ C, ω i := rfl
  rw [e, e, covariance_fun_sum_fun_sum' (fun i _ => h2 i) fun i _ => h2 i]
  simp only [h1, Finset.sum_ite_eq, Finset.sum_ite_mem]
  simp

/-- The even and the odd places of a normal sequence are two independent normal sequences. -/
theorem gauss_split : gaussLaw.map (fun (ω : ℕ → ℝ) => ((fun l => ω (2*l) : ℕ → ℝ),
    (fun l => ω (2*l+1) : ℕ → ℝ))) = gaussLaw.prod gaussLaw := by
  have h1 : (gaussLaw.prod gaussLaw).map (fun p i => (p.1 i, p.2 i)) =
      gaussLaw.map GridGeneral.pairs := by
    rw [GridGeneral.gaussLaw_pairs]
    exact Measure.infinitePi_prod_infinitePi (fun _ : ℕ => gaussianReal 0 1)
  let G (u : ℕ → ℝ × ℝ) : (ℕ → ℝ) × (ℕ → ℝ) := (fun l => (u l).1, fun l => (u l).2)
  have hG : Measurable G := by simp only [G]; fun_prop
  have hp : Measurable GridGeneral.pairs := by unfold GridGeneral.pairs; fun_prop
  have h2 := congrArg (Measure.map G) h1
  rw [Measure.map_map hG (by fun_prop), Measure.map_map hG hp] at h2
  exact h2.symm.trans Measure.map_id

theorem bend_measurable (a n : ℕ) :
    Measurable fun x : (ℕ → ℝ) × (ℕ → ℝ) => bend a n x.1 x.2 := by
  have h1 (k : ℕ) : Measurable fun x : (ℕ → ℝ) × (ℕ → ℝ) => psum x.1 k :=
    (MeshExcess.psum_measurable k).comp measurable_fst
  have h2 : Measurable fun x : (ℕ → ℝ) × (ℕ → ℝ) => psum x.2 n :=
    (MeshExcess.psum_measurable n).comp measurable_snd
  refine measurable_pi_iff.2 fun l => ?_
  unfold bend bridge
  split_ifs
  · exact ((measurable_pi_apply _).comp measurable_snd).add
      ((((h1 (a+n)).sub (h1 a)).sub h2).div_const _)
  · exact (measurable_pi_apply _).comp measurable_fst

/-- **The inside of a window is a new bridge.** With `MeasurePreserving.lintegral_comp` and Tonelli
the mean of F(g) is the mean over g of the mean over h of F(bend a n g h). A function of g that is
not changed by `bend a n · h` is a function of the outside, and is constant for the inner mean. -/
theorem window_fresh (a n : ℕ) :
    MeasurePreserving (fun x : (ℕ → ℝ) × (ℕ → ℝ) => bend a n x.1 x.2)
      (gaussLaw.prod gaussLaw) gaussLaw := by
  refine ⟨bend_measurable a n, ?_⟩
  rw [← gauss_split, Measure.map_map (bend_measurable a n) (by fun_prop)]
  -- the places of the window and of the new path
  let V := (Finset.Ico a (a+n)).image fun l => 2*l
  let W := (Finset.range n).image fun l => 2*l+1
  let p (l : ℕ) : ℕ := if a ≤ l ∧ l < a+n then 2*(l-a)+1 else 2*l
  let c (l : ℕ) : ℝ := if a ≤ l ∧ l < a+n then (n:ℝ)⁻¹ else 0
  let Z (l : ℕ) (ω : ℕ → ℝ) : ℝ := setSum {p l} ω + (c l*setSum V ω - c l*setSum W ω)
  have e : ((fun x : (ℕ → ℝ) × (ℕ → ℝ) => bend a n x.1 x.2) ∘
      fun ω => (fun l => ω (2*l), fun l => ω (2*l+1))) = fun ω l => Z l ω := by
    funext ω l
    have h1 : setSum V ω = psum (fun l => ω (2*l)) (a+n) - psum (fun l => ω (2*l)) a := by
      simp only [setSum, V]
      rw [Finset.sum_image fun i _ j _ h => by simpa using h, Finset.sum_Ico_eq_sub _ (by omega)]
      rfl
    have h2 : setSum W ω = psum (fun l => ω (2*l+1)) n := by
      simp only [setSum, W]
      rw [Finset.sum_image fun i _ j _ h => by simpa using h]
      rfl
    have h3 : setSum {p l} ω = ω (p l) := by simp [setSum]
    simp only [Function.comp, Z, bend, bridge, h3, p, c]
    rw [h1, h2]
    split_ifs <;> ring
  rw [e]
  have hS (A : Finset ℕ) : Measurable (setSum A) :=
    Finset.measurable_sum A fun i _ => measurable_pi_apply i
  have m1 (l : ℕ) := setSum_memLp {p l}
  have m2 (l : ℕ) : MemLp (fun ω => c l*setSum V ω - c l*setSum W ω) 2 gaussLaw :=
    ((setSum_memLp V).const_mul _).sub ((setSum_memLp W).const_mul _)
  have m3 (l : ℕ) := (setSum_memLp V).const_mul (c l)
  have m4 (l : ℕ) := (setSum_memLp W).const_mul (c l)
  refine gauss_family (fun l => (hS _).add (((hS _).const_mul _).sub ((hS _).const_mul _)))
    ?_ (fun l => ?_) fun l k => ?_
  · refine setSum_process.of_isGaussianProcess fun l => ⟨{{p l}, V, W},
      ContinuousLinearMap.proj (R := ℝ) ⟨{p l}, by simp⟩ +
        (c l • ContinuousLinearMap.proj (R := ℝ) ⟨V, by simp⟩ -
          c l • ContinuousLinearMap.proj (R := ℝ) ⟨W, by simp⟩), fun ω => rfl⟩
  · simp only [Z]
    rw [integral_add ((m1 l).integrable one_le_two) ((m2 l).integrable one_le_two),
      integral_sub ((m3 l).integrable one_le_two) ((m4 l).integrable one_le_two),
      integral_const_mul, integral_const_mul, setSum_mean, setSum_mean, setSum_mean]
    ring
  · have hVW : V ∩ W = ∅ := by
      ext i; simp only [V, W, Finset.mem_inter, Finset.mem_image, Finset.notMem_empty, iff_false]
      rintro ⟨⟨x, -, rfl⟩, y, -, h⟩; omega
    have hWV : W ∩ V = ∅ := by rw [Finset.inter_comm, hVW]
    have hV : V.card = n := by
      rw [Finset.card_image_of_injective _ fun i j h => by simpa using h, Nat.card_Ico]; omega
    have hW : W.card = n := by
      rw [Finset.card_image_of_injective _ fun i j h => by simpa using h, Finset.card_range]
    have hpV (l : ℕ) : {p l} ∩ V = ∅ := by
      refine Finset.singleton_inter_of_notMem fun h => ?_
      obtain ⟨x, hx, h⟩ := Finset.mem_image.mp h
      rw [Finset.mem_Ico] at hx
      simp only [p] at h
      split_ifs at h <;> omega
    have hpW (l k : ℕ) : c k*((({p l} ∩ W).card : ℕ) : ℝ) = c k*(n*c l) := by
      by_cases hl : a ≤ l ∧ l < a+n
      · have h1 : p l ∈ W := Finset.mem_image.mpr
          ⟨l-a, Finset.mem_range.mpr (by omega), by simp only [p]; rw [ite_eq_left hl]⟩
        have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        rw [Finset.singleton_inter_of_mem h1, Finset.card_singleton]
        simp only [c]
        rw [ite_eq_left (c := a ≤ l ∧ l < a+n) hl]; field_simp; simp
      · have h1 : p l ∉ W := fun h => by
          obtain ⟨x, hx, h⟩ := Finset.mem_image.mp h
          simp only [p] at h
          rw [ite_eq_right hl] at h; omega
        rw [Finset.singleton_inter_of_notMem h1]
        simp only [c]
        rw [ite_eq_right (c := a ≤ l ∧ l < a+n) hl]; simp
    have hp (l k : ℕ) : ((({p l} ∩ {p k} : Finset ℕ).card : ℕ) : ℝ) = if l = k then 1 else 0 := by
      split_ifs with h
      · simp [h]
      · have : p l ≠ p k := fun h1 => h (by simp only [p] at h1; split_ifs at h1 <;> omega)
        rw [Finset.singleton_inter_of_notMem (by simpa using this)]; simp
    have eZ (l : ℕ) : Z l = setSum {p l} + (c l • setSum V - c l • setSum W) := rfl
    have q1 := setSum_memLp
    have q2 (l : ℕ) (A : Finset ℕ) : MemLp (c l • setSum A) 2 gaussLaw := (q1 A).const_smul _
    have q3 (l : ℕ) := (q2 l V).sub (q2 l W)
    have k1 (A : Finset ℕ) : cov[setSum A, Z k; gaussLaw] =
        ((A ∩ {p k}).card : ℝ) + (c k*((A ∩ V).card : ℝ) - c k*((A ∩ W).card : ℝ)) := by
      rw [eZ, covariance_add_right (q1 _) (q1 _) (q3 k), covariance_sub_right (q1 _) (q2 _ _)
        (q2 _ _), covariance_smul_right, covariance_smul_right, setSum_cov, setSum_cov, setSum_cov]
    have hZ : MemLp (Z k) 2 gaussLaw := (q1 _).add (q3 k)
    rw [eZ l, covariance_add_left (q1 _) (q3 l) hZ, covariance_sub_left (q2 _ _) (q2 _ _) hZ,
      covariance_smul_left, covariance_smul_left, k1, k1, k1, hp, hpW, hpV,
      Finset.inter_comm V {p k}, Finset.inter_comm W {p k}, hpV, hVW, hWV,
      Finset.inter_self, Finset.inter_self, hV, hW]
    have h5 := hpW k l
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
    linear_combination -h5
end OracleCount.PhiFinite
