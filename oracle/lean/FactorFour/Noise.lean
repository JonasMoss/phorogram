module
public import HistogramAIC.Clock
import Mathlib.Tactic

/-! Independent two-sided Brownian motions, one for each cut, started at zero. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open Penalised.Local HistogramAIC.Linear

/-- A two-sided path minus its value at zero. -/
def B (p : Pair) (x : ℝ) := W p x - W p 0

@[simp] theorem B_zero (p : Pair) : B p 0 = 0 := sub_self _
theorem B_cont (p : Pair) : Continuous (B p) := (W_cont p).sub continuous_const
theorem B_meas (x : ℝ) : Measurable fun p => B p x := (W_meas x).sub (W_meas 0)

private def price (K : ℝ) (i : ℕ) (W : Path) := K * stepOsc W i ^ 4 / ((i:ℝ)+1)^3
private def total (K : ℝ) (W : Path) := ∑' i, ENNReal.ofReal (price K i W)

private theorem total_int {K : ℝ} (hK : 0 ≤ K) :
    Integrable (fun W => (total K W).toReal) wiener ∧ ∀ᵐ W ∂wiener, total K W ≠ ∞ := by
  have hi (i : ℕ) : Integrable (price K i) wiener :=
    (((stationary_shift i).integrable_comp_of_integrable fourth_int).const_mul _).div_const _
  have hn (i : ℕ) (W : Path) : 0 ≤ price K i W := by unfold price; positivity
  have hm (i : ℕ) := (hi i).aemeasurable.ennreal_ofReal
  have hs : Summable fun i => ∫ W, price K i W ∂wiener := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3))
    convert h.mul_left (K * ∫ W, osc W ^ 4 ∂wiener) using 1
    funext i
    unfold price stepOsc
    rw [integral_div, integral_const_mul, integral_shift i fourth_int]
    simp [div_eq_mul_inv]
  have hfin : ∫⁻ W, total K W ∂wiener < ∞ := by
    unfold total
    rw [lintegral_tsum hm]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (.of_forall (hn _))]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg (hn i)) hs]
    exact ENNReal.ofReal_lt_top
  have hmeas : AEMeasurable (total K) wiener := AEMeasurable.tsum hm
  exact ⟨integrable_toReal_of_lintegral_ne_top hmeas hfin.ne,
    (ae_lt_top' hmeas hfin.ne).mono (fun _ h => h.ne)⟩

private theorem half_bound {a : ℝ} (ha : 0 < a) {W : Path} (hw : total (1/a^3) W ≠ ∞) (x : ℝ)
    (hx : 0 ≤ x) : |W x - W 0| ≤ (total (1/a^3) W).toReal + 2*a*(x^2+1) := by
  have h := level_le W le_rfl hx le_rfl
  simp only [Nat.floor_zero,Nat.cast_zero,amount,cells,← Finset.range_eq_Ico] at h
  let m := ⌊x⌋₊ + 1
  have h₁ (i : ℕ) (hi : i ∈ Finset.range m) : stepOsc W i ≤ price (1/a^3) i W + (m:ℝ)*a := by
    have hu : (i:ℝ)+1 ≤ m := by exact_mod_cast (Finset.mem_range.mp hi : i+1 ≤ m)
    have hh : 0 ≤ price (1/a^3) i W := by unfold price; positivity
    rcases le_total (stepOsc W i) (((i:ℝ)+1)*a) with ht|ht
    · linarith [mul_le_mul_of_nonneg_right hu ha.le]
    have h₀ : 0 ≤ stepOsc W i := step_nonneg W i
    have hh : stepOsc W i ≤ price (1/a^3) i W := by
      unfold price
      rw [le_div_iff₀ (by positivity),one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
      have hc := pow_le_pow_left₀ (by positivity : 0 ≤ ((i:ℝ)+1)*a) ht 3
      linarith [mul_le_mul_of_nonneg_left hc h₀]
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  have h₂ : (∑ i ∈ Finset.range m, price (1/a^3) i W) ≤ (total (1/a^3) W).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hw,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => by unfold price; positivity)]
    exact sum_le_tsum _
  refine h.trans ((Finset.sum_le_sum h₁).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hm : (m:ℝ) ≤ x+1 := by simp [m,Nat.floor_le hx]
  have h3 : (m:ℝ)*(m*a) ≤ 2*a*(x^2+1) := by
    have : (m:ℝ)^2 ≤ 2*(x^2+1) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2).trans (by nlinarith [sq_nonneg (x-1)])
    nlinarith
  linarith

/-- A Brownian path stays below an integrable constant plus any small multiple of x². -/
theorem path_bound {a : ℝ} (ha : 0 < a) : ∃ D : Pair → ℝ, Integrable D law ∧
    ∀ᵐ p ∂law, ∀ x, |B p x| ≤ D p + a*x^2 := by
  have h2 : 0 < a/2 := by positivity
  obtain ⟨hi,hf⟩ := total_int (K := 1/(a/2)^3) (by positivity)
  refine ⟨fun p => (total (1/(a/2)^3) p.1).toReal + (total (1/(a/2)^3) p.2).toReal + 2*a,
    ((hi.comp_fst wiener).add (hi.comp_snd wiener)).add (integrable_const _),?_⟩
  filter_upwards [(measurePreserving_fst (μ := wiener) (ν := wiener)).quasiMeasurePreserving.ae hf,
    (measurePreserving_snd (μ := wiener) (ν := wiener)).quasiMeasurePreserving.ae hf]
    with p h₁ h₂
  intro x
  have b := half_bound h2 h₁ _ (le_max_right x 0)
  have d := half_bound h2 h₂ _ (le_max_right (-x) 0)
  unfold B W
  rw [neg_zero,max_self,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add b d).trans ?_)
  rcases le_total x 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; linarith
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; linarith

variable {k : ℕ}

/-- One independent path for each cut. -/
abbrev Paths (k : ℕ) := Fin (k+1) → Pair
abbrev paths (k : ℕ) : Measure (Paths k) := Measure.pi fun _ => law

theorem eval_mp (j : Fin (k+1)) : MeasurePreserving (fun p : Paths k => p j) (paths k) law :=
  measurePreserving_eval (fun _ => law) j

theorem kernel_cov (x y : ℝ) : cov[fun p => B p x, fun p => B p y; law] =
    min x y - min x 0 - min 0 y := by
  have h (u : ℝ) : MemLp (fun p => W p u) 2 law := (gp.hasGaussianLaw_eval u).memLp_two
  have e : cov[fun p => B p x, fun p => B p y; law] =
      cov[(fun p => W p x) - fun p => W p 0, (fun p => W p y) - fun p => W p 0; law] := rfl
  rw [e,covariance_sub_sub (h x) (h 0) (h y) (h 0)]
  rw [W_cov,W_cov,W_cov,W_cov,kernel,kernel,kernel,kernel,min_self]
  ring

theorem B_mean (x : ℝ) : (∫ p, B p x ∂law) = 0 := by
  unfold B
  rw [integral_sub (gp.hasGaussianLaw_eval x).integrable (gp.hasGaussianLaw_eval 0).integrable,
    W_mean,W_mean,sub_zero]

theorem paths_gaussian : IsGaussianProcess (fun (a : Fin (k+1) × ℝ) (p : Paths k) => B (p a.1) a.2)
    (paths k) where
  hasGaussianLaw I := by
    have hg (j : Fin (k+1)) : IsGaussianProcess
        (fun (a : Fin (k+1) × ℝ) (q : Pair) => if a.1 = j then B q a.2 else 0) law := by
      apply gp.of_isGaussianProcess
      intro a
      by_cases h : a.1 = j
      · exact ⟨{a.2,0},
          { toFun y := y ⟨a.2,by simp⟩ - y ⟨0,by simp⟩
            map_add' := by intros; simp; ring
            map_smul' := by intros; simp; ring }, by simp [h,B]⟩
      · exact ⟨∅,0,by simp [h]⟩
    let R := fun (j : Fin (k+1)) (q : Pair) => I.restrict
      (fun a : Fin (k+1) × ℝ => if a.1 = j then B q a.2 else 0)
    have hR (j) : Measurable (R j) := by
      refine Measurable.of_eval fun a => ?_
      by_cases h : a.val.1 = j
      · simpa [R,h] using B_meas a.val.2
      · simp [R,h]
    have hl (j : Fin (k+1)) : HasGaussianLaw (fun p : Paths k => R j (p j)) (paths k) := by
      refine ⟨((hR j).comp (eval_mp j).measurable).aemeasurable,?_⟩
      change IsGaussian ((paths k).map (R j ∘ fun p => p j))
      rw [← Measure.map_map (hR j) (eval_mp j).measurable,(eval_mp j).map_eq]
      exact ((hg j).hasGaussianLaw I).isGaussian_map
    have hi : iIndepFun (fun (j : Fin (k+1)) (p : Paths k) => R j (p j)) (paths k) :=
      iIndepFun_pi fun j => (hR j).aemeasurable
    convert hi.hasGaussianLaw_sum hl using 1
    funext p a
    simp [R,Finset.sum_apply]

theorem paths_mean (j : Fin (k+1)) (x : ℝ) : (∫ p, B (p j) x ∂paths k) = 0 := by
  have h := integral_map (μ := paths k) (eval_mp j).measurable.aemeasurable
    (f := fun q => B q x) (B_meas x).aestronglyMeasurable
  rw [(eval_mp j).map_eq,B_mean] at h
  exact h.symm

theorem paths_cov (i j : Fin (k+1)) (x y : ℝ) :
    cov[fun p : Paths k => B (p i) x, fun p => B (p j) y; paths k] =
      if i = j then min x y - min x 0 - min 0 y else 0 := by
  split_ifs with h
  · subst h
    rw [← kernel_cov,← (eval_mp (k := k) i).map_eq,covariance_map
      (B_meas x).aestronglyMeasurable (B_meas y).aestronglyMeasurable
      (eval_mp i).measurable.aemeasurable]
    rfl
  · have hi : iIndepFun (fun (j : Fin (k+1)) (p : Paths k) => p j) (paths k) :=
      iIndepFun_pi (X := fun _ => id) fun j => aemeasurable_id
    exact ((hi.indepFun h).comp (B_meas x) (B_meas y)).covariance_eq_zero
      (paths_gaussian.hasGaussianLaw_eval (i,x)).memLp_two
      (paths_gaussian.hasGaussianLaw_eval (j,y)).memLp_two

end OracleCount.FactorFour
