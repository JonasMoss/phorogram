module

public import PhiFinite.SumsAbovePath
public import PhiFinite.MissingMain
public import PhiFinite.ClusterWalk
public import PhiFinite.RoundMove
import Mathlib.Tactic

/-! # One more coarse window, from above, in the mean

9.11 of `oracle/notes/phi-law-finite.md`. The means of the terms of `sum_above_path`.

* `loud_small`: the paths that are not quiet cost little, by the moments of the steps.
* `rest_small`: the taxes, the knots that are not good, and the small terms.
* `above_mean`: the mean of the sum over the windows. -/

open MeasureTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh (fourth fourth_nonneg)

variable {δ e ρ σ U Y s h x ε K Kₑ K' ζ y : ℝ} {S : Set ℕ} {N M c a : ℕ}

/-! ### The levels -/

theorem nearGap_measurable (hδ : 0 < δ) (he : 0 < e) (ρ Y s U h : ℝ) (S : Set ℕ) (a N M : ℕ) :
    Measurable (nearGap δ e ρ Y s U h S a N M) := by
  have ml := lev_measurable hδ he ρ Y S a N M
  have mhi : Measurable fun p : ℝ × (ℕ → ℝ) => high a N p.2 + h :=
    (((top_measurable 0 _).comp (steps_measurable a)).comp measurable_snd).add_const h
  have mA : MeasurableSet {p : ℝ × (ℕ → ℝ) | lev δ e ρ Y S a N M p.1 p.2 ≤ high a N p.2 + h} :=
    measurableSet_le ml mhi
  have h1 : Measurable fun p : (ℕ → ℝ) × ℝ => ENNReal.ofReal
      ({p : ℝ × (ℕ → ℝ) | lev δ e ρ Y S a N M p.1 p.2 ≤ high a N p.2 + h}.indicator
        (fun q => gap a N q.2) (p.2, p.1)) :=
    ((((gap_measurable a N).comp measurable_snd).indicator mA).comp measurable_swap).ennreal_ofReal
  exact h1.lintegral_prod_right'

/-! ### Paths that are not quiet -/

theorem loud_measurable (δ ρ U Y : ℝ) (a N : ℕ) : Measurable (loud δ ρ U Y a N) := by
  classical
  have h1 : MeasurableSet {g : ℕ → ℝ | Quiet δ Y a g} := by
    have := (quiet_measurable δ Y a).compl
    simpa [compl_def] using this
  refine Measurable.ite h1 measurable_const (Finset.measurable_fun_sum _ fun p _ => ?_)
  have h2 : Measurable fun g : ℕ → ℝ => g (p-1) := measurable_pi_apply _
  exact (h2.norm.const_mul _).add ((h2.pow_const 2).const_mul _)

theorem loud_small (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hρ : 0 < ρ) (hU : 0 ≤ U)
    (hy : δ * (2*U + 2/ρ * (1 + fourth)) ≤ y) (hq : gaussLaw.real {g | ¬ Quiet δ Y a g} ≤ δ^4) :
    MeanLe (loud δ ρ U Y a N) (√δ * (y * (N*δ))) := by
  classical
  have hf := fourth_nonneg
  have hr : 0 ≤ √δ := Real.sqrt_nonneg _
  let q : (ℕ → ℝ) → ℝ := {g | ¬ Quiet δ Y a g}.indicator fun _ => 1
  have q0 (g : ℕ → ℝ) : 0 ≤ q g := indicator_nonneg (fun _ _ => zero_le_one) g
  have m0 : MeanLe q (δ^4) := by
    refine ⟨(integrable_const 1).indicator (quiet_measurable _ _ _), ?_⟩
    refine le_of_eq_of_le ?_ hq
    exact integral_indicator_one (quiet_measurable _ _ _)
  have m2 (k : ℕ) : MeanLe (fun g => g k ^ 2) 1 := ⟨step_pow_int k 2, (step_two k).le⟩
  have m4 (k : ℕ) : MeanLe (fun g => g k ^ 4) fourth := ⟨step_pow_int k 4, (step_four k).le⟩
  have d2 : 0 ≤ (δ^2)⁻¹ := by positivity
  let G (k : ℕ) (g : ℕ → ℝ) : ℝ := √δ * U * ((δ^2)⁻¹ * q g + δ^2 * g k ^ 2) +
    2/ρ * δ * ((δ^2)⁻¹ * q g + δ^2 * g k ^ 4)
  have mG (k : ℕ) : MeanLe (G k) (√δ * U * ((δ^2)⁻¹ * δ^4 + δ^2 * 1) +
      2/ρ * δ * ((δ^2)⁻¹ * δ^4 + δ^2 * fourth)) :=
    (((m0.mul d2).add ((m2 k).mul (sq_nonneg δ))).mul (by positivity)).add
      (((m0.mul d2).add ((m4 k).mul (sq_nonneg δ))).mul (by positivity))
  have hG (g : ℕ → ℝ) : loud δ ρ U Y a N g ≤ ∑ p ∈ Finset.Ico a (a+N), G (p-1) g := by
    have G0 (k : ℕ) : 0 ≤ G k g := by have := q0 g; positivity
    unfold loud
    split_ifs with h1
    · exact Finset.sum_nonneg fun p _ => G0 _
    · refine Finset.sum_le_sum fun p _ => ?_
      have h2 : q g = 1 := indicator_of_mem (show g ∈ {g | ¬ Quiet δ Y a g} from h1) _
      have h3 (z : ℝ) : z ≤ (δ^2)⁻¹ + δ^2 * z^2 := by
        have h4 : (δ^2)⁻¹ + δ^2 * z^2 - z = (δ^2)⁻¹ * ((δ^2*z - 1/2)^2 + 3/4) := by
          field_simp; ring
        have h5 : 0 ≤ (δ^2)⁻¹ * ((δ^2*z - 1/2)^2 + 3/4) := by positivity
        linarith
      have h4 := h3 |g (p-1)|
      have h5 := h3 (g (p-1) ^ 2)
      rw [sq_abs] at h4
      rw [show (g (p-1) ^ 2)^2 = g (p-1) ^ 4 by ring] at h5
      change _ ≤ √δ * U * ((δ^2)⁻¹ * q g + δ^2 * g (p-1) ^ 2) +
        2/ρ * δ * ((δ^2)⁻¹ * q g + δ^2 * g (p-1) ^ 4)
      rw [h2, mul_one]
      gcongr
  have i1 : Integrable (fun g => ∑ p ∈ Finset.Ico a (a+N), G (p-1) g) gaussLaw :=
    integrable_finsetSum _ fun p _ => (mG _).1
  have i2 : Integrable (loud δ ρ U Y a N) gaussLaw := by
    refine i1.mono' (loud_measurable _ _ _ _ _ _).aestronglyMeasurable (ae_of_all _ fun g => ?_)
    rw [Real.norm_of_nonneg (loud_nonneg hδ hρ hU a N g)]
    exact hG g
  refine ⟨i2, (integral_mono i2 i1 hG).trans ?_⟩
  rw [integral_finsetSum _ fun p _ => (mG _).1]
  refine (Finset.sum_le_sum fun p _ => (mG (p-1)).2).trans ?_
  rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
  have e1 : (δ^2)⁻¹ * δ^4 = δ^2 := by field_simp
  have e2 : δ ≤ √δ := by
    have h1 := Real.sq_sqrt hδ.le
    have h2 : √δ ≤ 1 := Real.sqrt_le_one.2 hδ1
    nlinarith
  rw [e1]
  calc (N:ℝ) * (√δ * U * (δ^2 + δ^2 * 1) + 2/ρ * δ * (δ^2 + δ^2 * fourth))
      ≤ N * (√δ * U * (δ^2 + δ^2 * 1) + 2/ρ * √δ * (δ^2 + δ^2 * fourth)) := by gcongr
    _ = √δ * (δ * (2*U + 2/ρ * (1 + fourth)) * (N*δ)) := by ring
    _ ≤ _ := by gcongr

/-! ### Taxes, bad knots and small terms -/

theorem knotSum_len (hδ : 0 < δ) (e : ℝ) (S : Set ℕ) (M : ℕ) (g : ℕ → ℝ) :
    knotSum (chain δ e S M g) (fun i _ j => δ * ((j:ℝ) - i)) ≤ 2 * (δ*M) := by
  rw [knotSum_mul, chain, knotSum_pts]
  have := mul_le_mul_of_nonneg_left (knotSum_length (finCost δ e (wall δ e S M g) g) M) hδ.le
  linarith

theorem rest_small (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) (he : 0 < e) (he1 : e ≤ 1) (hρ : 0 < ρ)
    (hε : 0 ≤ ε) (hK : 0 ≤ K) (hKₑ : 0 ≤ Kₑ) (hK' : 0 ≤ K') (hζ : 0 ≤ ζ) (hS : ∀ k ∈ S, Odd k)
    (hM : Even M) (hl : 1 ≤ δ*M)
    (hB : ∫⁻ g, ENNReal.ofReal (knotSum (chain δ e S M g) (badAt δ ρ σ U Y g)) ∂gaussLaw ≤
      ENNReal.ofReal (ζ * √δ * (δ*M)))
    (hR : ∀ g, knotSum (chain δ e S M g) (moveRest δ g) ≤ K' * δ * (δ*M + cost δ e S M g)) :
    ∃ F, MeanLe F (√δ * ((√e + ε/ρ) * (2 * (δ*M))) + (K * (ζ * √δ * (δ*M)) +
        Kₑ * (K' * δ * (δ*M + 4*(δ*M))))) ∧
      ∀ g, knotSum (chain δ e S M g) (restAt δ e ρ σ U Y ε K Kₑ g) ≤ F g := by
  classical
  have h1 : MeanLe (fun g => knotSum (chain δ e S M g) (badAt δ ρ σ U Y g))
      (ζ * √δ * (δ*M)) := by
    refine integral_of_lintegral ?_ (fun g => knotSum_nonneg fun i p j a b =>
      badAt_nonneg hδ g a.2.2.1 b.2.2.1) (by positivity) hB
    exact knotSum_chain_measurable δ e S M fun i p j =>
      Measurable.ite (goodKnot_measurable _ _ _ _ _ i p j) measurable_const
        (moveMain_measurable δ i p j)
  have h2 : MeanLe (cost δ e S M) (4*(δ*M)) := cost_integrable hδ hδ1 he he1 hS hM hl
  refine ⟨_, (MeanLe.const _).add ((h1.mul hK).add
    ((((MeanLe.const (δ*M)).add h2).mul (r := K' * δ) (by positivity)).mul hKₑ)), fun g => ?_⟩
  have h3 := knotSum_len hδ e S M g
  have h4 : knotSum (chain δ e S M g) (restAt δ e ρ σ U Y ε K Kₑ g) =
      √δ * ((√e + ε/ρ) * knotSum (chain δ e S M g) (fun i _ j => δ * ((j:ℝ) - i))) +
        (K * knotSum (chain δ e S M g) (badAt δ ρ σ U Y g) +
          Kₑ * knotSum (chain δ e S M g) (moveRest δ g)) := by
    rw [← knotSum_mul, ← knotSum_mul, ← knotSum_mul, ← knotSum_mul, ← knotSum_add, ← knotSum_add]
    rfl
  rw [h4]
  have h5 := hR g
  gcongr

/-! ### The mean of the sum -/

theorem above_mean (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) (he : 0 < e) (he1 : e ≤ 1) (hρ : 0 < ρ)
    (hσ : 0 < σ) (hU : 0 ≤ U) (hε : 0 ≤ ε) (hK : 0 ≤ K) (hKₑ : 0 ≤ Kₑ) (hK' : 0 ≤ K') (hζ : 0 ≤ ζ)
    (hs : 0 < s) (hx : 0 < x) (hx1 : 2*x < 1) (hsσ : s ≤ x*σ) (hN : 0 < N)
    (hN2 : Even N) (hS : ∀ k ∈ S, Odd k) (hM : Even M) (hl : 1 ≤ δ*M) (A : Finset ℕ)
    (hL : ∀ c ∈ A, ∀ g, Quiet δ Y (c*N) g → LevelKnot δ e ρ s U Y h x S (c*N) N M g)
    (hE : ∀ c ∈ A, ∀ g, Quiet δ Y (c*N) g → ∀ i p j,
      Mild δ ρ Y (chain δ e S M g) (c*N) N g i p j → cost δ e (S ∪ win N c) M g ≤ cost δ e S M g +
        √δ * (2 * kink δ g i p j * gap (c*N) N g + √e * (δ * ((j:ℝ) - i)) + ε))
    (hR : ∀ c ∈ A, ∀ g, cost δ e (S ∪ win N c) M g ≤ cost δ e S M g +
      knotSum (chain δ e S M g) (roundCost δ K Kₑ (win N c) g))
    (hB : ∫⁻ g, ENNReal.ofReal (knotSum (chain δ e S M g) (badAt δ ρ σ U Y g)) ∂gaussLaw ≤
      ENNReal.ofReal (ζ * √δ * (δ*M)))
    (hR' : ∀ g, knotSum (chain δ e S M g) (moveRest δ g) ≤ K' * δ * (δ*M + cost δ e S M g))
    (hy : δ * (2*U + 2/ρ * (1 + fourth)) ≤ y)
    (hq : ∀ a, gaussLaw.real {g | ¬ Quiet δ Y a g} ≤ δ^4) {J : ℕ → ℝ} (hJ0 : ∀ c, 0 ≤ J c)
    (hJ : ∀ c ∈ A, ∫⁻ g, nearGap δ e ρ Y s U h S (c*N) N M g ∂gaussLaw ≤ ENNReal.ofReal (J c)) :
    ∑ c ∈ A, (meanCost δ e (S ∪ win N c) M - meanCost δ e S M) ≤
      √δ * (2/(1-2*x)) * ∑ c ∈ A, 2 * J c +
        (√δ * ((√e + ε/ρ) * (2 * (δ*M))) + (K * (ζ * √δ * (δ*M)) +
          Kₑ * (K' * δ * (δ*M + 4*(δ*M)))) + K * ∑ _c ∈ A, √δ * (y * (N*δ))) := by
  have hx2 : 0 < 1 - 2*x := by linarith
  have hf := fourth_nonneg
  have hSw (c : ℕ) : ∀ k ∈ S ∪ win N c, Odd k := by
    rintro k (h1 | h1)
    exacts [hS k h1, h1.1]
  have i0 := (cost_integrable hδ hδ1 he he1 hS hM hl).1
  have i1 (c : ℕ) := (cost_integrable hδ hδ1 he he1 (hSw c) hM hl).1
  let D (g : ℕ → ℝ) : ℝ := ∑ c ∈ A, (cost δ e (S ∪ win N c) M g - cost δ e S M g)
  have i2 (c : ℕ) : Integrable (fun g => cost δ e (S ∪ win N c) M g - cost δ e S M g) gaussLaw :=
    (i1 c).sub i0
  have iD : Integrable D gaussLaw := integrable_finsetSum _ fun c _ => i2 c
  have eD : ∫ g, D g ∂gaussLaw =
      ∑ c ∈ A, (meanCost δ e (S ∪ win N c) M - meanCost δ e S M) := by
    change ∫ g, ∑ c ∈ A, (cost δ e (S ∪ win N c) M g - cost δ e S M g) ∂gaussLaw = _
    rw [integral_finsetSum _ fun c _ => i2 c]
    exact Finset.sum_congr rfl fun c _ => integral_sub (i1 c) i0
  have D0 (g : ℕ → ℝ) : 0 ≤ D g := Finset.sum_nonneg fun c _ =>
    sub_nonneg.2 (cost_mono hδ he subset_union_left (hSw c) hM g)
  obtain ⟨F, mF, hF⟩ := rest_small hδ hδ1 he he1 hρ hε hK hKₑ hK' hζ hS hM hl hB hR'
  have mL : MeanLe (fun g => ∑ c ∈ A, loud δ ρ U Y (c*N) N g)
      (∑ _c ∈ A, √δ * (y * (N*δ))) := by
    have h1 (c : ℕ) := loud_small (N := N) hδ (by linarith) hρ hU hy (hq (c*N))
    refine ⟨integrable_finsetSum _ fun c _ => (h1 c).1, ?_⟩
    rw [integral_finsetSum _ fun c _ => (h1 c).1]
    exact Finset.sum_le_sum fun c _ => (h1 c).2
  have mR := mF.add (mL.mul hK)
  have R0 (g : ℕ → ℝ) : 0 ≤ F g + K * ∑ c ∈ A, loud δ ρ U Y (c*N) N g := by
    refine add_nonneg (le_trans (knotSum_nonneg fun i p j a b => ?_) (hF g))
      (mul_nonneg hK (Finset.sum_nonneg fun c _ => loud_nonneg hδ hρ hU _ _ _))
    exact restAt_nonneg hδ hρ hε hK hKₑ g a.2.2.1 b.2.2.1
  have mn (c : ℕ) := nearGap_measurable hδ he ρ Y s U h S (c*N) N M
  have mn' (c : ℕ) : Measurable fun g => nearGap δ e ρ Y s U h S (c*N) N M (-g) :=
    (mn c).comp measurable_neg
  have mn2 (c : ℕ) : Measurable fun g => nearGap δ e ρ Y s U h S (c*N) N M g +
      nearGap δ e ρ Y s U h S (c*N) N M (-g) := (mn c).add (mn' c)
  have mA : Measurable fun g => ∑ c ∈ A, (nearGap δ e ρ Y s U h S (c*N) N M g +
      nearGap δ e ρ Y s U h S (c*N) N M (-g)) := Finset.measurable_fun_sum _ fun c _ => mn2 c
  have C0 : 0 ≤ √δ * (2/(1-2*x)) := by positivity
  have J0 : 0 ≤ ∑ c ∈ A, 2 * J c := Finset.sum_nonneg fun c _ => mul_nonneg zero_le_two (hJ0 c)
  have key : ENNReal.ofReal (∫ g, D g ∂gaussLaw) ≤
      ENNReal.ofReal (√δ * (2/(1-2*x)) * ∑ c ∈ A, 2 * J c) +
        ENNReal.ofReal (∫ g, (F g + K * ∑ c ∈ A, loud δ ρ U Y (c*N) N g) ∂gaussLaw) := by
    rw [ofReal_integral_eq_lintegral_ofReal iD (ae_of_all _ D0),
      ofReal_integral_eq_lintegral_ofReal mR.1 (ae_of_all _ R0)]
    refine (lintegral_mono fun g => (sum_above_path hδ hρ hσ hU hε hK hKₑ hs hx hx1 hsσ hN hN2 A
      hL hE fun c hc => hR c hc g).trans (add_le_add le_rfl
        (ENNReal.ofReal_le_ofReal (add_le_add (hF g) le_rfl)))).trans ?_
    rw [lintegral_add_left (mA.const_mul _)]
    refine add_le_add ?_ le_rfl
    rw [lintegral_const_mul _ mA, lintegral_finsetSum _ fun c _ => mn2 c, ENNReal.ofReal_mul C0,
      ENNReal.ofReal_sum_of_nonneg fun c _ => mul_nonneg zero_le_two (hJ0 c)]
    gcongr with c hc
    rw [lintegral_add_left (mn c), lintegral_neg, two_mul, ENNReal.ofReal_add (hJ0 c) (hJ0 c)]
    exact add_le_add (hJ c hc) (hJ c hc)
  have t0 : 0 ≤ √δ * (2/(1-2*x)) * ∑ c ∈ A, 2 * J c := mul_nonneg C0 J0
  have t1 : 0 ≤ ∫ g, (F g + K * ∑ c ∈ A, loud δ ρ U Y (c*N) N g) ∂gaussLaw := integral_nonneg R0
  rw [← ENNReal.ofReal_add t0 t1, ENNReal.ofReal_le_ofReal_iff (add_nonneg t0 t1), eD] at key
  exact key.trans (add_le_add le_rfl mR.2)

end OracleCount.PhiFinite
