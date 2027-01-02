module
public import Penalised.FastDisjoint
import Mathlib.Tactic

/-! Second moment bound for finding an extreme bin. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast
open Real MeasureTheory Set Filter Topology
open scoped Classical

theorem search_miss {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {k : ℕ} (hk : 0 < k) {W : Fin k → Ω → ℝ} {B ε : ℝ}
    (hi : ∀ i, Integrable (W i) μ)
    (hm : ∀ i, 1-ε ≤ ∫ x, W i x ∂μ)
    (hp : ∀ i j, Integrable (fun x => W i x * W j x) μ)
    (hc : ∀ i j, (∫ x, W i x * W j x ∂μ) ≤ 1 + if i=j then B else 0) :
    μ.real {x | ∀ i, W i x = 0} ≤ B/k + 2*ε := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let S := fun x => ∑ i, W i x
  have hs : Integrable S μ := integrable_finsetSum _ fun i _ => hi i
  have h1 : (k:ℝ)*(1-ε) ≤ ∫ x, S x ∂μ := by
    unfold S
    rw [integral_finsetSum _ fun i _ => hi i]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm i)
  have he : (fun x => S x * S x) = fun x => ∑ i, ∑ j, W i x * W j x := by
    funext x
    simp [S,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  have hij (i) : Integrable (fun x => ∑ j, W i x * W j x) μ :=
    integrable_finsetSum _ fun j _ => hp i j
  have hss : Integrable (fun x => S x * S x) μ := by
    rw [he]
    exact integrable_finsetSum _ fun i _ => hij i
  have h2 : (∫ x, S x * S x ∂μ) ≤ (k:ℝ)*(k+B) := by
    rw [he,integral_finsetSum _ fun i _ => hij i]
    have h (i : Fin k) : (∫ x, ∑ j, W i x * W j x ∂μ) ≤ (k:ℝ) + B := by
      rw [integral_finsetSum _ fun j _ => hp i j]
      simpa [Finset.sum_add_distrib] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hc i j)
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  let T := fun x => S x * S x - 2*(k:ℝ)*S x + (k:ℝ)^2
  have ht : Integrable T μ := (hss.sub (hs.const_mul _)).add (integrable_const _)
  have hn : ∀ᵐ x ∂μ, 0 ≤ T x := Eventually.of_forall fun x => by
    unfold T
    nlinarith [sq_nonneg (S x-k)]
  have hb := mul_meas_ge_le_integral_of_nonneg hn ht ((k:ℝ)^2)
  have hsub : {x | ∀ i, W i x = 0} ⊆ {x | (k:ℝ)^2 ≤ T x} := by
    intro x hx
    change ∀ i, W i x = 0 at hx
    simp [T,S,hx]
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)^2 by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg _)) (hb.trans ?_)
  unfold T
  have hdiff : Integrable (fun x => S x * S x - 2*(k:ℝ)*S x) μ := hss.sub (hs.const_mul _)
  rw [integral_add hdiff (integrable_const _),
    integral_sub hss (hs.const_mul _),integral_const_mul,integral_const,probReal_univ,one_smul]
  rw [show (k:ℝ)^2*(B/k+2*ε) = k*B + 2*k^2*ε by field_simp]
  linarith [mul_le_mul_of_nonneg_left h1 hk'.le]

variable {Q : Measure ℝ} [IsProbabilityMeasure Q] {n k : ℕ}

theorem likelihood_search {I : Fin k → Set ℝ} {t : Fin k → ℝ} {B ε T : ℝ}
    (hk : 0 < k) (hB : 0 ≤ B)
    (hi : ∀ i, MeasurableSet (I i)) (hd : Pairwise (fun i j => Disjoint (I i) (I j)))
    (ht : ∀ i, t i ∈ Icc (0:ℝ) 1)
    (hw : ∀ i, ∃ W : (Fin n → ℝ) → ℝ, Measurable W ∧ (∀ X, 0 ≤ W X) ∧
      (∀ X, W X ≤ likelihood Q (I i) (t i) X) ∧ (∀ X, W X ≤ B) ∧
      (∀ X, score Q (I i) X ^ 2 < T → W X = 0) ∧
      1-ε ≤ ∫ X, W X ∂law Q n) :
    (law Q n).real {X | ∀ i, score Q (I i) X ^ 2 < T} ≤ B/k + 2*ε := by
  choose W hm hn hl hb hz he using hw
  have hwi (i) : Integrable (W i) (law Q n) := by
    apply (integrable_const B).mono' (hm i).aestronglyMeasurable
    filter_upwards with X
    simpa [abs_of_nonneg (hn i X)] using hb i X
  have hprod (i j) : Integrable (fun X => W i X * W j X) (law Q n) := by
    apply (integrable_const (B*B)).mono' ((hm i).mul (hm j)).aestronglyMeasurable
    filter_upwards with X
    rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg (hn i X) (hn j X))]
    exact mul_le_mul (hb i X) (hb j X) (hn j X) hB
  have sub : {X : Fin n → ℝ | ∀ i, score Q (I i) X ^ 2 < T} ⊆ {X | ∀ i, W i X = 0} := by
    intro X hx i
    exact hz i X (hx i)
  refine (measureReal_mono sub).trans (search_miss hk hwi he hprod ?_)
  intro i j
  by_cases hh : i=j
  · subst j
    rw [ite_eq_left rfl]
    have h := likelihood_integrable (Q := Q) (hi i) n (t i)
    have hle := integral_mono (hprod i i) (h.const_mul B) (fun X =>
      mul_le_mul (hb i X) (hl i X) (hn i X) hB)
    rw [integral_const_mul,likelihood_mean (hi i)] at hle
    linarith
  rw [ite_eq_right hh,add_zero]
  obtain ⟨hm',he'⟩ := likelihood_cross (Q := Q) (hi i) (hi j) (hd hh) (ht i) (ht j) n
  exact (integral_mono (hprod i j) hm' fun X =>
    mul_le_mul (hl i X) (hl j X) (hn j X) ((hn i X).trans (hl i X))).trans he'

end OracleCount.Penalised.Extreme.Fast
