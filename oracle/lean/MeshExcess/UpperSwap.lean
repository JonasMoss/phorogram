module

public import SharpRisk.Model
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # A fresh path on a block of cells

`oracle/notes/wip/mesh-upper.md`, Lemma 5.

* `gauss_isometry`: a linear map that changes finitely many coordinates and keeps their sum of
  squares preserves the law of independent standard normal variables.
* `mix s g h`: the path g with its cells in s replaced by those of h, with the mean of g.
* `mix_law`: (g,h) ↦ (`mix s g h`, `mix s h g`) preserves the law of two independent paths. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpRisk

/-! ### Linear maps of normal variables -/

theorem pi_isometry {ι : Type*} [Fintype ι] (F : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hF : ∀ x, ∑ i, F x i ^ 2 = ∑ i, x i ^ 2) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map F =
      Measure.pi fun _ : ι => gaussianReal 0 1 := by
  let e := WithLp.linearEquiv 2 ℝ (ι → ℝ)
  let L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι := e.symm.toLinearMap ∘ₗ F ∘ₗ e.toLinearMap
  let I : EuclideanSpace ℝ ι →ₗᵢ[ℝ] EuclideanSpace ℝ ι := ⟨L, fun x => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simpa [L, e] using hF (e x)⟩
  let E := I.toLinearIsometryEquiv rfl
  have h1 := stdGaussian_map E
  rw [← map_pi_eq_stdGaussian] at h1
  have h2 : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  have h3 : Measurable (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) := by fun_prop
  have hE : Measurable E := E.continuous.measurable
  have hm := congrArg (Measure.map (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ))) h1
  rw [Measure.map_map hE h2, Measure.map_map h3 (hE.comp h2), Measure.map_map h3 h2] at hm
  have e1 : (WithLp.ofLp ∘ E ∘ (WithLp.toLp 2) : (ι → ℝ) → (ι → ℝ)) = F := by
    funext x; rfl
  have e2 : (WithLp.ofLp ∘ (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι)) = id := by
    funext x; rfl
  rwa [e1, e2, Measure.map_id] at hm

open scoped Classical in
/-- Only the coordinates in S change, and they keep their sum of squares. -/
theorem gauss_isometry {κ : Type*} (S : Finset κ) (G : (κ → ℝ) →ₗ[ℝ] (κ → ℝ)) (hG : Measurable G)
    (h1 : ∀ x, ∀ i ∉ S, G x i = x i)
    (h2 : ∀ x x', (∀ i ∈ S, x i = x' i) → ∀ i ∈ S, G x i = G x' i)
    (h3 : ∀ x, ∑ i ∈ S, G x i ^ 2 = ∑ i ∈ S, x i ^ 2) :
    (Measure.infinitePi fun _ : κ => gaussianReal 0 1).map G =
      Measure.infinitePi fun _ : κ => gaussianReal 0 1 := by
  set μ := Measure.infinitePi fun _ : κ => gaussianReal 0 1 with hμ
  let ext : (S → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun y i => if h : i ∈ S then y ⟨i, h⟩ else 0
      map_add' := fun y y' => by funext i; by_cases h : i ∈ S <;> simp [h]
      map_smul' := fun r y => by funext i; by_cases h : i ∈ S <;> simp [h] }
  let res : (κ → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun x i => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let F : (S → ℝ) →ₗ[ℝ] (S → ℝ) := res ∘ₗ G ∘ₗ ext
  have hF : ∀ y, ∑ i, F y i ^ 2 = ∑ i, y i ^ 2 := by
    intro y
    have e1 : ∑ i, F y i ^ 2 = ∑ i ∈ S, G (ext y) i ^ 2 :=
      Finset.sum_coe_sort S fun i => G (ext y) i ^ 2
    have e2 : ∑ i, y i ^ 2 = ∑ i ∈ S, ext y i ^ 2 := by
      rw [← Finset.sum_coe_sort S fun i => ext y i ^ 2]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [ext]
    rw [e1, h3, e2]
  have hFm : Measurable F := F.continuous_of_finiteDimensional.measurable
  have hP := pi_isometry F hF
  have hFG (x : κ → ℝ) (i : S) : G x i = F (S.restrict x) i := by
    refine h2 x _ (fun j hj => ?_) i i.2
    simp [ext, hj]
  refine Measure.eq_infinitePi _ fun I t ht => ?_
  have hb : MeasurableSet (Set.pi (I : Set κ) t) :=
    MeasurableSet.pi I.countable_toSet fun i hi => ht i hi
  rw [Measure.map_apply hG hb]
  -- the box as a condition on S and one outside
  let t' (i : κ) : Set ℝ := if i ∈ I then t i else univ
  have ht' (i : κ) : MeasurableSet (t' i) := by
    simp only [t']; split_ifs with h
    · exact ht i h
    · exact MeasurableSet.univ
  let A : Set (S → ℝ) := F ⁻¹' Set.pi univ fun i : S => t' i
  let B : Set ((I \ S : Finset κ) → ℝ) := Set.pi univ fun i => t i
  have hA0 : MeasurableSet (Set.pi univ fun i : S => t' i) :=
    MeasurableSet.univ_pi fun i => ht' i
  have hA : MeasurableSet A := hFm hA0
  have hB : MeasurableSet B :=
    MeasurableSet.univ_pi fun i => ht i (Finset.mem_sdiff.1 i.2).1
  have e : G ⁻¹' Set.pi (I : Set κ) t = S.restrict ⁻¹' A ∩ (I \ S).restrict ⁻¹' B := by
    ext x
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_inter_iff, A, B, mem_univ,
      forall_true_left, Subtype.forall, Finset.mem_sdiff, Finset.restrict]
    constructor
    · refine fun h => ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [← hFG x ⟨i, hi⟩]
        simp only [t']; split_ifs with h4
        · exact h i h4
        · exact mem_univ _
      · rw [← h1 x i hi.2]; exact h i hi.1
    · rintro ⟨h4, h5⟩ i hi
      by_cases hS : i ∈ S
      · have h6 := h4 i hS
        rw [← hFG x ⟨i, hS⟩] at h6
        simpa only [t', hi, ite_true] using h6
      · rw [h1 x i hS]; exact h5 i ⟨hi, hS⟩
  have hI : iIndepFun (fun (l : κ) (g : κ → ℝ) => g l) μ :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have hd : IndepFun (S.restrict : (κ → ℝ) → (S → ℝ)) ((I \ S).restrict) μ :=
    hI.indepFun_finset S (I \ S) Finset.disjoint_sdiff fun l => measurable_pi_apply l
  have hr (J : Finset κ) : μ.map J.restrict = Measure.pi fun _ : J => gaussianReal 0 1 :=
    Measure.infinitePi_map_restrict _
  have hrm (J : Finset κ) : Measurable (J.restrict : (κ → ℝ) → (J → ℝ)) :=
    Finset.measurable_restrict J
  have m1 : μ (S.restrict ⁻¹' A) = ∏ i ∈ S, gaussianReal 0 1 (t' i) := by
    rw [← Measure.map_apply (hrm S) hA, hr]
    rw [← Measure.map_apply hFm hA0, hP, Measure.pi_pi]
    exact Finset.prod_coe_sort S fun i => gaussianReal 0 1 (t' i)
  have m2 : μ ((I \ S).restrict ⁻¹' B) = ∏ i ∈ I \ S, gaussianReal 0 1 (t i) := by
    rw [← Measure.map_apply (hrm _) hB, hr, Measure.pi_pi]
    exact Finset.prod_coe_sort (I \ S) fun i => gaussianReal 0 1 (t i)
  have m3 : ∏ i ∈ S, gaussianReal 0 1 (t' i) = ∏ i ∈ I ∩ S, gaussianReal 0 1 (t i) := by
    rw [Finset.inter_comm, ← Finset.prod_ite_mem]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [t']; split_ifs
    · rfl
    · exact measure_univ
  rw [e, hd.measure_inter_preimage_eq_mul A B hA hB, m1, m2, m3,
    Finset.prod_inter_mul_prod_sdiff]

/-! ### The fresh path -/

/-- Mean noise of the cells in s. -/
def bmean (s : Finset ℕ) (g : ℕ → ℝ) : ℝ := (∑ l ∈ s, g l) / s.card

/-- The path g with fresh cells from h in s, but with the mean of g over s. -/
def mix (s : Finset ℕ) (g h : ℕ → ℝ) (l : ℕ) : ℝ :=
  if l ∈ s then bmean s g + h l - bmean s h else g l

theorem mix_of_mem {s : Finset ℕ} (g h : ℕ → ℝ) {l : ℕ} (hl : l ∈ s) :
    mix s g h l = bmean s g + h l - bmean s h := by rw [mix, ite_eq_left hl]

theorem mix_of_notMem {s : Finset ℕ} (g h : ℕ → ℝ) {l : ℕ} (hl : l ∉ s) :
    mix s g h l = g l := by rw [mix, ite_eq_right hl]

theorem card_mul_bmean (s : Finset ℕ) (g : ℕ → ℝ) : (s.card:ℝ) * bmean s g = ∑ l ∈ s, g l := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have : (s.card:ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    rw [bmean, mul_div_cancel₀ _ this]

theorem mix_sum (s : Finset ℕ) (g h : ℕ → ℝ) : ∑ l ∈ s, mix s g h l = ∑ l ∈ s, g l := by
  rw [Finset.sum_congr rfl fun l hl => mix_of_mem g h hl, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    card_mul_bmean, card_mul_bmean]
  ring

theorem mix_mean (s : Finset ℕ) (g h : ℕ → ℝ) : bmean s (mix s g h) = bmean s g := by
  rw [bmean, mix_sum, bmean]

/-- The swap is an involution. -/
theorem mix_mix (s : Finset ℕ) (g h : ℕ → ℝ) : mix s (mix s g h) (mix s h g) = g := by
  funext l
  by_cases hl : l ∈ s
  · rw [mix_of_mem _ _ hl, mix_mean, mix_mean, mix_of_mem _ _ hl]; ring
  · rw [mix_of_notMem _ _ hl, mix_of_notMem _ _ hl]

theorem bmean_measurable (s : Finset ℕ) : Measurable (bmean s) := by unfold bmean; fun_prop

theorem mix_measurable (s : Finset ℕ) :
    Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) => mix s p.1 p.2 := by
  refine measurable_pi_iff.2 fun l => ?_
  have := bmean_measurable s
  unfold mix
  split_ifs <;> fun_prop

theorem mix_sq (s : Finset ℕ) (g h : ℕ → ℝ) :
    ∑ l ∈ s, mix s g h l ^ 2 + ∑ l ∈ s, mix s h g l ^ 2 =
      ∑ l ∈ s, g l ^ 2 + ∑ l ∈ s, h l ^ 2 := by
  have h1 := card_mul_bmean s g
  have h2 := card_mul_bmean s h
  have key (g h : ℕ → ℝ) : ∑ l ∈ s, mix s g h l ^ 2 = ∑ l ∈ s, h l ^ 2 +
      2*(bmean s g - bmean s h) * ∑ l ∈ s, h l + s.card * (bmean s g - bmean s h)^2 := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [mix_of_mem _ _ hl]; ring
  rw [key g h, key h g, ← h1, ← h2]; ring

/-- Two independent paths as one family. -/
def two (w : Fin 2 × ℕ → ℝ) : (ℕ → ℝ) × (ℕ → ℝ) := (fun l => w (0, l), fun l => w (1, l))

theorem two_measurable : Measurable two := by unfold two; fun_prop

theorem two_law : (Measure.infinitePi fun _ : Fin 2 × ℕ => gaussianReal 0 1).map two =
    gaussLaw.prod gaussLaw := by
  have h2 := Measure.infinitePi_map_curry (X := ℝ) fun (_ : Fin 2) (_ : ℕ) => gaussianReal 0 1
  have h3 := (measurePreserving_finTwoArrow gaussLaw).map_eq
  rw [← Measure.infinitePi_eq_pi] at h3
  change _ = Measure.infinitePi fun _ : Fin 2 => gaussLaw at h2
  rw [← h2, Measure.map_map (by fun_prop) (by fun_prop)] at h3
  exact h3

/-- **Lemma 5.** The swap preserves the law of two independent paths. -/
theorem mix_law (s : Finset ℕ) :
    (gaussLaw.prod gaussLaw).map (fun p => (mix s p.1 p.2, mix s p.2 p.1)) =
      gaussLaw.prod gaussLaw := by
  let G0 (w : Fin 2 × ℕ → ℝ) (q : Fin 2 × ℕ) : ℝ :=
    mix s (fun l => w (q.1, l)) (fun l => w (1 - q.1, l)) q.2
  have hl : IsLinearMap ℝ G0 := by
    refine ⟨fun w w' => ?_, fun r w => ?_⟩ <;> funext q <;>
      simp only [G0, mix, bmean, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum] <;> split_ifs <;> ring
  let G := hl.mk' G0
  have hG : Measurable G := by
    refine measurable_pi_iff.2 fun q => ?_
    exact (measurable_pi_apply q.2).comp ((mix_measurable s).comp
      (f := fun w : Fin 2 × ℕ → ℝ => ((fun l => w (q.1, l)), fun l => w (1 - q.1, l)))
      (by fun_prop))
  have hGe (x : Fin 2 × ℕ → ℝ) (i : Fin 2 × ℕ) :
      G x i = mix s (fun l => x (i.1, l)) (fun l => x (1 - i.1, l)) i.2 := rfl
  have h := gauss_isometry (Finset.univ ×ˢ s) G hG
    (fun x i hi => by
      have : i.2 ∉ s := by simpa using hi
      rw [hGe, mix_of_notMem _ _ this])
    (fun x x' hx i hi => by
      have hi' : i.2 ∈ s := by simpa using hi
      have hb (a : Fin 2) : bmean s (fun l => x (a, l)) = bmean s (fun l => x' (a, l)) := by
        unfold bmean
        rw [Finset.sum_congr rfl fun l hl => hx (a, l) (by simpa using hl)]
      rw [hGe, hGe, mix_of_mem _ _ hi', mix_of_mem _ _ hi', hb, hb,
        hx (1 - i.1, i.2) (by simpa using hi')])
    (fun x => by
      rw [Finset.sum_product, Finset.sum_product, Fin.sum_univ_two, Fin.sum_univ_two]
      exact mix_sq s _ _)
  have hM : Measurable fun p : (ℕ → ℝ) × (ℕ → ℝ) => (mix s p.1 p.2, mix s p.2 p.1) :=
    (mix_measurable s).prodMk ((mix_measurable s).comp measurable_swap)
  rw [← two_law, Measure.map_map hM two_measurable]
  conv_rhs => rw [← h, Measure.map_map two_measurable hG]
  rfl

end OracleCount.MeshExcess
