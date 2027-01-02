module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-! # Bounding the overlap of endpoint slides

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Count the possible slope labels first. Within each label the initial
sites lie in a short interval and are separated by the mesh. Integrating
this count bounds the total mass of the slides.
-/

open Finset MeasureTheory
open scoped Classical
namespace OracleCount.GridCone

public theorem slide_mass {ι κ Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (I : Finset ι) (J : Finset κ) (E : ι → κ → Set Ω) (F : Set Ω) (K : ℕ)
    (hE : ∀ i ∈ I, ∀ j ∈ J, MeasurableSet (E i j)) (hF : MeasurableSet F)
    (hsub : ∀ i ∈ I, ∀ j ∈ J, E i j ⊆ F)
    (hcount : ∀ y, ((I ×ˢ J).filter fun v => y ∈ E v.1 v.2).card ≤ K) :
    (∑ i ∈ I, ∑ j ∈ J, μ.real (E i j)) ≤ K * μ.real F := by
  let f (v : ι × κ) := (E v.1 v.2).indicator (fun _ => (1:ℝ))
  have hm (v) (hv : v ∈ I ×ˢ J) := hE v.1 (mem_product.mp hv).1 v.2 (mem_product.mp hv).2
  have hi (v) (hv : v ∈ I ×ˢ J) : Integrable (f v) μ :=
    (integrable_const _).indicator (hm v hv)
  have hp (y : Ω) : ∑ v ∈ I ×ˢ J, f v y ≤ F.indicator (fun _ => (K:ℝ)) y := by
    by_cases hy : y ∈ F
    · rw [Set.indicator_of_mem hy]
      simp only [f,Set.indicator,sum_boole]
      exact_mod_cast hcount y
    rw [Set.indicator_of_notMem hy]
    refine le_of_eq (sum_eq_zero fun v hv => Set.indicator_of_notMem ?_ _)
    exact fun h => hy (hsub v.1 (mem_product.mp hv).1 v.2 (mem_product.mp hv).2 h)
  have h := integral_mono (integrable_finsetSum _ hi) ((integrable_const _).indicator hF) hp
  rw [integral_finsetSum _ hi,integral_indicator_const _ hF,smul_eq_mul,mul_comm] at h
  rw [← sum_product I J (fun v => μ.real (E v.1 v.2))]
  exact (sum_congr rfl fun v hv => (integral_indicator_one (μ := μ) (hm v hv)).symm).trans_le h

private theorem slide_fiber (A : Finset ℝ) {u γ D : ℝ} (hu : 0 < u) (hγ : 0 ≤ γ)
    (hD : 0 < D) (hsep : ∀ x ∈ A, ∀ y ∈ A, x < y → u ≤ y-x)
    (hwidth : ∀ x ∈ A, ∀ y ∈ A, x < y → D^2*(y-x) ≤ 32*γ) :
    A.card ≤ ⌊32*γ/(D^2*u)⌋₊+1 := by
  rcases A.eq_empty_or_nonempty with rfl|hne
  · simp
  let a := A.min' hne
  have ha : a ∈ A := A.min'_mem hne
  have hlo (x) (hx : x ∈ A) : a ≤ x := A.min'_le x hx
  let f (x : ℝ) := ⌊(x-a)/u⌋₊
  have hf : StrictMonoOn f (A : Set ℝ) := by
    intro x hx y hy hxy
    have h₁ := (le_div_iff₀ hu).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr (hlo x hx)) hu.le))
    have h₂ := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one ((y-a)/u))
    apply (Nat.cast_lt (α := ℝ)).mp
    apply lt_of_mul_lt_mul_right _ hu.le
    unfold f
    linarith only [h₁,h₂,hsep x hx y hy hxy]
  rw [← card_range (⌊32*γ/(D^2*u)⌋₊+1)]
  refine card_le_card_of_injOn f (fun x hx => mem_range.mpr
    (Nat.lt_succ_of_le (Nat.floor_mono ?_))) hf.injOn
  rw [← div_div,div_le_div_iff_of_pos_right hu,le_div_iff₀' (by positivity)]
  rcases (hlo x hx).eq_or_lt with rfl|hlt
  · rw [sub_self,mul_zero]
    positivity
  exact hwidth a ha x hx hlt

public theorem slide_card (I : Finset ℝ) (J : Finset ℤ) (G : ℝ → ℤ → Prop) {u γ D : ℝ}
    (hu : 0 < u) (hγ : 0 ≤ γ) (hD : 0 < D) (hsep : ∀ x ∈ I, ∀ y ∈ I, x < y → u ≤ y-x)
    (hJ : ∀ x ∈ I, ∀ i ∈ J, G x i → ∀ y ∈ I, ∀ j ∈ J, G y j → |(i:ℝ)-j| ≤ 802)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ∀ i ∈ J, G x i → G y i → x < y → D^2*(y-x) ≤ 32*γ) :
    ((I ×ˢ J).filter fun v => G v.1 v.2).card ≤ 803*(⌊32*γ/(D^2*u)⌋₊+1) := by
  let U := (I ×ˢ J).filter fun v => G v.1 v.2
  let L := U.image Prod.snd
  have hL (i) (hi : i ∈ L) : i ∈ J ∧ ∃ x ∈ I, G x i := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    obtain ⟨hv,hg⟩ := mem_filter.mp hv
    exact ⟨(mem_product.mp hv).2,v.1,(mem_product.mp hv).1,hg⟩
  have hn : L.card ≤ 803 := by
    rcases L.eq_empty_or_nonempty with h|h
    · simp [h]
    let i := L.min' h
    obtain ⟨hi,x,hx,hxi⟩ := hL i (L.min'_mem h)
    have hsub : L ⊆ Icc i (i+802) := by
      intro j hj
      obtain ⟨hj',y,hy,hyj⟩ := hL j hj
      have hle := (abs_le.mp (hJ y hy j hj' hyj x hx i hi hxi)).2
      refine mem_Icc.mpr ⟨L.min'_le j hj,?_⟩
      exact_mod_cast (show (j:ℝ) ≤ i+802 by linarith only [hle])
    exact (card_le_card hsub).trans (by rw [Int.card_Icc]; omega)
  rw [mul_comm 803]
  refine le_trans (card_le_mul_card_image (f := Prod.snd) U _ ?_) (Nat.mul_le_mul_left _ hn)
  intro i hi
  have hc := slide_fiber (I.filter fun x => G x i) hu hγ hD
    (fun x hx y hy => hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    (fun x hx y hy => hI x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 i (hL i hi).1
      (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) hc
  · intro v hv
    obtain ⟨hv,he⟩ := mem_filter.mp hv
    obtain ⟨hv,hg⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨(mem_product.mp hv).1,he ▸ hg⟩
  exact fun v hv w hw he => Prod.ext he ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)

end OracleCount.GridCone
