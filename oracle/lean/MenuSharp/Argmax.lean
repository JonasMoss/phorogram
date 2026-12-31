module

public import MenuSharp.Two
public import PhiFinite.SumsNeg
import Mathlib.Tactic

/-! # A walk seen from its highest point

`depL j g i` and `depR j g i` are the depths below the point j, i steps to the left and to the right.
They are two independent walks from 0. The point j is highest among 0, …, n if both walks are
nonnegative. `top_split` is this fact for any function of the two walks, and `top_one`: exactly one
point is highest, almost surely. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

/-- The depth i steps to the left of j. -/
def depL (j : ℕ) (g : ℕ → ℝ) (i : ℕ) : ℝ := MeshExcess.psum g j - MeshExcess.psum g (j-i)

/-- The depth i steps to the right of j. -/
def depR (j : ℕ) (g : ℕ → ℝ) (i : ℕ) : ℝ := MeshExcess.psum g j - MeshExcess.psum g (j+i)

theorem depL_measurable (j : ℕ) : Measurable (depL j) :=
  measurable_pi_iff.2 fun i => (psum_measurable j).sub (psum_measurable (j-i))

theorem depR_measurable (j : ℕ) : Measurable (depR j) :=
  measurable_pi_iff.2 fun i => (psum_measurable j).sub (psum_measurable (j+i))

/-- The steps of the left walk. -/
def back (j : ℕ) (g : ℕ → ℝ) (l : ℕ) : ℝ := g (SharpCount.Mesh.refl j l)

theorem back_measurable (j : ℕ) : Measurable (back j) := by unfold back; fun_prop

theorem back_law (j : ℕ) : gaussLaw.map (back j) = gaussLaw :=
  SharpCount.Mesh.gaussLaw_comp (SharpCount.Mesh.refl_injective j)

theorem psum_back {j i : ℕ} (hi : i ≤ j) (g : ℕ → ℝ) :
    MeshExcess.psum (back j g) i = MeshExcess.psum g j - MeshExcess.psum g (j-i) := by
  induction i with
  | zero => simp [MeshExcess.psum]
  | succ i ih =>
    have h1 : MeshExcess.psum (back j g) (i+1) = MeshExcess.psum (back j g) i + back j g i :=
      Finset.sum_range_succ _ _
    have h2 : MeshExcess.psum g (j-i) = MeshExcess.psum g (j-(i+1)) + g (j-(i+1)) := by
      rw [show j-i = (j-(i+1))+1 by omega]; exact Finset.sum_range_succ _ _
    have h3 : back j g i = g (j-(i+1)) := by
      unfold back SharpCount.Mesh.refl
      rw [ite_eq_left (by omega)]; congr 1; omega
    rw [h1, ih (by omega), h3]; linarith

/-- **The two walks from the point j are independent.** -/
theorem top_split (j : ℕ) {F : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞}
    (hF : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => F q.1 q.2) (u1 : ∀ q, Upto' j fun p => F p q) :
    ∫⁻ g, F (depL j g) (depR j g) ∂gaussLaw =
      ∫⁻ z, ∫⁻ z', F (pos 0 z) (pos 0 z') ∂gaussLaw ∂gaussLaw := by
  have hm : Measurable fun g => F (depL j g) (depR j g) :=
    hF.comp ((depL_measurable j).prodMk (depR_measurable j))
  rw [glue_mean hm j]
  have e (g h : ℕ → ℝ) : F (depL j (PriceLimit.glue j (g, h))) (depR j (PriceLimit.glue j (g, h))) =
      F (pos 0 (back j g)) (pos 0 (fun l => -h l)) := by
    have h1 : depR j (PriceLimit.glue j (g, h)) = pos 0 (fun l => -h l) := by
      funext i
      rw [depR, glue_high, glue_low _ _ _ le_rfl, pos, psum_neg]; ring
    rw [h1]
    refine u1 _ _ _ fun i hi => ?_
    rw [depL, glue_low _ _ _ le_rfl, glue_low _ _ _ (Nat.sub_le j i), pos, psum_back hi]; ring
  simp only [e]
  have hp := pos_meas 0
  have e1 (g : ℕ → ℝ) : ∫⁻ h, F (pos 0 (back j g)) (pos 0 (fun l => -h l)) ∂gaussLaw =
      ∫⁻ z', F (pos 0 (back j g)) (pos 0 z') ∂gaussLaw := by
    have := lintegral_neg fun h => F (pos 0 (back j g)) (pos 0 h)
    exact this
  simp only [e1]
  have hG : Measurable fun g => ∫⁻ z', F (pos 0 g) (pos 0 z') ∂gaussLaw := by
    refine Measurable.lintegral_prod_right'
      (f := fun q : (ℕ → ℝ) × (ℕ → ℝ) => F (pos 0 q.1) (pos 0 q.2)) ?_
    have h2 : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => (pos 0 q.1, pos 0 q.2) :=
      (hp.comp measurable_fst).prodMk (hp.comp measurable_snd)
    exact hF.comp h2
  have h3 := lintegral_map (μ := gaussLaw) hG (back_measurable j)
  rw [back_law] at h3
  exact h3.symm

/-- The point j is highest among 0, …, n. -/
def Peak (n j : ℕ) (g : ℕ → ℝ) : Prop :=
  j ≤ n ∧ ∀ i ≤ n, MeshExcess.psum g i ≤ MeshExcess.psum g j

theorem peak_iff {n j : ℕ} (hj : j ≤ n) (g : ℕ → ℝ) :
    Peak n j g ↔ Abv j (depL j g) ∧ Abv (n-j) (depR j g) := by
  constructor
  · intro h
    exact ⟨fun i _ => sub_nonneg.2 (h.2 _ (by omega)), fun i _ => sub_nonneg.2 (h.2 _ (by omega))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hj, fun i hi => ?_⟩
    rcases le_total i j with h | h
    · have := h1 (j-i) (by omega)
      rw [depL, show j-(j-i) = i by omega] at this
      exact sub_nonneg.1 this
    · have := h2 (i-j) (by omega)
      rw [depR, show j+(i-j) = i by omega] at this
      exact sub_nonneg.1 this

theorem peak_measurable (n j : ℕ) : MeasurableSet {g : ℕ → ℝ | Peak n j g} := by
  have e : {g : ℕ → ℝ | Peak n j g} = {_g | j ≤ n} ∩
      {g | ∀ i ≤ n, MeshExcess.psum g i ≤ MeshExcess.psum g j} := rfl
  rw [e]
  refine MeasurableSet.inter (MeasurableSet.const _) ?_
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le (psum_measurable i) (psum_measurable j)

theorem peak_indicator {n j : ℕ} (hj : j ≤ n) (g : ℕ → ℝ) :
    {g : ℕ → ℝ | Peak n j g}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) g =
      ab j (depL j g) * ab (n-j) (depR j g) := by
  by_cases h : Peak n j g
  · obtain ⟨h1, h2⟩ := (peak_iff hj g).1 h
    rw [indicator_of_mem (show g ∈ {g | Peak n j g} from h), ab_of h1, ab_of h2]; simp
  · rw [indicator_of_notMem (show g ∉ {g | Peak n j g} from h)]
    by_cases h1 : Abv j (depL j g)
    · rw [ab_not (n := n-j) fun h2 => h ((peak_iff hj g).2 ⟨h1, h2⟩), mul_zero]
    · rw [ab_not h1, zero_mul]

/-- **The mean over the paths with the highest point j.** -/
theorem peak_mean {n j : ℕ} (hj : j ≤ n) {F : (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞}
    (hF : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => F q.1 q.2) (u1 : ∀ q, Upto' j fun p => F p q) :
    ∫⁻ g, {g : ℕ → ℝ | Peak n j g}.indicator 1 g * F (depL j g) (depR j g) ∂gaussLaw =
      two j (n-j) F := by
  have h := top_split j (F := fun p q => ab j p * (ab (n-j) q * F p q))
    (((ab_measurable j).comp measurable_fst).mul (((ab_measurable _).comp measurable_snd).mul hF))
    (fun q p p' h => by simp only [ab_upto j p p' h, u1 q p p' h])
  simp only [peak_indicator hj, mul_assoc]
  rw [h, two]
  refine lintegral_congr fun z => ?_
  refine lintegral_const_mul _ ?_
  have h1 : Measurable fun z' : ℕ → ℝ => (pos 0 z, pos 0 z') := measurable_const.prodMk (pos_meas 0)
  exact ((ab_measurable _).comp (pos_meas 0)).mul (hF.comp h1)

/-- Some point is highest. -/
theorem exists_peak (n : ℕ) (g : ℕ → ℝ) : ∃ j, Peak n j g := by
  obtain ⟨j, hj, h⟩ := Finset.exists_max_image (Finset.range (n+1)) (MeshExcess.psum g) ⟨0, by simp⟩
  exact ⟨j, by have := Finset.mem_range.1 hj; omega, fun i hi => h i (Finset.mem_range.2 (by omega))⟩

/-- Two sums are almost surely different. -/
theorem psum_ne {i j : ℕ} (h : i < j) :
    ∀ᵐ g ∂gaussLaw, MeshExcess.psum g i ≠ MeshExcess.psum g j := by
  have h1 : gaussLaw.map (fun g => ∑ l ∈ Finset.Ico i j, g l) =
      gaussianReal 0 (j-i : ℕ) := by
    have := (gaussLaw_sum (Finset.Ico i j)).map_eq
    rwa [Nat.card_Ico] at this
  have h2 : gaussLaw {g | ∑ l ∈ Finset.Ico i j, g l = 0} = 0 := by
    have h3 : gaussLaw.map (fun g => ∑ l ∈ Finset.Ico i j, g l) {0} = 0 := by
      have h0 : ((j-i : ℕ) : NNReal) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      have := nullSingletonClass_gaussianReal (μ := 0) h0
      rw [h1]; exact measure_singleton _
    rwa [Measure.map_apply (by fun_prop) (measurableSet_singleton _)] at h3
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with g hg h4
  apply hg
  rw [Finset.sum_Ico_eq_sub _ h.le]
  exact sub_eq_zero.2 h4.symm

/-- **Exactly one point is highest.** -/
theorem peak_one (n : ℕ) : ∀ᵐ g ∂gaussLaw,
    ∑ j ∈ Finset.range (n+1), {g : ℕ → ℝ | Peak n j g}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) g = 1 := by
  have h : ∀ᵐ g ∂gaussLaw, ∀ i j, i < j → MeshExcess.psum g i ≠ MeshExcess.psum g j := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    by_cases hij : i < j
    · filter_upwards [psum_ne hij] with g hg _ using hg
    · exact .of_forall fun g h => absurd h hij
  filter_upwards [h] with g hg
  obtain ⟨j, hj⟩ := exists_peak n g
  rw [Finset.sum_eq_single j]
  · rw [indicator_of_mem (show g ∈ {g | Peak n j g} from hj)]; rfl
  · intro i _ hij
    refine indicator_of_notMem (fun hi : Peak n i g => ?_) _
    have h1 := le_antisymm (hj.2 i hi.1) (hi.2 j hj.1)
    rcases lt_or_gt_of_ne hij with h2 | h2
    · exact hg _ _ h2 h1
    · exact hg _ _ h2 h1.symm
  · intro h; exact absurd (Finset.mem_range.2 (by have := hj.1; omega)) h

/-- The sum over the highest point. -/
theorem peak_sum (n : ℕ) {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) : ∫⁻ g, F g ∂gaussLaw =
    ∑ j ∈ Finset.range (n+1), ∫⁻ g, {g : ℕ → ℝ | Peak n j g}.indicator 1 g * F g ∂gaussLaw := by
  have hm (j : ℕ) : Measurable fun g =>
      {g : ℕ → ℝ | Peak n j g}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) g * F g :=
    (measurable_one.indicator (peak_measurable n j)).mul hF
  rw [← lintegral_finsetSum _ fun j _ => hm j]
  refine lintegral_congr_ae ?_
  filter_upwards [peak_one n] with g hg
  rw [← Finset.sum_mul, hg, one_mul]

/-- The chances of the places of the highest point. -/
theorem peak_prob {n j : ℕ} (hj : j ≤ n) : gaussLaw {g : ℕ → ℝ | Peak n j g} = up j * up (n-j) := by
  have h := peak_mean hj (F := fun _ _ => 1) measurable_const (fun _ _ _ _ => rfl)
  simp only [mul_one] at h
  rw [lintegral_indicator_one (peak_measurable n j)] at h
  rw [h, two_eq _ _ _ measurable_const, cmean2]
  simp only [cmean_const, mul_one]

theorem peak_total (n : ℕ) : ∑ j ∈ Finset.range (n+1), up j * up (n-j) = 1 := by
  have h := peak_sum n (F := fun _ => 1) measurable_const
  simp only [mul_one, lintegral_indicator_one (peak_measurable n _)] at h
  rw [lintegral_one, measure_univ] at h
  rw [h]
  exact Finset.sum_congr rfl fun j hj => (peak_prob (by have := Finset.mem_range.1 hj; omega)).symm

end OracleCount.MenuSharp
