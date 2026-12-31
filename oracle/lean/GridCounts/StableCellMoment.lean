module
public import GridCounts.StableCellVisit
import GridCounts.StableStripWeight
import GridCounts.StableSideSum
import Mathlib.Tactic

/-! # Exponential moments of visits to the starting height of a cell

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Expand the weight by the first visit in each nonempty subset. After
any observed prefix, summing the conditional visit bounds over the
remaining sites costs at most 4 H √n / √D.
-/

open Real MeasureTheory ProbabilityTheory Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {a b D H r : ℝ} {n : ℕ} {E : Set (Path × Path)}

private theorem cell_hit_sum (hD : 0 < D) (hH : 0 < H) (I : Finset ℝ)
    (hsep : ∀ z ∈ I, ∀ v ∈ I, z < v → D ≤ v-z)
    (hI : ∀ z ∈ I, D ≤ z-b ∧ z-b ≤ n*D) :
    ∑ z ∈ I, 2*H/√(z-b) ≤ 4*H*√n/√D := by
  have hs := side_inv hD (fun z => z-b) I hI (by
    intro z hz v hv hne hle
    have hlt : z < v := lt_of_le_of_ne (by linarith only [hle]) hne
    linarith only [hsep z hz v hv hlt])
  have he (z : ℝ) : 2*H/√(z-b) = 2*H/D*(D/√(z-b)) := by
    rw [← mul_div_assoc,div_mul_cancel₀ _ hD.ne']
  simp_rw [he]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*H/D)).trans_eq ?_
  rw [sqrt_mul' _ hD.le]
  field_simp
  rw [sq_sqrt hD.le]
  ring

private def cellWeight (a H r : ℝ) (I : Finset ℝ) (E : Set (Path × Path)) :=
  E.indicator fun p => (1+r)^(I.filter fun z => p ∈ cellHit a H z).card

private theorem cellWeight_sum (a H r : ℝ) (I : Finset ℝ) (E : Set (Path × Path))
    (p : Path × Path) :
    cellWeight a H r I E p = E.indicator (fun _ => (1:ℝ)) p +
      r*∑ z ∈ I, cellWeight a H r (I.filter fun v => z < v) (E ∩ cellHit a H z) p := by
  by_cases he : p ∈ E
  · unfold cellWeight
    rw [Set.indicator_of_mem he,Set.indicator_of_mem he,strip_weights]
    congr 2
    rw [sum_filter]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : p ∈ cellHit a H z
    · rw [ite_eq_left hz,Set.indicator_of_mem (show p ∈ E ∩ cellHit a H z from ⟨he,hz⟩),
        filter_filter,filter_filter]
      simp only [and_comm]
    rw [ite_eq_right hz,Set.indicator_of_notMem (show p ∉ E ∩ cellHit a H z from fun h => hz h.2)]
  simp [cellWeight,Set.indicator,he]

private theorem cellKnown.moment (hD : 0 < D) (hH : 0 < H) (hr : 0 ≤ r)
    (hsmall : r*(8*H*√n) ≤ √D) (I : Finset ℝ) (he : cellKnown a b E) (hab : a ≤ b)
    (hsep : ∀ z ∈ I, ∀ v ∈ I, z < v → D ≤ v-z)
    (hI : ∀ z ∈ I, D ≤ z-b ∧ z-b ≤ n*D) :
    Integrable (cellWeight a H r I E) lineLaw ∧
      (∫ p, cellWeight a H r I E p ∂lineLaw) ≤ 2*lineLaw.real E := by
  induction I using Finset.strongInductionOn generalizing b E with
  | _ I ih =>
    let J := fun z => I.filter fun v => z < v
    let F := fun z => E ∩ cellHit a H z
    let f := fun z => cellWeight a H r (J z) (F z)
    have h₁ (z) (hz : z ∈ I) : b < z := sub_pos.mp (hD.trans_le (hI z hz).1)
    have h₂ (z) (hz : z ∈ I) :
        Integrable (f z) lineLaw ∧ (∫ p, f z p ∂lineLaw) ≤ 2*lineLaw.real (F z) := by
      have hj : J z ⊂ I := ⟨filter_subset _ _,fun h => (mem_filter.mp (h hz)).2.false⟩
      refine ih (J z) hj (he.hit hab (h₁ z hz)) (hab.trans (h₁ z hz).le)
        (fun v hv w hw => hsep v (mem_filter.mp hv).1 w (mem_filter.mp hw).1) ?_
      intro v hv
      obtain ⟨hv,hzv⟩ := mem_filter.mp hv
      exact ⟨hsep z hz v hv hzv,(sub_le_sub_left (h₁ z hz).le _).trans (hI v hv).2⟩
    have hi := integrable_finsetSum I (fun z hz => (h₂ z hz).1)
    have hi' : Integrable (E.indicator (fun _ => (1:ℝ))) lineLaw :=
      (integrable_const _).indicator he.measurableSet
    have hsplit : cellWeight a H r I E =
        fun p => E.indicator (fun _ => (1:ℝ)) p + r*∑ z ∈ I, f z p :=
      funext (cellWeight_sum a H r I E)
    rw [hsplit]
    refine ⟨hi'.add (hi.const_mul _),?_⟩
    rw [integral_add hi' (hi.const_mul _),integral_indicator_const _ he.measurableSet,
      smul_eq_mul,mul_one,integral_const_mul,integral_finsetSum _ (fun z hz => (h₂ z hz).1)]
    have hm : (∑ z ∈ I, ∫ p, f z p ∂lineLaw) ≤ 2*lineLaw.real E*(4*H*√n/√D) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (cell_hit_sum hD hH I hsep hI)
        (by positivity : 0 ≤ 2*lineLaw.real E))
      rw [mul_sum]
      refine sum_le_sum fun z hz => (h₂ z hz).2.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (he.bound hab (h₁ z hz) hH.le) (by norm_num)
    have hs : r*(8*H*√n/√D) ≤ 1 := by
      rw [← mul_div_assoc,div_le_one (sqrt_pos.mpr hD)]
      exact hsmall
    simp only [div_eq_mul_inv] at hm hs
    linarith only [mul_le_mul_of_nonneg_left hm hr,
      mul_le_mul_of_nonneg_right hs (measureReal_nonneg (μ:=lineLaw) (s:=E))]

theorem cellVisits_moment {D H r : ℝ} {n : ℕ} (hD : 0 < D) (hH : 0 < H) (hr : 0 ≤ r)
    (hsmall : r*(8*H*√n) ≤ √D) (a : ℝ) (I : Finset ℕ) (hI : ∀ j ∈ I, 0 < j ∧ j ≤ n) :
    Integrable (fun p => (1+r)^(cellVisits a D H (linePath p) I)) lineLaw ∧
      (∫ p, (1+r)^(cellVisits a D H (linePath p) I) ∂lineLaw) ≤ 2 := by
  let f := fun j : ℕ => a+j*D
  have hf : StrictMono f := fun i j hij =>
    add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hD) _
  have he : cellKnown a a Set.univ := ⟨Set.univ,MeasurableSet.univ,rfl⟩
  have h := cellKnown.moment hD hH hr hsmall (I.image f) he le_rfl (by
    intro z hz v hv hlt
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    have hij : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from hf.lt_iff_lt.mp hlt)
    unfold f
    linarith only [mul_le_mul_of_nonneg_right hij hD.le]) (by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    obtain ⟨hl,hu⟩ := hI j hj
    unfold f
    rw [add_sub_cancel_left]
    exact ⟨le_mul_of_one_le_left hD.le (by exact_mod_cast hl),
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hD.le⟩)
  simp only [cellWeight,Set.indicator_univ,filter_image,card_image_of_injective _ hf.injective,
    measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] at h
  exact h

end OracleCount.GridCone
