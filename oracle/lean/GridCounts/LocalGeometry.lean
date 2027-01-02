module
public import H1Counts.Density
import Mathlib.Tactic

/-! # Geometry and mass of two separated windows

For oracle/notes/ratio-one-general.md, §4, Lemma 4. Small windows
around separated centers do not meet the intervals supplying smooth
scores. Each cutoff is one on its own interval and zero both on the
other interval and on the other window.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {f χ ψ : ℝ → ℝ} {A B : Set ℝ} {x y ζ R T b D : ℝ}

theorem densLaw_le_volume (hu : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ D) :
    densLaw f ≤ ENNReal.ofReal D • volume := by
  have h : densLaw f ≤ (volume.restrict (Ioc (0:ℝ) 1)).withDensity
      (fun _ => ENNReal.ofReal D) := by
    refine withDensity_mono ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ENNReal.ofReal_le_ofReal (hu t (Ioc_subset_Icc_self ht))
  rw [withDensity_const] at h
  refine h.trans (Measure.le_iff.mpr fun s _ => ?_)
  rw [smul_apply,smul_eq_mul,smul_apply,smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_le_self s) _

theorem local_window_mass {P : Measure ℝ} {r : ℝ} (hd : 0 ≤ D)
    (hp : P ≤ ENNReal.ofReal D • volume) (hr : 0 ≤ r) (hA : ∀ t ∈ A, |x-t| ≤ r) :
    P.real A ≤ 2*D*r := by
  have hs : A ⊆ Icc (x-r) (x+r) := by
    intro t ht
    obtain ⟨hl,hu⟩ := abs_le.mp (hA t ht)
    exact ⟨by linarith,by linarith⟩
  have h := (measure_mono (μ := P) hs).trans (hp _)
  rw [smul_apply,smul_eq_mul,Real.volume_Icc] at h
  refine (ENNReal.toReal_mono (by finiteness) h).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hd,ENNReal.toReal_ofReal (by linarith)]
  ring

private theorem local_interval {r : ℝ}
    (hx : x ∈ Icc (ζ/2) (1-ζ/2)) (hxy : ζ/2 ≤ |x-y|) (hb : 0 < b) (hbζ : b < ζ/4)
    (hrb : r < b/4) (hA : ∀ t ∈ A, |x-t| ≤ r) (hB : ∀ t ∈ B, |y-t| ≤ r)
    (hx1 : ∀ t, |x-t| ≤ ζ/8 → χ t = 1) (hy0 : ∀ t, ζ/4 ≤ |y-t| → ψ t = 0) :
    Disjoint A B ∧ Icc (x+b/4) (x+b/2) ⊆ Icc (0:ℝ) 1 ∩ (A ∪ B)ᶜ ∧
    (∀ t ∈ A, ψ t = 0) ∧
    (∀ t ∈ Icc (x+b/4) (x+b/2), χ t = 1) ∧ (∀ t ∈ Icc (x+b/4) (x+b/2), ψ t = 0) := by
  have far (t : ℝ) (h : |x-t| ≤ b/2) : ζ/4 ≤ |y-t| := by
    have h' := abs_sub_le x t y
    rw [abs_sub_comm t y] at h'
    linarith
  have hA' (t : ℝ) (ht : t ∈ A) : ζ/4 ≤ |y-t| := far t ((hA t ht).trans (by linarith))
  have near (t : ℝ) (ht : t ∈ Icc (x+b/4) (x+b/2)) : |x-t| ≤ b/2 :=
    abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨disjoint_left.mpr ?_,?_,fun t ht => hy0 t (hA' t ht),
    fun t ht => hx1 t ((near t ht).trans (by linarith)),fun t ht => hy0 t (far t (near t ht))⟩
  · intro t ha hb'
    linarith [hA' t ha,hB t hb']
  · intro t ht
    refine ⟨⟨by linarith [hx.1,ht.1],by linarith [hx.2,ht.2]⟩,?_⟩
    rintro (ha|hb')
    · linarith [(abs_le.mp (hA t ha)).1,ht.1]
    · linarith [far t (near t ht),hB t hb']

theorem local_geometry (hd : 0 ≤ D) (hu : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ D)
    (hx : x ∈ Icc (ζ/2) (1-ζ/2)) (hy : y ∈ Icc (ζ/2) (1-ζ/2)) (hxy : ζ/2 ≤ |x-y|)
    (hb : 0 < b) (hbζ : b < ζ/4) (hr : 0 ≤ R/T) (hrb : R/T < b/4)
    (hA : ∀ t ∈ A, |x-t| ≤ R/T) (hB : ∀ t ∈ B, |y-t| ≤ R/T)
    (hx1 : ∀ t, |x-t| ≤ ζ/8 → χ t = 1) (hx0 : ∀ t, ζ/4 ≤ |x-t| → χ t = 0)
    (hy1 : ∀ t, |y-t| ≤ ζ/8 → ψ t = 1) (hy0 : ∀ t, ζ/4 ≤ |y-t| → ψ t = 0) :
    Disjoint A B ∧ (densLaw f).real (A ∪ B) ≤ 4*D*R/T ∧ densLaw f ≤ ENNReal.ofReal D • volume ∧
    Icc (x+b/4) (x+b/2) ⊆ Icc (0:ℝ) 1 ∩ (A ∪ B)ᶜ ∧
    Icc (y+b/4) (y+b/2) ⊆ Icc (0:ℝ) 1 ∩ (A ∪ B)ᶜ ∧
    (∀ t ∈ B, χ t = 0) ∧ (∀ t ∈ A, ψ t = 0) ∧
    (∀ t ∈ Icc (x+b/4) (x+b/2), χ t = 1) ∧ (∀ t ∈ Icc (x+b/4) (x+b/2), ψ t = 0) ∧
    (∀ t ∈ Icc (y+b/4) (y+b/2), ψ t = 1) ∧ (∀ t ∈ Icc (y+b/4) (y+b/2), χ t = 0) := by
  have hp := densLaw_le_volume hu
  obtain ⟨hdj,hs,h0,h1,h2⟩ := local_interval hx hxy hb hbζ hrb hA hB hx1 hy0
  obtain ⟨_,hs',h0',h1',h2'⟩ :=
    local_interval hy (by rwa [abs_sub_comm]) hb hbζ hrb hB hA hy1 hx0
  rw [union_comm] at hs'
  refine ⟨hdj,?_,hp,hs,hs',h0',h0,h1,h2,h1',h2'⟩
  exact (measureReal_union_le A B).trans ((add_le_add (local_window_mass hd hp hr hA)
    (local_window_mass hd hp hr hB)).trans_eq (by ring))

end OracleCount.GridCone
