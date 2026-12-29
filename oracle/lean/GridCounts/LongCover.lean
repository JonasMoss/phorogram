module
public import GridCounts.LongWindow
public import GridCounts.FlatCover
import Mathlib.Tactic

/-! # Deterministic data for the pilot and oracle comparison

For oracle/notes/ratio-one-general.md, §2 and §3, Corollary 3.
A cover consists of windows, short gaps and flat intervals. Near
the endpoints only the global derivative bound is used. The flat
intervals are inside the region of accurate pilot slopes.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

structure GuardedCover (n k m p : ℕ) (T G a δ ζ R : ℝ) (f : ℝ → ℝ) where
  W : Fin k → SampleWindow n T G a δ R f
  L : Fin m → ℝ
  U : Fin m → ℝ
  A : Fin p → ℝ
  B : Fin p → ℝ
  radius : 0 < R
  ordered : ∀ i j, i < j → (W i).U ≤ (W j).L
  guard : ∀ i, (W i).Guarded ζ
  short : ∀ i, 0 ≤ L i ∧ L i ≤ U i ∧ U i ≤ 1
  separated : ∀ i j, i < j → B i ≤ A j
  flat : ∀ i, ζ ≤ A i ∧ B i ≤ 1-ζ ∧ flatLength δ ≤ T*(B i-A i) ∧ BoundedSlope (A i) (B i) (2*δ) f
  cover : Icc 0 1 \ (⋃ i, Icc (W i).L (W i).U) ⊆ (⋃ i, Icc (L i) (U i)) ∪ (⋃ i, Icc (A i) (B i))

variable {n k m p : ℕ} {T G a δ ζ R M ρ D u v : ℝ} {f q : ℝ → ℝ}

theorem BoundedSlope.weaken {E : ℝ} (h : BoundedSlope u v D f) (he : D ≤ E) :
    BoundedSlope u v E f :=
  ⟨h.nonneg.trans he,h.cont,h.diff,fun _ ht => (h.bound _ ht).trans he⟩

theorem LongPilot.global_slope (h : LongPilot f q M ρ) (hf : BoundedSlope 0 1 D f) :
    BoundedSlope 0 1 (D+M) q := by
  have he := h.globalBound
  have hq : DifferentiableOn ℝ q (Ioo 0 1) := by simpa using he.diff.add hf.diff
  refine ⟨add_nonneg hf.nonneg he.nonneg,by simpa using he.cont.add hf.cont,hq,?_⟩
  intro t ht
  have hder := he.bound t ht
  rw [deriv_sub (hq.differentiableAt (isOpen_Ioo.mem_nhds ht))
    (hf.diff.differentiableAt (isOpen_Ioo.mem_nhds ht))] at hder
  linarith only [hder,hf.bound t ht,abs_sub_abs_le_abs_sub (deriv q t) (deriv f t)]

namespace GuardedCover

variable (v : GuardedCover n k m p T G a δ ζ R f)

theorem density_flat (hd : 0 < δ) (hz : 0 < ζ) (i : Fin p) :
    0 ≤ v.A i ∧ v.B i ≤ 1 ∧ flatLength δ ≤ T*(v.B i-v.A i) ∧
    BoundedSlope (v.A i) (v.B i) (3*δ) f := by
  obtain ⟨hl,hr,hw,hs⟩ := v.flat i
  exact ⟨hz.le.trans hl,by linarith,hw,hs.weaken (by linarith)⟩

theorem pilot_flat (h : LongPilot f q M ρ) (hz : ρ ≤ ζ) (hd : ρ ≤ δ) (i : Fin p) :
    BoundedSlope (v.A i) (v.B i) (3*δ) q := by
  obtain ⟨hl,hr,_,hs⟩ := v.flat i
  exact (h.slope hs (hz.trans hl) (by linarith)).weaken (by linarith)

def cost (K C F : ℝ) :=
  (K/(2*R) + F*δ^((8:ℝ)/15))*(T*(G/T)^((1:ℝ)/5)) +
    (∑ i, (1 + T*(v.U i-v.L i)))*(C*(G/T)^((1:ℝ)/5))

def bracket (z : Fin n → ℝ) (q : ℝ → ℝ) (count : ℕ) (err : ℝ) : Prop :=
  (∑ i, (↑(sInf ((v.W i).counts z q 0)) : ℝ)) - err ≤ count ∧
    (count : ℝ) ≤ (∑ i, (↑(sSup ((v.W i).counts z q 0)) : ℝ)) + err

end GuardedCover
end OracleCount.GridCone
