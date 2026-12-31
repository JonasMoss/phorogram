module
public import GridCounts.MixChain
public import GridCounts.MixPartition
public import GridCounts.MixScale
import Mathlib.Tactic

/-! # A deterministic cover for every C¹ density

For oracle/notes/ratio-one-general.md, §§2–3, Corollary 3.
The number N of pieces depends only on f and δ. The common width
can be chosen before the grid offset. Neither the construction
nor the bound on the gap charge uses the observations.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {f : ℝ → ℝ} {δ ζ R : ℝ} {N : ℕ}

structure GuardedCover.Tiled {n k m p : ℕ} {T G a : ℝ}
    (v : GuardedCover n k m p T G a δ ζ R f) (N : ℕ) (d : ℝ) : Prop where
  width : ∀ i, (v.W i).U - (v.W i).L = d
  buffer : ∀ i, T*((v.W i).B-(v.W i).A) = 2*log (n:ℝ)^2
  gaps : m = 2*N
  short : ∀ i, v.U i-v.L i ≤ 3*ζ
  charge : (∑ i, (1 + T*(v.U i-v.L i))) ≤ (N:ℝ)*(2+6*ζ*T)

theorem CoverBlock.tiled {n : ℕ} {T G a d : ℝ} (v : CoverBlock n T G a δ ζ R d 0 1 f)
    (hR : 0 < R) (ht : 0 < T) (hm : v.m = 2*N) : (v.finish hR).Tiled N d :=
  ⟨fun i => (v.window i).2.2.2.1,fun i => (v.window i).2.2.2.2,hm,
    fun i => (v.short i).2.2.2,v.charge hR ht hm⟩

theorem mixed_cover {n : ℕ} {T G d : ℝ} (z : ℕ → ℝ) (hN : 0 < N)
    (h0 : z 0 = 0) (h1 : z N = 1)
    (hc : ∀ i < N, 0 ≤ z i ∧ z i ≤ z (i+1) ∧ z (i+1) ≤ 1 ∧
      (BoundedSlope (z i) (z (i+1)) (2*δ) f ∨ SteepOn (z i) (z (i+1)) δ f))
    (hz : 0 < ζ) (hR : 0 < R) (ht : 0 < T) (hg : 1/G ≤ ζ)
    (hd : d ≤ ζ) (hflat : flatLength δ ≤ ζ*T)
    (hw : ∀ a l r, 0 ≤ l → r ≤ 1 → SteepOn l r δ f →
      Nonempty (SteepTiling n T G a δ ζ R d l r f)) (a : ℝ) :
    ∃ k m p, ∃ v : GuardedCover n k m p T G a δ ζ R f, v.Tiled N d := by
  have hpiece (i) (hi : i < N) :
      ∃ v : CoverBlock n T G a δ ζ R d (z i) (z (i+1)) f, v.m = 2 := by
    obtain ⟨hl,hlr,hr,hf|hs⟩ := hc i hi
    · obtain ⟨v,hv,_⟩ := CoverBlock.of_flat (n := n) (G := G) (a := a) (R := R) (d := d)
        hl hr hlr hz ht hflat hf
      exact ⟨v,hv⟩
    · obtain ⟨w⟩ := hw a _ _ hl hr hs
      obtain ⟨v,hv,_⟩ := CoverBlock.of_steep hl hr hlr hz hg hd w
      exact ⟨v,hv⟩
  have hchain := CoverBlock.chain z hN (fun i hi => (hc i hi).2.1) hpiece
  rw [h0,h1] at hchain
  obtain ⟨v,hm⟩ := hchain
  exact ⟨_,_,_,v.finish hR,v.tiled hR ht hm⟩

theorem sample_mixed_cover {T G : ℕ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (h : SampleRegime T G) (hd : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ {ζ R : ℝ}, 0 < ζ → 0 < R →
      ∀ᶠ n in atTop, ∃ d : ℝ, 2*R/T n ≤ d ∧ d ≤ 2*R/T n+1/G n ∧
        ∀ a, ∃ k m p, ∃ v : GuardedCover n k m p (T n) (G n) a δ ζ R f, v.Tiled N d := by
  obtain ⟨N,hN,hc⟩ := mixed_subdivision hf hd
  have hpos : 0 < (N:ℝ) := by exact_mod_cast hN
  refine ⟨N,hN,?_⟩
  intro ζ R hz hR
  filter_upwards [sample_steep_tiles hf h hd hz hR,h.root,h.long_width hz,
    h.margin hz (flatLength δ)] with n hw ht hg hm
  obtain ⟨d,hl,hu,hd',hw'⟩ := hw
  refine ⟨d,hl,hu,mixed_cover (fun i => (i:ℝ)/N) hN (by simp) (div_self hpos.ne')
    ?_ hz hR ht (hg.2.1.trans hg.2.2.1) hd' hm hw'⟩
  intro i hi
  simp only [Nat.cast_add,Nat.cast_one]
  exact ⟨by positivity,div_le_div_of_nonneg_right (by linarith) hpos.le,
    (div_le_one hpos).mpr (by exact_mod_cast (show i+1 ≤ N from hi)),hc i hi⟩

end OracleCount.GridCone
