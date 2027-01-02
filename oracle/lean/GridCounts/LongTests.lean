module
public import GridCounts.LongSplit
public import GridCounts.LongThree
public import GridCounts.LongGrid
import Mathlib.Tactic

/-! # Interior and crossing bins

For oracle/notes/ratio-one-general.md, §2. Test the midpoint of a bin
contained in the steep part. If the bin leaves that part, test three
different single cuts in the overlap. They need not be made together.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {a h w ε δ ζ A B u v d ρ M : ℝ} {F f q e : ℝ → ℝ}

def LongAccuracy (a h w ε : ℝ) (F f : ℝ → ℝ) : Prop :=
  ∀ l ∈ latticeSites a h, ∀ r ∈ latticeSites a h, 0 ≤ l → r ≤ 1 → w ≤ r-l →
    |chordSlope F l r - binMean f l r| ≤ ε

def LongTests (a h w ε u v : ℝ) (f e : ℝ → ℝ) : Prop :=
  ∀ t ∈ latticeSites a h, u+w ≤ t → t+w ≤ v → ∀ r : ℝ,
    |binMean e u t - binMean e t v| ≤ r → |binMean f u t - binMean f t v| ≤ 2*ε+2*r

theorem BestPath.long_tests {j i : ℕ} {x : ℕ → ℝ}
    (hx : BestPath (latticeSites a h) (histogramFee F q 0) x j)
    (hi : i < j) (hu : 0 ≤ x i) (hv : x (i+1) ≤ 1)
    (hf : ContinuousOn f (Icc 0 1)) (he : ContinuousOn (q-f) (Icc 0 1))
    (hw : 0 < w) (hnoise : LongAccuracy a h w ε F f) :
    LongTests a h w ε (x i) (x (i+1)) f (q-f) := by
  have hq : ContinuousOn q (Icc 0 1) := by simpa using he.add hf
  intro t ht hl hr r h
  have hut : x i < t := by linarith
  have htv : t < x (i+1) := by linarith
  have h₀ := hu.trans hut.le
  have h₁ := htv.le.trans hv
  have hleft := Icc_subset_Icc hu h₁
  have hright := Icc_subset_Icc h₀ hv
  rw [binMean_sub (hf.mono hleft) (hq.mono hleft) hut.le,
    binMean_sub (hf.mono hright) (hq.mono hright) htv.le,sub_sub_sub_comm] at h
  exact hx.long_split hi ht hut htv (hq.mono (Icc_subset_Icc hu hv))
    (hnoise _ (hx.mem _ hi.le) _ ht hu h₁ (by linarith))
    (hnoise _ ht _ (hx.mem _ hi) h₀ hv (by linarith)) h

theorem LongTests.inside (test : LongTests a h w (δ/16*w) u v f e)
    (hs : SteepOn A B δ f) (he : BoundedSlope ρ (1-ρ) ρ e)
    (hh : 0 < h) (hw : h ≤ w) (hδ : 0 < δ) (hρ : ρ ≤ δ/16)
    (ha : A ≤ u) (hb : v ≤ B) (hl : ρ ≤ u) (hr : v ≤ 1-ρ) :
    v-u < 4*w := by
  by_contra! hlen
  obtain ⟨t,ht,hut,htv⟩ := long_grid_middle (a := a) hh hw hlen
  have hu : u < t := by linarith
  have hv : t < v := by linarith
  have hc := test t ht hut htv _ (he.mean_contrast hl hu hv hr)
  have hgap := (hs.mean_gap ha hu hv hb).trans hc
  have h₁ := mul_le_mul_of_nonneg_right hρ (sub_pos.mpr (hu.trans hv)).le
  have h₂ := mul_le_mul_of_nonneg_left hlen hδ.le
  linarith only [hgap,h₁,h₂,mul_pos hδ (hh.trans_le hw)]

theorem LongTests.crossing (test : LongTests a h w ε u v f e)
    (hs : SteepOn A B δ f) (hf : ContinuousOn f (Icc 0 1))
    (he : BoundedSlope 0 1 M e) (hi : BoundedSlope ρ (1-ρ) ρ e)
    (hh : 0 < h) (hw : h ≤ w) (hd : w ≤ d) (hδ : 0 < δ)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2) (hu : 0 ≤ u) (hv : v ≤ 1)
    (hspan : 8*d ≤ min B v - max A u) :
    δ*d^2 ≤ 4*(2*ε+2*(4*M*ρ+2*ρ)) := by
  have hd' := (hh.trans_le hw).trans_le hd
  obtain ⟨x,hx,y,hy,z,hz,hux,hxy,hyz,hzv,hl,hr⟩ := long_grid_cuts (a := a) hh
    (hw.trans hd) (le_max_right _ _) (min_le_right _ _) hspan
  have ht (t) (ht : t ∈ latticeSites a h) (hl : u+d ≤ t) (hr : t+d ≤ v) :=
    test t ht (by linarith) (by linarith) _ (long_mean_error he hi hρ hρ' hu
      (by linarith) (by linarith) hv)
  exact hs.three_cuts (hf.mono (Icc_subset_Icc hu hv)) hδ hd' (by linarith)
    (by linarith : u < x) (by linarith : z < v)
    ((le_max_left _ _).trans hl) (hr.trans (min_le_left _ _)) hxy hyz
    (ht x hx hux (by linarith)) (ht y hy (by linarith) (by linarith)) (ht z hz (by linarith) hzv)

end OracleCount.GridCone
