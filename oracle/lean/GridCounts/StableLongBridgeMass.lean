module
public import GridCounts.StableBridgeClip
public import GridCounts.StableSlideWideRun
import Mathlib.Tactic

/-! # Spatially localized clipped durations

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Measure the first D units of each bin with any nondecreasing 1-Lipschitz
primitive. The unmatched total is controlled by pairing only bins longer
than the clipping threshold, with no need to identify the shorter ones.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def longBridgeMass (f : ℝ → ℝ) (D : ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ range j, (f (min (x i+D) (x (i+1))) - f (x i))

variable {S : Set ℝ} {l r b d D t : ℝ} {x y : ℕ → ℝ} {j m : ℕ} {f : ℝ → ℝ}

theorem longBridgeMass_id (ht : 0 < t) (hD : 0 < D) (x : ℕ → ℝ) (j : ℕ) :
    longBridgeMass id D x j = D * bridgeClip t (D*t^2) x j := by
  unfold longBridgeMass bridgeClip
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [id_eq]
  rw [mul_min_of_nonneg _ _ hD.le,mul_one,show D*((x (i+1)-x i)*t^2/(D*t^2)) =
    x (i+1)-x i by field_simp]
  rw [← min_sub_sub_right,add_sub_cancel_left]

private theorem Route.longBridgeMass_compl (hx : Route S l r x j)
    (hf : Monotone f) (D : ℝ) :
    longBridgeMass f D x j + (∑ i ∈ range j, max 0 (f (x (i+1))-f (x i+D))) = f r - f l := by
  unfold longBridgeMass
  rw [← sum_add_distrib]
  calc
    _ = ∑ i ∈ range j, (f (x (i+1)) - f (x i)) := by
      refine sum_congr rfl fun i _ => ?_
      rcases le_total (x i+D) (x (i+1)) with h|h
      · rw [min_eq_left h,max_eq_right (sub_nonneg.mpr (hf h))]
        ring
      rw [min_eq_right h,max_eq_left (sub_nonpos.mpr (hf h)),add_zero]
    _ = _ := by simpa [hx.left,hx.right] using sum_range_sub (fun n => f (x n)) j

theorem Route.longBridgeMass_diff (hx : Route S l r x j) (hy : Route S l r y m)
    (hb : 0 < b) (hd : 4*b ≤ d) (hD : d ≤ D)
    (hm : ∀ i < j, d ≤ x (i+1)-x i →
      ∃ v < m, |y v-x i| ≤ b ∧ |y (v+1)-x (i+1)| ≤ b)
    (hf : Monotone f) (hLip : ∀ a c : ℝ, |f a-f c| ≤ |a-c|) :
    longBridgeMass f D y m - longBridgeMass f D x j ≤ (wideStarts d 1 x j).card*(2*b) := by
  let A := longBins x j d
  let g (z : ℕ → ℝ) (i : ℕ) := max 0 (f (z (i+1)) - f (z i+D))
  have h₀ (i) (hi : i ∈ A) : i < j ∧ d < x (i+1) - x i :=
    ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  choose! v hv hv₁ hv₂ using fun i hi => hm i (h₀ i hi).1 (h₀ i hi).2.le
  have hi : Set.InjOn v A := by
    have hn (i) (hi : i ∈ A) (k) (hk : k ∈ A) (he : v i = v k) : ¬i < k := by
      intro hik
      have hle := hx.mono.monotoneOn (show i+1 ≤ j from (h₀ i hi).1) (h₀ k hk).1.le hik
      have h₁ := (abs_le.mp (hv₁ i hi)).2
      rw [he] at h₁
      linarith only [h₁,(abs_le.mp (hv₁ k hk)).1,hle,(h₀ i hi).2,hd,hb]
    exact fun i hi k hk he => le_antisymm (le_of_not_gt (hn k hk i hi he.symm))
      (le_of_not_gt (hn i hi k hk he))
  have hsum : (∑ i ∈ A, (g x i - 2*b)) ≤ ∑ i ∈ range m, g y i := by
    refine sum_le_sum_of_injOn v hi ?_ ?_ (fun _ _ _ => le_max_left _ _)
    · intro v' hv'
      obtain ⟨i,h,rfl⟩ := mem_image.mp hv'
      exact mem_range.mpr (hv i h)
    intro i h
    unfold g
    refine sub_le_iff_le_add.mpr (max_le (add_nonneg (le_max_left _ _) (by positivity)) ?_)
    have h₁ := (abs_le.mp ((hLip (y (v i)+D) (x i+D)).trans
      (show |y (v i)+D-(x i+D)| ≤ b by rw [add_sub_add_right_eq_sub]; exact hv₁ i h))).2
    have h₂ := (abs_le.mp ((hLip _ _).trans (hv₂ i h))).1
    linarith only [h₁,h₂,le_max_right 0 (f (y (v i+1)) - f (y (v i)+D))]
  have hsum' : ∑ i ∈ A, g x i = ∑ i ∈ range j, g x i := by
    refine sum_subset (filter_subset _ _) fun i h hi => ?_
    have he : x (i+1)-x i ≤ d := le_of_not_gt fun hlt => hi (mem_filter.mpr ⟨h,hlt⟩)
    exact max_eq_left (sub_nonpos.mpr (hf (by linarith)))
  rw [sum_sub_distrib,hsum',sum_const,nsmul_eq_mul] at hsum
  have ha : A ⊆ wideStarts d 1 x j := by
    intro i hi
    have h := h₀ i hi
    exact mem_filter.mpr ⟨mem_range.mpr h.1,i,i+1,by omega,by omega,by omega,h.1,by omega,h.2⟩
  have hc : (A.card:ℝ) ≤ (wideStarts d 1 x j).card := by exact_mod_cast card_le_card ha
  unfold g at hsum
  linarith only [hsum,hx.longBridgeMass_compl hf D,hy.longBridgeMass_compl hf D,
    mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*b)]

end OracleCount.GridCone
