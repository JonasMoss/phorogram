module
public import Penalised.EdgeNoiseWindow
import Mathlib.Tactic

/-! Fine empirical fluctuations charged only to the mass in the specified
subinterval. Each bin starts in a distinct grid cell, and summing over the
three-cell windows counts each unit of mass at most three times. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Penalised

private theorem overlap {A B : ℝ} {P : ℕ → ℝ} (h : ∀ i, A ≤ P i ∧ P i ≤ B) (N : ℕ) :
    (∑ i ∈ Finset.range N, (P (i+3) - P i)) ≤ 3*(B-A) := by
  let T := fun i => P i + P (i+1) + P (i+2)
  have he (i : ℕ) : P (i+3) - P i = T (i+1) - T i := by unfold T; ring
  simp_rw [he]
  rw [Finset.sum_range_sub]
  unfold T
  linarith [(h 0).1,(h (0+1)).1,(h (0+2)).1,(h N).2,(h (N+1)).2,(h (N+2)).2]

private def slot (w : ℝ) (e : ℝ × ℝ) := ⌊e.1 / w⌋₊

private theorem slot_bounds {w : ℝ} (hw : 0 < w) {e : ℝ × ℝ} (he : 0 ≤ e.1) :
    (slot w e : ℝ) * w ≤ e.1 ∧ e.1 < ((slot w e : ℝ) + 1) * w :=
  ⟨(le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg he hw.le)),
    (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)⟩

private theorem slot_inj {w : ℝ} (hw : 0 < w) {B : Bins} (hB : Valid w B) :
    Set.InjOn (slot w) B := by
  intro e he d hd h
  obtain ⟨he₁, he₂⟩ := slot_bounds hw (hB.1.proper e he).1
  obtain ⟨hd₁, hd₂⟩ := slot_bounds hw (hB.1.proper d hd).1
  rw [h] at he₁ he₂
  rcases hB.1.sep e he d hd with h' | h' | h'
  · exact h'
  · linarith [hB.2 e he]
  · linarith [hB.2 d hd]

theorem edge_noise : ∃ K : ℝ, 0 < K ∧ ∀ {f : ℝ → ℝ} {a b w : ℝ} {n : ℕ},
    H1Density f → 0 ≤ a → a < b → b ≤ 1 → 0 < w → 0 < n →
    ∃ Y : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Y X) ∧ Integrable Y (iidLaw (densLaw f) n) ∧
      (∫ X, Y X ∂iidLaw (densLaw f) n) ≤ K * (∫ t in a..b, f t) / (n*w) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ C : Bins, Valid w C →
        (∀ e ∈ C, e.2-e.1 ≤ 2*w) →
        (∑ e ∈ children C (a,b), massErr (ext f) X e.1 e.2 ^ 2 / (e.2-e.1)) ≤ Y X := by
  obtain ⟨K,hK,h⟩ := edge_window
  refine ⟨3*K,by positivity,?_⟩
  intro f a b w n hf ha hab hb hw hn
  let u := fun i : ℕ => min b (max a (i*w))
  have hu (i) : a ≤ u i ∧ u i ≤ b :=
    ⟨le_min hab.le (le_max_left _ _),min_le_left _ _⟩
  have hmon (i) : u i ≤ u (i+3) := by
    unfold u
    gcongr
    omega
  choose Y hy hi hm hv using fun i => h (n := n) hf
    (ha.trans (hu i).1) (hmon i) ((hu (i+3)).2.trans hb) hn
  let N := ⌊1/w⌋₊+1
  let T := Finset.range N
  refine ⟨fun X => (∑ i ∈ T, Y i X)/w,
    fun X => div_nonneg (Finset.sum_nonneg fun i _ => hy i X) hw.le,
    (integrable_finsetSum T (fun i _ => hi i)).div_const _,?_,?_⟩
  · have hs := overlap (P := fun i => prim (ext f) (u i))
      (fun i => ⟨hf.dens.mono (hu i).1,hf.dens.mono (hu i).2⟩) N
    have he : prim (ext f) b - prim (ext f) a = ∫ t in a..b, f t := by
      rw [prim_sub hf.dens.cont]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab.le] at ht
      exact ext_eq (Icc_subset_Icc ha hb ht)
    rw [integral_div,integral_finsetSum T (fun i _ => hi i),← he]
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => hm i)) hw.le).trans ?_
    rw [← Finset.sum_div,← Finset.mul_sum]
    exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs hK.le) (Nat.cast_nonneg n)) hw.le).trans_eq (by ring)
  filter_upwards [ae_all_iff.mpr hv] with X hX C hc hfine
  have hsub : children C (a,b) ⊆ C := Finset.filter_subset _ _
  have hT : (children C (a,b)).image (slot w) ⊆ T := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨-, h₁, h₂⟩ := hc.1.proper e (hsub he)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (h₁.le.trans h₂) hw.le)))
  rw [Finset.sum_div]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hT
    (fun i _ _ => div_nonneg (hy i X) hw.le))
  rw [Finset.sum_image (fun _ he _ hd => slot_inj hw hc (hsub he) (hsub hd))]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨h₀,h₁,h₂⟩ := hc.1.proper e (hsub he)
  obtain ⟨hl,hr⟩ := slot_bounds hw h₀
  have he' : a ≤ e.1 ∧ e.2 ≤ b := (Finset.mem_filter.mp he).2
  have hl' : u (slot w e) ≤ e.1 := min_le_of_right_le (max_le he'.1 hl)
  have hr' : e.2 ≤ u (slot w e + 3) := by
    apply le_min he'.2
    apply le_max_of_le_right
    push_cast
    linarith [hfine e (hsub he)]
  exact (div_le_div_of_nonneg_left (sq_nonneg _) hw (hc.2 _ (hsub he))).trans
    (div_le_div_of_nonneg_right (hX _ _ _ hl' h₁.le hr') hw.le)

end OracleCount.Penalised
