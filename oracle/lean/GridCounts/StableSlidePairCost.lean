module
public import GridCounts.StableSlidePair
public import GridCounts.StableSlideRoute
public import GridCounts.StableSlideDir
import Mathlib.Tactic

/-! # Comparing two sites after a common displacement

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The short chord can have any slope. Moving both ends together leaves its cost unchanged, and we apply the one-step estimate to the two outer bins.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S T : Set ℝ} {l r γ η D a b p q y z s h Y Z : ℝ} {W : ℝ → ℝ}

theorem pairValue_diag (S : Set ℝ) (l r : ℝ) (W : ℝ → ℝ) (a b p y : ℝ) :
    pairValue S l r W a b p p y y = slideValue S l r W a b p y := by
  simp [pairValue,slideValue,slideFee]

theorem FreeSlide.pair (he : FreeSlide S l r D γ W p y a b s) :
    PairSlide S l r D γ W p p y y a b s :=
  ⟨he.left,he.right,he.before,le_rfl,he.gap,he.long,he.slope,by rw [pairValue_diag]; exact he.cost⟩

theorem PairSlide.exclude {i : ℤ} (he : PairSlide S l r D γ W p q y z a b s)
    (hs : s ∈ slideBand D i) (hD : 0 < D) (hh : 0 < h) (hh' : h ≤ D/4)
    (hγ : 16*(γ+η) < D^2*h)
    (hy : Y = y+h*slideDir D i) (hz : Z = z+h*slideDir D i) :
    ¬ pairFloor S l r η W (p+h) (q+h) Y Z := by
  intro hF
  have hf := hF a he.left b he.right (by linarith only [he.before,hh])
    (by linarith only [he.long,hD,hh'])
  have herr : |h*slideDir D i-h*s| ≤ D*h/8 := by
    rw [← mul_sub,abs_mul,abs_of_pos hh,show D*h/8 = h*(D/8) by ring]
    exact mul_le_mul_of_nonneg_left hs hh.le
  have hm := slide_cost_of_error_gap (X:=y-W a) (s:=s) (e:=h*slideDir D i-h*s) (sub_pos.mpr he.before)
    he.long hD he.gap hh hh' herr
  rw [show p-a+h = p+h-a by ring,
    show y-W a+h*s+(h*slideDir D i-h*s) = Y-W a by rw [hy]; ring,
    show (b-q-h)*s-(h*slideDir D i-h*s) = W b-Z by rw [hz]; linarith only [he.slope],
    show b-q-h = b-(q+h) by ring,← he.slope] at hm
  have hc := he.cost
  unfold pairValue at hc hf
  rw [add_sub_add_right_eq_sub,show Z-Y = z-y by rw [hz,hy]; ring] at hf
  linarith only [hc,hf,hm,hγ]

theorem turnNear.pair_floor {y : ℕ → ℝ} {m : ℕ}
    (hf : (T ∩ Icc l r).Finite) (hsub : S ⊆ T)
    (hy : turnNear T l r γ W y m) (hys : Route S l r y m)
    (hp : p ∈ T ∩ Icc l r) (hq : q ∈ T ∩ Icc l r) (hpq : p ≤ q) :
    pairFloor S l r γ W p q (W p) (W q) := by
  rcases hpq.eq_or_lt with rfl|hlt
  · intro a ha b hb hap hpb
    rw [pairValue_diag]
    exact hy.slide_floor hf hsub hys hp a ha b hb hap hpb
  intro a ha b hb hap hqb
  let F := fee W id 0
  have hl : l ∈ S := hys.left ▸ hys.mem 0 (Nat.zero_le m)
  have hr : r ∈ S := hys.right ▸ hys.mem m le_rfl
  have ha' : a ∈ T ∩ Icc l r := ⟨hsub ha.1,ha.2⟩
  have hb' : b ∈ T ∩ Icc l r := ⟨hsub hb.1,hb.2⟩
  have hs := hf.subset (inter_subset_inter_left _ hsub)
  have hm : segmentValue S l r F ≤ segmentValue T l r F + γ :=
    ((hys.minimum (P := fun _ _ => True) trivial hs F).2
      (mem_routeCosts.mpr ⟨y,m,hys,trivial,rfl⟩)).trans hy.2
  have h₀ := slide_segment_subset
    (hf.subset (inter_subset_inter_right _ (Icc_subset_Icc le_rfl ha.2.2)))
    hsub hl ha.1 ha.2.1 F
  have h₁ := slide_segment_subset
    (hf.subset (inter_subset_inter_right _ (Icc_subset_Icc hb.2.1 le_rfl)))
    hsub hb.1 hr hb.2.2 F
  have h₂ := edgeExcess_nonneg hf (hsub hl) ha' hp hap F
  have h₃ := edgeExcess_nonneg hf (hsub hl) hp hq hlt F
  have h₅ := edgeExcess_nonneg hf (hsub hl) hq hb' hqb F
  have h₄ := segmentValue_triangle hf (hsub hl) (hsub hr) hb' F
  unfold edgeExcess at h₂ h₃ h₅
  simp only [pairValue,← fee_slide W hap,← fee_slide W hlt,← fee_slide W hqb]
  linarith only [hm,h₀,h₁,h₂,h₃,h₄,h₅]

end OracleCount.GridCone
