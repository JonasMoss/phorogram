module
public import GridCounts.StableTollIntervals
import Mathlib.Tactic

/-! # Projecting nearby sites onto the chosen intervals

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A reference knot close to a rival start in the interval can be
clamped to its two endpoints. Pay the clipping loss only once.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y : ℕ → ℝ} {j m a b c d : ℕ} {ι : Type} {I : Finset ι} {f g : ι → ℕ}

def tollIndices (I : Finset ι) (f g : ι → ℕ) (x y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun n => ∃ i ∈ I, x (f i) ≤ y n ∧ y n ≤ x (g i)

theorem tollFamily.project (h : tollFamily I f g j) (hx : Route S l r x j)
    {n k : ℕ} {B : ℝ} (hn : n ∈ tollIndices I f g x y m) (hk : k ≤ j)
    (hb : |y n - x k| ≤ B) :
    ∃ z ∈ (I.biUnion fun i => Finset.Icc (f i) (g i)).image x, |y n-z| ≤ B := by
  obtain ⟨_,i,hi,hl,hr⟩ := mem_filter.mp hn
  obtain ⟨hfg,hg⟩ := h.1 i hi
  have hm (a) (ha : f i ≤ a) (ha' : a ≤ g i) :
      x a ∈ (I.biUnion fun i => Finset.Icc (f i) (g i)).image x :=
    mem_image_of_mem _ (mem_biUnion.mpr ⟨i,hi,mem_Icc.mpr ⟨ha,ha'⟩⟩)
  rcases le_total k (f i) with h₁|h₁
  · refine ⟨_,hm _ le_rfl hfg.le,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    exact (sub_le_sub_left (hx.mono.monotoneOn hk (hfg.le.trans hg) h₁) _).trans
      ((le_abs_self _).trans hb)
  rcases le_total k (g i) with h₂|h₂
  · exact ⟨_,hm _ h₁ h₂,hb⟩
  refine ⟨_,hm _ hfg.le le_rfl,?_⟩
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hr)]
  rw [abs_sub_comm] at hb
  exact (sub_le_sub (hx.mono.monotoneOn hg hk h₂) le_rfl).trans ((le_abs_self _).trans hb)

theorem tollFamily.pack_sum {u B t D : ℝ}
    (h : tollFamily I f g j)
    (hx : Route (latticeSites 0 u) 0 r x j)
    (ox : BestPath (latticeSites 0 u) (fee W id 0) x j)
    (hy : Route (latticeSites 0 u) 0 r y m) (hB : 0 < B) (hD : 0 < D) (ht : 0 < t) :
    ((tollIndices I f g x y m).card:ℝ) ≤
      (farVisitKnots u r (B/t^2) W y m).card + ((m:ℝ)-bridgeClip t D y m) +
        (1+6*B/D)*(2*∑ i ∈ I, (↑(g i-f i) + 1 : ℝ)) := by
  let J := tollIndices I f g x y m
  let F := farVisitKnots u r (B/t^2) W y m
  let U := (I.biUnion fun i => Finset.Icc (f i) (g i)).image x
  have hU : (U.card:ℝ) ≤ ∑ i ∈ I, (↑(g i-f i) + 1 : ℝ) := by
    have ha : U.card ≤ ∑ i ∈ I, (g i-f i + 1) := by
      refine (card_image_le.trans card_biUnion_le).trans ?_
      refine sum_le_sum fun i hi => ?_
      rw [Nat.card_Icc]
      have h₁ := (h.1 i hi).1
      omega
    exact_mod_cast ha
  have hsub : J ⊆ range m := filter_subset _ _
  have he (n) (hn : n ∈ J \ F) : ∃ z ∈ U, |y n-z| ≤ 3*(B/t^2) := by
    obtain ⟨hn,hf⟩ := mem_sdiff.mp hn
    by_contra hh
    exact hf (mem_filter.mpr ⟨hsub hn,x,j,hx,ox,fun k hk =>
      lt_of_not_ge fun hb => hh (h.project hx hn hk hb)⟩)
  have hp := hy.visit_near_pack (by positivity : 0 < 3*(B/t^2)) hD t
    (sdiff_subset.trans hsub) he
  rw [show 2*(3*(B/t^2))*t^2 = 6*B by field_simp; ring] at hp
  have hsize : (J.card:ℝ) ≤ ((J \ F).card:ℝ) + F.card := by
    exact_mod_cast (card_le_card_sdiff_add_card (s:=J) (t:=F))
  change (J.card:ℝ) ≤ (F.card:ℝ) + _ + _
  linarith only [hp,hsize,mul_le_mul_of_nonneg_left hU (show 0 ≤ 1+6*B/D by positivity)]

theorem tollFamily.pack {u B t D : ℝ} {K : ℕ}
    (h : tollFamily I f g j) (hK : ∀ i ∈ I, g i ≤ f i + K)
    (hx : Route (latticeSites 0 u) 0 r x j)
    (ox : BestPath (latticeSites 0 u) (fee W id 0) x j)
    (hy : Route (latticeSites 0 u) 0 r y m) (hB : 0 < B) (hD : 0 < D) (ht : 0 < t) :
    ((tollIndices I f g x y m).card:ℝ) ≤
      (farVisitKnots u r (B/t^2) W y m).card + ((m:ℝ)-bridgeClip t D y m) +
        (1+6*B/D)*(2*((I.card:ℝ)*(K+1))) := by
  refine (h.pack_sum hx ox hy hB hD ht).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  gcongr with i hi
  exact Nat.cast_le.mpr (Nat.sub_le_iff_le_add'.mpr (hK i hi))

end OracleCount.GridCone
