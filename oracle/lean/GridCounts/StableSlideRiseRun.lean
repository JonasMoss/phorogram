module
public import GridCounts.StableSlideRise
public import GridCounts.StableSlideNearby
import Mathlib.Tactic

/-! # Rises in bin width between returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A long bin forces a rise in one of the preceding N steps. For a qualifying rise between returns, either the incoming bin is tiny or the optimum has a knot nearby. Large turns in the latter case give an exact match.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


def riseAt (W : ℝ → ℝ) (F T b ρ H s : ℝ) (M : ℕ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m a : ℕ) : Prop :=
  F ≤ y (a+2)-y (a+1) ∧ y (a+1)-y a + 3*F/4 ≤ y (a+2)-y (a+1) ∧
  (b ≤ y (a+1)-y a →
    ∀ u v c d, returnPair W H s x j y m u v c d → c ≤ a → a+2 ≤ d → d-c ≤ M →
      UsesSite x j (y (a+1)) ∨
      (|edgeTurn W (y a) (y (a+1)) (y (a+2))| < T ∧
        ∃ n ≤ j, x n ∈ Set.Ioo (y (a+1)-b) (y (a+1)+ρ)))

def riseControl (W : ℝ → ℝ) (D F T b ρ H s : ℝ) (P N M : ℕ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ) : Prop :=
  ∃ k : ℕ, i+1+N ≤ k ∧ k < i+1+N+P ∧ D < y (k+1)-y k ∧
    ∃ a : ℕ, k-N ≤ a ∧ a < k ∧ riseAt W F T b ρ H s M x j y m a

def riseFailures (W : ℝ → ℝ) (D F T b ρ H s : ℝ) (P N M : ℕ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) :=
  (range m).filter fun i => i+1+N+P ≤ m ∧ ¬ riseControl W D F T b ρ H s P N M x j y m i

variable {S : Set ℝ} {r D F T b b' ρ H s Z C : ℝ} {W : ℝ → ℝ}
  {x y : ℕ → ℝ} {j m P M N Q i : ℕ}

theorem riseControl_of_good (hx : Route S 0 r x j) (hb : BestPath S (fee W id 0) x j)
    (hy : Route S 0 r y m) (hs : 0 < s) (hD : 0 < D) (hF : 0 < F)
    (hb' : b' ≤ b) (hbF : b ≤ F) (hN : 0 < N) (hP : N ≤ P)
    (hQ : N+P ≤ Q) (hM : M ≤ Q) (hFN : F*(N+1:ℝ) ≤ D/2)
    (hZ : Z ≤ N*D/2) (hC : Z + 4*H/s ≤ C*F)
    (hi : i+1+N+P ≤ m)
    (hn : i ∉ longExceptions D P (returnAlt W T b' H s M x j y m) y m)
    (hn' : i+N ∉ longExceptions D P (returnAlt W T b' H s M x j y m) y m)
    (hw : i ∉ wideStarts Z Q y m)
    (hv : ∀ a : ℕ, i ≤ a → a ≤ i+N+P → a ∉ isolatedAlt W F b ρ C H s M x j y m) :
    riseControl W D F T b ρ H s P N M x j y m i := by
  have hex : ∃ k : ℕ, i+1+N ≤ k ∧ k < i+1+N+P ∧ D < y (k+1)-y k := by
    by_contra! h
    exact hn' (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,
      fun k hl hr => h k (by omega) (by omega)⟩))
  obtain ⟨k,hk,hk',hlong⟩ := hex
  have hz : y (k+1)-y (k-N) ≤ Z := by
    by_contra! h
    exact hw (mem_filter.mpr ⟨mem_range.mpr (by omega),k-N,k+1,by omega,by omega,
      by omega,by omega,by omega,h⟩)
  obtain ⟨a,ha,ha',h₁,h₂⟩ :=
    hy.width_rise hD hF hN hFN hZ (by omega) (by omega) hlong hz
  refine ⟨k,hk,hk',hlong,a,ha,ha',h₁,h₂,?_⟩
  intro h₃ u v c d hp hc hd hm
  by_cases h : UsesSite x j (y (a+1))
  · exact Or.inl h
  refine Or.inr ⟨?_,?_⟩
  · by_contra! ht
    have hret : a ∈ returnAlt W T b' H s M x j y m := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,h⟩,
        ⟨hb'.trans h₃,hb'.trans (hbF.trans h₁),ht⟩,u,v,c,d,hp,hc,hd,hm⟩
    rcases le_or_gt a (i+P) with hle|hlt
    · exact hn (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),a-i,
        by omega,by rwa [show i+(a-i) = a by omega]⟩))
    exact hn' (mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),a-(i+N),
      by omega,by rwa [show i+N+(a-(i+N)) = a by omega]⟩))
  · by_contra! hgap
    have hspan : y d-y c ≤ Z := by
      by_contra! h
      exact hw (mem_filter.mpr ⟨mem_range.mpr (by omega),c,d,hp.2.2.1,by omega,by omega,
        hp.2.2.2.1,hm.trans hM,h⟩)
    have hends := (hp.width_le hs hx hb hy).trans ((add_le_add_left hspan _).trans hC)
    exact hv a (by omega) (by omega) (mem_filter.mpr
      ⟨mem_range.mpr (by omega),by omega,h₃,h₂,h₁,hgap,u,v,c,d,hp,hc,hd,hm,hends⟩)

theorem riseFailures_count (hx : Route S 0 r x j) (hb : BestPath S (fee W id 0) x j)
    (hy : Route S 0 r y m) (hs : 0 < s) (hD : 0 < D) (hF : 0 < F)
    (hb' : b' ≤ b) (hbF : b ≤ F) (hN : 0 < N) (hP : N ≤ P)
    (hQ : N+P ≤ Q) (hM : M ≤ Q) (hFN : F*(N+1:ℝ) ≤ D/2)
    (hZ : Z ≤ N*D/2) (hC : Z + 4*H/s ≤ C*F)
    :
    let U := longExceptions D P (returnAlt W T b' H s M x j y m) y m
    let V := isolatedAlt W F b ρ C H s M x j y m
    (riseFailures W D F T b ρ H s P N M x j y m).card ≤
      2*U.card + (wideStarts Z Q y m).card + (N+P+1)*V.card := by
  intro U V
  let A (l : ℕ) := V.image fun a => a-l
  have h : riseFailures W D F T b ρ H s P N M x j y m ⊆
      U ∪ U.image (fun a => a-N) ∪ wideStarts Z Q y m ∪ (range (N+P+1)).biUnion A := by
    intro i hi
    obtain ⟨_,hi,hn⟩ := mem_filter.mp hi
    by_contra hc
    simp only [mem_union,not_or] at hc
    apply hn
    refine riseControl_of_good hx hb hy hs hD hF hb' hbF hN hP hQ hM hFN hZ hC hi
      hc.1.1.1 (fun h => hc.1.1.2 (mem_image.mpr ⟨i+N,h,Nat.add_sub_cancel _ _⟩))
      hc.1.2 ?_
    intro a ha ha' h
    exact hc.2 (mem_biUnion.mpr ⟨a-i,mem_range.mpr (by omega),mem_image.mpr ⟨a,h,by omega⟩⟩)
  refine (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
  · refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  · exact card_biUnion_le.trans ((sum_le_sum (fun l (_ : l ∈ range (N+P+1)) =>
      show (A l).card ≤ V.card from card_image_le)).trans (by simp))

end OracleCount.GridCone
