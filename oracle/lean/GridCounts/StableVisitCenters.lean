module
public import GridCounts.StableVisitReadyMove
public import GridCounts.StableVisitExchange
public import GridCounts.StableVisitConjugate
import Mathlib.Tactic

/-! # Aligning an exchange with the two optimal paths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
All centers use heights relative to the start of the window.
The pair of chords may be different at each time. Disjointness
ensures the exchange is active at every requested site.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {k P r i j m : ℕ} {p : Path × Path} {b D u K J H κ s a e : ℝ}
  {x y : ℕ → ℝ} {W : ℝ → ℝ}

def visitCenter (b : ℝ) (P r : ℕ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j i : ℕ) (s a : ℝ) : Prop :=
  ∃ l h, visitSpan b P r i x j l h ∧ s ∈ Icc (x l) (x h) ∧
    splitChord W s (x l) (x h) = a + W 0

theorem visitCenter.hit (hc : visitCenter b P r W x j i s a)
    (ha : |W s - W 0 - a| ≤ 2*D^2) : visitCandidate b P r W D x j i s := by
  obtain ⟨l,h,hs,ht,he⟩ := hc
  exact ⟨l,h,hs,ht,by rw [he,show W s - (a + W 0) = W s - W 0 - a by ring]; exact ha⟩

theorem visitReady.gap (hr : visitReady u b P r W D K J H κ x j y m i)
    (hx : visitCenter b P r W x j i s a) (hy : visitCenter b P r W y m i s e) :
    2*(2*D^2) < |e-a| ∧ |e-a| ≤ κ*√u := by
  obtain ⟨l,h,hs,ht,he⟩ := hx
  obtain ⟨l',h',hs',ht',he'⟩ := hy
  constructor
  · by_contra! hle
    refine Set.disjoint_left.mp (hr.1.2 hs hs')
      (show (s,(a+e)/2 + W 0) ∈ visitTube W D (x l) (x h) from ?_) ?_
    · refine ⟨ht,?_⟩
      change |(a+e)/2 + W 0 - splitChord W s (x l) (x h)| ≤ _
      rw [he,abs_le]
      constructor <;> linarith only [abs_le.mp hle]
    · refine ⟨ht',?_⟩
      change |(a+e)/2 + W 0 - splitChord W s (y l') (y h')| ≤ _
      rw [he',abs_le]
      constructor <;> linarith only [abs_le.mp hle]
  rw [show e - a = (e + W 0) - (a + W 0) by ring]
  refine hr.2.2 hs hs' (s:=s) ⟨ht,?_⟩ ⟨ht',?_⟩
  · change |a + W 0 - splitChord W s (x l) (x h)| ≤ _
    rw [he,sub_self,abs_zero]
    positivity
  change |e + W 0 - splitChord W s (y l') (y h')| ≤ _
  rw [he',sub_self,abs_zero]
  positivity

def visitAligned (u b : ℝ) (P r : ℕ) (W : ℝ → ℝ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m i : ℕ)
    (S : Set (Fin k)) (A B : Fin k → ℝ) : Prop :=
  ∀ n ∈ S,
    let s := u*(n.val+1:ℕ)
    visitCenter b P r W x j i s (A n) ∧ visitCenter b P r W y m i s (B n)

def visitAlignedMany (u b : ℝ) (P r : ℕ) (W : ℝ → ℝ)
    (x : ℕ → ℝ) (j : ℕ) (y : ℕ → ℝ) (m : ℕ) (L : Finset ℕ)
    (S : Set (Fin k)) (A B : Fin k → ℝ) : Prop :=
  ∀ n ∈ S,
    let s := u*(n.val+1:ℕ)
    ∃ i ∈ L, visitCenter b P r W x j i s (A n) ∧ visitCenter b P r W y m i s (B n)

theorem visitAligned.many {S : Set (Fin k)} {A B : Fin k → ℝ}
    (h : visitAligned u b P r W x j y m i S A B) :
    visitAlignedMany u b P r W x j y m {i} S A B :=
  fun n hn => ⟨i,mem_singleton_self i,h n hn⟩

theorem visit_many_exchange {L : Finset ℕ} {C : ℝ} {S : Set (Fin k)} {A B : (Fin k → ℝ) → Fin k → ℝ}
    (hr : ∀ i ∈ L, visitReady u b P r (linePath p) D K C H κ x j y m i)
    (hL : (L.card:ℝ)*C ≤ J)
    (hu : 0 < u) (hκ : 0 < κ) (hH : 0 < H)
    (ha : let w := visitHeights (lineSteps k 0 u p)
          visitAlignedMany u b P r (linePath p) x j y m L S (A w) (B w)) :
    let v := lineSteps k 0 u p
    normalDensity 0 (fun _ => u.toNNReal) v ≤
      exp (4*J*κ*(H+κ)) * normalDensity 0 (fun _ => u.toNNReal)
        (visitLift (visitExchange S (2*D^2) A B) v) := by
  let v := lineSteps k 0 u p
  let w := visitHeights v
  let F := visitExchange S (2*D^2) A B
  refine visit_many_move (k:=k) hr hL hu hκ hH (visitDelta F v) (by rw [visitDelta]) ?_ ?_
  · rintro (_|n) hn
    · rw [visitDelta]
    rw [visitDelta,dite_eq_right (by omega)]
  intro n hn s
  have hδ : visitDelta F v (n.val+1) = F w n - w n := by
    rw [visitDelta,dite_eq_left n.isLt]
  rw [hδ] at hn ⊢
  have hS : n ∈ S := by
    by_contra h
    simp [F,visitExchange,h] at hn
  obtain ⟨i,hi,hx,hy⟩ := ha n hS
  obtain ⟨hg,hg'⟩ := (hr i hi).gap hx hy
  have hf : F w n = visitSwap (2*D^2) (A w n) (B w n) (w n) :=
    ite_eq_left ⟨hS,hg⟩
  rw [hf] at hn ⊢
  refine ⟨⟨i,hi,?_⟩,(visitSwap_abs _ _ _ _).trans hg'⟩
  have he : w n = linePath p s - linePath p 0 := visitHeights_steps k u p n
  by_cases h : |w n - A w n| ≤ 2*D^2
  · exact .inl (hx.hit (he ▸ h))
  by_cases h' : |w n - B w n| ≤ 2*D^2
  · exact .inr (hy.hit (he ▸ h'))
  simp [visitSwap,h,h'] at hn

theorem visitReady.exchange {S : Set (Fin k)} {A B : (Fin k → ℝ) → Fin k → ℝ}
    (hr : visitReady u b P r (linePath p) D K J H κ x j y m i)
    (hu : 0 < u) (hκ : 0 < κ) (hH : 0 < H)
    (ha : let w := visitHeights (lineSteps k 0 u p)
          visitAligned u b P r (linePath p) x j y m i S (A w) (B w)) :
    let v := lineSteps k 0 u p
    normalDensity 0 (fun _ => u.toNNReal) v ≤
      exp (4*J*κ*(H+κ)) * normalDensity 0 (fun _ => u.toNNReal)
        (visitLift (visitExchange S (2*D^2) A B) v) := by
  exact visit_many_exchange (L:={i}) (fun l hl => (mem_singleton.mp hl).symm ▸ hr)
    (by simp) hu hκ hH ha.many

end OracleCount.GridCone
