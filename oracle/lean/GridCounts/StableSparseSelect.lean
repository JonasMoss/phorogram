module
public import GridCounts.StableSparseEdges
public import GridCounts.StableSparseTurn
public import GridCounts.StableSlideWideRun
import GridCounts.StableCrossExchange
import Mathlib.Tactic

/-! # Edges near the start of a long bin

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Keep the extreme knots within half a window of each long start. Every
omitted knot in that window is an interior contact on a retained edge
of at most the window length. The first edge cannot contain such a knot.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def sparseSel (D l : ℝ) (E : Finset (ℝ × ℝ)) :=
  E.filter fun e => ∃ f ∈ E, D < f.2-f.1 ∧ (|e.1-f.1| ≤ l/2 ∨ |e.2-f.1| ≤ l/2)

variable {S : Set ℝ} {x y : ℕ → ℝ} {j m : ℕ} {W : ℝ → ℝ} {u r l v w z : ℝ}

private theorem sparse_chord (hv : v < z) (hw : z < w) (hl : w-v ≤ l)
    (ht : |edgeTurn W v z w| ≤ w-v) : |W z - splitChord W z v w| ≤ l^2 := by
  have h₁ := sub_pos.mpr hv
  have h₂ := sub_pos.mpr hw
  have h₃ := sub_pos.mpr (hv.trans hw)
  rw [edgeTurn_chord W hv hw,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < (z-v)*(w-z)/(w-v))]
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  rw [div_mul_cancel₀ _ h₃.ne',sq]
  exact mul_le_mul (by linarith only [hl,hw]) (by linarith only [hl,hv]) h₂.le (h₃.le.trans hl)

private theorem sparse_cover (hx : Route (latticeSites 0 u) 0 r x j)
    (hb : BestPath (latticeSites 0 u) (fee W id 0) x j) (hu : 0 < u)
    (hy : Route (latticeSites 0 u) 0 r y m) (hxy : ∀ i ≤ m, y i ∈ x '' Set.Iic j)
    (h₁ : UsesSite y m (x (min 1 j))) (hz : UsesSite x j z)
    (hv : UsesSite y m v) (hw : UsesSite y m w)
    (hvz : v ≤ z) (hzw : z ≤ w) (hl : w-v ≤ l) :
    z ∈ rimPool hu l (l^2) W (routeEdges y m) ∨ UsesSite y m z := by
  refine or_iff_not_imp_right.mpr fun hno => ?_
  obtain ⟨n,hn,rfl⟩ := hz
  have hn' : n < j := hn.eq_or_lt.resolve_left fun he =>
    hno ⟨m,le_rfl,by rw [he,hx.right,hy.right]⟩
  obtain ⟨i,hi,a,b,ha,hn₁,hb',ea,eb⟩ := hy.coarse_cover hx hxy hn'
  have ha' := ha.eq_or_lt.resolve_left fun he => hno ⟨i,hi.le,by rw [← ea,he]⟩
  have hₗ := hx.mono (ha.trans hn) hn ha'
  have hᵣ := hx.mono hn hb' hn₁
  have hleft {q : ℝ} (hq : UsesSite y m q) (hle : q ≤ x n) : q ≤ x a := by
    obtain ⟨k,hk,rfl⟩ := hq
    have hki : k < i+1 := (hy.mono.lt_iff_lt hk hi).mp ((hle.trans_lt hᵣ).trans_eq eb)
    exact (hy.mono.monotoneOn hk hi.le (Nat.le_of_lt_succ hki)).trans_eq ea.symm
  have hright : x b ≤ w := by
    obtain ⟨k,hk,rfl⟩ := hw
    have hik : i < k := (hy.mono.lt_iff_lt hi.le hk).mp (ea.symm.trans_lt (hₗ.trans_le hzw))
    exact eb.trans_le (hy.mono.monotoneOn hi hk hik)
  have hlen : x b-x a ≤ l := by linarith only [hleft hv hvz,hright,hl]
  have hpos : 0 < x a := by
    have hk := hleft h₁ (hx.mono.monotoneOn (min_le_right 1 j) hn (by omega))
    exact (hx.left.symm.trans_lt (hx.mono (Nat.zero_le _) (min_le_right 1 j)
      (by omega))).trans_le hk
  have he : (x a,x b) ∈ routeEdges y m :=
    mem_image.mpr ⟨i,mem_Ico.mpr ⟨Nat.zero_le _,hi⟩,by rw [ea,eb]⟩
  have hₐ := lattice_sep 0 hu _ (hx.mem a (ha.trans hn)) _ (hx.mem n hn) hₗ
  have hᵦ := lattice_sep 0 hu _ (hx.mem n hn) _ (hx.mem b hb') hᵣ
  exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨he,hpos.ne'⟩,mem_filter.mpr ⟨mem_filter.mpr
    ⟨(sampleSites_finite _ _ _ hu).mem_toFinset.mpr
      ⟨hx.mem n hn,by linarith only [hₐ],by linarith only [hᵦ]⟩,
      Or.inl (by linarith only [hlen,hᵣ])⟩,
    sparse_chord hₗ hᵣ hlen (hx.sparse_turn hb ha' hn₁ hb')⟩⟩

private theorem sparse_count (hx : Route S 0 r x j) {E : Finset (ℝ × ℝ)}
    (hE : E ⊆ routeEdges x j) (B : Finset ℝ) (hc : ∀ e ∈ E, e.1 ∈ B ∨ e.2 ∈ B) :
    E.card ≤ 2*B.card := by
  rw [two_mul,← card_filter_add_card_filter_not (s:=E) (fun e => e.1 ∈ B)]
  refine Nat.add_le_add (card_le_card_of_injOn Prod.fst (fun e h => (mem_filter.mp h).2) ?_)
    (card_le_card_of_injOn Prod.snd (fun e h => (hc e (mem_filter.mp h).1).resolve_left
      (mem_filter.mp h).2) ?_)
  · intro e he f hf h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hE (mem_filter.mp he).1)
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (hE (mem_filter.mp hf).1)
    rw [hx.mono.injOn (mem_Ico.mp hi).2.le (mem_Ico.mp hk).2.le h]
  · intro e he f hf h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hE (mem_filter.mp he).1)
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (hE (mem_filter.mp hf).1)
    rw [Nat.succ.inj (hx.mono.injOn (mem_Ico.mp hi).2 (mem_Ico.mp hk).2 h)]

theorem Route.sparse_select (hx : Route (latticeSites 0 u) 0 r x j)
    (hb : BestPath (latticeSites 0 u) (fee W id 0) x j) (hu : 0 < u) (D : ℝ) (hl : 0 < l) :
    ∃ (y : ℕ → ℝ) (m : ℕ), Route (latticeSites 0 u) 0 r y m ∧
      (∀ i ≤ m, y i ∈ x '' Set.Iic j) ∧ m ≤ 2*(wideStarts D 1 x j).card+3 ∧
      (sparseSel D l (routeEdges x j)).card ≤
        2*((rimPool hu l (l^2) W (routeEdges y m)).card + (m+1)) := by
  let I := wideStarts D 1 x j
  let X := (range (j+1)).image x
  let U (i) := insert (x i) (X.filter fun z => |z-x i| ≤ l/2)
  have hu' (i) : (U i).Nonempty := ⟨x i,mem_insert_self _ _⟩
  let L (i) := (U i).min' (hu' i)
  let R (i) := (U i).max' (hu' i)
  let A := I.image L ∪ I.image R
  obtain ⟨y,m,hy,hxy,hm,h₁,hv⟩ := hx.sparse_sites A
  have hA : A.card ≤ 2*I.card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  let B := rimPool hu l (l^2) W (routeEdges y m) ∪ (range (m+1)).image y
  have hc : B.card ≤ (rimPool hu l (l^2) W (routeEdges y m)).card + (m+1) :=
    (card_union_le _ _).trans (Nat.add_le_add_left (card_image_le.trans_eq (card_range _)) _)
  refine ⟨y,m,hy,hxy,hm.trans (Nat.add_le_add_right hA 3),
    (sparse_count hx (filter_subset _ _) B ?_).trans (Nat.mul_le_mul_left 2 hc)⟩
  intro e he
  obtain ⟨he,f,hf,hd,hz⟩ := mem_filter.mp he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
  have hi' := (mem_Ico.mp hi).2
  have hiI : i ∈ I := mem_filter.mpr ⟨mem_range.mpr hi',i,i+1,by omega,
    by omega,by omega,hi',by omega,hd⟩
  have hU {z : ℝ} (hz : z ∈ U i) : UsesSite x j z ∧ |z-x i| ≤ l/2 := by
    rcases mem_insert.mp hz with rfl|h
    · exact ⟨⟨i,hi'.le,rfl⟩,by rw [sub_self,abs_zero]; positivity⟩
    obtain ⟨h,hz⟩ := mem_filter.mp h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    exact ⟨⟨k,Nat.le_of_lt_succ (mem_range.mp hk),rfl⟩,hz⟩
  have hL : UsesSite x j (L i) ∧ |L i-x i| ≤ l/2 := hU (min'_mem _ _)
  have hR : UsesSite x j (R i) ∧ |R i-x i| ≤ l/2 := hU (max'_mem _ _)
  have hlen : R i-L i ≤ l := by
    linarith only [(abs_le.mp hL.2).1,(abs_le.mp hR.2).2]
  have hmem {n : ℕ} (hn : n ≤ j) (hz : |x n-x i| ≤ l/2) : x n ∈ B := by
    have hnU : x n ∈ U i := mem_insert_of_mem (mem_filter.mpr
      ⟨mem_image_of_mem x (mem_range.mpr (Nat.lt_succ_of_le hn)),hz⟩)
    have hLY := hv _ (mem_union_left _ (mem_image_of_mem L hiI)) hL.1
    have hRY := hv _ (mem_union_right _ (mem_image_of_mem R hiI)) hR.1
    refine mem_union.mpr ((sparse_cover hx hb hu hy hxy h₁ ⟨n,hn,rfl⟩ hLY hRY
      (min'_le _ _ hnU) (le_max' _ _ hnU) hlen).imp_right ?_)
    rintro ⟨k,hk,ek⟩
    exact mem_image.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le hk),ek⟩
  obtain ⟨n,hn,rfl⟩ := mem_image.mp he
  exact hz.imp (hmem (mem_Ico.mp hn).2.le) (hmem (mem_Ico.mp hn).2)

end OracleCount.GridCone
