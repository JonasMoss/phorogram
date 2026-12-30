module
public import GridCounts.StableRevealCell
import Mathlib.Tactic

/-! # Recognizing a candidate from a reference optimum

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The predecessor precedes the cell and the next knot follows the deleted
interval. Removing just the middle knot bounds the cost before exposure.
Mandatory use of that knot yields the strict cost drop at its reveal time.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S T : Set ℝ} {L a b c s g v r η u A B e : ℝ} {N i j m : ℕ}
    {x y : ℕ → ℝ} {W V : ℝ → ℝ} {rule : RevealPlan v} {p : Path × Path}

theorem Route.reveal_drop (hx : Route S 0 L x j) (hs : (S ∩ Icc 0 L).Finite)
    (hi : i+2 ≤ j) (hl : x i < a) (hr : c ≤ x (i+2))
    (hw : x (i+1)-x i ≤ s) (hw' : x (i+2)-x (i+1) ≤ s) (W : ℝ → ℝ) :
    revealValue (S \ Set.Ico a c) L W ≤ pathCost (fee W id 0) x 0 j + s^3/2 := by
  let T := S \ Set.Ico a c
  let F := fee W id 0
  have hf : (T ∩ Icc 0 L).Finite := hs.subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
  have h₁ := hx.inc i (by omega)
  have h₂ := hx.inc (i+1) hi
  have hij : i ≤ j := by omega
  have left (n : ℕ) (hn : n ≤ i) : x n ∈ T :=
    ⟨hx.mem _ (hn.trans hij),fun h =>
      (lt_of_le_of_lt (hx.mono.monotoneOn (hn.trans hij) hij hn) hl).not_ge h.1⟩
  have right (n : ℕ) (hn : i+2 ≤ n) (hn' : n ≤ j) : x n ∈ T :=
    ⟨hx.mem _ hn',fun h => (hr.trans (hx.mono.monotoneOn hi hn' hn)).not_gt h.2⟩
  have h₀ : 0 ∈ T := hx.left ▸ left 0 (Nat.zero_le _)
  have hL : L ∈ T := hx.right ▸ right j hi le_rfl
  have hleft := hx.slide_segment_part hf (Nat.zero_le i) hij (fun n _ hn => left n hn) F
  have hright := hx.slide_segment_part hf hi le_rfl right F
  rw [hx.left] at hleft
  rw [hx.right] at hright
  have hx₁ : x i ∈ T ∩ Icc 0 L := ⟨left _ le_rfl,(hx.site hij).2⟩
  have hx₂ : x (i+2) ∈ T ∩ Icc 0 L := ⟨right _ le_rfl hi,(hx.site hi).2⟩
  have he := edgeExcess_nonneg hf h₀ hx₁ hx₂ (h₁.trans h₂) F
  unfold edgeExcess at he
  have ht := segmentValue_triangle hf h₀ hL hx₂ F
  have hd : F (x i) (x (i+2)) - F (x i) (x (i+1)) - F (x (i+1)) (x (i+2)) ≤ s^3/2 := by
    unfold F
    rw [fee_splitGain W h₁ h₂]
    have hl' := sub_pos.mpr h₁
    have hr' := sub_pos.mpr h₂
    have hs' := hl'.trans_le hw
    unfold splitGain
    refine (sub_le_self _ (by positivity)).trans ?_
    have hu := mul_le_mul (mul_le_mul (add_le_add hw hw') hw hl'.le (by positivity))
      hw' hr'.le (by positivity)
    linarith only [hu]
  have he' : pathCost F x 0 j = pathCost F x 0 i + F (x i) (x (i+1)) +
      F (x (i+1)) (x (i+2)) + pathCost F x (i+2) j := by
    rw [← pathCost_add _ _ (Nat.zero_le (i+2)) hi,
      ← pathCost_add _ _ (Nat.zero_le (i+1)) (Nat.le_succ (i+1)),pathCost_single,
      ← pathCost_add _ _ (Nat.zero_le i) i.le_succ,pathCost_single]
  change segmentValue T 0 L F ≤ pathCost F x 0 j + s^3/2
  linarith only [he,ht,hd,he',hleft,hright]

theorem Route.reveal_restrict (hx : Route S 0 L x j) (ox : BestPath S (fee W id v) x j)
    (hi : i < j) (hl : x i ≤ b) (hr : c ≤ x (i+1)) :
    Route (S \ Set.Ioo b c) 0 L x j ∧ BestPath (S \ Set.Ioo b c) (fee W id v) x j := by
  have hr' : Route (S \ Set.Ioo b c) 0 L x j := by
    refine ⟨hx.left,hx.right,fun k hk => ⟨hx.mem k hk,?_⟩,hx.inc⟩
    intro hm
    rcases le_or_gt k i with h|h
    · exact hm.1.not_ge ((hx.mono.monotoneOn hk hi.le h).trans hl)
    exact hm.2.not_ge (hr.trans (hx.mono.monotoneOn hi hk h))
  exact ⟨hr',hr'.mem,hr'.inc,fun y m h₀ h₁ hm hinc =>
    ox.best y m h₀ h₁ (fun k hk => (hm k hk).1) hinc⟩

theorem Route.reveal_pivot (hx : Route S 0 L x j) (hs : (S ∩ Icc 0 L).Finite)
    (ox : BestPath S (fee W id 0) x j) (hi : i+2 ≤ j) (he : x (i+1) = b)
    (hb : b ∈ Set.Ico a c) (hl : x i < a) (hr : c ≤ x (i+2))
    (hw : x (i+1)-x i ≤ s) (hw' : x (i+2)-x (i+1) ≤ s)
    (hm : ¬ visitAvoid S 0 L b 0 g W) :
    revealPivot S L a c b s g W := by
  have hf : ((S \ Set.Ioo b c) ∩ Icc 0 L).Finite :=
    hs.subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
  obtain ⟨hx',ox'⟩ := hx.reveal_restrict ox (show i+1 < j from hi) he.le hr
  have hcost : revealValue (S \ Set.Ioo b c) L W = pathCost (fee W id 0) x 0 j :=
    (hx'.optimum_cost hf ox').symm
  refine ⟨hb,?_,?_⟩
  · rw [hcost]
    exact hx.reveal_drop hs hi hl hr hw hw' W
  have h₀ : 0 ∈ S \ Set.Ico b c :=
    ⟨hx.left ▸ hx.mem 0 (Nat.zero_le j),
      fun h => ((hx.site (show i ≤ j by omega)).2.1.trans_lt (hl.trans_le hb.1)).not_ge h.1⟩
  have hL : L ∈ S \ Set.Ico b c :=
    ⟨hx.right ▸ hx.mem j le_rfl,fun h => (hr.trans (hx.site hi).2.2).not_gt h.2⟩
  let T := S \ Set.Ico b c
  have ht : (T ∩ Icc 0 L).Finite := hs.subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
  obtain ⟨y,m,hy,_,hy'⟩ := mem_routeCosts.mp
    (segment_min ht h₀ hL ((hx.site le_rfl).2.1.trans_eq hx.right) (fee W id 0)).1
  rw [hcost,hx.optimum_cost hs ox]
  by_contra! hn
  apply hm
  refine ⟨y,m,⟨hy.left,hy.right,fun k hk => (hy.mem k hk).1,hy.inc⟩,?_,hy'.trans_le hn⟩
  rintro ⟨k,hk,hb'⟩
  exact (hy.mem k hk).2 (by rw [hb']; exact ⟨le_rfl,hb.2⟩)

theorem RevealPlan.selected_of_best (rule : RevealPlan v) (ht : T ⊆ S)
    (hs : (S ∩ Icc 0 L).Finite) (hx : Route T 0 L x j)
    (ox : BestPath S (fee W id 0) x j) (hf : uniqueFirst S (fee W id 0))
    (hv : ∀ t ∈ T ∩ Icc 0 L, V t = W t + c)
    (hy : Route T 0 e y m) (oy : BestPath S (fee W id v) y m)
    (h : rule.test S W b e x j) : rule.selected T L b e V := by
  have h' := rule.restrict ht hs hx hv hy oy h
  have hx' : Route S 0 L x j :=
    ⟨hx.left,hx.right,fun k hk => ht (hx.mem k hk),hx.inc⟩
  have ox' : BestPath T (fee W id 0) x j :=
    ⟨hx.mem,hx.inc,fun z n hz₀ hz₁ hz hi =>
      ox.best z n hz₀ hz₁ (fun k hk => ht (hz k hk)) hi⟩
  refine ⟨⟨x,j,hx,hx.best_height_shift_signed hv ox',h'⟩,?_⟩
  rintro ⟨z,n,hz,oz,hn⟩
  have hz' : Route S 0 L z n :=
    ⟨hz.left,hz.right,fun k hk => ht (hz.mem k hk),hz.inc⟩
  have oz' : BestPath T (fee W id 0) z n :=
    hz.best_height_shift_signed (c:=-c) (fun a ha => by rw [hv a ha]; ring) oz
  have oz₀ : BestPath S (fee W id 0) z n := by
    refine ⟨hz'.mem,hz'.inc,?_⟩
    intro w l hw₀ hw₁ hw hinc
    exact (oz'.best x j (hx.left.trans hz.left.symm) (hx.right.trans hz.right.symm)
      hx.mem hx.inc).trans (ox.best w l (hw₀.trans (hz.left.trans hx.left.symm))
      (hw₁.trans (hz.right.trans hx.right.symm)) hw hinc)
  obtain ⟨heq,hknots⟩ := hf.route_eq hz' hx' oz₀ ox
  subst n
  exact hn ((rule.congr hknots).mpr h')

theorem Route.reveal_choice (hx : Route S 0 L x j) (hs : (S ∩ Icc 0 L).Finite)
    (ox : BestPath S (fee (linePath p) id 0) x j)
    (hf : uniqueFirst S (fee (linePath p) id 0)) (hi : i+2 ≤ j) (he : x (i+1) = b)
    (hb : b ∈ Set.Ico a c) (hl : x i < a) (hr : c ≤ x (i+2))
    (hw : x (i+1)-x i ≤ s) (hw' : x (i+2)-x (i+1) ≤ s)
    (hm : ¬ visitAvoid S 0 L b 0 g (linePath p)) (hrule : rule.test S (linePath p) b e x j)
    (hy : Route (S \ Set.Ioo b c) 0 e y m) (oy : BestPath S (fee (linePath p) id v) y m) :
    revealChoice S L a c b e s g rule (outsideTrace b c p) := by
  have hc := hx.reveal_pivot hs ox hi he hb hl hr hw hw' hm
  refine ⟨(revealPivot.trace hb.2 hb.1).mpr hc,?_⟩
  let T := S \ Set.Ioo b c
  have hv (t) (h : t ∈ T ∩ Icc 0 L) : outsideTrace b c p t = linePath p t + -linePath p 0 := by
    rw [← sub_eq_add_neg]
    rcases le_or_gt t b with h'|h'
    · exact outsideTrace_of_le h.2.1 h' c p
    exact outsideTrace_of_ge hb.2 (le_of_not_gt fun h'' => h.1.2 ⟨h',h''⟩) p
  have hx' := (hx.reveal_restrict ox (show i+1 < j from hi) he.le hr).1
  exact rule.selected_of_best Set.sdiff_subset hs hx' ox hf hv hy oy hrule

theorem Route.reveal_cell {k : ℕ} (hx : Route S 0 L x j) (hs : (S ∩ Icc 0 L).Finite)
    (ox : BestPath S (fee (linePath p) id 0) x j)
    (hf : uniqueFirst S (fee (linePath p) id 0)) (hi : i+2 ≤ j) (he : x (i+1) = b)
    (hb : b ∈ Set.Ico a c) (hl : x i < a) (hr : c ≤ x (i+2))
    (hw : x (i+1)-x i ≤ s) (hw' : x (i+2)-x (i+1) ≤ s)
    (hm : ¬ visitAvoid S 0 L b 0 g (linePath p)) (hrule : rule.test S (linePath p) b e x j)
    (he' : e ≤ L) (hy : Route S 0 e y m) (oy : BestPath S (fee (linePath p) id v) y m)
    (hk : k < m) (ht : signedReady S b c u r η v N b (y k) (y (k+1)))
    (h₁ : (|splitChord (linePath p) b (y k) (y (k+1)) - linePath p b| + r)^2 ≤ η/4*u)
    (h₂ : (splitChord (linePath p) c (y k) (y (k+1)) - linePath p c)^2*(N*u) ≤ η/4*(c-b)^2) :
    p ∈ revealCell S L a c s g u r η v N rule := by
  have hb' : b ∈ S ∩ Icc 0 L := he ▸ hx.site (show i+1 ≤ j by omega)
  have he₀ : e ∈ S ∩ Icc 0 L :=
    ⟨hy.right ▸ hy.mem m le_rfl,(hy.site le_rfl).2.1.trans_eq hy.right,he'⟩
  have hyl := ht.2.2.2.1
  have hyr := ht.2.2.2.2.1
  obtain ⟨hy',oy'⟩ := hy.reveal_restrict oy hk hyl.le hyr
  have hch := hx.reveal_choice hs ox hf hi he hb hl hr hw hw' hm hrule hy' oy
  let T := S \ Set.Ioo b c
  have hv (z) (hz : z ∈ T ∩ Icc 0 e) :
      outsideTrace b c p z = linePath p z - linePath p 0 := by
    rcases le_or_gt z b with h|h
    · exact outsideTrace_of_le hz.2.1 h c p
    exact outsideTrace_of_ge hb.2 (le_of_not_gt fun h' => hz.1.2 ⟨h,h'⟩) p
  have ob : BestPath T (fee (outsideTrace b c p) id v) y m :=
    hy'.best_height_shift_signed (c:= -linePath p 0)
      (fun z hz => (hv z hz).trans (sub_eq_add_neg _ _)) oy'
  refine ⟨b,hb',e,he₀,hch,⟨y k,hy.site hk.le,y (k+1),hy.site hk,ht,
    ⟨y,m,hy',ob,k,hk,rfl,rfl⟩,?_⟩,?_⟩
  · have hc (z) (hz : outsideTrace b c p z = linePath p z - linePath p 0) :
        splitChord (outsideTrace b c p) z (y k) (y (k+1)) - outsideTrace b c p z =
          splitChord (linePath p) z (y k) (y (k+1)) - linePath p z := by
      unfold splitChord
      rw [hv _ (hy'.site hk.le),hv _ (hy'.site hk),hz]
      ring
    rwa [hc b (outsideTrace_of_le hb'.2.1 le_rfl _ _),hc c (outsideTrace_of_ge hb.2 le_rfl _),
      and_iff_left h₂]
  · intro h
    obtain ⟨l,hl,hz⟩ := h hy oy
    exact (hy'.mem l hl).2 hz

end OracleCount.GridCone
