module
public import GridCounts.ConeLoss
public import GridCounts.ConeExtend

/-! # Localizing the common knot

For the two interval alternatives of Lemma 1 in oracle/notes/ratio-one-general.md.
A path may go outside the interval on which the target is nearly linear. We
only need the bins crossing the region between the outer ends of the buffers
to have both endpoints inside the interval.
-/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {F G : ℝ → ℝ → ℝ} {x : ℕ → ℝ} {n : ℕ} {A B : ℝ}

/-- All bins overlapping the interior of the test region have local endpoints.
A bin merely touching its outer boundary can be ignored. -/
def LocalBins (A B : ℝ) (x : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ k < n, x k < 257 → -256 < x (k+1) →
    x k ∈ Icc A B ∧ x (k+1) ∈ Icc A B

/-- The test region lies in the middle half, and every bin overlapping
it has length at most a quarter of the interval length. -/
theorem LocalBins.of_quarter (hl : A+(B-A)/4 ≤ -256) (hr : 257 ≤ B-(B-A)/4)
    (hw : ∀ k < n, x k < 257 → -256 < x (k+1) → x (k+1)-x k ≤ (B-A)/4) :
    LocalBins A B x n := by
  intro k hk ha hb
  have := hw k hk ha hb
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Changing costs off the grid preserves optimality, even if the
alternative path has a different number of bins. -/
theorem BestPath.recost (hx : BestPath S F x n)
    (h : ∀ a ∈ S, ∀ b ∈ S, a < b → F a b = G a b) :
    BestPath S G x n := by
  have same (y : ℕ → ℝ) (m : ℕ) (hm : ∀ i ≤ m, y i ∈ S)
      (hi : ∀ i < m, y i < y (i+1)) : pathCost F y 0 m = pathCost G y 0 m := by
    apply Finset.sum_congr rfl
    intro i hik
    have him := (Finset.mem_Ico.mp hik).2
    exact h _ (hm i him.le) _ (hm _ him) (hi i him)
  refine ⟨hx.mem, hx.inc, ?_⟩
  intro y m h0 he hm hi
  rw [← same x n hx.mem hx.inc, ← same y m hm hi]
  exact hx.best y m h0 he hm hi

theorem BestPath.ordered (hx : BestPath S F x n) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    x i ≤ x j := by
  rcases hij.eq_or_lt with rfl|hlt
  · exact le_rfl
  exact (hx.mono hlt hj).le

/-- A fit taken inside the local interval has local bins automatically. -/
theorem BestPath.localBins (hx : BestPath S F x n) (ha : A ≤ x 0) (hb : x n ≤ B) :
    LocalBins A B x n := by
  have inside (k : ℕ) (hk : k ≤ n) : x k ∈ Icc A B :=
    ⟨ha.trans (hx.ordered (Nat.zero_le _) hk), (hx.ordered hk le_rfl).trans hb⟩
  exact fun k hk _ _ => ⟨inside k hk.le, inside _ hk⟩

/-- Bracket the test region by knots and restrict to the local grid.
This also covers a single bin spanning the entire test region. -/
theorem BestPath.localize (hx : BestPath S F x n) (ha : x 0 ≤ -256) (hb : 257 ≤ x n)
    (hloc : LocalBins A B x n) :
    ∃ i j, i < j ∧ j ≤ n ∧ x i ≤ -256 ∧ 257 ≤ x j ∧
      BestPath (S ∩ Icc A B) F (fun k => x (i+k)) (j-i) := by
  obtain ⟨i, _, hi, hi₀, hi₁⟩ := first_change (P := fun k => -256 < x k)
    (Nat.zero_le n) (not_lt.mpr ha) (by linarith)
  have xl := le_of_not_gt hi₀
  obtain ⟨r, hir, hr, hr₀, hr₁⟩ := first_change (P := fun k => 257 ≤ x k)
    hi.le (by linarith) hb
  have hleft := (hloc i hi (by linarith) hi₁).1
  have hright := (hloc r hr (not_le.mp hr₀)
    (hi₁.trans_le (hx.ordered (by omega) hr))).2
  have hij : i < r+1 := by omega
  have hy := hx.restrict hij.le hr
  refine ⟨i,r+1,hij,hr,xl,hr₁,?_,hy.inc,?_⟩
  · intro k hk
    refine ⟨hy.mem k hk, ?_, ?_⟩
    · exact hleft.1.trans (hx.ordered (Nat.le_add_right i k) (by omega))
    · exact (hx.ordered (show i+k ≤ r+1 by omega) hr).trans hright.2
  · intro y m h0 hm hmem hinc
    exact hy.best y m h0 hm (fun k hk => (hmem k hk).1) hinc

variable {M Y f q : ℝ → ℝ} {price mesh s t : ℝ}

/-- The common knot needs only local assumptions on the grid, data, targets
and loss. The optimizing path itself may extend beyond the local interval. -/
theorem ReferenceSpike.common_knot_local (e : ReferenceSpike (S ∩ Icc A B) Y t)
    (hd : ∀ z ∈ buffers, ∃ r ∈ S ∩ Icc A B, |r-z| ≤ 1/10^11)
    (hm : 0 < mesh) (sep : ∀ a ∈ S ∩ Icc A B, ∀ b ∈ S ∩ Icc A B, a < b → mesh ≤ b-a)
    (h : CentredOn (S ∩ Icc A B) M f Y) (hs : |s| = 1)
    (hf : SlopeOn A B s f) (hq : SlopeOn A B s q)
    (hl : -(mesh/10^13) ≤ price) (hp : price ≤ 1/10^26)
    (hx : BestPath S F x n)
    (hcost : ∀ a ∈ S ∩ Icc A B, ∀ b ∈ S ∩ Icc A B, a < b → F a b = histogramFee M q price a b)
    (ha : x 0 ≤ -256) (hb : 257 ≤ x n) (hloc : LocalBins A B x n) :
    ∃ k, 0 < k ∧ k < n ∧ x k = t := by
  obtain ⟨i,j,hij,hj,hL,hR,hy⟩ := hx.localize ha hb hloc
  have hAB := e.site.2.1.trans e.site.2.2
  obtain ⟨cf,df⟩ := hf.extend hAB
  obtain ⟨cq,dq⟩ := hq.extend hAB
  have hy' := hy.recost (G := histogramFee M (lineExtension A B s q) price)
    (fun a ha b hb hab => (hcost a ha b hb hab).trans
      (histogramFee_extend M q s price ha.2 hb.2).symm)
  obtain ⟨k,hk,hk',hek⟩ := e.common_knot hd hm sep (h.extend inter_subset_right s) hs
    cf cq df dq hl hp hy' hL (by simpa only [Nat.add_sub_of_le hij.le] using hR)
  exact ⟨i+k, by omega, by omega, hek⟩

/-- Both interval alternatives in Lemma 1. The short-bin condition need
only hold for the fitted path, never for its competitors. -/
theorem ReferenceSpike.common_knot_intervals (e : ReferenceSpike (S ∩ Icc A B) Y t)
    (hd : ∀ z ∈ buffers, ∃ r ∈ S ∩ Icc A B, |r-z| ≤ 1/10^11)
    (hm : 0 < mesh) (sep : ∀ a ∈ S ∩ Icc A B, ∀ b ∈ S ∩ Icc A B, a < b → mesh ≤ b-a)
    (h : CentredOn (S ∩ Icc A B) M f Y) (hs : |s| = 1)
    (hf : SlopeOn A B s f) (hq : SlopeOn A B s q)
    (hl : -(mesh/10^13) ≤ price) (hp : price ≤ 1/10^26)
    (hx : BestPath S (histogramFee M q price) x n) (ha : x 0 ≤ -256) (hb : 257 ≤ x n)
    (hfit : (A ≤ x 0 ∧ x n ≤ B) ∨ (A+(B-A)/4 ≤ -256 ∧ 257 ≤ B-(B-A)/4 ∧
      ∀ k < n, x k ≤ B-(B-A)/4 → A+(B-A)/4 ≤ x (k+1) → x (k+1)-x k ≤ (B-A)/4)) :
    ∃ k, 0 < k ∧ k < n ∧ x k = t := by
  refine e.common_knot_local hd hm sep h hs hf hq hl hp hx (fun _ _ _ _ _ => rfl) ha hb ?_
  rcases hfit with ⟨hL,hR⟩ | ⟨hL,hR,hw⟩
  · exact hx.localBins hL hR
  exact LocalBins.of_quarter hL hR
    (fun k hk hkL hkR => hw k hk (hkL.le.trans hR) (hL.trans hkR.le))

end OracleCount.GridCone
