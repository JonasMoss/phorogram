module

public import GridH1.ZeroEmpty
public import GridH1.UniformCells
import Mathlib.Tactic

/-! # Fewer bins at a small cost

First all pairs of adjacent bins without observations are merged. This does not change the loss
(`drop_empties`). Then adjacent bins are merged as long as their union is calm, which means that a
constant fits f well there (`calm_thin`). Each bin of the new partition costs at most η more. A calm
interval has at most two knots of the new partition. An interval with N observations has at most
2 N + 2 knots, since no two adjacent bins of the old partition are empty. -/

open MeasureTheory Set OracleCount.GridH1
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance
open SharpRisk

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B Q : Bins} {l x r a b η : ℝ} {C : ℝ → ℝ → Prop}

theorem join_sum (h : FreePartition B) (he : (l,x) ∈ B) (hf : (x,r) ∈ B) (φ : ℝ × ℝ → ℝ) :
    ∑ e ∈ joinBin B l x r, φ e + (φ (l,x) + φ (x,r)) = ∑ e ∈ B, φ e + φ (l,r) := by
  have hne : (x,r) ∈ B.erase (l,x) := by
    refine Finset.mem_erase.mpr ⟨?_, hf⟩
    intro e
    have := (h.proper _ he).2.1
    simp only [Prod.mk.injEq] at e
    simp only at this
    linarith [e.1]
  unfold joinBin
  rw [Finset.sum_insert (h.not_mem_join he hf), ← Finset.add_sum_erase B _ he,
    ← Finset.add_sum_erase _ _ hne]
  ring

/-- No two adjacent bins are empty. -/
def NoGap (X : Fin n → ℝ) (B : Bins) : Prop := ∀ l x r, (l,x) ∈ B → (x,r) ∈ B →
  sampleMass X l x = 0 → sampleMass X x r ≠ 0

theorem drop_empties (hf : Continuous f) (X : Fin n → ℝ) (hB : FreePartition B) :
    ∃ Q, FreePartition Q ∧ lossOf f X Q = lossOf f X B ∧ NoGap X Q := by
  have hex : ∃ c, ∃ Q, (FreePartition Q ∧ lossOf f X Q = lossOf f X B) ∧ Q.card = c :=
    ⟨_, B, ⟨hB, rfl⟩, rfl⟩
  obtain ⟨Q, ⟨hQ, hL⟩, hcard⟩ := Nat.find_spec hex
  refine ⟨Q, hQ, hL, fun l x r he hr h0 h1 => ?_⟩
  have hlx : l < x := (hQ.proper _ he).2.1
  have hxr : x < r := (hQ.proper _ hr).2.1
  have h2 : sampleMass X l r = 0 := by
    rw [← sampleMass_split X hlx.le hxr.le, h0, h1, add_zero]
  have h3 := join_lossOf hQ he hr f X
  have hI (a b : ℝ) : IntervalIntegrable (fun z => f z ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable _ _
  rw [zero_empty_loss h0, zero_empty_loss h1, zero_empty_loss h2,
    ← intervalIntegral.integral_add_adjacent_intervals (hI l x) (hI x r)] at h3
  have h4 := Nat.find_min' hex ⟨joinBin Q l x r, ⟨hQ.join he hr, by linarith⟩, rfl⟩
  have h5 := hQ.join_card he hr
  omega

theorem mem_posKnots : x ∈ posKnots B ↔ 0 < x ∧ ∃ r, (x,r) ∈ B := by
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
    exact ⟨h2, e.2, h1⟩
  · rintro ⟨h0, r, hr⟩
    exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hr, h0⟩, rfl⟩

/-- The error of the height, the part of the loss of a bin that falls when bins are merged. -/
def heightErr (f : ℝ → ℝ) (X : Fin n → ℝ) (e : ℝ × ℝ) : ℝ :=
  massErr f X e.1 e.2 ^ 2 / (e.2 - e.1)

theorem heightErr_merge (f : ℝ → ℝ) (X : Fin n → ℝ) (h1 : l < x) (h2 : x < r) :
    heightErr f X (l,r) ≤ heightErr f X (l,x) + heightErr f X (x,r) := by
  have hc := sub_pos.mpr h1
  have hd := sub_pos.mpr h2
  have e : massErr f X l r = massErr f X l x + massErr f X x r := by
    unfold massErr; rw [← sampleMass_split X h1.le h2.le]; ring
  simp only [heightErr, e]
  rw [show r-l = (x-l)+(r-x) by ring, div_add_div _ _ hc.ne' hd.ne',
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (massErr f X l x*(r-x) - massErr f X x r*(x-l)), mul_pos hc hd]

/-- **Merge all adjacent bins with a calm union.** -/
theorem calm_thin (hf : Continuous f) (X : Fin n → ℝ) (hB : FreePartition B) (hη : 0 ≤ η)
    (hsub : ∀ l r l' r', C l r → l ≤ l' → r' ≤ r → C l' r')
    (hbias : ∀ l r, l < r → C l r → bias f l r ≤ η) :
    ∃ Q, FreePartition Q ∧ posKnots Q ⊆ posKnots B ∧
      lossOf f X Q ≤ lossOf f X B + η*Q.card ∧ ∀ l x r, (l,x) ∈ Q → (x,r) ∈ Q → ¬ C l r := by
  let φ (e : ℝ × ℝ) : ℝ := if C e.1 e.2 then heightErr f X e else binLossOf f X e.1 e.2
  have hex : ∃ c, ∃ Q, (FreePartition Q ∧ posKnots Q ⊆ posKnots B ∧
      ∑ e ∈ Q, φ e ≤ ∑ e ∈ B, φ e) ∧ Q.card = c :=
    ⟨_, B, ⟨hB, Finset.Subset.refl _, le_rfl⟩, rfl⟩
  obtain ⟨Q, ⟨hQ, hK, hL⟩, hcard⟩ := Nat.find_spec hex
  have hφ (e : ℝ × ℝ) (he : e.1 < e.2) :
      φ e ≤ binLossOf f X e.1 e.2 ∧ binLossOf f X e.1 e.2 ≤ φ e + η := by
    have h1 := binLossOf_bias hf X he
    have h2 := bias_nonneg (f := f) he.le
    by_cases hc : C e.1 e.2
    · have h3 := hbias _ _ he hc
      simp only [φ, hc, ite_true, heightErr]
      constructor <;> linarith
    · simp only [φ, hc, ite_false]
      constructor <;> linarith
  refine ⟨Q, hQ, hK, ?_, fun l x r he hr hc => ?_⟩
  · have h1 : lossOf f X Q ≤ ∑ e ∈ Q, (φ e + η) :=
      Finset.sum_le_sum fun e he => (hφ e (hQ.proper e he).2.1).2
    have h2 : ∑ e ∈ B, φ e ≤ lossOf f X B :=
      Finset.sum_le_sum fun e he => (hφ e (hB.proper e he).2.1).1
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  · have hlx : l < x := (hQ.proper _ he).2.1
    have hxr : x < r := (hQ.proper _ hr).2.1
    have h1 := join_sum hQ he hr φ
    have h2 := heightErr_merge f X hlx hxr
    have h3 : φ (l,r) = heightErr f X (l,r) := by simp only [φ, hc, ite_true]
    have h4 : φ (l,x) = heightErr f X (l,x) := by
      simp only [φ, hsub _ _ _ _ hc le_rfl hxr.le, ite_true]
    have h5 : φ (x,r) = heightErr f X (x,r) := by
      simp only [φ, hsub _ _ _ _ hc hlx.le le_rfl, ite_true]
    have hj : posKnots (joinBin Q l x r) ⊆ posKnots Q := fun y hy => by
      obtain ⟨h0, s, hs⟩ := mem_posKnots.mp hy
      rcases Finset.mem_insert.mp hs with h6 | h6
      · obtain ⟨rfl, -⟩ := Prod.mk.inj h6
        exact mem_posKnots.mpr ⟨h0, x, he⟩
      · exact mem_posKnots.mpr ⟨h0, s, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h6)⟩
    have h6 := Nat.find_min' hex ⟨joinBin Q l x r, ⟨hQ.join he hr, hj.trans hK, by linarith⟩, rfl⟩
    have h7 := hQ.join_card he hr
    omega

/-- The bin that ends at or before the next knot. -/
theorem bin_before (hQ : FreePartition Q) {y s : ℝ} (hx : (x,r) ∈ Q) (hy : (y,s) ∈ Q)
    (hxy : x < y) : r ≤ y := by
  have h1 : y < s := (hQ.proper _ hy).2.1
  rcases hQ.sep _ hx _ hy with h | h | h
  · obtain ⟨rfl, -⟩ := Prod.mk.inj h
    exact absurd hxy (lt_irrefl _)
  · exact h
  · simp only at h; linarith

/-- A calm interval has at most two knots. -/
theorem calm_two (hQ : FreePartition Q) (hC : ∀ l x r, (l,x) ∈ Q → (x,r) ∈ Q → ¬ C l r)
    (hsub : ∀ l r l' r', C l r → l ≤ l' → r' ≤ r → C l' r') (hab : C a b) {S : Finset ℝ}
    (hS : S ⊆ posKnots Q) (hSab : ∀ x ∈ S, a ≤ x ∧ x ≤ b) : S.card ≤ 2 := by
  by_contra! hc
  obtain ⟨x₁, x₂, x₃, k1, k2, k3, n12, n13, n23⟩ := Finset.two_lt_card_iff.mp hc
  have key (x y z : ℝ) (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (h1 : x < y) (h2 : y < z) :
      False := by
    obtain ⟨-, r, hr⟩ := mem_posKnots.mp (hS hx)
    obtain ⟨-, s, hs⟩ := mem_posKnots.mp (hS hy)
    obtain ⟨-, t, ht⟩ := mem_posKnots.mp (hS hz)
    have h3 := bin_before hQ hr hs h1
    have h4 : z < 1 := by
      have := hQ.proper _ ht
      simp only at this
      linarith
    obtain ⟨g, hg, hg1⟩ := PartitionOn.next hQ hr (by simp only; linarith)
    simp only at hg1
    have h5 : g.2 ≤ z := bin_before hQ (x := g.1) (by exact hg) ht (by linarith)
    refine hC x r g.2 hr (by rw [← hg1]; exact hg) (hsub _ _ _ _ hab (hSab x hx).1 ?_)
    exact h5.trans (hSab z hz).2
  rcases lt_or_gt_of_ne n12 with h1 | h1 <;> rcases lt_or_gt_of_ne n13 with h2 | h2 <;>
    rcases lt_or_gt_of_ne n23 with h3 | h3
  · exact key _ _ _ k1 k2 k3 h1 h3
  · exact key _ _ _ k1 k3 k2 h2 h3
  · linarith
  · exact key _ _ _ k3 k1 k2 h2 h1
  · exact key _ _ _ k2 k1 k3 h1 h2
  · linarith
  · exact key _ _ _ k2 k3 k1 h3 h2
  · exact key _ _ _ k3 k2 k1 h3 h1

/-- An interval with N observations has at most 2N+2 knots if no two adjacent bins are empty. -/
theorem full_count (hB : FreePartition B) (hN : NoGap X B) (hn : 0 < n) {I : Set ℝ}
    (hI : I.OrdConnected) : ((posKnots B).filter fun x => x ∈ I).card ≤
      2*(Finset.univ.filter fun i => X i ∈ I).card + 2 := by
  set S := (posKnots B).filter fun x => x ∈ I
  set N := Finset.univ.filter fun i => X i ∈ I
  rcases S.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp
  obtain ⟨z, hz, hmax⟩ := S.exists_max_image id hne
  simp only [id] at hmax
  have hS (x) (hx : x ∈ S) : 0 < x ∧ x ∈ I ∧ ∃ r, (x,r) ∈ B := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨h3, h4⟩ := mem_posKnots.mp h1
    exact ⟨h3, h2, h4⟩
  choose! R hR using fun x (hx : x ∈ S) => (hS x hx).2.2
  obtain ⟨t, ht⟩ := (hS z hz).2.2
  have hzI := (hS z hz).2.1
  have hz1 : z < 1 := by
    have := hB.proper _ ht
    simp only at this
    linarith
  have hend (x) (hx : x ∈ S.erase z) : x < R x ∧ R x ≤ z ∧ R x ∈ S := by
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hx
    have h3 : x < z := lt_of_le_of_ne (hmax x h2) h1
    have h4 : x < R x := (hB.proper _ (hR x h2)).2.1
    have h5 := bin_before hB (hR x h2) ht h3
    obtain ⟨g, hg, hg1⟩ := PartitionOn.next hB (hR x h2) (by simp only; linarith)
    simp only at hg1
    refine ⟨h4, h5, Finset.mem_filter.mpr ⟨mem_posKnots.mpr ⟨(hS x h2).1.trans h4, g.2, ?_⟩, ?_⟩⟩
    · rw [← hg1]; exact hg
    · exact hI.out (hS x h2).2.1 hzI ⟨h4.le, h5⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- the bins with observations
  let F := (S.erase z).filter fun x => sampleMass X x (R x) ≠ 0
  let E := (S.erase z).filter fun x => ¬ sampleMass X x (R x) ≠ 0
  have hinj {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) {p : ℝ} (h1 : p ∈ Ico x (R x))
      (h2 : p ∈ Ico y (R y)) : x = y := by
    rcases hB.sep _ (hR x hx) _ (hR y hy) with h | h | h
    · exact (Prod.mk.inj h).1
    · simp only at h; linarith [h1.2, h2.1]
    · simp only at h; linarith [h2.2, h1.1]
  have hF : F.card ≤ N.card := by
    have hobs (x) (hx : x ∈ F) : ∃ i, X i ∈ Ico x (R x) := by
      by_contra! h
      refine (Finset.mem_filter.mp hx).2 ?_
      unfold sampleMass
      rw [Finset.sum_eq_zero fun i _ => ?_, zero_div]
      exact ite_eq_right fun h1 => h i h1
    choose! i hi using hobs
    refine Finset.card_le_card_of_injOn i (fun x hx => ?_) fun x hx y hy hxy => ?_
    · have hx' := (Finset.mem_filter.mp hx).1
      obtain ⟨-, h2, -⟩ := hend x hx'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI.out
        (hS x (Finset.mem_of_mem_erase hx')).2.1 hzI ⟨(hi x hx).1, ((hi x hx).2.trans_le h2).le⟩⟩
    · have hx' := Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1
      have hy' := Finset.mem_of_mem_erase (Finset.mem_filter.mp hy).1
      have h1 := hi x hx
      rw [hxy] at h1
      exact hinj hx' hy' h1 (hi y hy)
  have hE : E.card ≤ F.card + 1 := by
    refine le_trans ?_ (Finset.card_insert_le z F)
    refine Finset.card_le_card_of_injOn R (fun x hx => ?_) fun x hx y hy hxy => ?_
    · obtain ⟨hx', h0⟩ := Finset.mem_filter.mp hx
      obtain ⟨h1, h2, h3⟩ := hend x hx'
      refine Finset.mem_insert.mpr ?_
      by_cases h4 : R x = z
      · exact .inl h4
      · refine .inr (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h4, h3⟩, ?_⟩)
        exact hN _ _ _ (hR x (Finset.mem_of_mem_erase hx')) (hR _ h3) (not_not.mp h0)
    · have hx' := Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1
      have hy' := Finset.mem_of_mem_erase (Finset.mem_filter.mp hy).1
      have h1 := (hend x (Finset.mem_filter.mp hx).1).1
      have h2 := (hend y (Finset.mem_filter.mp hy).1).1
      rcases le_total x y with h | h
      · exact hinj hx' hy' (p := y) ⟨h, by rw [hxy]; exact h2⟩ ⟨le_rfl, h2⟩
      · exact hinj hx' hy' (p := x) ⟨le_rfl, h1⟩ ⟨h, by rw [← hxy]; exact h1⟩
  have h1 : F.card + E.card = (S.erase z).card :=
    Finset.card_filter_add_card_filter_not (s := S.erase z) _
  have h2 := Finset.card_erase_add_one hz
  omega

/-- The number of bins is at most one more than the number of positive knots. -/
theorem card_knots (hB : FreePartition B) : B.card ≤ (posKnots B).card + 1 := by
  have h1 : B.card = (B.image Prod.fst).card := by
    refine (Finset.card_image_of_injOn fun e he d hd h => ?_).symm
    have p := hB.proper e he
    have q := hB.proper d hd
    rcases hB.sep e he d hd with h2 | h2 | h2
    · exact h2
    · linarith
    · linarith
  rw [h1]
  refine (Finset.card_le_card (t := insert 0 (posKnots B)) fun x hx => ?_).trans
    (Finset.card_insert_le _ _)
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
  rcases (hB.proper e he).1.eq_or_lt with h2 | h2
  · rw [← h2]; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (mem_posKnots.mpr ⟨h2, e.2, he⟩)

end OracleCount.Tolerance
