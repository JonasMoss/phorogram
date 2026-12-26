module

public import PseudoRegular.PairSaving
import Mathlib.Tactic

/-! Disjoint adjacent pairs in selected regions of an equal subdivision. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

private abbrev PairIndex := Σ _e : ℝ × ℝ, ℕ

private def candidate (m : ℝ × ℝ → ℕ) (u : PairIndex) : BinPair :=
  let e := u.1
  let w := rateWidth e (m e)
  let k := 2*u.2
  ⟨(tile e.1 w k).1,(tile e.1 w k).2,(tile e.1 w (k+1)).2⟩

private def indices (S : Bins) (m : ℝ × ℝ → ℕ) : Finset PairIndex :=
  S.sigma fun e => Finset.range (m e / 2)

variable {m : ℝ × ℝ → ℕ} {R S : Bins}

private theorem cell_index {u : PairIndex} (hu : u ∈ indices S m) {z : ℝ × ℝ}
    (hz : z ∈ (candidate m u).cells) :
    ∃ i < m u.1, i / 2 = u.2 ∧ tile u.1.1 (rateWidth u.1 (m u.1)) i = z := by
  have hi := Finset.mem_range.mp (Finset.mem_sigma.mp hu).2
  simp only [BinPair.cells,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact ⟨2*u.2,by omega,by omega,rfl⟩
  · exact ⟨2*u.2+1,by omega,by omega,rfl⟩

private theorem shared_index (hr : FreePartition R) (hm : ∀ e ∈ R, 0 < m e) (hs : S ⊆ R)
    {u v : PairIndex} (hu : u ∈ indices S m) (hv : v ∈ indices S m) {z : ℝ × ℝ}
    (hz : z ∈ (candidate m u).cells) (hz' : z ∈ (candidate m v).cells) : u = v := by
  obtain ⟨i,hi,hai,hei⟩ := cell_index hu hz
  obtain ⟨j,hj,haj,hej⟩ := cell_index hv hz'
  have he := hs (Finset.mem_sigma.mp hu).1
  have hf := hs (Finset.mem_sigma.mp hv).1
  obtain ⟨hd,h1⟩ := width_spec hr hm he
  obtain ⟨hd',h2⟩ := width_spec hr hm hf
  have bi := tile_bounds (a := u.1.1) hd hi
  have bj := tile_bounds (a := v.1.1) hd' hj
  rw [hei,h1] at bi
  rw [hej,h2] at bj
  have heq : u.1 = v.1 := by
    rcases hr.sep _ he _ hf with h|h|h
    · exact h
    · linarith [bi.1,bi.2.1,bi.2.2,bj.1]
    · linarith [bj.1,bj.2.1,bj.2.2,bi.1]
  rw [← heq] at hej
  have ht := congrArg Prod.fst (hei.trans hej.symm)
  simp only [tile,add_right_inj] at ht
  have hij : i = j := Nat.cast_injective (mul_right_cancel₀ hd.ne' ht)
  exact Sigma.ext heq (heq_of_eq (by rw [← hai,← haj,hij]))

theorem candidate_pairs {f : ℝ → ℝ} {R S : Bins} (hr : FreePartition R) (hs : S ⊆ R)
    {L d a b T : ℝ} (_hL : 0 < L) (ha : 0 < a) (hb : 0 < b) (ht : 0 < T)
    (hlen : L ≤ ∑ e ∈ S, width e) (hf : ∀ e ∈ S, ∀ x ∈ Icc e.1 e.2, d ≤ f x)
    {m : ℝ × ℝ → ℕ} (hm : ∀ e ∈ R, 0 < m e)
    (hw : ∀ e ∈ S, T * rateWidth e (m e) ∈ Icc a b)
    (hbig : 2*b*R.card ≤ L*T) :
    ∃ P : Finset BinPair, L*T/(4*b) ≤ P.card ∧
      (∀ p ∈ P, p.cells ⊆ subdivide R m) ∧
      (∀ p ∈ P, p.mid-p.left = p.right-p.mid) ∧
      (↑P : Set BinPair).PairwiseDisjoint BinPair.cells ∧
      ∀ p ∈ P, T*(p.mid-p.left) ∈ Icc a b ∧ ∀ x ∈ Icc p.left p.right, d ≤ f x := by
  classical
  let P := (indices S m).image (candidate m)
  have inj : InjOn (candidate m) ↑(indices S m) := by
    intro u hu v hv huv
    refine shared_index hr hm hs hu hv (z := ((candidate m u).left,(candidate m u).mid))
      (by simp [BinPair.cells]) ?_
    rw [← huv]
    simp [BinPair.cells]
  refine ⟨P,?_,?_,?_,?_,?_⟩
  · have hsum : L*T ≤ ∑ e ∈ S, (2*((m e / 2 : ℕ):ℝ)*b + b) := by
      apply (mul_le_mul_of_nonneg_right hlen ht.le).trans
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun e he => ?_
      have h1 := (width_spec hr hm (hs he)).2
      have h2 : (m e:ℝ) ≤ 2*((m e / 2 : ℕ):ℝ)+1 := by
        exact_mod_cast (show m e ≤ 2*(m e / 2) + 1 by omega)
      unfold width
      linarith only [congrArg (fun z => z * T) h1,
        mul_le_mul_of_nonneg_left (hw e he).2 (Nat.cast_nonneg (m e)),
        mul_le_mul_of_nonneg_right h2 hb.le]
    rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,Finset.sum_const,
      nsmul_eq_mul] at hsum
    rw [div_le_iff₀ (by positivity),Finset.card_image_of_injOn inj,indices,Finset.card_sigma]
    simp only [Finset.card_range,Nat.cast_sum]
    have hcard : (S.card:ℝ) ≤ R.card := Nat.cast_le.mpr (Finset.card_le_card hs)
    linarith [mul_le_mul_of_nonneg_right hcard hb.le]
  · intro p hp z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨i,hi,_,hi'⟩ := cell_index hu hz
    exact Finset.mem_biUnion.mpr ⟨_,hs (Finset.mem_sigma.mp hu).1,mem_tiles.mpr ⟨i,hi,hi'⟩⟩
  · intro p hp
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    simp only [candidate,tile]
    push_cast
    ring
  · intro p hp q hq hpq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
    exact Finset.disjoint_left.mpr fun _ hz hz' =>
      hpq (congrArg _ (shared_index hr hm hs hu hv hz hz'))
  · intro p hp
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    have he := (Finset.mem_sigma.mp hu).1
    have hi := Finset.mem_range.mp (Finset.mem_sigma.mp hu).2
    have hd : 0 < rateWidth u.1 (m u.1) :=
      pos_of_mul_pos_right (ha.trans_le (hw _ he).1) ht.le
    constructor
    · change T * width (tile u.1.1 (rateWidth u.1 (m u.1)) (2*u.2)) ∈ Icc a b
      rw [tile_width]
      exact hw _ he
    · intro x hx
      have h1 := tile_bounds (a := u.1.1) hd (show 2*u.2 < m u.1 by omega)
      have h2 := tile_bounds (a := u.1.1) hd (show 2*u.2+1 < m u.1 by omega)
      rw [(width_spec hr hm (hs he)).2] at h2
      exact hf _ he _ ⟨h1.1.trans hx.1,hx.2.trans h2.2.2⟩

end OracleCount.PseudoRegular
