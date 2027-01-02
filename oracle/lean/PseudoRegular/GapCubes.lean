module

public import PseudoRegular.GapLower
public import PseudoRegular.ThinGap
import Mathlib.Tactic

/-! # The zero-price cubic cost is the sum over open gaps -/

open Set TopologicalSpace
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Z : Set ℝ} {a b ε : ℝ}

private theorem zero_interval (hab : a ≤ b) :
    thinRaw false 0 (Icc a b) ≤ 0 := by
  have hs : ThinStride true (Icc a b) a b 0 := {
    left := left_mem_Icc.mpr hab
    right := right_mem_Icc.mpr hab
    nonneg := le_rfl
    bound := by simpa
    mode := by simp
    next := by
      intro i _
      simpa using And.intro (left_mem_Icc.mpr hab) hab
    dense := fun t h1 h2 => ⟨t,⟨h1.le,h2.le⟩,le_rfl,by simp⟩ }
  have ht : ThinTrace true (Icc a b) 1 (sInf (Icc a b)) (sSup (Icc a b)) 0 := by
    rw [(isLeast_Icc hab).csInf_eq,(isGreatest_Icc hab).csSup_eq]
    exact ⟨b,0,hs,by simp [ThinTrace]⟩
  simpa [thinRaw_zero_mode true] using thinRaw_of_trace (s := 0) le_rfl isCompact_Icc ht

/-- If every gap is short, each point of the interval is close to a knot. -/
private theorem gap_net (hc : IsCompact Z) (ha : a ∈ Z) (hb : b ∈ Z) (he : 0 < ε)
    (hs : ∀ e : thinGaps Z, a ≤ e.val.1 → e.val.2 ≤ b → e.val.2 - e.val.1 ≤ ε)
    (t : ℝ) (ht : t ∈ Icc a b) : ∃ u ∈ Z ∩ Icc a b, |u-t| ≤ ε := by
  by_cases hz : t ∈ Z
  · exact ⟨t,⟨hz,ht⟩,by simpa using he.le⟩
  let x := sSup (Z ∩ Iic t)
  let y := sInf (Z ∩ Ici t)
  have hx : IsGreatest (Z ∩ Iic t) x :=
    ⟨(hc.inter_right isClosed_Iic).sSup_mem ⟨a,ha,ht.1⟩,
      fun _ h => le_csSup (hc.inter_right isClosed_Iic).bddAbove h⟩
  have hy : IsLeast (Z ∩ Ici t) y :=
    ⟨(hc.inter_right isClosed_Ici).sInf_mem ⟨b,hb,ht.2⟩,
      fun _ h => csInf_le (hc.inter_right isClosed_Ici).bddBelow h⟩
  have hx' : x < t := lt_of_le_of_ne hx.1.2 (fun h => hz (h ▸ hx.1.1))
  have hy' : t ≤ y := hy.1.2
  have hd : Disjoint Z (Ioo x y) := by
    refine disjoint_left.mpr fun u hu h => ?_
    rcases le_total u t with hut|hut
    · exact h.1.not_ge (hx.2 ⟨hu,hut⟩)
    exact h.2.not_ge (hy.2 ⟨hu,hut⟩)
  have hax := hx.2 (show a ∈ Z ∩ Iic t from ⟨ha,ht.1⟩)
  have hyb := hy.2 (show b ∈ Z ∩ Ici t from ⟨hb,ht.2⟩)
  have hxy : y-x ≤ ε := hs ⟨(x,y),hx.1.1,hy.1.1,hx'.trans_le hy',hd⟩ hax hyb
  refine ⟨x,⟨hx.1.1,hax,hx'.le.trans ht.2⟩,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hx'.le)]
  linarith

private theorem short_gaps_bound (hc : IsCompact Z) (ha : a ∈ Z) (hb : b ∈ Z)
    (hab : a ≤ b) (he : 0 < ε)
    (hs : ∀ e : thinGaps Z, a ≤ e.val.1 → e.val.2 ≤ b → e.val.2 - e.val.1 ≤ ε) :
    thinRaw false 0 (Z ∩ Icc a b) ≤ ε*(b-a)^2/2 := by
  have hl : IsLeast (Z ∩ Icc a b) a := ⟨⟨ha,le_rfl,hab⟩,fun _ h => h.2.1⟩
  have hr : IsGreatest (Z ∩ Icc a b) b := ⟨⟨hb,hab,le_rfl⟩,fun _ h => h.2.2⟩
  have h := thinRaw_bin_move (K := ⟨Icc a b,isCompact_Icc⟩)
    (L := ⟨Z ∩ Icc a b,hc.inter_right isClosed_Icc⟩) (le_refl 0)
    ⟨a,left_mem_Icc.mpr hab⟩ ⟨a,hl.1⟩ (Or.inl rfl) he.le (gap_net hc ha hb he hs)
    (by change |sInf (Z ∩ Icc a b)-sInf (Icc a b)| ≤ ε; simpa only [hl.csInf_eq,(isLeast_Icc hab).csInf_eq,sub_self,abs_zero] using he.le)
    (by change |sSup (Z ∩ Icc a b)-sSup (Icc a b)| ≤ ε; simpa only [hr.csSup_eq,(isGreatest_Icc hab).csSup_eq,sub_self,abs_zero] using he.le)
  change thinRaw false 0 (Z ∩ Icc a b) ≤ thinRaw false 0 (Icc a b) +
    ε*(sSup (Z ∩ Icc a b)-sInf (Z ∩ Icc a b))^2/2 at h
  rw [hl.csInf_eq,hr.csSup_eq] at h
  exact h.trans (add_le_of_nonpos_left (zero_interval hab))

private theorem gap_split (hc : IsCompact Z) (e : thinGaps Z)
    (hl : a ≤ e.val.1) (hr : e.val.2 ≤ b) :
    thinRaw false 0 (Z ∩ Icc a b) =
      thinRaw false 0 (Z ∩ Icc a e.val.1) + thinRaw false 0 (Z ∩ Icc e.val.2 b) +
        gapCube e := by
  obtain ⟨he,hf,hef,hd⟩ := e.property
  have h : Z ∩ Icc a b = (Z ∩ Icc a e.val.1) ∪ (Z ∩ Icc e.val.2 b) := by
    ext x
    constructor
    · rintro ⟨hx,hax,hxb⟩
      rcases le_or_gt x e.val.1 with h|h
      · exact Or.inl ⟨hx,hax,h⟩
      exact Or.inr ⟨hx,le_of_not_gt fun hh => disjoint_left.mp hd hx ⟨h,hh⟩,hxb⟩
    rintro (⟨hx,hax,hxe⟩|⟨hx,hfx,hxb⟩)
    · exact ⟨hx,hax,hxe.trans (hef.le.trans hr)⟩
    exact ⟨hx,hl.trans (hef.le.trans hfx),hxb⟩
  rw [h]
  exact thinRaw_zero_cut false (hc.inter_right isClosed_Icc) (hc.inter_right isClosed_Icc)
    ⟨⟨he,hl,le_rfl⟩,fun _ h => h.2.2⟩ ⟨⟨hf,le_rfl,hr⟩,fun _ h => h.2.1⟩ hef.le

/-- Remove a gap longer than ε whenever one exists. Each remaining piece
is shorter by at least ε. The quadratic error budget is superadditive
across the two pieces. -/
private theorem gap_approx (hc : IsCompact Z) (he : 0 < ε) (n : ℕ)
    (ha : a ∈ Z) (hb : b ∈ Z) (hab : a ≤ b) (hn : b-a ≤ n*ε) :
    ∃ S : Finset (thinGaps Z), (∀ e ∈ S, a ≤ e.val.1 ∧ e.val.2 ≤ b) ∧
      thinRaw false 0 (Z ∩ Icc a b) ≤ ∑ e ∈ S, gapCube e + ε*(b-a)^2/2 := by
  classical
  induction n using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    by_cases h : ∀ e : thinGaps Z, a ≤ e.val.1 → e.val.2 ≤ b → e.val.2 - e.val.1 ≤ ε
    · refine ⟨∅,by simp,?_⟩
      simpa using short_gaps_bound hc ha hb hab he h
    push Not at h
    obtain ⟨e,hl,hr,hw⟩ := h
    have hef := e.2.2.2.1
    cases n with
    | zero =>
      rw [Nat.cast_zero,zero_mul] at hn
      linarith
    | succ n =>
      rw [Nat.cast_succ,add_mul,one_mul] at hn
      obtain ⟨S,hS,hS'⟩ := ih n (Nat.lt_succ_self n) ha e.2.1 hl (by linarith)
      obtain ⟨T,hT,hT'⟩ := ih n (Nat.lt_succ_self n) e.2.2.1 hb hr (by linarith)
      have hd : Disjoint S T := by
        refine Finset.disjoint_left.mpr fun f fs ft => ?_
        exact hef.not_ge ((hT f ft).1.trans (f.2.2.2.1.le.trans (hS f fs).2))
      have hx : e ∉ S ∪ T := by
        intro hx
        rcases Finset.mem_union.mp hx with h|h
        · exact hef.not_ge (hS e h).2
        exact hef.not_ge (hT e h).1
      refine ⟨insert e (S ∪ T),?_,?_⟩
      · intro f hf
        rcases Finset.mem_insert.mp hf with rfl|hh
        · exact ⟨hl,hr⟩
        rcases Finset.mem_union.mp hh with hs|ht
        · exact ⟨(hS f hs).1,(hS f hs).2.trans (hef.le.trans hr)⟩
        exact ⟨hl.trans (hef.le.trans (hT f ht).1),(hT f ht).2⟩
      rw [gap_split hc e hl hr,Finset.sum_insert hx,Finset.sum_union hd]
      have hsum : (e.val.1-a)^2 + (b-e.val.2)^2 ≤ (b-a)^2 := by
        calc
          _ ≤ ((e.val.1-a) + (b-e.val.2))^2 := by
            nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
          _ ≤ _ := pow_le_pow_left₀ (by linarith) (by linarith) _
      linarith only [hS',hT',mul_le_mul_of_nonneg_left hsum he.le]

/-- At price zero the cubic infimum is exactly the sum of the costs of
all open gaps in the convex hull, including empty and singleton cases. -/
theorem thinRaw_zero_eq_gapCubes (hc : IsCompact Z) :
    thinRaw false 0 Z = ∑' e : thinGaps Z, gapCube e := by
  obtain ⟨hs,hl⟩ := gapCubes_lower hc
  refine le_antisymm ?_ hl
  rcases Z.eq_empty_or_nonempty with hz|hz
  · rw [thinRaw_subsingleton false le_rfl (by rw [hz]; exact subsingleton_empty)]
    exact tsum_nonneg fun e => (gapCube_pos e).le
  let a := sInf Z
  let b := sSup Z
  have ha : a ∈ Z := hc.sInf_mem hz
  have hb : b ∈ Z := hc.sSup_mem hz
  have hab : a ≤ b := csInf_le hc.bddBelow hb
  have heq : Z ∩ Icc a b = Z :=
    inter_eq_self_of_subset_left fun _ hx => ⟨csInf_le hc.bddBelow hx,le_csSup hc.bddAbove hx⟩
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let ε := δ / ((b-a)^2+1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/ε)
  obtain ⟨S,_,hu⟩ := gap_approx hc he n ha hb hab ((div_lt_iff₀ he).mp hn).le
  rw [heq] at hu
  refine hu.trans (add_le_add (hs.sum_le_tsum S (fun e _ => (gapCube_pos e).le)) ?_)
  rw [show ε = δ / ((b-a)^2+1) from rfl,div_mul_eq_mul_div,
    div_le_iff₀ (by norm_num : (0:ℝ)<2),div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg hδ.le (sq_nonneg (b-a))]

/-- The priced excess subtracts precisely the open-gap contribution. -/
theorem thinCost_eq_gapCubes (r : Bool) (s : ℝ) (hc : IsCompact Z) :
    thinCost r s Z = thinRaw r s Z - ∑' e : thinGaps Z, gapCube e := by
  rw [thinCost,thinRaw_zero_eq_gapCubes hc]

end OracleCount.PseudoRegular
