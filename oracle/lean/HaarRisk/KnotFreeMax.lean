module

public import HaarRisk.KnotFreePatch
import Mathlib.Tactic

/-! # Attainment of the free score

See oracle/notes/knot-stein.md, "Why preassigned trees miss the free optimum".
The endpoint and score after n bins range over a compact subset of the plane.
Adjoining another bin of width at least δ is continuous on the feasible set. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Free
open Set
variable {B : Bins} {n : ℕ} {Y : ℝ → ℝ} {δ L r : ℝ}

private theorem drop_last (h : Valid δ r B) (hne : B.Nonempty) :
    ∃ l, (l,r) ∈ B ∧ 0 ≤ l ∧ l < r ∧ Valid δ l (B.erase (l,r)) := by
  obtain ⟨⟨l,s⟩,he,hmax⟩ := Finset.exists_max_image B (fun x => x.2) hne
  obtain ⟨hl,hls,hs⟩ := h.1.proper _ he
  change 0 ≤ l at hl
  change l < s at hls
  have heq : s = r := by
    refine hs.eq_or_lt.resolve_right fun hlt => ?_
    obtain ⟨t,ht,hst⟩ := h.1.covers s ⟨hl.trans hls.le,hlt⟩
    exact hst.2.not_ge (hmax _ ht)
  subst s
  refine ⟨l,he,hl,hls,⟨?_,fun _ _ => ⟨trivial,trivial⟩, ?_,?_⟩,
    fun _ hx => h.2 _ (Finset.mem_of_mem_erase hx)⟩
  · intro x hx
    obtain ⟨hne',hx'⟩ := Finset.mem_erase.mp hx
    obtain ⟨h1,h2,h3⟩ := h.1.proper _ hx'
    refine ⟨h1,h2,?_⟩
    rcases h.1.sep _ hx' _ he with hh|hh|hh
    · exact (hne' hh).elim
    · exact hh
    · exact (h2.not_ge (h3.trans hh)).elim
  · exact fun _ hx _ hy => h.1.sep _ (Finset.mem_of_mem_erase hx) _
      (Finset.mem_of_mem_erase hy)
  · intro t ht
    obtain ⟨e,he',ht'⟩ := h.1.covers t ⟨ht.1,ht.2.trans hls⟩
    refine ⟨e,Finset.mem_erase.mpr ⟨?_,he'⟩,ht'⟩
    rintro rfl
    exact ht.2.not_ge ht'.1

private def states (Y : ℝ → ℝ) (p δ L : ℝ) (n : ℕ) : Set (ℝ × ℝ) :=
  {x | x.1 ∈ Icc 0 L ∧ ∃ B, Valid δ x.1 B ∧ B.card = n ∧ score Y p B = x.2}

private def addBin (Y : ℝ → ℝ) (p : ℝ) (v : (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  (v.2, v.1.2 + (energy Y v.1.1 v.2 - p))

private theorem states_succ (hd : 0 < δ) (Y : ℝ → ℝ) (p L : ℝ) (n : ℕ) :
    states Y p δ L (n+1) = addBin Y p ''
      ((states Y p δ L n ×ˢ Icc 0 L) ∩ {v | v.1.1 + δ ≤ v.2}) := by
  ext ⟨r,s⟩
  constructor
  · rintro ⟨hr,B,hB,hc,rfl⟩
    obtain ⟨l,he,hl,hlr,hD⟩ := drop_last hB (Finset.card_pos.mp (by omega))
    refine ⟨((l,score Y p (B.erase (l,r))),r),⟨⟨⟨⟨hl,hlr.le.trans hr.2⟩, _,hD,?_,rfl⟩,hr⟩,?_⟩,?_⟩
    · rw [Finset.card_erase_of_mem he, hc, Nat.add_sub_cancel]
    · exact (le_sub_iff_add_le'.mp (hB.2 _ he))
    · refine Prod.ext rfl ?_
      exact Finset.sum_erase_add B (fun e => energy Y e.1 e.2 - p) he
  · rintro ⟨⟨⟨l,t⟩,u⟩,⟨⟨⟨hl,D,hD,hc,he⟩,hu⟩,hw⟩,hh⟩
    change l+δ ≤ u at hw
    change (u, t + (energy Y l u - p)) = (r,s) at hh
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
    have hlt : l < u := by linarith
    have hE : Piece l u {(l,u)} := Patch.singleton hlt trivial trivial
    have hdis := hD.1.disjoint hE
    refine ⟨hu,D ∪ {(l,u)},⟨hD.1.append hE hl.1 hlt.le,?_⟩,?_,?_⟩
    · intro e he'
      rcases Finset.mem_union.mp he' with h|h
      · exact hD.2 _ h
      obtain rfl := Finset.mem_singleton.mp h
      exact le_sub_iff_add_le'.mpr hw
    · rw [Finset.card_union_of_disjoint hdis, hc, Finset.card_singleton]
    · change score Y p D = t at he
      rw [score,Finset.sum_union hdis, Finset.sum_singleton, ← he]
      rfl

private theorem compact_states (hd : 0 < δ) (hL : 0 ≤ L) (hY : Continuous Y)
    (p : ℝ) (n : ℕ) : IsCompact (states Y p δ L n) := by
  induction n with
  | zero =>
    have hs : states Y p δ L 0 = {(0,0)} := by
      ext ⟨r,s⟩
      constructor
      · rintro ⟨hr,B,hB,hc,rfl⟩
        obtain rfl := Finset.card_eq_zero.mp hc
        have hr0 : r = 0 := by
          refine hr.1.eq_or_lt.symm.elim ?_ ?_
          · intro h
            obtain ⟨e,he,_⟩ := hB.1.covers 0 ⟨le_rfl,h⟩
            simp at he
          · exact Eq.symm
        simp [hr0,score]
      · intro h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (mem_singleton_iff.mp h)
        refine ⟨⟨le_rfl,hL⟩, ∅, ⟨⟨by simp,by simp,by simp,?_⟩,by simp⟩,rfl,by simp [score]⟩
        exact fun t ht => (ht.2.not_ge ht.1).elim
    rw [hs]
    exact isCompact_singleton
  | succ n ih =>
    rw [states_succ hd]
    apply IsCompact.image_of_continuousOn
    · exact (ih.prod isCompact_Icc).inter_right (isClosed_le (by fun_prop) continuous_snd)
    · apply ContinuousOn.prodMk continuousOn_snd
      have hdiv : ∀ v ∈ ((states Y p δ L n ×ˢ Icc 0 L) ∩ {v | v.1.1 + δ ≤ v.2}),
          v.2 - v.1.1 ≠ 0 := fun v hv => (hd.trans_le (le_sub_iff_add_le'.mpr hv.2)).ne'
      exact (by fun_prop : ContinuousOn (fun v : (ℝ × ℝ) × ℝ => v.1.2) _).add
        (((by fun_prop : ContinuousOn (fun v : (ℝ × ℝ) × ℝ => (Y v.2-Y v.1.1)^2) _).div
          (by fun_prop) hdiv).sub continuousOn_const)

/-- The unrestricted score is attained by a feasible finite partition on
every continuous path and for every real price. -/
theorem attained (hd : 0 < δ) (hL : δ ≤ L) (hY : Continuous Y) (p : ℝ) :
    ∃ B, Valid δ L B ∧ score Y p B =
      ⨆ B : {B : Bins // Valid δ L B}, score Y p B.val := by
  have hl := hd.trans_le hL
  obtain ⟨n,hn⟩ := exists_nat_gt (L/δ)
  let S := ⋃ i : Fin n, states Y p δ L i.val
  have hc : IsCompact S := isCompact_iUnion fun i => compact_states hd hl.le hY p _
  have hc' := hc.inter_right (isClosed_eq (f := Prod.fst) (g := fun _ => L)
    continuous_fst continuous_const)
  have hmem {B : Bins} (hB : Valid δ L B) :
      (L,score Y p B) ∈ S ∩ {x | x.1 = L} := by
    have hw := Finset.sum_le_sum hB.2
    rw [Finset.sum_const,nsmul_eq_mul,telescope hB.1 hl.le (fun x => x),sub_zero] at hw
    have he : B.card < n := by exact_mod_cast ((le_div_iff₀ hd).mpr hw).trans_lt hn
    exact ⟨mem_iUnion.mpr ⟨⟨B.card,he⟩,⟨hl.le,le_rfl⟩,B,hB,rfl,rfl⟩,rfl⟩
  have hbase : Valid δ L {(0,L)} :=
    ⟨Patch.singleton hl trivial trivial,by simp [hL]⟩
  obtain ⟨⟨l,s⟩,⟨hx,hl'⟩,hmax⟩ := hc'.exists_isMaxOn ⟨_,hmem hbase⟩ continuous_snd.continuousOn
  change l = L at hl'
  subst l
  obtain ⟨i,_,B,hB,_,he⟩ := mem_iUnion.mp hx
  have hb (D : {B : Bins // Valid δ L B}) : score Y p D.val ≤ score Y p B := by
    rw [he]
    exact hmax (hmem D.property)
  have : Nonempty {B : Bins // Valid δ L B} := ⟨⟨_,hbase⟩⟩
  refine ⟨B,hB,le_antisymm
    (le_ciSup (f := fun D : {B : Bins // Valid δ L B} => score Y p D.val) ?_ ⟨B,hB⟩)
    (ciSup_le hb)⟩
  exact ⟨_,forall_mem_range.mpr hb⟩

end OracleCount.Knot.Free
