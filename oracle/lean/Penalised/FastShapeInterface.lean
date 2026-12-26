module
public import Penalised.FastShapeIsolate
public import Penalised.FastShapeReplace
public import Penalised.FastShapeSlack
import BorelCounts.Marked
import Mathlib.Tactic

/-! A collapsed cut in physical coordinates is the right endpoint of a
long bin. Its replacement patch includes the next long bin and any
intervening short. Neighbouring patches can share one long bin. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeInterface
open Set ShapeReplace ShapeIsolate

/-- The short, when present, is collapsed onto its left endpoint t. -/
def Cut (D : Bins) (d A t u B : ℝ) : Prop :=
  (A,t) ∈ D ∧ (u,B) ∈ D ∧ d < t-A ∧ d < B-u ∧
    (u = t ∨ ((t,u) ∈ D ∧ u-t ≤ d))

/-- The actual bins affected by a move of this interface. -/
def cells (A t u B : ℝ) : Bins :=
  if u = t then {(A,t),(u,B)} else {(A,t),(t,u),(u,B)}

variable {D : Bins} {d A t u B A' t' u' B' A'' t'' u'' B'' : ℝ}

theorem Cut.ordered (c : Cut D d A t u B) (hD : FreePartition D) :
    A < t ∧ t ≤ u ∧ u < B := by
  refine ⟨(hD.proper _ c.1).2.1,?_,(hD.proper _ c.2.1).2.1⟩
  rcases c.2.2.2.2 with rfl | h
  · exact le_rfl
  · exact (hD.proper _ h.1).2.1.le

theorem Cut.short (c : Cut D d A t u B) (hne : u ≠ t) : (t,u) ∈ D ∧ u-t ≤ d :=
  c.2.2.2.2.resolve_left hne

theorem Cut.subset (c : Cut D d A t u B) : cells A t u B ⊆ D := by
  unfold cells
  split
  · exact Finset.insert_subset_iff.mpr ⟨c.1,Finset.singleton_subset_iff.mpr c.2.1⟩
  · rename_i h
    exact Finset.insert_subset_iff.mpr ⟨c.1,Finset.insert_subset_iff.mpr
      ⟨(c.short h).1,Finset.singleton_subset_iff.mpr c.2.1⟩⟩

theorem Cut.piece (c : Cut D d A t u B) (hD : FreePartition D) :
    Piece A B (cells A t u B) := by
  obtain ⟨hl,hm,hr⟩ := c.ordered hD
  have h₁ : Piece A t {(A,t)} := Patch.singleton hl trivial trivial
  have h₂ : Piece u B {(u,B)} := Patch.singleton hr trivial trivial
  unfold cells
  split
  · subst u
    simpa only [Finset.singleton_union] using h₁.append h₂ hl.le hr.le
  · rename_i hne
    have ht := hm.lt_of_ne (Ne.symm hne)
    have h₃ : Piece t u {(t,u)} := Patch.singleton ht trivial trivial
    simpa only [Finset.singleton_union] using
      h₁.append (h₃.append h₂ hm hr.le) hl.le (hm.trans hr.le)

theorem Cut.card (c : Cut D d A t u B) (hD : FreePartition D) :
    (cells A t u B).card = if u = t then 2 else 3 := by
  obtain ⟨hl,hm,hr⟩ := c.ordered hD
  unfold cells
  split
  · subst u
    simp [hl.ne]
  · rename_i hne
    simp [hl.ne,(hl.trans_le hm).ne,Ne.symm hne]

theorem Cut.inside (c : Cut D d A t u B) (hD : FreePartition D) :
    insideBins D A B = cells A t u B := by
  have hp := c.piece hD
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨he,hl,hr⟩ := Finset.mem_filter.mp he
    have ht := (hD.proper _ he).2.1
    obtain ⟨f,hf,hx⟩ := hp.covers e.1 ⟨hl,ht.trans_le hr⟩
    rcases hD.sep e he f (c.subset hf) with rfl|h|h
    · exact hf
    · exact (ht.not_ge (h.trans hx.1)).elim
    · exact (hx.2.not_ge h).elim
  intro e he
  exact Finset.mem_filter.mpr ⟨c.subset he,(hp.proper e he).1,(hp.proper e he).2.2⟩

private theorem same_start {a b b' : ℝ} (hD : FreePartition D)
    (h : (a,b) ∈ D) (h' : (a,b') ∈ D) : b = b' := by
  rcases hD.sep _ h _ h' with e|e|e
  · exact congrArg Prod.snd e
  · exact ((hD.proper _ h).2.1.not_ge e).elim
  · exact ((hD.proper _ h').2.1.not_ge e).elim

/-- The collapsed location determines both anchors and the mark. -/
theorem Cut.unique (c : Cut D d A t u B) (c' : Cut D d A' t u' B')
    (hD : FreePartition D) : A = A' ∧ u = u' ∧ B = B' := by
  have ha : A = A' := by
    rcases hD.sep _ c.1 _ c'.1 with e|e|e
    · exact congrArg Prod.fst e
    · exact ((c'.ordered hD).1.not_ge e).elim
    · exact ((c.ordered hD).1.not_ge e).elim
  have hu : u = u' := by
    rcases c.2.2.2.2 with rfl|h <;> rcases c'.2.2.2.2 with rfl|h'
    · rfl
    · have he := same_start hD c.2.1 h'.1
      exact (c.2.2.2.1.not_ge (he.symm ▸ h'.2)).elim
    · have he := same_start hD c'.2.1 h.1
      exact (c'.2.2.2.1.not_ge (he.symm ▸ h.2)).elim
    · exact same_start hD h.1 h'.1
  subst u'
  exact ⟨ha,rfl,same_start hD c.2.1 c'.2.1⟩

/-- From left to right the patches are disjoint or share the intervening long. -/
theorem Cut.order (c : Cut D d A t u B) (c' : Cut D d A' t' u' B')
    (hD : FreePartition D) (hlt : t < t') :
    B ≤ A' ∨ (u,B) = (A',t') := by
  have hu : u ≤ A' := by
    rcases c.2.2.2.2 with rfl|h
    · rcases hD.sep _ c.1 _ c'.1 with e|e|e
      · exact (hlt.ne (congrArg Prod.snd e)).elim
      · exact e
      · exact (hlt.not_ge (le_trans e (c.ordered hD).1.le)).elim
    rcases hD.sep _ h.1 _ c'.1 with e|e|e
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact (c'.2.2.1.not_ge h.2).elim
    · exact e
    · exact (hlt.not_ge e).elim
  rcases hD.sep _ c.2.1 _ c'.1 with e|e|e
  · exact .inr e
  · exact .inl e
  · exact ((c'.ordered hD).1.not_ge (le_trans e hu)).elim

theorem Cut.separation (c : Cut D d A t u B) (c' : Cut D d A' t' u' B')
    (hD : FreePartition D) (hlt : t < t') :
    u ≤ A' ∧ B ≤ t' := by
  rcases c.order c' hD hlt with h|h
  · exact ⟨(c.ordered hD).2.2.le.trans h,h.trans (c'.ordered hD).1.le⟩
  · exact ⟨le_of_eq (congrArg Prod.fst h),le_of_eq (congrArg Prod.snd h)⟩

theorem Cut.gap (c : Cut D d A t u B) (c' : Cut D d A' t' u' B')
    (hD : FreePartition D) (hlt : t < t') :
    t'-A' ≤ t'-t ∧ B-u ≤ t'-t := by
  obtain ⟨ha,hb⟩ := c.separation c' hD hlt
  have hu := (c.ordered hD).2.1
  exact ⟨sub_le_sub_left (hu.trans ha) _,sub_le_sub hb hu⟩

theorem Cut.alternate (c : Cut D d A t u B) (c' : Cut D d A' t' u' B')
    (c'' : Cut D d A'' t'' u'' B'') (hD : FreePartition D)
    (h₁ : t < t') (h₂ : t' < t'') : B ≤ A'' :=
  (c.separation c' hD h₁).2.trans
    ((c'.ordered hD).2.1.trans (c'.separation c'' hD h₂).1)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ}
    {w α z p q h L R δ K x y P ρ η τ : ℝ}

/-- A long ending in the buffered window induces an interface. -/
theorem of_long (hD : FreePartition D)
    (shape : Shape f X D p q h L R δ z K) (hq : q ≤ 1)
    (hcut : h/L^6 < δ*h) (hs : 0 < R*h)
    (he : (A,t) ∈ D) (hlo : h/L^6 < t-A)
    (hl : p ≤ t-32*(R*h)) (hr : t+32*(R*h) ≤ q) :
    ∃ u B, Cut D (h/L^6) A t u B := by
  obtain ⟨⟨a,b⟩,hb,ha⟩ := hD.next he (show t < 1 by linarith only [hr,hs,hq])
  change a = t at ha
  subst a
  have htb : t < b := (hD.proper _ hb).2.1
  rcases shape t b hb t (left_mem_Icc.mpr htb.le) hl hr with H|H
  · exact ⟨t,b,he,hb,hlo,hcut.trans_le H.1,.inl rfl⟩
  · obtain ⟨a,B,_,_,_,hB,_,hlong⟩ := H.2.2
    exact ⟨b,B,he,hB,hlo,hcut.trans_le hlong,.inr ⟨hb,H.1⟩⟩

/-- This also includes shorts straddling a tile boundary. Only a point
of the short needs to lie in the buffered window. -/
theorem of_short_at (shape : Shape f X D p q h L R δ z K)
    (hcut : h/L^6 < δ*h) (he : (t,u) ∈ D) (hshort : u-t ≤ h/L^6)
    (hx : x ∈ Icc t u) (hl : p ≤ x-32*(R*h)) (hr : x+32*(R*h) ≤ q) :
    ∃ A B, Cut D (h/L^6) A t u B := by
  obtain ⟨_,_,A,B,_,_,hA,hB,ha,hb⟩ := (shape t u he x hx hl hr).resolve_left
    (fun h => (hshort.trans_lt hcut).not_ge h.1)
  exact ⟨A,B,hA,hB,hcut.trans_le ha,hcut.trans_le hb,.inr ⟨he,hshort⟩⟩

theorem of_short (hD : FreePartition D)
    (shape : Shape f X D p q h L R δ z K) (hcut : h/L^6 < δ*h)
    (he : (t,u) ∈ D) (hshort : u-t ≤ h/L^6)
    (hl : p ≤ t-32*(R*h)) (hr : t+32*(R*h) ≤ q) :
    ∃ A B, Cut D (h/L^6) A t u B :=
  of_short_at shape hcut he hshort (left_mem_Icc.mpr (hD.proper _ he).2.1.le) hl hr

/-- Local spacing input in the form supplied by the spacing theorem. -/
def Spacing (D : Bins) (d h ρ η p q P : ℝ) : Prop :=
  ∀ l r, (l,r) ∈ D → d < r-l → ∀ x ∈ Icc l r,
    p ≤ x-P*h → x+P*h ≤ q → |(r-l)/h-ρ| < η

/-- For a marked cut the right anchor starts up to d to the right of t. -/
theorem Cut.widths (c : Cut D d A t u B) (hD : FreePartition D)
    (sp : Spacing D d h ρ η p q P) (hd : 0 ≤ d)
    (hl : p ≤ t-P*h) (hr : t+d+P*h ≤ q) :
    |(t-A)/h-ρ| < η ∧ |(B-u)/h-ρ| < η := by
  obtain ⟨ha,hu,hb⟩ := c.ordered hD
  have hgap : u-t ≤ d := by
    rcases c.2.2.2.2 with rfl | h
    · simpa using hd
    · exact h.2
  exact ⟨sp A t c.1 c.2.2.1 t (right_mem_Icc.mpr ha.le) hl
    (by linarith only [hr,hd]),
    sp u B c.2.1 c.2.2.2.1 u (left_mem_Icc.mpr hb.le)
      (by linarith only [hl,hu]) (by linarith only [hr,hgap])⟩

/-- At most one collapsed location lies in a tile shorter than its
local long bins. Only the left long needs a lower bound. -/
theorem unique_on (hD : FreePartition D)
    (lower : ∀ a b, (a,b) ∈ D → d < b-a → b ∈ Icc x y → y-x < b-a)
    (c : Cut D d A t u B) (c' : Cut D d A' t' u' B')
    (ht : t ∈ Icc x y) (ht' : t' ∈ Icc x y) :
    t = t' ∧ A = A' ∧ u = u' ∧ B = B' := by
  rcases lt_trichotomy t t' with h|rfl|h
  · exact ((lower _ _ c'.1 c'.2.2.1 ht').not_ge
      ((c.gap c' hD h).1.trans (sub_le_sub ht'.2 ht.1))).elim
  · exact ⟨rfl,c.unique c' hD⟩
  · exact ((lower _ _ c.1 c.2.2.1 ht).not_ge
      ((c'.gap c hD h).1.trans (sub_le_sub ht.2 ht'.1))).elim

/-- Normalized local spacing gives uniqueness in a physical tile of
length τh. No padding for the optional short is needed here. -/
theorem unique_tile (hD : FreePartition D) (sp : Spacing D d h ρ η p q P)
    (hh : 0 < h) (hτ : τ < ρ-η)
    (hl : p ≤ y-P*h) (hr : y+τ*h+P*h ≤ q)
    (c : Cut D d A t u B) (c' : Cut D d A' t' u' B')
    (ht : t ∈ Icc y (y+τ*h)) (ht' : t' ∈ Icc y (y+τ*h)) :
    t = t' ∧ A = A' ∧ u = u' ∧ B = B' := by
  refine unique_on hD ?_ c c' ht ht'
  intro a b he hlong hb
  have h₁ := (abs_lt.mp (sp a b he hlong b
    (right_mem_Icc.mpr (hD.proper _ he).2.1.le)
    (by linarith only [hl,hb.1]) (by linarith only [hr,hb.2]))).1
  rw [add_sub_cancel_left,← lt_div_iff₀ hh]
  linarith only [h₁,hτ]

/-- Both exterior anchors are strictly outside the tile. -/
theorem Cut.exterior (c : Cut D d A t u B) (hD : FreePartition D)
    (sp : Spacing D d h ρ η p q P) (hd : 0 ≤ d)
    (hh : 0 < h) (hτ : τ < ρ-η)
    (hl : p ≤ y-P*h) (hr : y+τ*h+d+P*h ≤ q)
    (ht : t ∈ Icc y (y+τ*h)) :
    A < y ∧ y+τ*h < B := by
  obtain ⟨h₁,h₂⟩ := c.widths hD sp hd
    (by linarith only [hl,ht.1]) (by linarith only [hr,ht.2])
  have ha : τ*h < t-A := (lt_div_iff₀ hh).mp (by linarith only [(abs_lt.mp h₁).1,hτ])
  have hb : τ*h < B-u := (lt_div_iff₀ hh).mp (by linarith only [(abs_lt.mp h₂).1,hτ])
  exact ⟨by linarith only [ha,ht.2],by linarith only [hb,ht.1,(c.ordered hD).2.1]⟩

/-- Index a finite family by the order of its collapsed locations. -/
private theorem ranks {ι : Type*} {s : Finset ι} {v : ι → ℝ}
    (hinj : InjOn v (s : Set ι)) :
    ∃ rank : ι → ℕ, InjOn rank (s : Set ι) ∧
      ∀ i ∈ s, ∀ j ∈ s, rank i + 2 ≤ rank j → ∃ k ∈ s, v i < v k ∧ v k < v j := by
  classical
  let below (i : ι) := s.filter fun k => v k < v i
  let rank (i : ι) := (below i).card
  have hmono (i j) (hi : i ∈ s) (h : v i < v j) : rank i < rank j := by
    refine Finset.card_lt_card ⟨fun k hk => ?_,fun hn => ?_⟩
    · obtain ⟨hk,hl⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hk,hl.trans h⟩
    · exact lt_irrefl _ (Finset.mem_filter.mp (hn
        (show i ∈ below j from Finset.mem_filter.mpr ⟨hi,h⟩))).2
  refine ⟨rank,?_,?_⟩
  · intro i hi j hj hij
    rcases lt_trichotomy (v i) (v j) with h|h|h
    · exact ((hmono i j hi h).ne hij).elim
    · exact hinj hi hj h
    · exact ((hmono j i hj h).ne hij.symm).elim
  intro i hi j _ hr
  by_contra! h
  have hsub : below j ⊆ insert i (below i) := by
    intro k hk
    obtain ⟨hk,hk'⟩ := Finset.mem_filter.mp hk
    rcases lt_or_ge (v k) (v i) with hlt|hle
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hk,hlt⟩)
    have heq : v i = v k := hle.eq_or_lt.resolve_right (fun hlt =>
      hk'.not_ge (h k hk hlt))
    exact Finset.mem_insert.mpr (.inl (hinj hk hi heq.symm))
  have hcard : rank j ≤ rank i + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  omega

/-- Charge all profitable interfaces once, allowing their replacement
patches to overlap at consecutive long bins. No measurable enumeration
or measurable choice of improvements is required. -/
theorem count_improvements {ι : Type*} {s : Finset ι}
    {a v b g : ι → ℝ} {ε : ℝ}
    (hfit : NearMax w ε (criterion α z X) D)
    (hc : ∀ i ∈ s, Cut D d (a i) (v i) (b i) (g i))
    (hinj : InjOn v (s : Set ι))
    (hg : ∀ i ∈ s, ∃ E, Feasible w (a i) (g i) E ∧
      criterion α z X (cells (a i) (v i) (b i) (g i)) + η < criterion α z X E) :
    (s.card : ℝ)*η ≤ 2*ε := by
  obtain ⟨rank,hi,hmid⟩ := ranks hinj
  refine ShapeSlack.count_improvements (D := fun i => cells (a i) (v i) (b i) (g i))
    hfit hi (fun i h => (hc i h).subset) (fun i h => (hc i h).piece hfit.valid.1) ?_ hg
  intro i hi j hj h
  obtain ⟨k,hk,h₁,h₂⟩ := hmid i hi j hj h
  exact (hc i hi).alternate (hc k hk) (hc j hj) hfit.valid.1 h₁ h₂

end OracleCount.Penalised.Extreme.Fast.ShapeInterface
