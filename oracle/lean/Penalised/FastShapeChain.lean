module
public import Penalised.FastShapeIsolate
public import Penalised.FastShapeReplace
import BorelCounts.Marked
import Mathlib.Tactic

/-! Starting at any buffered long bin, a block of m consecutive long bins
and the intervening shorts fits in a deterministic window of length 16mBh.
The isolation property is needed only at the visited endpoints. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeChain
open Set ShapeReplace ShapeIsolate

variable {n m : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Bins}
    {w α z p q h L B δ K l r t : ℝ}

/-- Advance to the next long bin, keeping the intervening short if present. -/
theorem step (hfit : NearMax w 1 (criterion α z X) D)
    (shape : Shape f X D p q h L B δ z K) (hq : q ≤ 1)
    (hcut : h/L^6 < δ*h) (hw : 0 < w) (hB : 1 ≤ B) (hh : 0 < h)
    (he : (l,r) ∈ D) (hlo : δ*h ≤ r-l)
    (hl : p ≤ l-32*(B*h)) (hr : l+48*(B*h) ≤ q) :
    ∃ x y F, (x,y) ∈ D ∧ δ*h ≤ y-x ∧ l < x ∧ x ≤ l+16*(B*h) ∧
      F ⊆ D ∧ Piece l x F ∧ (l,r) ∈ F ∧
      (F.filter fun e => δ*h ≤ e.2-e.1).card = 1 ∧
      (F.filter fun e => ¬ δ*h ≤ e.2-e.1).card ≤ 1 ∧
      ∀ e ∈ F, e.2-e.1 < δ*h → e.2-e.1 ≤ h/L^6 := by
  have hs := mul_pos (zero_lt_one.trans_le hB) hh
  have hlt : l < r := sub_pos.mp (hw.trans_le (hfit.valid.2 _ he))
  have hlong := (shape l r he l (left_mem_Icc.mpr hlt.le) hl
    (by linarith only [hs,hr])).resolve_right fun h => (h.1.trans_lt hcut).not_ge hlo
  obtain ⟨⟨x,b⟩,hb,hx⟩ := hfit.valid.1.next he (show r < 1 by
    linarith only [hlong.2,hs,hr,hq])
  change x = r at hx
  subst x
  have hrb : r < b := (hfit.valid.1.proper _ hb).2.1
  have h₁ : Piece l r {(l,r)} := Patch.singleton hlt trivial trivial
  rcases shape r b hb r (left_mem_Icc.mpr hrb.le)
      (by linarith only [hl,hlt]) (by linarith only [hlong.2,hr,hs]) with H|H
  · refine ⟨r,b,{(l,r)},hb,H.1,hlt,by linarith only [hlong.2,hs],
      Finset.singleton_subset_iff.mpr he,h₁,Finset.mem_singleton_self _,?_,?_,?_⟩
    · simp [Finset.filter_singleton,hlo]
    · simp [Finset.filter_singleton,hlo.not_gt]
    · intro e h
      obtain rfl := Finset.mem_singleton.mp h
      exact fun h => (hlo.not_gt h).elim
  obtain ⟨a,d,_,_,_,hd,_,hld⟩ := H.2.2
  have h₂ : Piece r b {(r,b)} := Patch.singleton hrb trivial trivial
  have hshort := H.1.trans_lt hcut
  refine ⟨b,d,{(l,r)} ∪ {(r,b)},hd,hld,hlt.trans hrb,
    by linarith only [hlong.2,hlo,hshort],
    Finset.union_subset (Finset.singleton_subset_iff.mpr he) (Finset.singleton_subset_iff.mpr hb),
    h₁.append h₂ hlt.le hrb.le,by simp,?_,?_,?_⟩
  · simp [Finset.filter_insert,Finset.filter_singleton,hlo,hshort.not_ge]
  · simp [Finset.filter_insert,Finset.filter_singleton,hlo.not_gt,hshort]
  · intro e h
    rcases Finset.mem_union.mp h with h|h
    · obtain rfl := Finset.mem_singleton.mp h
      exact fun h => (hlo.not_gt h).elim
    · obtain rfl := Finset.mem_singleton.mp h
      exact fun _ => H.1

private theorem split_card {F E : Bins} (disj : Disjoint F E)
    (P : ℝ × ℝ → Prop) [DecidablePred P] :
    ((F ∪ E).filter P).card = (F.filter P).card + (E.filter P).card := by
  rw [Finset.filter_union,Finset.card_union_of_disjoint
    (disj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

/-- A block ending at the last long bin has strictly fewer shorts than longs. -/
theorem between (hfit : NearMax w 1 (criterion α z X) D)
    (shape : Shape f X D p q h L B δ z K) (hq : q ≤ 1)
    (hcut : h/L^6 < δ*h) (hw : 0 < w) (hB : 1 ≤ B) (hh : 0 < h)
    (hm : 1 ≤ m) (he : (l,r) ∈ D) (hlo : δ*h ≤ r-l)
    (hl : p ≤ l-32*(B*h)) (hr : l+(32+16*(m:ℝ))*(B*h) ≤ q) :
    ∃ b E, E ⊆ D ∧ Piece l b E ∧ b ≤ l+16*(m:ℝ)*(B*h) ∧ (l,r) ∈ E ∧
      (E.filter fun e => δ*h ≤ e.2-e.1).card = m ∧
      (E.filter fun e => ¬ δ*h ≤ e.2-e.1).card < m ∧
      ∀ e ∈ E, e.2-e.1 < δ*h → e.2-e.1 ≤ h/L^6 := by
  have hs := mul_pos (zero_lt_one.trans_le hB) hh
  induction m generalizing l r with
  | zero => omega
  | succ m ih =>
    push_cast at hr
    have hspace : l+48*(B*h) ≤ q := by
      linarith only [hr,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hs.le]
    by_cases hzero : m = 0
    · subst m
      have hlt : l < r := (hfit.valid.1.proper _ he).2.1
      have hlong := (shape l r he l (left_mem_Icc.mpr hlt.le) hl
        (by linarith only [hs,hspace])).resolve_right fun h => (h.1.trans_lt hcut).not_ge hlo
      refine ⟨r,{(l,r)},Finset.singleton_subset_iff.mpr he,Patch.singleton hlt trivial trivial,
        ?_,Finset.mem_singleton_self _,?_,?_,?_⟩
      · push_cast
        linarith only [hlong.2,hs]
      · simp [Finset.filter_singleton,hlo]
      · simp [Finset.filter_singleton,hlo.not_gt]
      · intro e h
        obtain rfl := Finset.mem_singleton.mp h
        exact fun h => (hlo.not_gt h).elim
    obtain ⟨x,y,F,hxy,hlong,hlt,hx,hF,pF,heF,hFl,hFs,hFw⟩ :=
      step hfit shape hq hcut hw hB hh he hlo hl hspace
    obtain ⟨b,E,hE,pE,hb,heE,hEl,hEs,hEw⟩ :=
      ih (by omega) hxy hlong (by linarith only [hl,hlt]) (by linarith only [hr,hx])
    have hxb : x ≤ b := ((pE.proper _ heE).2.1.trans_le (pE.proper _ heE).2.2).le
    refine ⟨b,F ∪ E,Finset.union_subset hF hE,pF.append pE hlt.le hxb,
      ?_,Finset.mem_union_left _ heF,?_,?_,?_⟩
    · push_cast
      linarith only [hx,hb]
    · rw [split_card (pF.disjoint pE),hFl,hEl]
      omega
    · rw [split_card (pF.disjoint pE)]
      omega
    · intro e h
      exact (Finset.mem_union.mp h).elim (hFw e) (hEw e)

/-- Every buffered long bin starts a contiguous piece with exactly m longs. -/
theorem chain (hfit : NearMax w 1 (criterion α z X) D)
    (shape : Shape f X D p q h L B δ z K) (hq : q ≤ 1)
    (hcut : h/L^6 < δ*h) (hw : 0 < w) (hB : 1 ≤ B) (hh : 0 < h)
    (hm : 1 ≤ m) (he : (l,r) ∈ D) (hlo : δ*h ≤ r-l)
    (hl : p ≤ l-32*(B*h)) (hr : l+(32+16*(m:ℝ))*(B*h) ≤ q) :
    ∃ b E, E ⊆ D ∧ Piece l b E ∧ b ≤ l+16*(m:ℝ)*(B*h) ∧ (l,r) ∈ E ∧
      (E.filter fun e => δ*h ≤ e.2-e.1).card = m ∧
      (E.filter fun e => ¬ δ*h ≤ e.2-e.1).card ≤ m ∧
      ∀ e ∈ E, e.2-e.1 < δ*h → e.2-e.1 ≤ h/L^6 := by
  obtain ⟨b,E,hE,pE,hb,heE,hEl,hEs,hEw⟩ :=
    between hfit shape hq hcut hw hB hh hm he hlo hl hr
  exact ⟨b,E,hE,pE,hb,heE,hEl,hEs.le,hEw⟩

/-- A point in the bin suffices with an extra 8Bh of left margin. -/
theorem meeting (hfit : NearMax w 1 (criterion α z X) D)
    (shape : Shape f X D p q h L B δ z K) (hq : q ≤ 1)
    (hcut : h/L^6 < δ*h) (hw : 0 < w) (hB : 1 ≤ B) (hh : 0 < h)
    (hm : 1 ≤ m) (he : (l,r) ∈ D) (hlo : δ*h ≤ r-l)
    (ht : t ∈ Icc l r) (hl : p ≤ t-40*(B*h)) (hr : t+(32+16*(m:ℝ))*(B*h) ≤ q) :
    ∃ b E, E ⊆ D ∧ Piece l b E ∧ b ≤ l+16*(m:ℝ)*(B*h) ∧ (l,r) ∈ E ∧
      (E.filter fun e => δ*h ≤ e.2-e.1).card = m ∧
      (E.filter fun e => ¬ δ*h ≤ e.2-e.1).card ≤ m ∧
      ∀ e ∈ E, e.2-e.1 < δ*h → e.2-e.1 ≤ h/L^6 := by
  have hs := mul_pos (zero_lt_one.trans_le hB) hh
  have hlong := (shape l r he t ht (by linarith only [hl,hs])
    (by linarith only [hr,mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hs.le])).resolve_right
      fun h => (h.1.trans_lt hcut).not_ge hlo
  exact chain hfit shape hq hcut hw hB hh hm he hlo
    (by linarith only [hl,ht.2,hlong.2]) (by linarith only [hr,ht.1])

end OracleCount.Penalised.Extreme.Fast.ShapeChain
