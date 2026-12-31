module
public import BestWidth.Floor
public import Penalised.Peak
import Mathlib.Tactic

/-! Cuts of a tiling with a least width, and improvements between cuts, made in many blocks at once. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {d d' L R a b c s t τ : ℝ} {l u w m : List Bin}

theorem Wide.join (h : Wide d a b l) (h' : Wide d b c m) : Wide d a c (l++m) := by
  induction h with
  | nil => exact h'
  | cons hab _ ih => exact .cons hab (ih h')

theorem Wide.tail (h : Wide d a c (l++m)) (h' : Wide d a b l) : Wide d b c m := by
  induction h' with
  | nil => exact h
  | cons hab _ ih => cases h with | cons _ h => exact ih h

theorem Wide.tiles_one (h : Wide d a b l) (hd : 1 ≤ d) : Tiles a b l := by
  induction h with
  | nil => exact .nil _
  | cons hab _ ih => exact .cons (by linarith) ih

theorem Tiles.wide_one (h : Tiles a b l) : Wide 1 a b l := by
  induction h with
  | nil => exact .nil _
  | cons hab _ ih => exact .cons hab ih

theorem total_append (F : Bin → ℝ) (l m : List Bin) : total F (l++m) = total F l+total F m := by
  simp [total]

/-- The tiling l has a cut at τ. -/
def CutAt (d L R τ : ℝ) (l : List Bin) : Prop := ∃ u w, Wide d L τ u ∧ Wide d τ R w ∧ l = u++w

/-- Between two cuts there is a tiling. -/
theorem between (hd : 0 < d) (hτ : τ < s) (hs : CutAt d L R s l)
    (ht : CutAt d L R τ l) : ∃ u m w, Wide d L τ u ∧ Wide d τ s m ∧ Wide d s R w ∧ l = u++m++w := by
  obtain ⟨u1,w1,h1,h2,rfl⟩ := ht
  obtain ⟨u2,w2,h3,h4,e⟩ := hs
  rcases List.append_eq_append_iff.mp e with ⟨m,rfl,rfl⟩|⟨m,rfl,rfl⟩
  · exact ⟨u1,m,w2,h1,h3.tail h1,h4,by simp⟩
  · exact absurd ((h1.tail h3).le hd.le) (not_le.mpr hτ)

/-- **Improve in many blocks at once.** The numbers s j < t j are cuts of l in the j-th block of length D, for the
good j. If the piece between them can be improved by g j, so can the whole, by the sum. -/
theorem improve (F : Bin → ℝ) {D : ℝ} (hd : 0 < d') (hdd : d ≤ d') (good : ℕ → Prop) [DecidablePred good]
    (s t g : ℕ → ℝ) (hb : ∀ j, good j → D*j ≤ s j ∧ s j < t j ∧ t j ≤ D*(j+1)) (N : ℕ) :
    ∀ (T : ℝ) (l : List Bin), Wide d' 0 T l →
    (∀ j < N, good j → CutAt d' 0 T (s j) l ∧ CutAt d' 0 T (t j) l) →
    (∀ j < N, good j → ∀ u m w, l = u++m++w → Wide d' (s j) (t j) m →
      ∃ m', Wide d (s j) (t j) m' ∧ total F m' ≤ total F m-g j) →
    ∃ l', Wide d 0 T l' ∧ total F l' ≤ total F l-∑ j ∈ Finset.range N, if good j then g j else 0 := by
  induction N with
  | zero => exact fun T l hl _ _ => ⟨l,hl.mono hdd,by simp⟩
  | succ N ih =>
    intro T l hl hc hi
    by_cases hN : good N
    · obtain ⟨c1,c2⟩ := hc N N.lt_succ_self hN
      obtain ⟨b1,b2,b3⟩ := hb N hN
      obtain ⟨u,m,w,h1,h2,h3,rfl⟩ := between hd b2 c2 c1
      obtain ⟨m',hm,hm'⟩ := hi N N.lt_succ_self hN u m w rfl h2
      have sub (τ : ℝ) (h : τ < s N) (hτ : CutAt d' 0 T τ (u++m++w)) : CutAt d' 0 (s N) τ u := by
        obtain ⟨u1,w1,g1,g2,e⟩ := hτ
        rw [List.append_assoc] at e
        rcases List.append_eq_append_iff.mp e with ⟨x,rfl,_⟩|⟨x,rfl,_⟩
        · exact absurd ((g1.tail h1).le hd.le) (not_le.mpr h)
        · exact ⟨u1,x,g1,h1.tail g1,rfl⟩
      have before (j : ℕ) (hj : j < N) (h : good j) : t j ≤ s N := by
        have h4 : ((j:ℝ)+1) ≤ N := by exact_mod_cast hj
        have : 0 ≤ D := by nlinarith [hb N hN]
        nlinarith [(hb j h).2.2]
      have cut_end : CutAt d' 0 (s N) (s N) u := ⟨u,[],h1,.nil _,by simp⟩
      obtain ⟨u',hu,hu'⟩ := ih (s N) u h1
        (fun j hj h => by
          have h4 := before j hj h
          have h5 := (hb j h).2.1
          have h6 := hc j (hj.trans N.lt_succ_self) h
          refine ⟨sub _ (h5.trans_le h4) h6.1,?_⟩
          rcases h4.lt_or_eq with h7|h7
          · exact sub _ h7 h6.2
          · rw [h7]; exact cut_end)
        (fun j hj h u1 m1 w1 e hm1 => hi j (hj.trans N.lt_succ_self) h u1 m1 (w1++(m++w)) (by rw [e]; simp) hm1)
      refine ⟨u'++m'++w,(hu.join hm).join (h3.mono hdd),?_⟩
      rw [Finset.sum_range_succ,ite_eq_left hN]
      simp only [total_append]
      linarith
    · obtain ⟨l',h1,h2⟩ := ih T l hl (fun j hj => hc j (hj.trans N.lt_succ_self))
        fun j hj => hi j (hj.trans N.lt_succ_self)
      exact ⟨l',h1,by rw [Finset.sum_range_succ,ite_eq_right hN]; simpa using h2⟩

end OracleCount.BestWidth
