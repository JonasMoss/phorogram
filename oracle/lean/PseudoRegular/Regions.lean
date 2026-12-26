module

public import PseudoRegular.Defs
import Mathlib.Tactic

/-! Locate both ends of a regular region by walking from an interior knot. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {B : Bins} {x d : ℝ}

def Linked (B : Bins) (x d : ℝ) : Prop :=
  (x-d,x) ∈ B ∧ (x,x+d) ∈ B

def Interior (B : Bins) (x : ℝ) : Prop := ∃ d, Linked B x d

theorem Linked.bounds (h : Linked B x d) (hb : FreePartition B) :
    0 < x ∧ x < 1 ∧ 0 < d := by
  obtain ⟨a,b,_⟩ := hb.proper _ h.1
  obtain ⟨_,c,e⟩ := hb.proper _ h.2
  dsimp at *
  exact ⟨a.trans_lt b, c.trans_le e, by linarith⟩

theorem Linked.unique (h : Linked B x d) (hb : FreePartition B)
    {u : ℝ} (hu : Linked B x u) : d = u := by
  have hd := (h.bounds hb).2.2
  have hv := (hu.bounds hb).2.2
  rcases hb.sep _ h.2 _ hu.2 with a|a|a
  · exact add_left_cancel (congrArg Prod.snd a : x + d = x + u)
  · change x + d ≤ x at a
    linarith
  · change x + u ≤ x at a
    linarith

open Classical in
def countToEnd (B : Bins) (x d : ℝ) : ℕ :=
  if h : ∃ n : ℕ, ¬ Interior B (x + n*d) then Nat.find h else 0

theorem count_exists (hb : FreePartition B) (x : ℝ) (hd : d ≠ 0) :
    ∃ n : ℕ, ¬ Interior B (x + n*d) := by
  rcases hd.lt_or_gt with h|h
  · obtain ⟨n,hn⟩ := exists_nat_gt (x / -d)
    have := (div_lt_iff₀ (by linarith : 0 < -d)).mp hn
    exact ⟨n, fun ⟨_,hl⟩ => by linarith [(hl.bounds hb).1]⟩
  · obtain ⟨n,hn⟩ := exists_nat_gt ((1-x) / d)
    have := (div_lt_iff₀ h).mp hn
    exact ⟨n, fun ⟨_,hl⟩ => by linarith [(hl.bounds hb).2.1]⟩

theorem count_zero (hx : ¬ Interior B x) (d : ℝ) : countToEnd B x d = 0 := by
  classical
  have h : ∃ n : ℕ, ¬ Interior B (x+n*d) := ⟨0,by simpa using hx⟩
  rw [countToEnd, dite_eq_left h, Nat.find_eq_zero]
  simpa using hx

theorem count_step (hb : FreePartition B) (hx : Interior B x) (hd : d ≠ 0) :
    countToEnd B x d = countToEnd B (x+d) d + 1 := by
  classical
  have h := count_exists hb x hd
  have h' := count_exists hb (x+d) hd
  rw [countToEnd, dite_eq_left h, countToEnd, dite_eq_left h']
  refine (Nat.find_eq_iff _).mpr ⟨?_, ?_⟩
  · rw [show x + ((Nat.find h' + 1 : ℕ) : ℝ) * d = x+d+Nat.find h'*d by push_cast; ring]
    exact Nat.find_spec h'
  · rintro (_|n) hn
    · simpa using hx
    · rw [show x + ((n+1 : ℕ) : ℝ) * d = x+d+n*d by push_cast; ring]
      exact Nat.find_min h' (Nat.lt_of_succ_lt_succ hn)

/-- A non-boundary knot reached by a step has the same spacing. -/
theorem Linked.right (h : Linked B x d) (hb : FreePartition B) (hi : Interior B (x+d)) :
    Linked B (x+d) d := by
  obtain ⟨u,hu⟩ := hi
  have hd := (h.bounds hb).2.2
  have hv := (hu.bounds hb).2.2
  suffices u = d by subst u; exact hu
  rcases hb.sep _ h.2 _ hu.1 with a|a|a
  · have he : x = x+d-u := congrArg Prod.fst a
    linarith
  · change x+d ≤ x+d-u at a
    linarith
  · change x+d ≤ x at a
    linarith

theorem Linked.left (h : Linked B x d) (hb : FreePartition B) (hi : Interior B (x-d)) :
    Linked B (x-d) d := by
  obtain ⟨u,hu⟩ := hi
  have hd := (h.bounds hb).2.2
  have hv := (hu.bounds hb).2.2
  suffices u = d by subst u; exact hu
  rcases hb.sep _ h.1 _ hu.2 with a|a|a
  · have he : x = x-d+u := congrArg Prod.snd a
    linarith
  · change x ≤ x-d at a
    linarith
  · change x-d+u ≤ x-d at a
    linarith

end OracleCount.PseudoRegular
