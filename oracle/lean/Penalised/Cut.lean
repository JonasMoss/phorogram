module

public import Penalised.Tilt
import Mathlib.Tactic

/-! Common cuts allow exchange of the two right pieces at no total cost.
Only the existence of optimal tilings through the cut is required. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

def HasCut (a b t : ℝ) (l : List Bin) : Prop :=
  ∃ u v, Tiles a t u ∧ Tiles t b v ∧ l = u ++ v

theorem HasCut.tiles {a b t : ℝ} {l : List Bin} (h : HasCut a b t l) : Tiles a b l := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact hu.join hv

def AttainsCut (W : Path) (θ p q : ℝ) (n : ℕ) (t : ℝ) : Prop :=
  ∃ l, HasCut 0 n t l ∧ value θ p q n W = total (cost W θ p q) l

/-- Absolute coordinates and a general additive objective. -/
def CutMinimum (F : Bin → ℝ) (a b t z : ℝ) : Prop :=
  (∀ l, Tiles a b l → z ≤ total F l) ∧
    ∃ l, HasCut a b t l ∧ z = total F l

variable {F : Bin → ℝ} {a b c d t x y z v : ℝ}

theorem CutMinimum.exchange (hx : CutMinimum F a c t x) (hy : CutMinimum F b d t y)
    (hz : ∀ l, Tiles a d l → z ≤ total F l) (hv : ∀ l, Tiles b c l → v ≤ total F l) :
    z + v ≤ x + y := by
  obtain ⟨l,⟨l₁,l₂,hl₁,hl₂,rfl⟩,rfl⟩ := hx.2
  obtain ⟨k,⟨k₁,k₂,hk₁,hk₂,rfl⟩,rfl⟩ := hy.2
  refine (add_le_add (hz _ (hl₁.join hk₂)) (hv _ (hk₁.join hl₂))).trans_eq ?_
  simp only [total, List.map_append, List.sum_append]
  ring

theorem CutMinimum.cancel (hx : CutMinimum F a c t x) (hy : CutMinimum F b d t y)
    (hz : CutMinimum F a d t z) (hv : CutMinimum F b c t v) :
    x - z - v + y = 0 := by
  linarith [hx.exchange hy hz.1 hv.1, hz.exchange hv hx.1 hy.1]

theorem Tiles.unshift {l : List Bin} (h : Tiles a b l) (m : ℕ) :
    ∃ k, Tiles (a-m) (b-m) k ∧ l = k.map (translate m) := by
  induction h with
  | nil => exact ⟨[], .nil _, rfl⟩
  | @cons a b c l hab _ ih =>
    obtain ⟨k,hk,rfl⟩ := ih
    exact ⟨(a-m,b-m)::k, .cons (by linarith) hk, by simp [translate]⟩

theorem HasCut.translate_right {l : List Bin} (h : HasCut a b t l) (m : ℕ) :
    HasCut (a+m) (b+m) (t+m) (l.map (translate m)) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact ⟨_, _, hu.translate_right m, hv.translate_right m, List.map_append⟩

variable {W : Path} {θ p q : ℝ} {n : ℕ}

theorem AttainsCut.minimum (h : AttainsCut W θ p q n t) :
    CutMinimum (cost W θ p q) 0 n t (value θ p q n W) :=
  ⟨fun _ hl => value_le _ _ _ W hl,h⟩

theorem AttainsCut.shift_minimum (m : ℕ) (h : AttainsCut (shift m W) θ p q n (t-m)) :
    CutMinimum (cost W θ p q) m (↑(n+m) : ℝ) t (value θ p q n (shift m W)) := by
  constructor
  · intro l hl
    obtain ⟨k,hk,rfl⟩ := hl.unshift m
    rw [sub_self, Nat.cast_add, add_sub_cancel_right] at hk
    rw [hk.translate_total le_rfl]
    exact value_le _ _ _ _ hk
  · obtain ⟨l,hl,he⟩ := h
    have ht := hl.translate_right m
    rw [zero_add, sub_add_cancel, ← Nat.cast_add] at ht
    exact ⟨_, ht, he.trans (hl.tiles.translate_total le_rfl m W θ p q).symm⟩

/-- The second difference with both endpoint shifts realised on the same path. -/
theorem common_cut_cancel (W : Path) (θ p q : ℝ) (n : ℕ) {t : ℝ}
    (h02 : AttainsCut W θ p q (n+2) t)
    (h01 : AttainsCut W θ p q (n+1) t)
    (h12 : AttainsCut (shift 1 W) θ p q (n+1) (t-1))
    (h11 : AttainsCut (shift 1 W) θ p q n (t-1)) :
    value θ p q (n+2) W - value θ p q (n+1) W -
      value θ p q (n+1) (shift 1 W) + value θ p q n (shift 1 W) = 0 := by
  have h₁ := AttainsCut.shift_minimum (W := W) (n := n) (t := t) 1
    (by simpa only [Nat.cast_one] using h11)
  have h₂ := AttainsCut.shift_minimum (W := W) (n := n+1) (t := t) 1
    (by simpa only [Nat.cast_one] using h12)
  exact h02.minimum.cancel h₁ h01.minimum h₂

end OracleCount.Penalised.Local
