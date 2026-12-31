module
public import GridCounts.StableTollRunCross
import Mathlib.Tactic

/-! # Certifying a whole interval of expensive returns

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A single inequality between prefix savings controls the forced cost
and the cost of every overlapping edge exchange.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {G : ℕ → ℝ} {j K i a b d m n : ℕ} {C : ℝ}
variable {S : Set ℝ} {l r v H D e : ℝ} {x : ℕ → ℝ} {W : ℝ → ℝ}
variable {p s : ℕ} {y : ℕ → ℝ}
variable {F : ℝ → ℝ → ℝ} {k : ℕ}
variable {ρ M : ℝ}
variable {P : ℝ} {c : ℕ}

structure tollReach (S : Set ℝ) (W : ℝ → ℝ) (x : ℕ → ℝ) (j i d b : ℕ)
    (v P : ℝ) : Prop where
  pos : 0 < P
  first : i ≤ d
  next : d < b
  last : b ≤ j
  low : P + (tollGain S 0 x (fee W id v) d - tollGain S 0 x (fee W id v) i) <
    pinToll S 0 (x i) (x b) (fee W id v)

theorem tollReach.sub (h : tollReach S W x j i d b v P) (hx : Route S 0 r x j)
    (hs : (S ∩ Icc 0 r).Finite) (hia : i ≤ a) (hac : a ≤ c) (hcd : c ≤ d) :
    tollReach S W x j a c b v P := by
  refine ⟨h.pos,hac,hcd.trans_lt h.next,h.last,?_⟩
  have h₁ := hx.toll_gain_mono hs hcd (h.next.le.trans h.last) (fee W id v)
  have h₂ := hx.pinToll_later hs hia (hac.trans (hcd.trans h.next.le)) h.last W v
  linarith only [h.low,h₁,h₂]

theorem tollReach.pin (h : tollReach S W x j i d b v P) (hx : Route S 0 r x j)
    (hs : (S ∩ Icc 0 r).Finite) (hia : i ≤ a) (had : a ≤ d) :
    P < pinToll S 0 (x a) (x b) (fee W id v) := by
  simpa using (h.sub hx hs hia le_rfl had).low

theorem tollReach.cross (h : tollReach S W x j i d b v P) (hx : Route S 0 r x j)
    (hs : (S ∩ Icc 0 r).Finite) (hia : i ≤ a) (had : a < d)
    (hy : Route S 0 (x b) y m) (oy : BestPath S (fee W id v) y m)
    (hk : k < m) (h₁ : x a < y (k+1)) (h₂ : y k < x (a+1)) :
    P < visitCrossFee (fee W id v) (x a) (x (a+1)) (y k) (y (k+1)) := by
  have h₃ := (h.sub hx hs (le_refl i) (Nat.le_succ_of_le hia) had).low
  have h₄ := hx.toll_cross hs hia (had.trans h.next) h.last hy oy hk h₁ h₂
  linarith only [h₃,h₄]

theorem tollRun.reach (h : tollRun S W x j K i b v C D ρ) (hx : Route S 0 r x j)
    (hs : (S ∩ Icc 0 r).Finite) (hC : 0 < C) (hρ : 0 < ρ)
    (hid : i ≤ d) (hspan : (↑(d-i):ℝ) ≤ ρ*(↑(b-i)+K)) :
    tollReach S W x j i d b v (C/32*(↑(b-i)+K)) := by
  have hlt : d-i < b-i := Nat.cast_lt.mp (hspan.trans_lt (h.span hx hs hC hρ))
  have hdb : d < b := by omega
  have hpos : 0 < b-i := Nat.sub_pos_of_lt h.next
  exact ⟨by positivity,hid,hdb,h.peak.2.1,h.low hC hρ hid hdb.le hspan⟩

theorem tollReach.start (h : tollReach S W x j i d b v P) (hx : Route S 0 r x j)
    (hs : (S ∩ Icc 0 r).Finite) : 0 < i := by
  have hpin := h.pos.trans (h.pin hx hs le_rfl h.first)
  by_contra! hn
  have hi := Nat.eq_zero_of_le_zero hn
  subst i
  have h₀ := hx.slide_segment_part hs (Nat.zero_le 0) (Nat.zero_le j)
    (fun n _ hn => hx.mem _ (hn.trans (Nat.zero_le _))) (fee W id v)
  rw [hx.left] at h₀
  simp only [pathCost,Finset.Ico_self,sum_empty] at h₀
  rw [pinToll,hx.left,add_sub_cancel_right] at hpin
  exact hpin.not_ge h₀

/-- With an earlier left endpoint, subtract only the savings available
inside the enlarged segment. -/
theorem tollRun.earlier (h : tollRun S W x j K i b v C D ρ) (hx : Route S 0 r x j)
    (hs : (S ∩ Icc 0 r).Finite) (hC : 0 < C) (ha : a ≤ i)
    (hg : tollLocal S W x a b v ≤ C/32*(↑(b-i)+K)) :
    tollReach S W x j a i b v (C/32*(↑(b-i)+K)) := by
  have hpos : 0 < b-i := Nat.sub_pos_of_lt h.next
  refine ⟨by positivity,ha,h.next,h.peak.2.1,?_⟩
  have hf := hx.slide_segment_part hs h.next.le h.peak.2.1
    (fun n _ hn => hx.mem _ (hn.trans h.peak.2.1)) (fee W id v)
  have h₁ := pathCost_add (fee W id v) x (Nat.zero_le i) h.next.le
  have h₂ := pathCost_add (fee W id v) x (Nat.zero_le a) (ha.trans h.next.le)
  have h₃ := h.cost
  unfold pinToll at h₃ ⊢
  unfold tollLocal at hg
  unfold tollGain
  linarith only [hg,h₁,h₂,h₃,hf,show 0 ≤ C*K by positivity]

end OracleCount.GridCone
