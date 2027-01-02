module
public import GridCounts.StableTollPatchRate
import Mathlib.Tactic

/-! # Uniform return costs over two full knot intervals

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The same high gain and low local cost work for every earlier
knot and every later endpoint. Maximality also bounds the cost above.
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

theorem tollPatch.gain (h : tollPatch S l W x j K s p v C)
    (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite) (hp : 0 < p)
    (ha : s-2*p ≤ a) (hab : a ≤ b) (hb : b ≤ s+2*p) :
    tollGain S l x (fee W id v) b - tollGain S l x (fee W id v) a ≤ 2*C*p := by
  obtain ⟨⟨_,_,hj,_,hh⟩,_⟩ := h
  have hm := hh (2*p) (by omega)
  rw [min_eq_left hj,Nat.cast_mul,Nat.cast_ofNat] at hm
  have hl := hx.toll_gain_mono hs ha (hab.trans (hb.trans hj)) (fee W id v)
  have hr := hx.toll_gain_mono hs hb hj (fee W id v)
  linarith only [hm,hl,hr]

theorem tollPatch.pair (h : tollPatch S l W x j K s p v C)
    (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite) (hp : 0 < p)
    (ha : s-2*p ≤ a) (ha' : a ≤ s-p) (hb : s+p ≤ b) (hb' : b ≤ s+2*p) :
    C*p/2 < pinToll S l (x a) (x b) (fee W id v) ∧
      pinToll S l (x a) (x b) (fee W id v) ≤ 2*C*p := by
  let F := fee W id v
  have hab : a ≤ b := by omega
  have hj := h.1.2.2.1
  have he := h.gain hx hs hp ha hab hb'
  obtain ⟨⟨_,_,_,hh,_⟩,hd⟩ := h
  have h₁ := hx.toll_gain_mono hs ha' (by omega) F
  have h₂ := hx.toll_gain_mono hs hb (hb'.trans hj) F
  have h₃ := hx.toll_local_mono hs ha hab hb' hj W v
  have h₄ := hx.slide_segment_part hs hab (hb'.trans hj)
    (fun n _ hn => hx.mem _ (hn.trans (hb'.trans hj))) F
  have h₅ := pathCost_add F x (Nat.zero_le a) hab
  unfold tollGain tollLocal pinToll at *
  unfold F at *
  constructor <;> linarith only [he,hh,hd,h₁,h₂,h₃,h₄,h₅]

theorem tollPatch.avoid (h : tollPatch S l W x j K s p v C)
    (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite) (hp : 0 < p)
    (hb : s+p ≤ b) (hb' : b ≤ s+2*p)
    (hy : Route S l (x b) y m)
    (hc : pathCost (fee W id v) y 0 m ≤ segmentValue S l (x b) (fee W id v) + C*p/2)
    (ha : s-2*p ≤ a) (ha' : a ≤ s-p) : ¬ UsesSite y m (x a) := by
  intro hya
  have hbj := hb'.trans h.1.2.2.1
  have hab : a ≤ b := by omega
  have haj := hab.trans hbj
  have hh := (hx.pinToll_min hs ⟨a,haj,rfl⟩ ⟨b,hbj,rfl⟩
    (hx.mono.monotoneOn haj hbj hab) (fee W id v)).2 (mem_routeCosts.mpr ⟨y,m,hy,hya,rfl⟩)
  exact (h.pair hx hs hp ha ha' hb hb').1.not_ge (le_of_add_le_add_left (hh.trans hc))

end OracleCount.GridCone
