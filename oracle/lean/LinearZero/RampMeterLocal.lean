module

public import LinearZero.RampMeterExpected
public import LinearZero.RampMeterStorage

/-! # Bit allowances inside a scan or reconstruction unit -/

@[expose] public section
namespace LinearZero.GridPath.Meter
open Adaptive
open Scan.Q.Bits (common starts Start)

variable {n b j t : ℕ} {Y : Fin n → ℚ}

/-- The partial sums computed before projection, including on a proposal
which fails the later legality check. -/
def SuffixBits (b W : ℕ) (w : Fin n → ℚ) : Prop :=
  ∀ i : ℕ, ∃ k : ℕ, k.size ≤ W ∧
    ((List.ofFn w).drop i).sum = (k : ℚ) / Approx.Bits.scale n b

theorem anchored_suffix (hn : 0 < n) (r : Job n t) (b : ℕ) :
    SuffixBits b (word n b t) (r.data.widths b r.len) := by
  let I := Approx.Bits.encode r.data r.len
  obtain ⟨_,hw,h⟩ := r.bounded hn b (s := (I.search b).out) List.mem_cons_self
  intro i
  have he := Approx.Bits.encode_eq hn r.masses r.offsets r.pos
  rw [suffix_eq]
  exact ⟨_,(h.subtotal (suffixSet n i)).trans hw,
    (Approx.Bits.Input.widths_sum hn he b _).1⟩

theorem free_suffix (hn : 0 < n) (e : ↥(Scan.Q.edges Y)) (b : ℕ) :
    let r := runJobs hn Y e
    SuffixBits b (word n b (common Y).size) (r.data.width b (2*r.data.p ⟨0,hn⟩)) := by
  obtain ⟨he,_,hw,h⟩ := free_bits hn e b
  intro r i
  refine ⟨_,(h.subtotal (suffixSet n i)).trans hw,?_⟩
  rw [suffix_eq]
  simp only [r,he,Nat.cast_sum,Finset.sum_div]

/-- Reserve a full descending search per prefix step, including zero,
and a quadratic comparison table per trial. -/
def scanSlots (n : ℕ) (s : Start) := (s.2.2+1)*(n+1)*(n+1)^2

/-- Allow recomputing the search per output, a full width vector per
frame, and linear count-list access per width. -/
def jobSlots (r : Job n t) (b : ℕ) := ((r.trace b).length+1)*(n+1)^3

theorem local_price (hn : 0 < n) (h : Query Y (denom n j))
    {s : Start} (hs : s ∈ starts Y) (r : Job n (common Y).size) :
    (scanSlots n s + jobSlots r (bits n j)) * (word n (bits n j) (common Y).size)^3 ≤
      20*300^3*unitCost n j := by
  let z := span n j
  have hz : n+1 ≤ z := by unfold z span; omega
  have hk := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hs).2).2
  have ha : scanSlots n s ≤ z*z*z^2 := by
    unfold scanSlots
    gcongr; omega
  have hv : (r.trace (bits n j)).length+1 ≤ 19*z := by
    apply (Nat.succ_le_succ (r.visits hn _)).trans
    have hc : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n)).le
    unfold Approx.Run.steps z span
    omega
  have hw : word n (bits n j) (common Y).size ≤ 300*z^2 := by
    apply (word_le ..).trans
    have := (Nat.size_le_size h.common_le).trans (denom_size hn j)
    unfold z span
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  calc
    _ ≤ (z*z*z^2 + 19*z*z^3) * (300*z^2)^3 := by unfold jobSlots; gcongr
    _ = 20*300^3*z^10 := by ring

end LinearZero.GridPath.Meter
