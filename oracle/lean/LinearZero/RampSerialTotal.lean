module

public import LinearZero.RampSerialTicks

/-! # Expected elementary data operations in reconstruction -/

open MeasureTheory
open scoped ENNReal
@[expose] public section
namespace LinearZero.GridPath.Meter.Serial
open Adaptive FreeCuts GapIntegral
open Approx.Bits (Frame encode)
open Scan.Q.Bits (common)

variable {n t : ℕ} {Y : Fin n → ℚ}

/-- Compute one vector at every visited frame and once more for output. -/
def anchorCost (r : Job n t) (b : ℕ) :=
  let I := encode r.data r.len
  let frames := (I.search b).out :: r.trace b
  (frames.map fun s => ∑ i : Fin n, (atFrame I b (word n b t) s i).units).sum

theorem anchor_le (hn : 0 < n) (r : Job n t) (b : ℕ) :
    anchorCost r b ≤ ((r.trace b).length+1) * (n*(255*(word n b t)^3)) := by
  let I := encode r.data r.len
  unfold anchorCost
  apply (List.sum_le_length_nsmul _ (n*(255*(word n b t)^3)) ?_).trans
  · simp
  intro a ha
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
  have h : s ∈ r.trace b := by
    rcases List.mem_cons.mp hs with rfl|h
    · exact List.mem_cons_self
    exact h
  simpa using Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n))
    (fun i => (atFrame I b (word n b t) s i).units) (255*(word n b t)^3)
    (fun i _ => (anchored_tick hn r h i).2)

def allAnchors (jobs : Jobs n) (b : ℕ) (Y : Fin n → ℚ) :=
  ∑ e : ↥(Scan.Q.edges Y), anchorCost (jobs Y e) b

def allFree (hn : 0 < n) (b : ℕ) (Y : Fin n → ℚ) :=
  ∑ e : ↥(Scan.Q.edges Y), ∑ i : Fin n, (freeTick hn e b i).units

def tickCost (hn : 0 < n) (b : ℕ) (Y : Fin n → ℚ) :=
  allAnchors (runJobs hn) b Y + allAnchors (secondJobs hn) b Y + allFree hn b Y

private theorem sum_bound (jobs : Jobs n) (b : ℕ) (Y : Fin n → ℚ)
    (f : ↥(Scan.Q.edges Y) → ℕ)
    (h : ∀ e, f e ≤ (((jobs Y e).trace b).length+1) *
      (n*(255*(word n b (common Y).size)^3))) :
    ∑ e, f e ≤ 255 * work jobs b Y := by
  apply (Finset.sum_le_sum (fun e _ => h e)).trans
  rw [← Finset.sum_mul]
  unfold work slots
  generalize pointCount Y = p
  generalize (∑ e : ↥(Scan.Q.edges Y), (((jobs Y e).trace b).length+1)) = r
  generalize word n b (common Y).size = W
  ring_nf
  omega

def tickConstant := 3*255*(70000*300^3)

theorem tick_price (hn : 0 < n) : PriceBound (tickCost hn) tickConstant 13 := by
  intro b Y D h
  have ha (jobs : Jobs n) : allAnchors jobs b Y ≤ 255*work jobs b Y :=
    sum_bound jobs b Y _ (fun _ => anchor_le hn _ _)
  have hf : allFree hn b Y ≤ 255*work (runJobs hn) b Y := by
    apply sum_bound
    intro e
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    simpa using Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n))
      (fun i => (freeTick hn e b i).units) (255*(word n b (common Y).size)^3)
      (fun i _ => (free_tick hn e b i).2)
  have h1 := work_bound hn (runJobs hn) b Y D h
  have h2 := work_bound hn (secondJobs hn) b Y D h
  unfold tickCost tickConstant
  rw [mul_assoc (3*255)]
  have := ha (runJobs hn)
  have := ha (secondJobs hn)
  omega

theorem expected_ticks (hn : 0 < n) {p : ℝ → ℝ} {M : ℝ} {J : ℕ} (hp : IsDensity p)
    (hM : 0 ≤ M) (hden : ∀ᵐ x ∂volume, p x ≤ M) (hJ : 2*n*M ≤ (2:ℝ)^J) :
    (∫⁻ X, totalPrice (solver (generate hn)) (tickCost hn) X ∂sampleLaw p n) ≤
      ENNReal.ofReal ((factor n tickConstant 13:ℝ) * (base n + 1 + (J:ℝ))^13 *
        (1+J+moment 13)) :=
  expected_price hn (solver_sound hn) hp hM hden hJ (tick_price hn)

end LinearZero.GridPath.Meter.Serial
