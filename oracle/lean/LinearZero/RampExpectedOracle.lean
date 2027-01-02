module

public import LinearZero.RampProposals

/-!
# Arithmetic charges of the proposed ramp oracle

The second anchored attempt and the free-start evaluation are charged
even on edges where they are unnecessary. The polynomial bound on a
single batch is independent of the accuracy of the proposals.
-/

open MeasureTheory
@[expose] public section
namespace LinearZero.GridPath
open Adaptive LossBits FreeCuts GapIntegral
open Scan.Q.Bits (common)
open Approx.Bits (encode encode_eq lengthBits Frame Input)

variable {n : ℕ} {Y : Fin n → ℚ}

theorem first_mass (hn : 0 < n) (e : ↥(Scan.Q.edges Y)) :
    0 < (runJobs hn Y e).data.p ⟨0,hn⟩ := by
  let a := e.val.1.2
  let z := e.val.2.1.2
  let cs := e.val.2.2
  let f := fun k => ((a :: cs) ++ [z]).getD k z
  have h : ((a :: cs) ++ [z]).Pairwise (· < ·) :=
    (valid_counts (Finset.mem_filter.mp e.property).2.2.2.2).1
  have lt : f 0 < f 1 := by
    unfold f
    generalize cs = u at h ⊢
    cases u with
    | nil => simpa [List.getD] using h
    | cons c t =>
      simp only [List.cons_append,List.pairwise_cons] at h
      simpa [List.getD] using h.1 c (by simp)
  change 0 < ((f 1 - f 0 : ℕ):ℚ) / n
  exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt lt) (by positivity)

/-- A singleton bracket with midpoint 2P/n allows reuse of the same
integer square root as in an anchored run. -/
def freeFrame (hn : 0 < n) (I : Input n) : Frame :=
  let m := 2 * I.P ⟨0,hn⟩ * n
  ⟨m,m,1⟩

theorem free_bits (hn : 0 < n) (e : ↥(Scan.Q.edges Y)) (b : ℕ) :
    let j := runJobs hn Y e
    let I := encode j.data j.len
    let s := freeFrame hn I
    (∀ i, j.data.width b (2*j.data.p ⟨0,hn⟩) i =
      (I.ticks b s i:ℚ) / Approx.Bits.scale n b) ∧
    ∃ w ≤ word n b (common Y).size, I.Bounded b w s := by
  intro j I s
  have he : Approx.Bits.Encodes I j.data j.len :=
    encode_eq hn j.masses j.offsets j.pos
  have hpos : 0 < I.P ⟨0,hn⟩ := by
    have hp : 0 < j.data.p ⟨0,hn⟩ := first_mass hn e
    rw [he.mass] at hp
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hp
  have hg : s.Good n := by
    have hle := Nat.mul_le_mul_right n (Input.mass_le hn he ⟨0,hn⟩)
    refine ⟨Nat.zero_lt_one,?_,le_rfl,?_⟩
    · change 0 < 2 * I.P ⟨0,hn⟩ * n
      positivity
    · change 2 * I.P ⟨0,hn⟩ * n ≤ 25*n^2*1
      nlinarith
  have hm : s.mid n = 2*j.data.p ⟨0,hn⟩ := by
    rw [he.mass]
    simp only [s,freeFrame,Frame.mid,Frame.l,Frame.u]
    push_cast
    field_simp
    ring
  have hC (i) : I.C i ≤ 4*n := by
    have h := j.small i
    rw [he.offset,div_le_iff₀ (by positivity)] at h
    exact_mod_cast h
  refine ⟨fun i => by rw [← hm]; exact Input.width_eq hn he b hg i,
    Approx.Bits.budget n b (lengthBits j.len), ?_,?_⟩
  · apply le_trans _ (word_bounds n b (common Y).size).2.1
    have := j.lengthBits
    unfold Approx.Bits.budget Approx.Bits.word
    gcongr
  · exact Input.bounded hn he hC (le_max_left ..) (le_max_right ..) b hg
      (one_le_pow₀ (by decide))

def extra (hn : 0 < n) (b : ℕ) (Y : Fin n → ℚ) :=
  (n+1) * (∑ e : ↥(Scan.Q.edges Y), (((secondJobs hn Y e).trace b).length + 2)) *
    (word n b (common Y).size)^3

def charge (hn : 0 < n) (b : ℕ) (Y : Fin n → ℚ) :=
  price hn (generate hn) b Y + extra hn b Y

def coefficient := constant + 2*(70000 * 300^3)

theorem charge_bound (hn : 0 < n) : PriceBound (charge hn) coefficient 16 := by
  intro b Y D h
  have he : extra hn b Y ≤ 2 * work (secondJobs hn) b Y := by
    unfold extra work slots
    rw [← mul_assoc, mul_left_comm 2]
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    rw [mul_add,Finset.mul_sum]
    refine le_add_left (Finset.sum_le_sum fun e _ => ?_)
    omega
  unfold charge coefficient
  rw [add_mul]
  refine Nat.add_le_add (price_bound hn (sparse hn) b Y D h) (he.trans ?_)
  rw [mul_assoc]
  refine Nat.mul_le_mul_left _ ((work_bound hn (secondJobs hn) b Y D h).trans ?_)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))

/-- One accuracy hypothesis for the actual executable proposals. This
does not account for every operation of the proposal generator. -/
theorem expected_oracle (hn : 0 < n) (hc : Covers (generate hn))
    {p : ℝ → ℝ} {M : ℝ} {J : ℕ} (hp : IsDensity p)
    (hM : 0 ≤ M) (hden : ∀ᵐ x ∂volume, p x ≤ M) (hJ : 2*n*M ≤ (2:ℝ)^J) :
    (∫⁻ X, accounted (solver (generate hn)) (charge hn) X ∂sampleLaw p n) ≤
      bound n J coefficient 16 ∧
    ∀ᵐ X ∂sampleLaw p n, ∃ j c, X ∈ reached (solver (generate hn)) j ∧
      round hn j (digits X (bits n j)) = some c ∧
      (∀ Q, IsOptimal ramp X Q → composition Q = c) ∧
      mMin ramp X = c.length ∧ mMax ramp X = c.length :=
  ⟨expected_accounted hn (sound hn hc) hp hM hden hJ (charge_bound hn),
    (expected_path hn (sparse hn) hc hp hM hden hJ).2⟩

end LinearZero.GridPath
