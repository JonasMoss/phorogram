module

public import LinearZero.RampQueryCost
public import LinearZero.RampScanBits
public import LinearZero.RampBisectBits
public import LinearZero.RampBoxEdges
public import LinearZero.RampLossBits

/-!
# Expected bit charges for the finite scan and anchored reconstructions

We count visits in the actual scan and bisection traces. The charge at
width W is W³ per fixed group of integer operations. This permits, for
example, a binary search for an integer square root with schoolbook
multiplication. The metric covers these routines, separately from
choosing run data, allocating the graph and finding a feasible path.
-/

open MeasureTheory
noncomputable section
@[expose] public section
namespace LinearZero.Adaptive
open GapIntegral FreeCuts
open Scan.Q.Bits (common common_pos cells cellLog points shared_points)

variable {n b D : ℕ} {Y : Fin n → ℚ}

theorem Query.common_le (h : Query Y D) : common Y ≤ D :=
  Nat.le_of_dvd h.pos (Finset.lcm_dvd fun i _ => h.grid i)

theorem Query.reduced (h : Query Y D) : Query Y (common Y) :=
  ⟨common_pos Y, fun i => Finset.dvd_lcm (Finset.mem_univ i), h.inside, h.inj⟩

/-- The shared scan counts all trial points, including points which
could be skipped after the first acceptance. -/
def pointCount (Y : Fin n → ℚ) :=
  ∑ c ∈ cells Y, ((cellLog Y c).map (fun r => (points Y r).card)).sum

theorem edge_count (Y : Fin n → ℚ) : (Scan.Q.edges Y).card ≤
    (2*n+2)*((2*n+1)*((864*n^2+1)*(n+1))) + (2*n+2) := by
  have h := Cone.Graph.Table.edge_bound (Scan.Q.real Y)
  rw [← Fintype.card_congr (Equiv.ofBijective _ (Scan.Q.toEdge_bijective Y)),
    Fintype.card_coe] at h
  exact h

/-- One anchored reconstruction, with its integer representation. -/
structure Job (n t : ℕ) where
  data : Approx.Data n
  len : ℚ
  masses : ∀ i, (data.p i).den ∣ n
  offsets : ∀ i, (data.c i).den ∣ n
  small : ∀ i, data.c i ≤ 4
  pos : 0 ≤ len
  lengthBits : Approx.Bits.lengthBits len ≤ t

abbrev Jobs (n : ℕ) := ∀ (Y : Fin n → ℚ), ↥(Scan.Q.edges Y) → Job n (common Y).size

def Job.trace {t : ℕ} (r : Job n t) (b : ℕ) :=
  ((Approx.Bits.encode r.data r.len).search b).visited

theorem Job.visits {t : ℕ} (r : Job n t) (hn : 0 < n) (b : ℕ) :
    (r.trace b).length ≤ Approx.Run.steps n b + 1 :=
  ((Approx.Bits.encode r.data r.len).search_bound hn b).1

/-- Width for scan cross products, integer run reconstruction and
cross products between two feasible grid path losses. -/
def word (n b t : ℕ) :=
  1 + 2 * Scan.Q.Bits.bits n t + Approx.Bits.budget n b t + 2 * LossBits.outputBits n b t

theorem word_bounds (n b t : ℕ) :
    2 * Scan.Q.Bits.bits n t ≤ word n b t ∧
    Approx.Bits.budget n b t ≤ word n b t ∧
    2 * LossBits.outputBits n b t ≤ word n b t := by
  unfold word
  omega

theorem Job.bounded {t : ℕ} (r : Job n t) (hn : 0 < n) (b : ℕ)
    {s : Approx.Bits.Frame} (hs : s ∈ r.trace b) :
    let I := Approx.Bits.encode r.data r.len
    ∃ w ≤ word n b t, I.Bounded b w s := by
  have h := Approx.Bits.anchored hn r.masses r.offsets r.small r.pos b
  refine ⟨_, ?_, (h.2.2.2.2 s hs).2.2⟩
  apply le_trans _ (word_bounds n b t).2.1
  have := r.lengthBits
  unfold Approx.Bits.budget Approx.Bits.word
  gcongr

/-- For each scanned point allow a pair of counts over the full sample
and one local test. For each visited frame allow a width calculation for
each index and the scalar tests. One further batch returns the widths. -/
def slots (jobs : Jobs n) (b : ℕ) (Y : Fin n → ℚ) :=
  (n+1) * (pointCount Y +
    ∑ e : ↥(Scan.Q.edges Y), (((jobs Y e).trace b).length + 1))

def work (jobs : Jobs n) (b : ℕ) (Y : Fin n → ℚ) :=
  slots jobs b Y * (word n b (common Y).size)^3

private theorem size_self (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

private theorem clog_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n)).le

theorem word_le (n b t : ℕ) : word n b t ≤ 300 * (n+b+t+1)^2 := by
  let A := n+b+t+1
  have h : n+1 ≤ A := by unfold A; omega
  have h1 : 1 ≤ A := by omega
  have h2 : A ≤ A^2 := le_self_pow₀ h1 (by decide)
  have sn := size_self n
  have cl := clog_self n
  have ln := Nat.log_le_self 2 n
  have scan : Scan.Q.Bits.bits n t ≤ 31*A := by
    unfold Scan.Q.Bits.bits A
    omega
  have bis : Approx.Bits.budget n b t ≤ 116*A := by
    unfold Approx.Bits.budget Approx.Bits.word A
    omega
  have loss : LossBits.outputBits n b t ≤ 28*A^2 := by
    have l : 3 + n.size*2 + (12 + Nat.log 2 n + b + t)*2 ≤ 27*A := by unfold A; omega
    have m := Nat.mul_le_mul l (show n ≤ A by omega)
    unfold LossBits.outputBits
    nlinarith
  change word n b t ≤ 300*A^2
  unfold word
  omega

private theorem slot_bound (hn : 0 < n) (jobs : Jobs n) (b : ℕ) (Y : Fin n → ℚ)
    {A : ℕ} (h : n+b+1 ≤ A) : slots jobs b Y ≤ 70000 * A^7 := by
  have h1 : 1 ≤ A := by omega
  have h2 : 1 ≤ A^2 := one_le_pow₀ h1
  have ha : n+1 ≤ A := by omega
  have hc : 2*n+1 ≤ 2*A := by omega
  have hv : 2*n+2 ≤ 2*A := by omega
  have hg : 864*n^2+1 ≤ 865*A^2 := by
    have hsq := Nat.pow_le_pow_left (show n ≤ A by omega) 2
    omega
  have hpt : pointCount Y ≤ 1730 * A^5 := by
    apply (shared_points Y).trans
    calc
      _ ≤ (2*A)*(865*A^2)*A*A := by gcongr; omega
      _ = _ := by ring
  have he : (Scan.Q.edges Y).card ≤ 3462*A^5 := by
    apply (edge_count Y).trans
    calc
      _ ≤ (2*A)*((2*A)*((865*A^2)*A)) + 2*A := by gcongr
      _ ≤ _ := by nlinarith [show A ≤ A^5 from le_self_pow₀ h1 (by decide)]
  have hs : Approx.Run.steps n b + 2 ≤ 19*A := by
    unfold Approx.Run.steps
    have := clog_self n
    omega
  have calls : (∑ e : ↥(Scan.Q.edges Y), (((jobs Y e).trace b).length + 1)) ≤
      3462*A^5*(19*A) := by
    apply le_trans (Finset.sum_le_card_nsmul _ _ (19*A) fun e _ =>
      (Nat.succ_le_succ ((jobs Y e).visits hn b)).trans hs)
    rw [smul_eq_mul, Finset.card_univ, Fintype.card_coe]
    exact Nat.mul_le_mul_right _ he
  unfold slots
  calc
    _ ≤ A * (1730 * A^5 + 3462*A^5*(19*A)) := by gcongr
    _ ≤ _ := by nlinarith [show A^6 ≤ A^7 from Nat.pow_le_pow_right h1 (by decide)]

theorem work_bound (hn : 0 < n) (jobs : Jobs n) :
    PriceBound (work jobs) (70000 * 300^3) 13 := by
  intro b Y D h
  let A := n+b+D.size+1
  have hslots := slot_bound hn jobs b Y (A := A) (by unfold A; omega)
  have wh : word n b (common Y).size ≤ 300*A^2 := by
    have := Nat.size_le_size h.common_le
    apply (word_le ..).trans
    unfold A
    gcongr
  have combine (z : ℕ) : 70000*z^7*(300*z^2)^3 = 70000*300^3*z^13 := by ring
  exact (Nat.mul_le_mul hslots (Nat.pow_le_pow_left wh 3)).trans_eq (combine A)

variable {p : ℝ → ℝ} {S : Solver n} {M : ℝ}

/-- Expected bit-weighted work of a shared scan and one anchored job per
generated edge on every query, up to the first accepted round. -/
theorem expected_work (hn : 0 < n) (hS : Sound S) (hp : IsDensity p)
    (hM : 0 ≤ M) (hden : ∀ᵐ x ∂volume, p x ≤ M) {J : ℕ} (hJ : 2*n*M ≤ (2:ℝ)^J)
    (jobs : Jobs n) :
    (∫⁻ X, totalPrice S (work jobs) X ∂sampleLaw p n) ≤
      ENNReal.ofReal ((factor n (70000*300^3) 13:ℝ) * (base n + 1 + (J:ℝ))^13 *
        (1+J+moment 13)) :=
  expected_price hn hS hp hM hden hJ (work_bound hn jobs)

end LinearZero.Adaptive
