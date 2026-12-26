module

public import LinearZero.RampGridSolver

/-!
# Expected arithmetic charges including the integer path search

The builder may offer up to three placements per generated edge in total.
Coverage, and the work of turning width estimates into those proposals,
remain separate obligations.
-/

open MeasureTheory
@[expose] public section
namespace LinearZero.GridPath
open Adaptive LossBits FreeCuts GapIntegral
open Scan.Q.Bits (common)

variable {n : ℕ} {Y : Fin n → ℚ} {G : Builder n}

/-- Allow zero, the first observation and a free initial cut. Only the total
number of proposals matters. -/
def Sparse (G : Builder n) : Prop :=
  ∀ b Y D, Query Y D → (G b Y).length ≤ 3 * (Scan.Q.edges Y).card

/-- The same word used for the scan and bisection fits both signed
comparison magnitudes in every predecessor search. -/
theorem path_word (hn : 0 < n) (hy : spaced Y 0) (G : Builder n) (b k : ℕ)
    {r s : Row} (hr : r ∈ table n (scale b Y) (arcs G b Y) k)
    (hs : s ∈ table n (scale b Y) (arcs G b Y) k) :
    r.knots.length ≤ 2*n+1 ∧
    ((cost n (scale b Y) r).cross (cost n (scale b Y) s)).natAbs.size ≤
      word n b (common Y).size := by
  obtain ⟨hl,hc⟩ := row_bits (good hn hy G b) hr hs
  have h := budget_le n b (Nat.size_le.mp (le_refl (common Y).size)).le
  have hw := (word_bounds n b (common Y).size).2.2
  change LossBits.budget n (scale b Y) + 1 ≤ _ at h
  exact ⟨hl,hc.trans (by omega)⟩

/-- At most two full path evaluations and a comparison per predecessor
entry, with one extra entry for the selected path. -/
def pathCost (G : Builder n) (b : ℕ) (Y : Fin n → ℚ) :=
  (visits n (scale b Y) (arcs G b Y) + 1) * (4*n+4) * (word n b (common Y).size)^2

private theorem normalize (z : ℕ) :
    (2*z*(11000*z^5)^2) * (4*z) * (300*z^2)^2 = 8*11000^2*300^2*z^16 := by ring

theorem path_bound (hG : Sparse G) : PriceBound (pathCost G) (8*11000^2*300^2) 16 := by
  intro b Y D h
  let z := n+b+D.size+1
  have h1 : 1 ≤ z := by unfold z; omega
  have hn : n+1 ≤ z := by unfold z; omega
  have h2 : 1 ≤ z^2 := one_le_pow₀ h1
  have hg : 864*n^2+1 ≤ 865*z^2 := by
    have := Nat.pow_le_pow_left (show n ≤ z by omega) 2
    omega
  have hm : (arcs G b Y).length + 1 ≤ 11000*z^5 := by
    have le : (arcs G b Y).length ≤ 3*(Scan.Q.edges Y).card :=
      List.length_filter_le _ _ |>.trans (hG _ _ _ h)
    have hv : 2*n+2 ≤ 2*z := by omega
    have hc : 2*n+1 ≤ 2*z := by omega
    have he : (Scan.Q.edges Y).card ≤ (2*z)*((2*z)*((865*z^2)*z)) + 2*z := by
      apply (edge_count Y).trans
      gcongr
    have he' : (Scan.Q.edges Y).card ≤ 3462*z^5 := by
      nlinarith [show z ≤ z^5 from le_self_pow₀ h1 (by decide)]
    have : 1 ≤ z^5 := one_le_pow₀ h1
    omega
  have hw : word n b (common Y).size ≤ 300*z^2 := by
    have := Nat.size_le_size h.common_le
    apply (word_le ..).trans
    unfold z
    gcongr
  have hv : visits n (scale b Y) (arcs G b Y) + 1 ≤ 2*z*(11000*z^5)^2 := by
    have hle : visits n (scale b Y) (arcs G b Y) ≤ z*(11000*z^5)^2 := by
      apply (visits_le ..).trans
      gcongr
    rw [mul_assoc]
    have : 0 < z*(11000*z^5)^2 := by positivity
    omega
  calc
    _ ≤ (2*z*(11000*z^5)^2) * (4*z) * (300*z^2)^2 := by
      unfold pathCost
      gcongr
      omega
    _ = 8*11000^2*300^2*z^16 := normalize z

def price (hn : 0 < n) (G : Builder n) (b : ℕ) (Y : Fin n → ℚ) :=
  work (runJobs hn) b Y + pathCost G b Y

def constant := 70000 * 300^3 + 8 * 11000^2 * 300^2

theorem price_bound (hn : 0 < n) (hG : Sparse G) :
    PriceBound (price hn G) constant 16 := by
  intro b Y D h
  unfold price constant
  rw [add_mul]
  refine Nat.add_le_add ((work_bound hn (runJobs hn) b Y D h).trans ?_) (path_bound hG b Y D h)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))

/-- The reached rounds include the first successful one. Every compared
path and every probe comparison has a polynomial magnitude bound by
`path_word` and `testAt_bits` with `sized`, respectively. -/
theorem expected_path (hn : 0 < n) (hG : Sparse G) (hc : Covers G)
    {p : ℝ → ℝ} {M : ℝ} {J : ℕ} (hp : IsDensity p)
    (hM : 0 ≤ M) (hden : ∀ᵐ x ∂volume, p x ≤ M) (hJ : 2*n*M ≤ (2:ℝ)^J) :
    (∫⁻ X, accounted (solver G) (price hn G) X ∂sampleLaw p n) ≤ bound n J constant 16 ∧
    ∀ᵐ X ∂sampleLaw p n, ∃ j c, X ∈ reached (solver G) j ∧
      checkInt (solver G) j (digits X (bits n j)) = some c ∧
      (∀ Q, IsOptimal ramp X Q → composition Q = c) ∧
      mMin ramp X = c.length ∧ mMax ramp X = c.length :=
  ⟨expected_accounted hn (sound hn hc) hp hM hden hJ (price_bound hn hG),
    (expected_bits hn (sound hn hc) (sized hn G) hp hM hden hJ).2.2⟩

end LinearZero.GridPath
