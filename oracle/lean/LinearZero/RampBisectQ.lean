module

public import LinearZero.RampBisect
public import LinearZero.RampBoxScan

/-!
# Rational reconstruction of a run

The code below takes rational shares, offsets and total length. The
unknown true squared height is used only in the error theorem.
-/

@[expose] public section
namespace LinearZero.Approx

structure Data (n : ℕ) where
  p : Fin n → ℚ
  c : Fin n → ℚ
  mass : ∀ i, 0 ≤ p i
  offset : ∀ i, 0 ≤ c i
  total : ∑ i, p i ≤ 1

namespace Data
variable {n : ℕ} (D : Data n)

def scale (n b : ℕ) : ℚ := 4096*(n:ℚ)^2 * 2^b

def width (b : ℕ) (x : ℚ) (i : Fin n) :=
  (Nat.sqrt ⌊(scale n b * D.p i)^2 / (x+D.c i)⌋₊ : ℚ) / scale n b

def search (b : ℕ) (L : ℚ) : ℕ → ℚ → ℚ → ℚ
  | 0, l, u => (l+u)/2
  | k+1, l, u =>
    let x := (l+u)/2
    let t := ∑ i, D.width b x i
    if (u-l)*(n:ℚ)^3 ≤ 1/scale n b then x
    else if L < t then search b L k x u
    else if t+n/scale n b < L then search b L k l x
    else x

def widths (b : ℕ) (L : ℚ) : Fin n → ℚ :=
  D.width b (D.search b L (Run.steps n b) (1/(n:ℚ)^2) 25)

noncomputable section

def real : Run n where
  p i := D.p i
  c i := D.c i
  mass i := by exact_mod_cast D.mass i
  offset i := by exact_mod_cast D.offset i
  total := by exact_mod_cast D.total

@[simp] theorem scale_real (n b : ℕ) : (scale n b : ℝ) = mesh n b := by
  simp [scale,mesh]

theorem width_real (b : ℕ) (x : ℚ) (i : Fin n) :
    (D.width b x i : ℝ) = D.real.rounded b x i := by
  have m : 0 ≤ mesh n b * D.real.p i :=
    mul_nonneg (by unfold mesh; positivity) (D.real.mass i)
  have f (q : ℚ) : ⌊(q:ℝ)⌋₊ = ⌊q⌋₊ := by
    rw [← Int.floor_toNat, Rat.floor_cast, Int.floor_toNat]
  have eq : (((scale n b * D.p i)^2 / (x+D.c i) : ℚ):ℝ) =
      (mesh n b * D.real.p i)^2 / (x+D.real.c i) := by simp [real]
  rw [width, Rat.cast_div, scale_real, Rat.cast_natCast, ← f, eq,
    Run.rounded,Run.exactWidth,← mul_div_assoc]
  rcases le_total 0 ((x:ℝ)+D.real.c i) with h|h
  · rw [Scan.floor_div_sqrt m h]
  · simp [Real.sqrt_eq_zero_of_nonpos h,
      Nat.floor_of_nonpos (div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h)]

theorem search_real (b : ℕ) (L : ℚ) (k : ℕ) (l u : ℚ) :
    (D.search b L k l u : ℝ) = D.real.bisect b L k l u := by
  induction k generalizing l u with
  | zero => simp [search,Run.bisect]
  | succ k ih =>
    have e : (∑ i, D.real.rounded b (((l:ℝ)+u)/2) i) =
        ((∑ i, D.width b ((l+u)/2) i : ℚ):ℝ) := by
      simp [width_real]
    rw [search,Run.bisect]
    simp only [e, ← scale_real]
    have first : ((u:ℝ)-l)*n^3 ≤ 1/(scale n b:ℝ) ↔ (u-l)*(n:ℚ)^3 ≤ 1/scale n b := by
      norm_cast
    have next (t : ℚ) : (t:ℝ) + n/(scale n b : ℝ) < L ↔ t + n/scale n b < L := by
      norm_cast
    simp only [first,next,Rat.cast_lt]
    split_ifs <;> simp [ih]

/-- A rational call returns all the widths of an anchored run. The
guarantee is needed only for runs of an optimum where such z exists. -/
theorem certified (hn : 0 < n) (b : ℕ) (L : ℚ) {z : ℝ} (hz : z ∈ Set.Icc (Run.base n) 25)
    (hL : D.real.len z = L) (S : Finset (Fin n)) :
    |((∑ i ∈ S, D.widths b L i : ℚ):ℝ) - (∑ i ∈ S, D.real.exactWidth z i)| ≤ 2*n/mesh n b := by
  simpa [widths,width_real,search_real,Run.base,hL] using D.real.reconstruct hn b hz S

/-- No search is needed when the scalar at the free start is known. -/
theorem free (hn : 0 < n) (b : ℕ) (z : ℚ) (S : Finset (Fin n)) :
    (∑ i ∈ S, D.real.exactWidth z i) - ((∑ i ∈ S, D.width b z i : ℚ):ℝ) ∈
      Set.Icc (0:ℝ) (n/mesh n b) := by
  simpa [width_real] using D.real.rounding hn b z S

end
end Data
end LinearZero.Approx
