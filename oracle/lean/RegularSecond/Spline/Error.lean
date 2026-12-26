module

public import RegularSecond.Spline.Drift

/-! # The size of the criterion minus the loss, up to what is common to all m

`exc` is $2a_m+2\rho_m-\frac{\sigma}{6m_0^2}$. On the menu it is negligible against the risk, near
m₀ it is $O(n^{-5/6})$ plus a small multiple of $|m-m_0|$, and it is $O(n^{-5/6-1/200})$ when also
`wave` is small. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot hiding sampleLaw
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Spline

variable {f f' v : ℝ → ℝ} {A C c : ℝ} {m n J : ℕ}

/-- $\sigma$ for the pilot. -/
def sg (f v : ℝ → ℝ) (J : ℕ) (X : Fin n → ℝ) : ℝ := sig f v J (gc J X)

def exc (f f' v : ℝ → ℝ) (J m : ℕ) (X : Fin n → ℝ) : ℝ :=
  2 * cross f m (err f J X) + 2 * rho f m (err f J X) X - sg f v J X / (6 * bestCount f' n ^ 2)

/-- What is common to all m. -/
def com (f f' v : ℝ → ℝ) (J : ℕ) (X : Fin n → ℝ) : ℝ :=
  base f (splinePilot J X) X + sg f v J X / (6 * bestCount f' n ^ 2)

theorem crit_split (hf : UnitH1 f f') (v : ℝ → ℝ) (hm : 0 < m) {X : Fin n → ℝ} (hX : Inside X) :
    splineCrit J m X = lossAt f m X + com f f' v J X + exc f f' v J m X := by
  rw [crit_eq hf hm hX, com, exc]; unfold err; ring

/-- The terms in `cross_exp` without `wave`. -/
def rest (A C : ℝ) (J m : ℕ) (D : ℝ) : ℝ :=
  (√(C / J) + J / m * √A) * D + 2 * (√(C / m) * (2 * (D + √(C / J))))

theorem exc_le (h : Slope v A C) (hp : Prim f v) (hJ : 0 < J) (hm : 0 < m)
    (hM : 0 < bestCount f' n) (X : Fin n → ℝ) : |exc f f' v J m X| ≤
      2 * (rest A C J m (dnorm f J (gc J X)) * (m:ℝ)⁻¹ ^ 2) + 2 * (|wave v J m| * (m:ℝ)⁻¹ ^ 2) +
      √A * (2 * (dnorm f J (gc J X) + √(C / J))) *
        (|(m:ℝ) - bestCount f' n| * ((m:ℝ)⁻¹ * (bestCount f' n)⁻¹ ^ 2 + (m:ℝ)⁻¹ ^ 2 * (bestCount f' n)⁻¹)) +
      2 * |rho f m (err f J X) X| := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  set M := bestCount f' n
  have h1 := cross_exp h hp hJ hm (gc J X)
  have e0 : (fun x => hatSum J (gc J X) x - f x) = err f J X := by unfold err; rw [pilot_eq]
  rw [e0] at h1
  have h2 := sig_le (f := f) h hJ (gc J X)
  set a := cross f m (err f J X)
  set s := sig f v J (gc J X)
  set r := rho f m (err f J X) X
  have e : exc f f' v J m X = 2 * (a - s / (12 * m ^ 2)) +
      s / 6 * ((M - m) * ((m:ℝ)⁻¹ * M⁻¹ ^ 2 + (m:ℝ)⁻¹ ^ 2 * M⁻¹)) + 2 * r := by
    change 2 * a + 2 * r - s / (6 * M ^ 2) = _
    field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq ?_
    rw [rest]; ring
  · have hq : 0 ≤ (m:ℝ)⁻¹ * M⁻¹ ^ 2 + (m:ℝ)⁻¹ ^ 2 * M⁻¹ := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_sub_comm M]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    have := abs_nonneg s
    linarith
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]

/-- Orders for one n. -/
structure Ords (f' : ℝ → ℝ) (C : ℝ) (R : Resolution) (n : ℕ) : Prop where
  one : 1 ≤ n
  cell : 0 < R.count n
  J : Ord n (R.count n : ℝ) R.hi (1 / 4)
  Ji : Ord n (R.count n : ℝ)⁻¹ R.lo⁻¹ (-R.p)
  menu : ∀ m ∈ menu n, 0 < m ∧ Ord n (m:ℝ)⁻¹ 1 (-(1 / 3 - 1 / 100))
  M : Ord n (bestCount f' n) ((slopeEnergy f' / 6) ^ (1/3 : ℝ)) (1 / 3)
  Mi : Ord n (bestCount f' n)⁻¹ ((slopeEnergy f' / 6) ^ (1/3 : ℝ))⁻¹ (-(1 / 3))
  Mpos : 0 < bestCount f' n
  close : ∀ m, CloseTo f' n m → m ∈ OracleCount.RegularSecond.menu n ∧
    Ord n (m:ℝ)⁻¹ (2 * ((slopeEnergy f' / 6) ^ (1/3 : ℝ))⁻¹) (-(1 / 3))

theorem resolution_ords (hA : 0 < slopeEnergy f') (C : ℝ) (R : Resolution) : ∀ᶠ n : ℕ in atTop, Ords f' C R n := by
  filter_upwards [eventually_ge_atTop 1, R.bounds, menu_ord, near_menu hA] with n h1 ⟨h2, h3, h4⟩ h5 h6
  have hn : (0:ℝ) < n := by exact_mod_cast h1
  have hM := bestCount_pos hA h1
  have ha : 0 < (slopeEnergy f' / 6) ^ (1/3 : ℝ) := by positivity
  have hMi : Ord n (bestCount f' n)⁻¹ ((slopeEnergy f' / 6) ^ (1/3 : ℝ))⁻¹ (-(1 / 3)) :=
    Ord.inv hn ha (bestCount_eq hA n).ge
  refine ⟨h1, h2, h3, h4, fun m hm => ⟨(h5 m hm).1, (h5 m hm).2.2⟩, ⟨hM.le, (bestCount_eq hA n).le⟩,
    hMi, hM, fun m hm => ⟨h6 m hm, by positivity, ?_⟩⟩
  have h7 : bestCount f' n / 2 ≤ m := by have := (abs_le.mp hm).1; linarith
  have h8 := inv_anti₀ (by positivity) h7
  have e : (bestCount f' n / 2)⁻¹ = 2 * (bestCount f' n)⁻¹ := by field_simp
  rw [e] at h8
  have := hMi.2
  rw [mul_assoc]; linarith

theorem ords (hA : 0 < slopeEnergy f') (C : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Ords f' C (standard hc) n := resolution_ords hA C _

section
variable (hC : 0 ≤ C) (hA : 0 < A) {R : Resolution}
include hC hA

omit hA in
theorem rest_ord : ∃ K, ∀ {f' : ℝ → ℝ} {n m : ℕ} {D : ℝ}, Ords f' C R n →
    Ord n (m:ℝ)⁻¹ 1 (-(1 / 3 - 1 / 100)) → Ord n D 1 (-(1 / 8) + 1 / 200) →
    Ord n (rest A C (R.count n) m D) K (-(19 / 100)) := by
  refine ⟨?_, fun {f' n m D} O hm hD => ?_⟩
  rotate_left
  · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
    have hn : (0:ℝ) < n := by linarith
    have hlo := R.lower

    have k (r : ℝ) (hr : 0 ≤ r) : Ord n r r 0 := Ord.const hr
    have a1 := (((k C hC).mul hn O.Ji).sqrt hn)
    have a2 := ((O.J.mul hn hm).mul hn (k √A (sqrt_nonneg _)))
    have a3 := (((k C hC).mul hn hm).sqrt hn)
    simp only [rest, div_eq_mul_inv C, div_eq_mul_inv (R.count n : ℝ)]
    exact ((a1.add hn1 a2 (c := -(7 / 100)) (by linarith) (by norm_num)).mul hn hD).add hn1
      ((k 2 (by norm_num)).mul hn (a3.mul hn ((k 2 (by norm_num)).mul hn
        (hD.add hn1 a1 (c := -(12 / 100)) (by norm_num) (by norm_num; linarith))))) (c := -(19 / 100))
      (by norm_num) (by norm_num)

omit hA in
theorem sg_ord : ∃ K, ∀ {f' : ℝ → ℝ} {n : ℕ} {D : ℝ}, Ords f' C R n →
    Ord n D 1 (-(1 / 8) + 1 / 200) →
    Ord n (√A * (2 * (D + √(C / R.count n)))) K (-(12 / 100)) := by
  refine ⟨√A * (2 * (1 + √(C * R.lo⁻¹))), fun {f' n D} O hD => ?_⟩
  · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
    have hn : (0:ℝ) < n := by linarith
    have hlo := R.lower
    have k (r : ℝ) (hr : 0 ≤ r) : Ord n r r 0 := Ord.const hr
    have a1 := (((k C hC).mul hn O.Ji).sqrt hn)
    simp only [div_eq_mul_inv C]
    have r := (k √A (sqrt_nonneg _)).mul hn ((k 2 (by norm_num)).mul hn
        (hD.add hn1 a1 (c := -(12 / 100)) (by norm_num) (by norm_num; linarith)))
    exact r.mono hn1 (by norm_num)

/-- The uniform bound for `wave`, on the menu (p = 1/3 - 1/100) and near m₀ (p = 1/3). -/
theorem wave_ord (k : ℝ) {p : ℝ} (hp : 1 / 3 - 1 / 100 ≤ p) (hp' : p ≤ 1 / 3) :
    ∃ K, ∀ {f' v : ℝ → ℝ} {n m : ℕ}, Slope v A C → Ords f' C R n → 0 < m →
      Ord n (m:ℝ)⁻¹ k (-p) → Ord n |wave v (R.count n) m| K (-(p / 2)) := by
  refine ⟨√(C * k) * √A + k * (√C * √(R.hi * A)) + C * R.lo⁻¹, fun {f' v n m} h O hm0 hm => ?_⟩
  · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
    have hn : (0:ℝ) < n := by linarith
    have hlo := R.lower
    have k (r : ℝ) (hr : 0 ≤ r) : Ord n r r 0 := Ord.const hr
    have h1 := wave_uniform h hm0 O.cell
    rw [div_eq_mul_inv, div_eq_mul_inv C (R.count n : ℝ), one_div] at h1
    have a1 := ((((k C hC).mul hn hm).sqrt hn).mul hn (k √A (sqrt_nonneg _)))
    have a2 := hm.mul hn ((k √C (sqrt_nonneg _)).mul hn ((O.J.mul hn (k A hA.le)).sqrt hn))
    have a3 := (k C hC).mul hn O.Ji
    have := (a1.add hn1 a2 (c := -(p / 2)) (by linarith) (by linarith)).add hn1 a3
      (c := -(p / 2)) le_rfl (by linarith)
    exact ⟨abs_nonneg _, h1.trans this.2⟩
end

end OracleCount.RegularSecond.Spline
