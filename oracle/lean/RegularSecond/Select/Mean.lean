module

public import RegularSecond.Select.Risk

/-! # The mean of a lag criterion

$m\sum_j(p_{j+l}-p_j)^2=l^2A/m^2+O(m^{-5/2})$, and the end bins cost O(1/n). Together the mean of a lag
rule is $\alpha(m/n+A/(12m^2))$ up to $O(m^{-5/2}+1/n)$ and a term free of m. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

variable {f f' v : ℝ → ℝ} {A C : ℝ} {m n j l : ℕ}

/-- $\sum_j(p_{j+l}-p_j)^2$. -/
def lagEnergy (f : ℝ → ℝ) (m l : ℕ) : ℝ := ∑ j ∈ Finset.range (m - l), (pr f m (j + l) - pr f m j) ^ 2

theorem lagEnergy_nonneg (f : ℝ → ℝ) (m l : ℕ) : 0 ≤ lagEnergy f m l :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem Slope.lagEnergy_le (h : Slope v A C) (hp : Prim f v) (hm : 0 < m) (hl : l < m) :
    |m * lagEnergy f m l - l ^ 2 * A / m ^ 2| ≤
      (l ^ 2 * (A + C) + 2 * C * l ^ 3 + 4 * l ^ 3 * (A + C)) / (m ^ 2 * √m) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs1 : 1 ≤ √(m:ℝ) := Real.one_le_sqrt.mpr hm'
  have hss : √(m:ℝ) * √m = m := Real.mul_self_sqrt (by linarith)
  have hsm : √(m:ℝ) ≤ m := by nlinarith
  have hA := h.energy_nonneg
  have hC := h.pos
  set I := Finset.range (m - l)
  set r := fun j => (l:ℝ) / m * rise v m j
  set E := m * ∑ j ∈ Finset.Ico (m - l) m, rise v m j ^ 2
  have h1 : m * ∑ j ∈ I, rise v m j ^ 2 = A - (∑ j ∈ Finset.range m, wobble v m j) - E := by
    have := h.sum_sq hm
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.sub_le m l), mul_add] at this
    linarith
  have h2 := h.sum_wobble hm
  have h2' : 0 ≤ ∑ j ∈ Finset.range m, wobble v m j :=
    Finset.sum_nonneg fun _ _ => wobble_nonneg _ _ _
  have h3 : E ≤ l * (4 * (A + C) / √m) := by
    simp only [E]
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ (4 * (A + C) / √m) fun j hj => ?_).trans ?_
    · have := h.rise_sq hm j
      refine le_trans ?_ (h.bin_energy hm (Finset.mem_Ico.mp hj).2)
      rwa [one_div, inv_mul_eq_div, le_div_iff₀ (by linarith), mul_comm] at this
    · rw [Nat.card_Ico, nsmul_eq_mul, Nat.sub_sub_self hl.le]
  have h3' : 0 ≤ E := mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h4 : ∑ j ∈ I, r j ^ 2 = (l:ℝ) ^ 2 / m ^ 2 * ∑ j ∈ I, rise v m j ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp only [r]; ring
  have h5 := h.sum_slip hp hm l
  set W := ∑ j ∈ I, slip f v m l j ^ 2
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h6 : |lagEnergy f m l - ∑ j ∈ I, r j ^ 2| ≤ (∑ j ∈ I, r j ^ 2) / √m + (1 + √m) * W := by
    rw [lagEnergy, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have e : pr f m (j + l) - pr f m j = r j + slip f v m l j := by simp only [slip, r]; ring
    rw [e]
    set x := r j
    set y := slip f v m l j
    have k : 2 * |x| * |y| ≤ x ^ 2 / √m + √m * y ^ 2 := by
      rw [← sq_abs x, ← sq_abs y]
      have : |x| ^ 2 / √m + √m * |y| ^ 2 - 2 * |x| * |y| = (|x| - √m * |y|) ^ 2 / √m := by
        field_simp; ring
      have h0 : 0 ≤ (|x| - √m * |y|) ^ 2 / √m := by positivity
      linarith
    rw [show (x + y) ^ 2 - x ^ 2 = 2 * x * y + y ^ 2 by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg y)]
    linarith
  set R := ∑ j ∈ I, rise v m j ^ 2
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hRA : m * R ≤ A := by linarith
  have e1 : m * ∑ j ∈ I, r j ^ 2 = l ^ 2 / m ^ 2 * (m * R) := by rw [h4]; ring
  have h7 : |m * lagEnergy f m l - l ^ 2 / m ^ 2 * (m * R)| ≤
      l ^ 2 * A / (m ^ 2 * √m) + 2 * C * l ^ 3 / (m ^ 2 * √m) := by
    rw [← e1, ← mul_sub, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ m)]
    calc _ ≤ m * ((∑ j ∈ I, r j ^ 2) / √m + (1 + √m) * W) := by gcongr
      _ = l ^ 2 / m ^ 2 * (m * R) / √m + m * (1 + √m) * W := by rw [← e1]; ring
      _ ≤ l ^ 2 / m ^ 2 * A / √m + m * (√m + √m) * (C * l ^ 3 / m ^ 4) := by gcongr
      _ = _ := by
        congr 1
        · field_simp
        · have hq : √(m:ℝ) / m ^ 3 = 1 / (m ^ 2 * √m) := by
            rw [div_eq_div_iff (by positivity) (by positivity)]
            calc _ = (m:ℝ) ^ 2 * (√m * √m) := by ring
              _ = _ := by rw [hss]; ring
          calc _ = 2 * C * l ^ 3 * (√(m:ℝ) / m ^ 3) := by field_simp; ring
            _ = _ := by rw [hq]; ring
  have h8 : |l ^ 2 / m ^ 2 * (m * R) - l ^ 2 * A / m ^ 2| ≤
      l ^ 2 * C / (m ^ 2 * √m) + 4 * l ^ 3 * (A + C) / (m ^ 2 * √m) := by
    have e : (l:ℝ) ^ 2 / m ^ 2 * (m * R) - l ^ 2 * A / m ^ 2 =
        -(l ^ 2 / m ^ 2 * ((∑ j ∈ Finset.range m, wobble v m j) + E)) := by rw [h1]; ring
    rw [e, abs_neg, abs_of_nonneg (by positivity)]
    calc _ ≤ (l:ℝ) ^ 2 / m ^ 2 * (C / √m + l * (4 * (A + C) / √m)) := by
          gcongr
          exact h2.trans (by gcongr)
      _ = _ := by field_simp
  calc _ ≤ _ := abs_sub_le _ (l ^ 2 / m ^ 2 * (m * R)) _
    _ ≤ _ := add_le_add h7 h8
    _ = _ := by ring

/-- $\sum_j(p_j+p_{j+l})-\sum_j(p_{j+l}-p_j)^2$, which is 2 up to the end bins. -/
def lagMass (f : ℝ → ℝ) (m l : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m - l), (pr f m j + pr f m (j + l) - (pr f m (j + l) - pr f m j) ^ 2)

theorem lagMass_le (hf : UnitH1 f f') (hm : 0 < m) (hl : l < m) {F : ℝ} (hF : ∀ x, f x ≤ F) :
    |lagMass f m l - 2| ≤ (2 * l + 2) * F / m := by
  have hp := hf.pr_nonneg m
  have hle := hf.pr_le hm hF
  have hsum := hf.sum_pr hm
  have h1 : ∑ j ∈ Finset.range (m - l), pr f m j = 1 - ∑ j ∈ Finset.Ico (m - l) m, pr f m j := by
    rw [← hsum, ← Finset.sum_range_add_sum_Ico _ (Nat.sub_le m l)]; ring
  have h2 : ∑ j ∈ Finset.range (m - l), pr f m (j + l) = 1 - ∑ j ∈ Finset.range l, pr f m j := by
    have := Finset.sum_range_add (fun j => pr f m j) l (m - l)
    rw [Nat.add_sub_cancel' hl.le, hsum] at this
    simp only [add_comm _ l]
    linarith
  have h3 : ∑ j ∈ Finset.Ico (m - l) m, pr f m j ≤ l * (F / m) := by
    refine (Finset.sum_le_card_nsmul _ _ (F / m) fun j _ => hle j).trans ?_
    rw [Nat.card_Ico, nsmul_eq_mul, Nat.sub_sub_self hl.le]
  have h4 : ∑ j ∈ Finset.range l, pr f m j ≤ l * (F / m) := by
    refine (Finset.sum_le_card_nsmul _ _ (F / m) fun j _ => hle j).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
  have h5 : 0 ≤ ∑ j ∈ Finset.Ico (m - l) m, pr f m j := Finset.sum_nonneg fun j _ => hp j
  have h6 : 0 ≤ ∑ j ∈ Finset.range l, pr f m j := Finset.sum_nonneg fun j _ => hp j
  have h7 : lagEnergy f m l ≤ F / m * 2 := by
    calc _ ≤ ∑ j ∈ Finset.range (m - l), F / m * (pr f m j + pr f m (j + l)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have a1 := hp j; have a2 := hp (j + l); have a3 := hle j; have a4 := hle (j + l)
          nlinarith [mul_nonneg a1 a2, mul_nonneg a1 (sub_nonneg.mpr a3),
            mul_nonneg a2 (sub_nonneg.mpr a4)]
      _ = F / m * ((1 - ∑ j ∈ Finset.Ico (m - l) m, pr f m j) +
          (1 - ∑ j ∈ Finset.range l, pr f m j)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, h1, h2]
      _ ≤ _ := by
          have : 0 ≤ F / m := (hp 0).trans (hle 0)
          gcongr; linarith
  have h8 := lagEnergy_nonneg f m l
  have e : lagMass f m l = (1 - ∑ j ∈ Finset.Ico (m - l) m, pr f m j) +
      (1 - ∑ j ∈ Finset.range l, pr f m j) - lagEnergy f m l := by
    rw [lagMass, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2]; rfl
  have e2 : (2 * l + 2) * F / m = l * (F / m) + l * (F / m) + F / m * 2 := by ring
  rw [e, e2, abs_le]
  constructor <;> linarith

/-- The part of the mean of the criterion that depends on m. -/
def critMean (f : ℝ → ℝ) (K : ℕ) (a : ℕ → ℝ) (β : ℝ) (n m : ℕ) : ℝ :=
  lagTotal K a * (m / n - ((∫ x, f x ^ 2) - bias f (1 / m) 0) / n - bias f (1 / m) 0)
    - ∑ l ∈ Finset.Icc 1 K, a l * (m * lagEnergy f m l + m / n * lagMass f m l) + β * m / n

/-- **(11)** The mean of a lag rule is α M up to small terms. -/
theorem critMean_expansion (hf : UnitDensity f f') {K : ℕ} {a : ℕ → ℝ} {β : ℝ}
    (hr : LagRule K a β) : ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, 0 < n → K < m →
    |critMean f K a β n m - (a 0 + β) * smoothRisk f' n m| ≤ C * (1 / (m ^ 2 * √m) + 1 / n) := by
  obtain ⟨v, C, h, hp⟩ := hf.slopeData
  obtain ⟨B, hB, hb⟩ := hf.bias_expansion
  obtain ⟨F, hF1, hF⟩ := hf.bounded
  set A := slopeEnergy f'
  have hA := h.energy_nonneg
  have hC := h.pos
  set q := ∫ x, f x ^ 2
  have hq : 0 ≤ q := integral_nonneg fun _ => sq_nonneg _
  set s := lagTotal K a
  set c1 := fun l : ℕ => (l:ℝ) ^ 2 * (A + C) + 2 * C * l ^ 3 + 4 * l ^ 3 * (A + C)
  set c2 := fun l : ℕ => (2 * (l:ℝ) + 2) * F
  have hc1 (l : ℕ) : 0 ≤ c1 l := by positivity
  have hc2 (l : ℕ) : 0 ≤ c2 l := by positivity
  refine ⟨|s| * (q + B) + ∑ l ∈ Finset.Icc 1 K, |a l| * (c1 l + c2 l) + 1, by
    have := Finset.sum_nonneg fun l (_ : l ∈ Finset.Icc 1 K) =>
      mul_nonneg (abs_nonneg (a l)) (add_nonneg (hc1 l) (hc2 l))
    positivity, fun n m hn hKm => ?_⟩
  have hm : 0 < m := by omega
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set b := bias f (1 / m) 0
  have b0 : 0 ≤ b := bias_nonneg _ _ _
  have b1 : b ≤ q := bias_le_sq hf.toUnitH1 hm
  set X := 1 / ((m:ℝ) ^ 2 * √m)
  set Y := 1 / (n:ℝ)
  have hX : 0 ≤ X := by positivity
  have hY : 0 ≤ Y := by positivity
  have t1 : |b - A / (12 * m ^ 2)| ≤ B * X := (hb m hm).trans (le_of_eq (by simp only [X]; ring))
  have t2 : |(q - b) / n| ≤ q * Y := by
    rw [abs_of_nonneg (div_nonneg (by linarith) hn'.le)]
    calc _ ≤ q / n := by gcongr; linarith
      _ = _ := by simp only [Y]; ring
  have t3 (l : ℕ) (hl : l ∈ Finset.Icc 1 K) : |m * lagEnergy f m l + m / n * lagMass f m l -
      (l ^ 2 * A / m ^ 2 + 2 * m / n)| ≤ (c1 l + c2 l) * (X + Y) := by
    have hlm : l < m := by have := (Finset.mem_Icc.mp hl).2; omega
    have k1 := h.lagEnergy_le hp hm hlm
    have k2 := lagMass_le hf.toUnitH1 hm hlm hF
    have e : m * lagEnergy f m l + m / n * lagMass f m l - (l ^ 2 * A / m ^ 2 + 2 * m / n) =
        (m * lagEnergy f m l - l ^ 2 * A / m ^ 2) + m / n * (lagMass f m l - 2) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m:ℝ) / n)]
    have k3 : (m:ℝ) / n * |lagMass f m l - 2| ≤ c2 l * Y := by
      calc _ ≤ m / n * ((2 * l + 2) * F / m) := by gcongr
        _ = _ := by simp only [c2, Y]; field_simp
    have k4 : |m * lagEnergy f m l - l ^ 2 * A / m ^ 2| ≤ c1 l * X :=
      k1.trans (le_of_eq (by simp only [c1, X]; ring))
    have := mul_nonneg (hc1 l) hY
    have := mul_nonneg (hc2 l) hX
    linarith
  have e : critMean f K a β n m - (a 0 + β) * smoothRisk f' n m =
      s * (-((q - b) / n) - (b - A / (12 * m ^ 2))) - ∑ l ∈ Finset.Icc 1 K, a l *
        (m * lagEnergy f m l + m / n * lagMass f m l - (l ^ 2 * A / m ^ 2 + 2 * m / n)) := by
    have e1 : ∑ l ∈ Finset.Icc 1 K, a l * (m * lagEnergy f m l + m / n * lagMass f m l -
        (l ^ 2 * A / m ^ 2 + 2 * m / n)) =
        (∑ l ∈ Finset.Icc 1 K, a l * (m * lagEnergy f m l + m / n * lagMass f m l)) -
        (A / m ^ 2 * (∑ l ∈ Finset.Icc 1 K, (l:ℝ) ^ 2 * a l) + 2 * m / n *
          ∑ l ∈ Finset.Icc 1 K, a l) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    have e2 : ∑ l ∈ Finset.Icc 1 K, (l:ℝ) ^ 2 * a l = -(a 0 + β + s) / 12 := by
      have := hr.mean; simp only [s]; linarith
    have e3 : ∑ l ∈ Finset.Icc 1 K, a l = (s - a 0) / 2 := by simp only [s, lagTotal]; ring
    rw [e1, e2, e3, critMean, smoothRisk]
    ring
  rw [e]
  have t4 : |s * (-((q - b) / n) - (b - A / (12 * m ^ 2)))| ≤ |s| * (q + B) * (X + Y) := by
    rw [abs_mul, mul_assoc]
    gcongr
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    have := mul_nonneg hq hX
    have := mul_nonneg hB.le hY
    linarith
  have t5 : |∑ l ∈ Finset.Icc 1 K, a l * (m * lagEnergy f m l + m / n * lagMass f m l -
      (l ^ 2 * A / m ^ 2 + 2 * m / n))| ≤ (∑ l ∈ Finset.Icc 1 K, |a l| * (c1 l + c2 l)) * (X + Y) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l hl => ?_)
    rw [abs_mul, mul_assoc]
    gcongr
    exact t3 l hl
  refine (abs_sub _ _).trans ?_
  have : 0 ≤ X + Y := by positivity
  linarith

end OracleCount.RegularSecond
