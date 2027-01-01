import FlatPrice.Main
import PrunedTree.RoughLeaf

/-! # The tree for a density with a rough square

`grow μ s` cuts an interval if it may be cut, its mass is at least μ, and the squared distance of f from its average is
more than s times the average height. `leaf_rest`: a leaf has at most the squared distance
(s^(2/3) + 2μ^(2/3)) b(f²)^(2/3) + b(f²)/n. The second term is for leaves with little mass (`light_cell`), the last one
for short leaves. -/

open MeasureTheory Finset
noncomputable section
namespace OracleCount.PrunedTree.Flat
open Good (rest wild)
open SquareRisk (QDens)
open RoughRisk (Family rough)

variable {f : ℝ → ℝ} {n : ℕ} {μ s V : ℝ} {i q : ℕ × ℕ}

/-- The condition for a cut. -/
def Cut (μ s : ℝ) (f : ℝ → ℝ) (n : ℕ) (i : ℕ × ℕ) : Prop :=
  Allowed n i ∧ μ ≤ mass f i ∧ s * (2^i.1 * mass f i) < rest f i

open Classical in
/-- The tree: with an interval all larger dyadic intervals around it are cut. -/
def grow (μ s : ℝ) (f : ℝ → ℝ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (allowed n).filter fun i => ∀ l ≤ i.1, Cut μ s f n (i.1-l, i.2/2^l)

open Classical in
theorem mem_grow : i ∈ grow μ s f n ↔ ∀ l ≤ i.1, Cut μ s f n (i.1-l, i.2/2^l) := by
  rw [grow, mem_filter, mem_allowed]
  exact ⟨fun h => h.2, fun h => ⟨by simpa using (h 0 (Nat.zero_le _)).1, h⟩⟩

theorem cut_of_mem (h : i ∈ grow μ s f n) : Cut μ s f n i := by simpa using mem_grow.mp h 0 (Nat.zero_le _)

theorem grow_tree : IsTree n (grow μ s f n) := fun i hi => by
  refine ⟨(cut_of_mem hi).1, fun h0 => mem_grow.mpr fun l hl => ?_⟩
  have h := mem_grow.mp hi (l+1) (by simp only at hl; omega)
  rwa [pow_succ', ← Nat.div_div_eq_div_mul, show i.1 - (l+1) = i.1 - 1 - l by omega] at h

/-- A leaf is [0,1] or a half of an interval that is cut. -/
theorem leaf_up {T : Finset (ℕ × ℕ)} (h : q ∈ leaves T) : q = (0,0) ∨ up q ∈ T ∧ (q = low (up q) ∨ q = high (up q)) := by
  have h1 := (mem_sdiff.mp h).1
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at h1
  rcases h1 with h1 | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · exact Or.inl h1
  · exact Or.inr (by rw [up_low]; exact ⟨ha, Or.inl rfl⟩)
  · exact Or.inr (by rw [up_high]; exact ⟨ha, Or.inr rfl⟩)

theorem leaf_not_cut (h : q ∈ leaves (grow μ s f n)) : ¬ Cut μ s f n q := fun hc => by
  refine (mem_sdiff.mp h).2 (mem_grow.mpr fun l hl => ?_)
  cases l with
  | zero => simpa using hc
  | succ l =>
    rcases leaf_up h with rfl | ⟨h1, h2⟩
    · simp at hl
    · have h3 := mem_grow.mp h1 l (by rcases h2 with e | e <;> rw [e] at hl <;> simp only [low, high] at hl <;> omega)
      have e1 : q.1 - (l+1) = (up q).1 - l := by simp only [up]; omega
      have e2 : q.2/2^(l+1) = (up q).2/2^l := by simp only [up]; rw [pow_succ', Nat.div_div_eq_div_mul]
      rwa [e1, e2]

/-! ### One interval -/

/-- The integral of f² is at most a product of powers of those of f and f⁴. -/
theorem square_cube (h : QDens f) (hi : Inside i) :
    (∫ x in cell i, f x ^ 2)^3 ≤ mass f i ^ 2 * ∫ x in cell i, f x ^ 4 := by
  have hs : cell i ⊆ Set.Ioc 0 1 := Good.cell_sub hi
  have i1 := h.int_one.mono_set hs
  have i2 := h.int_two.mono_set hs
  have i4 := h.int_four.mono_set hs
  set A := ∫ x in cell i, f x ^ 2
  set D := ∫ x in cell i, f x ^ 4
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_Ioc fun _ _ => by positivity
  have hD : 0 ≤ D := setIntegral_nonneg measurableSet_Ioc fun _ _ => by positivity
  have hq : 0 ≤ mass f i := setIntegral_nonneg measurableSet_Ioc fun x _ => h.nonneg x
  have key (t : ℝ) (ht : 0 ≤ t) : 3 * t^2 * A ≤ 2 * t^3 * mass f i + D := by
    have e1 : ∫ x in cell i, 3 * t^2 * f x ^ 2 = 3 * t^2 * A := integral_const_mul _ _
    have e2 : ∫ x in cell i, (2 * t^3 * f x + f x ^ 4) = 2 * t^3 * mass f i + D :=
      (integral_add (i1.const_mul _) i4).trans (by rw [integral_const_mul]; rfl)
    rw [← e1, ← e2]
    refine setIntegral_mono (i2.const_mul _) ((i1.const_mul _).add i4) fun x => ?_
    have hx := h.nonneg x
    have : 0 ≤ f x * ((f x - t)^2 * (f x + 2*t)) := by positivity
    simp only; nlinarith
  rcases hA.eq_or_lt with h0 | h0
  · rw [← h0, zero_pow three_ne_zero]; positivity
  rcases hq.eq_or_lt with h1 | h1
  · exfalso
    have h2 : 0 ≤ D/A + 1 := by positivity
    have h3 := key (√(D/A+1)) (Real.sqrt_nonneg _)
    rw [← h1, Real.sq_sqrt h2, mul_zero, zero_add] at h3
    have : 3 * (D/A+1) * A = 3 * D + 3 * A := by field_simp
    linarith
  · have h3 := key (A / mass f i) (by positivity)
    have e : 3 * (A / mass f i)^2 * A - 2 * (A / mass f i)^3 * mass f i = A^3 / mass f i ^ 2 := by field_simp; ring
    have h4 : A^3 / mass f i ^ 2 ≤ D := by linarith
    rwa [div_le_iff₀' (by positivity)] at h4

theorem wild_eq (h : QDens f) (hi : Inside i) :
    ∫ x in cell i, f x ^ 4 = wild f i + 2^i.1 * (∫ x in cell i, f x ^ 2)^2 := by
  obtain ⟨b0, b1⟩ := hi.bin
  have hlr := bin_lt i
  have hz {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioc 0 1)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hg.mono_set (Set.Ioc_subset_Ioc ha hb))
  have h4 : IntegrableOn (fun x => (f x ^ 2)^2) (Set.Ioc 0 1) := by simpa only [← pow_mul] using h.int_four
  have e := SharpRisk.int_sq_split hlr (hz h.int_two b0 hlr.le b1) (hz h4 b0 hlr.le b1)
  have e2 : wild f i = ∫ x in (bin i).1..(bin i).2, (f x ^ 2 - (∫ x in (bin i).1..(bin i).2, f x ^ 2)/((bin i).2-(bin i).1))^2 := by
    rw [← intervalIntegral.integral_interval_sub_left (hz h.int_two le_rfl (b0.trans hlr.le) b1)
      (hz h.int_two le_rfl b0 (hlr.le.trans b1))]
    rfl
  rw [← e2] at e
  have c2 : ∫ x in (bin i).1..(bin i).2, f x ^ 2 = ∫ x in cell i, f x ^ 2 := intervalIntegral.integral_of_le hlr.le
  have c4 : ∫ x in (bin i).1..(bin i).2, (f x ^ 2)^2 = ∫ x in cell i, f x ^ 4 := by
    rw [intervalIntegral.integral_of_le hlr.le]; simp only [← pow_mul]; rfl
  rw [c2, c4, bin_length] at e
  rw [e]; field_simp; ring

/-- **An interval with little mass**: b(f)² ≤ 2 P^(2/3) b(f²)^(2/3), here in cubes. -/
theorem light_cell (h : QDens f) (hi : Inside i) : rest f i ^ 3 ≤ 8 * mass f i ^ 2 * wild f i := by
  obtain ⟨v0, w0, h1, h2⟩ := Good.rest_ineq h (show i.2 < 2^i.1 from hi)
  have h3 := square_cube h hi
  rw [wild_eq h hi] at h3
  have hz : (0:ℝ) < 2^i.1 := by positivity
  have hA : 0 ≤ ∫ x in cell i, f x ^ 2 := setIntegral_nonneg measurableSet_Ioc fun _ _ => by positivity
  have ev : rest f i = (∫ x in cell i, f x ^ 2) - 2^i.1 * mass f i ^ 2 := rfl
  change (2^i.1 * mass f i)^2 * rest f i ≤ wild f i at h1
  change rest f i ^ 2 ≤ (2^i.1)⁻¹ * wild f i at h2
  change 0 ≤ rest f i at v0
  change 0 ≤ wild f i at w0
  set A := ∫ x in cell i, f x ^ 2
  set v := rest f i
  set w := wild f i
  set z : ℝ := 2^i.1
  set m := mass f i
  have hmw : 0 ≤ m^2 * w := by positivity
  by_cases hc : A ≤ 2 * (z * m^2)
  · have h4 : v ≤ z * m^2 := by linarith
    have h5 : v^2 ≤ (z*m^2)^2 := pow_le_pow_left₀ v0 h4 2
    calc v^3 = v^2 * v := by ring
      _ ≤ (z*m^2)^2 * v := by gcongr
      _ = m^2 * ((z*m)^2 * v) := by ring
      _ ≤ m^2 * w := by gcongr
      _ ≤ _ := by linarith
  · push Not at hc
    have h4 : A ≤ 2 * v := by linarith
    have h5 : z * A^2 ≤ 4 * w := by
      calc z * A^2 ≤ z * (2*v)^2 := by gcongr
        _ = 4 * (z * v^2) := by ring
        _ ≤ 4 * (z * (z⁻¹ * w)) := by gcongr
        _ = _ := by field_simp
    have h6 : v ≤ A := by rw [ev]; have : 0 ≤ z * m^2 := by positivity
                          linarith
    calc v^3 ≤ A^3 := pow_le_pow_left₀ v0 h6 3
      _ ≤ m^2 * (w + z * A^2) := h3
      _ ≤ m^2 * (w + 4 * w) := by gcongr
      _ ≤ _ := by linarith

/-- A bound of the cube is a bound. -/
theorem of_cube {y c w : ℝ} (hc : 0 ≤ c) (hw : 0 ≤ w) (h : y^3 ≤ c^2 * w) : y ≤ c^(2/3:ℝ) * w^(1/3:ℝ) := by
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (h.trans_eq ?_)
  rw [mul_pow, ← Real.rpow_mul_natCast hc, ← Real.rpow_mul_natCast hw]
  norm_num

/-- The price of a cut. -/
theorem cut_height (h : QDens f) (hs : 0 < s) (hc : Cut μ s f n i) :
    s * (2^i.1 * mass f i)^3 ≤ wild f i ∧ s * (2^i.1 * mass f i) ≤ s^(2/3:ℝ) * wild f i^(1/3:ℝ) := by
  have hi : Inside i := hc.1.1
  obtain ⟨-, w0, h1, -⟩ := Good.rest_ineq h (show i.2 < 2^i.1 from hi)
  change (2^i.1 * mass f i)^2 * rest f i ≤ wild f i at h1
  have h2 : s * (2^i.1 * mass f i)^3 ≤ wild f i := by
    calc _ = (2^i.1 * mass f i)^2 * (s * (2^i.1 * mass f i)) := by ring
      _ ≤ (2^i.1 * mass f i)^2 * rest f i := by gcongr; exact hc.2.2.le
      _ ≤ _ := h1
  refine ⟨h2, of_cube hs.le w0 ?_⟩
  calc _ = s^2 * (s * (2^i.1 * mass f i)^3) := by ring
    _ ≤ _ := by gcongr

open Classical in
/-- **One leaf.** The middle term is only there if the leaf has mass less than μ. -/
theorem leaf_rest (h : QDens f) (hn : 0 < n) (hs : 0 < s) (hμ : 0 ≤ μ) (hq : Inside q) (hc : ¬ Cut μ s f n q) :
    rest f q ≤ s^(2/3:ℝ) * wild f q^(1/3:ℝ) + (if mass f q < μ then 2 * μ^(2/3:ℝ) * wild f q^(1/3:ℝ) else 0) +
      1/n * √(wild f q) := by
  obtain ⟨v0, w0, h1, h2⟩ := Good.rest_ineq h (show q.2 < 2^q.1 from hq)
  change (2^q.1 * mass f q)^2 * rest f q ≤ wild f q at h1
  change rest f q ^ 2 ≤ (2^q.1)⁻¹ * wild f q at h2
  change 0 ≤ rest f q at v0
  change 0 ≤ wild f q at w0
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hm : 0 ≤ mass f q := mass_nonneg (fun x _ => h.nonneg x) hq
  have t1 : 0 ≤ s^(2/3:ℝ) * wild f q^(1/3:ℝ) := by positivity
  have t2 : 0 ≤ 2 * μ^(2/3:ℝ) * wild f q^(1/3:ℝ) := by positivity
  have t2' : 0 ≤ if mass f q < μ then 2 * μ^(2/3:ℝ) * wild f q^(1/3:ℝ) else 0 := by split_ifs <;> first | exact t2 | exact le_rfl
  have t3 : 0 ≤ 1/n * √(wild f q) := by positivity
  by_cases c1 : mass f q < μ
  · have h3 : rest f q / 2 ≤ μ^(2/3:ℝ) * wild f q^(1/3:ℝ) := by
      refine of_cube hμ w0 ?_
      calc (rest f q / 2)^3 = rest f q ^ 3 / 8 := by ring
        _ ≤ 8 * mass f q ^ 2 * wild f q / 8 := by gcongr; exact light_cell h hq
        _ = mass f q ^ 2 * wild f q := by ring
        _ ≤ _ := by gcongr
    rw [ite_eq_left c1]; linarith
  by_cases c2 : 2^q.1 ≤ n^2
  · have h3 : rest f q ≤ s * (2^q.1 * mass f q) := not_lt.mp fun h3 => hc ⟨⟨hq, c2⟩, not_lt.mp c1, h3⟩
    have h4 : rest f q ≤ s^(2/3:ℝ) * wild f q^(1/3:ℝ) := by
      refine of_cube hs.le w0 ?_
      calc rest f q ^ 3 = rest f q ^ 2 * rest f q := by ring
        _ ≤ (s * (2^q.1 * mass f q))^2 * rest f q := by gcongr
        _ = s^2 * ((2^q.1 * mass f q)^2 * rest f q) := by ring
        _ ≤ _ := by gcongr
    linarith
  · have h3 : rest f q ≤ 1/n * √(wild f q) := by
      refine (pow_le_pow_iff_left₀ v0 t3 two_ne_zero).mp (h2.trans ?_)
      rw [mul_pow, Real.sq_sqrt w0, one_div, inv_pow]
      gcongr
      exact_mod_cast (not_le.mp c2).le
    linarith

end OracleCount.PrunedTree.Flat
