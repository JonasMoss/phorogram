import FlatPrice.Rate

/-! # Theorem 10, part 2

Let f ≥ m > 0 and let V_p(f²) be at most W for some p > 2/3. Take the tree `grow` with μ = 2K log n / n and s = 1/n.

* `grow_price`: the cuts cost at most the leaves, and the leaves at most a multiple of the integral of the maximal
  function `peak`. So the number of levels does not count.
* `light_sum`: a leaf with mass below μ has length at most μ/m, so it lies in an interval on which f² is steep, and there
  is little room for such leaves by the weak-type bound. -/

open MeasureTheory Finset
noncomputable section
namespace OracleCount.PrunedTree.Flat
open Good (rest wild steep peak)
open SquareRisk (QDens)
open RoughRisk (Family rough RoughLE)

variable {f : ℝ → ℝ} {n J : ℕ} {μ s p W K y m : ℝ} {i q : ℕ × ℕ} {T : Finset (ℕ × ℕ)}

/-- The height at a half is at most twice the height. -/
theorem noise_up (h : QDens f) (hi : Inside (up q)) (hq : q = low (up q) ∨ q = high (up q)) :
    noise f n q ≤ 2 * noise f n (up q) := by
  have h1 := mass_adds h.int_one (up q) hi
  have h2 := mass_nonneg (fun x _ => h.nonneg x) hi.low
  have h3 := mass_nonneg (fun x _ => h.nonneg x) hi.high
  have h4 : mass f q ≤ mass f (up q) := by
    rcases hq with e | e <;> have := congrArg (mass f) e <;> linarith
  have h5 : (2:ℝ)^q.1 = 2 * 2^(up q).1 := by
    rcases hq with e | e <;> · rw [e]; simp only [up_low, up_high]; exact pow_succ' _ _
  unfold noise
  rw [h5, ← mul_div_assoc, mul_assoc]; gcongr

theorem cell_up_sub (hq : q = low (up q) ∨ q = high (up q)) : cell q ⊆ cell (up q) := by
  rcases hq with e | e <;> rw [e]
  · simp only [up_low]; exact Good.left_sub _ _
  · simp only [up_high]; exact Good.right_sub _ _

/-- The integral of `peak` over a leaf. -/
theorem steep_mass (hi : Inside q) (hJ : (up q).1 ≤ J) (hq : q = low (up q) ∨ q = high (up q)) :
    (2^q.1)⁻¹ * steep f (up q) ≤ mass (peak f J) q := by
  have hs : cell q ⊆ Set.Ioc 0 1 := Good.cell_sub hi
  have h1 : IntegrableOn (peak f J) (cell q) := Good.peak_int.mono_set hs
  have hv : volume (cell q) ≠ ⊤ := by simp [cell]
  have h2 := setIntegral_mono_on (integrableOn_const hv) h1 measurableSet_Ioc fun x hx =>
    Good.steep_le_peak (f := f) (j := (up q).1) (k := (up q).2) hJ (cell_up_sub hq hx)
  rwa [setIntegral_const, cell_real, smul_eq_mul] at h2

/-- **The price**, by the maximal function. -/
theorem grow_price (h : QDens f) (hn : 0 < n) (hJ : Nat.log 2 (n^2) ≤ J) :
    ∑ i ∈ grow μ (1/n) f n, noise f n i ≤ 4 * (1/n:ℝ)^(2/3:ℝ) * ∫ x in Set.Ioc 0 1, peak f J x := by
  have hT := grow_tree (μ := μ) (s := 1/(n:ℝ)) (f := f) (n := n)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hs : (0:ℝ) < 1/n := by positivity
  set T := grow μ (1/(n:ℝ)) f n
  have h0 : ∀ q ∈ leaves T, 0 ≤ mass (peak f J) q := fun q hq =>
    mass_nonneg (fun x _ => Good.peak_nonneg x) (hT.leaf hq).1
  have e1 := noise_leaves hT h.int_one h.mass
  have e2 : ∑ q ∈ leaves T, mass (peak f J) q = ∫ x in Set.Ioc 0 1, peak f J x := by
    rw [hT.sum_leaves, sum_eq_zero fun i hi => by
      rw [mass_adds (f := peak f J) Good.peak_int i (hT i hi).1.1]; ring]
    simp [mass, cell]
  have e3 : noise f n (0,0) = 1/n := by simp [noise, mass_top h.mass]
  have h1 : ∑ i ∈ T, noise f n i ≤ ∑ q ∈ (leaves T).erase (0,0), noise f n q := by
    by_cases hz : (0,0) ∈ leaves T
    · have := add_sum_erase _ (noise f n) hz
      linarith
    · rw [erase_eq_of_notMem hz]; linarith
  rw [← e2, mul_sum]
  refine h1.trans ((sum_le_sum fun q hq => ?_).trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
    fun q hq _ => mul_nonneg (by positivity) (h0 q hq)))
  obtain ⟨hq0, hq1⟩ := mem_erase.mp hq
  obtain ⟨h2, h3⟩ := (leaf_up hq1).resolve_left hq0
  have hin := (hT _ h2).1
  have h4 := noise_up (n := n) h hin.1 h3
  have h5 := (cut_height h hs (cut_of_mem h2)).2
  have h6 := steep_mass (f := f) (J := J) (hT.leaf hq1).1 ((Nat.le_log_of_pow_le one_lt_two hin.2).trans hJ) h3
  have e4 : noise f n (up q) = 1/n * (2^(up q).1 * mass f (up q)) := by rw [noise]; ring
  have h7 : (2:ℝ)^q.1 = 2 * 2^(up q).1 := by
    rcases h3 with e | e <;> · rw [e]; simp only [up_low, up_high]; exact pow_succ' _ _
  have e5 : (2^q.1)⁻¹ * steep f (up q) = wild f (up q)^(1/3:ℝ) / 2 := by rw [steep, h7]; field_simp
  rw [e5] at h6
  calc noise f n q ≤ 2 * ((1/n:ℝ)^(2/3:ℝ) * wild f (up q)^(1/3:ℝ)) := by rw [e4] at h4; linarith
    _ = 4 * (1/n:ℝ)^(2/3:ℝ) * (wild f (up q)^(1/3:ℝ) / 2) := by ring
    _ ≤ _ := by gcongr

/-- f ≥ m bounds the masses from below. -/
theorem mass_ge (h : QDens f) (hm : ∀ x ∈ Set.Ioc (0:ℝ) 1, m ≤ f x) (hi : Inside i) : m * (2^i.1)⁻¹ ≤ mass f i := by
  have hs : cell i ⊆ Set.Ioc 0 1 := Good.cell_sub hi
  have hv : volume (cell i) ≠ ⊤ := by simp [cell]
  have h2 := setIntegral_mono_on (integrableOn_const hv) (h.int_one.mono_set hs) measurableSet_Ioc fun x hx =>
    hm x (hs hx)
  rwa [setIntegral_const, cell_real, smul_eq_mul, mul_comm] at h2

/-- The leaves of R lie in the set where `peak` is above y, so they are short together. -/
theorem short_sum (hp : 0 < p) (hW : RoughLE (SquareRisk.sq f) p W) (hT : IsTree n T) (hy : 0 < y) {R : Finset (ℕ × ℕ)}
    (hR : R ⊆ leaves T) (h : ∀ q ∈ R, ∀ x ∈ cell q, y < peak f J x) : ∑ q ∈ R, ((2:ℝ)^q.1)⁻¹ ≤ W * y^(-(3*p/2)) := by
  have hW0 := Good.order_nonneg hW
  have h1 := Good.weak_type (J := J) hp hW hy
  have hF := leaves_family hT hR
  have hd : Set.PairwiseDisjoint (R : Set (ℕ × ℕ)) cell := fun a ha b hb hab =>
    hF.disj (by simpa using mem_image_of_mem bin ha) (by simpa using mem_image_of_mem bin hb) (bin_inj.ne hab)
  have h2 : ENNReal.ofReal (∑ q ∈ R, ((2:ℝ)^q.1)⁻¹) ≤ ENNReal.ofReal (W * y^(-(3*p/2))) := by
    calc _ = ∑ q ∈ R, volume (cell q) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
          exact sum_congr rfl fun q _ => by rw [Good.cell_vol, one_div]
      _ = volume (⋃ q ∈ R, cell q) := (measure_biUnion_finset hd fun _ _ => measurableSet_Ioc).symm
      _ ≤ volume.restrict (Set.Ioc (0:ℝ) 1) {x | y < peak f J x} := by
          rw [Measure.restrict_apply (measurableSet_lt measurable_const Good.peak_meas)]
          refine measure_mono (Set.iUnion₂_subset fun q hq x hx => ⟨h q hq x hx, ?_⟩)
          exact Good.cell_sub (hT.leaf (hR hq)).1 hx
      _ ≤ _ := h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2

/-- **The leaves where f² is steep** have a small sum. -/
theorem steep_sum (hp : 2/3 < p) (hW : RoughLE (SquareRisk.sq f) p W) (hT : IsTree n T) (hy : 0 < y)
    {R : Finset (ℕ × ℕ)} (hR : R ⊆ leaves T) (h : ∀ q ∈ R, ∀ x ∈ cell q, y < peak f J x) :
    ∑ q ∈ R, wild f q^(1/3:ℝ) ≤ 2 * W * y^(1-3*p/2) := by
  have h1 := short_sum (by linarith) hW hT hy hR h
  have h2 := hW _ (leaves_family hT hR)
  rw [sum_image bin_inj.injOn] at h2
  have h3 : ∑ q ∈ R, ((2:ℝ)^q.1)⁻¹ * steep f q^(3*p/2) ≤ W := by
    refine (sum_le_sum fun q _ => ?_).trans h2
    have h4 := Good.summand_power (wild_nonneg (f := f) q) (r := (2^q.1)⁻¹) (by positivity) p
    rw [bin_length, show steep f q = wild f q^(1/3:ℝ) / (2^q.1)⁻¹ by rw [steep, div_inv_eq_mul, mul_comm]]
    exact h4.le
  have h5 (q : ℕ × ℕ) : wild f q^(1/3:ℝ) ≤ y * ((2:ℝ)^q.1)⁻¹ + y^(1-3*p/2) * (((2:ℝ)^q.1)⁻¹ * steep f q^(3*p/2)) := by
    have hz : 0 ≤ steep f q := Good.steep_nonneg q
    have e : wild f q^(1/3:ℝ) = ((2:ℝ)^q.1)⁻¹ * steep f q := by rw [steep]; field_simp
    have h6 : steep f q ≤ y + y^(1-3*p/2) * steep f q^(3*p/2) := by
      rcases le_total (steep f q) y with h7 | h7
      · have : 0 ≤ y^(1-3*p/2) * steep f q^(3*p/2) := by positivity
        linarith
      · have hz0 : 0 < steep f q := hy.trans_le h7
        have h8 : steep f q = steep f q^(1-3*p/2) * steep f q^(3*p/2) := by
          rw [← Real.rpow_add hz0]; norm_num
        have h9 : steep f q^(1-3*p/2) ≤ y^(1-3*p/2) := Real.rpow_le_rpow_of_nonpos hy h7 (by linarith)
        have h10 : steep f q^(1-3*p/2) * steep f q^(3*p/2) ≤ y^(1-3*p/2) * steep f q^(3*p/2) := by gcongr
        linarith
    rw [e]
    calc _ ≤ ((2:ℝ)^q.1)⁻¹ * (y + y^(1-3*p/2) * steep f q^(3*p/2)) := by gcongr
      _ = _ := by ring
  calc _ ≤ y * ∑ q ∈ R, ((2:ℝ)^q.1)⁻¹ + y^(1-3*p/2) * ∑ q ∈ R, ((2:ℝ)^q.1)⁻¹ * steep f q^(3*p/2) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_le_sum fun q _ => h5 q
    _ ≤ y * (W * y^(-(3*p/2))) + y^(1-3*p/2) * W := by gcongr
    _ = _ := by rw [Real.rpow_sub hy, Real.rpow_one, Real.rpow_neg hy.le]; ring

/-- **The light leaves.** -/
theorem light_sum (h : QDens f) (hp : 2/3 < p) (hW : RoughLE (SquareRisk.sq f) p W) (hm0 : 0 < m)
    (hm : ∀ x ∈ Set.Ioc (0:ℝ) 1, m ≤ f x) (hs : 0 < s) (hμ : 0 < μ) {R : Finset (ℕ × ℕ)}
    (hR : R ⊆ (leaves (grow μ s f n)).erase (0,0)) (hl : ∀ q ∈ R, mass f q < μ) :
    ∑ q ∈ R, wild f q^(1/3:ℝ) ≤ 2 * W * (m^2 * s^(1/3:ℝ) / (4*μ))^(1-3*p/2) := by
  have hT := grow_tree (μ := μ) (s := s) (f := f) (n := n)
  refine steep_sum (J := Nat.log 2 (n^2)) hp hW hT (by positivity) (hR.trans (erase_subset _ _)) fun q hq x hx => ?_
  obtain ⟨hq0, hq1⟩ := mem_erase.mp (hR hq)
  obtain ⟨h2, h3⟩ := (leaf_up hq1).resolve_left hq0
  have hin := (hT _ h2).1
  have hi : Inside (up q) := hin.1
  have h4 := (cut_height h hs (cut_of_mem h2)).1
  have h5 := Good.steep_le_peak (f := f) (j := (up q).1) (k := (up q).2) (Nat.le_log_of_pow_le one_lt_two hin.2)
    (cell_up_sub h3 hx)
  refine lt_of_lt_of_le ?_ h5
  have hz : (0:ℝ) < 2^(up q).1 := by positivity
  have h7 : (2:ℝ)^q.1 = 2 * 2^(up q).1 := by
    rcases h3 with e | e <;> · rw [e]; simp only [up_low, up_high]; exact pow_succ' _ _
  have a1 := (mass_ge h hm (hT.leaf hq1).1).trans_lt (hl q hq)
  rw [h7] at a1
  have a2 : m < 2 * μ * 2^(up q).1 := by
    have := mul_lt_mul_of_pos_right a1 (show (0:ℝ) < 2 * 2^(up q).1 by positivity)
    rw [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at this; linarith
  have a3 : m ≤ 2^(up q).1 * mass f (up q) := by
    have := mul_le_mul_of_nonneg_left (mass_ge h hm hi) hz.le
    calc m = 2^(up q).1 * (m * (2^(up q).1)⁻¹) := by field_simp
      _ ≤ _ := this
  have a4 : s^(1/3:ℝ) * m ≤ wild f (up q)^(1/3:ℝ) := by
    have h8 : (s * m^3)^(1/3:ℝ) ≤ wild f (up q)^(1/3:ℝ) :=
      Real.rpow_le_rpow (by positivity) (le_trans (by gcongr) h4) (by norm_num)
    rwa [Real.mul_rpow hs.le (by positivity), ← Real.rpow_natCast_mul hm0.le,
      show ((3:ℕ):ℝ) * (1/3) = 1 by norm_num, Real.rpow_one] at h8
  have hs3 : 0 < s^(1/3:ℝ) := by positivity
  change _ < 2^(up q).1 * wild f (up q)^(1/3:ℝ)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left a4 hz.le)
  rw [div_lt_iff₀ (by positivity)]
  have a5 : 0 < s^(1/3:ℝ) * m := by positivity
  nlinarith [mul_lt_mul_of_pos_left a2 a5, mul_pos (mul_pos hz a5) hμ]

end OracleCount.PrunedTree.Flat
