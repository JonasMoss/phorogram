import PrunedTree.RoughMain

/-! # The pruned tree for every density in L²

Theorem 11 of `oracle/entries/roughness.md`. Let 0 ≤ f₁ ≤ f. The tree of f costs at most log n times
(log n / n)^(2/3) V + ∫(f-f₁)² + 1/n, if V bounds the roughness of f₁² of order 2/3. The constant is 260 (1 + ∫f²). -/

open MeasureTheory Finset
noncomputable section
namespace OracleCount.PrunedTree.Good
open TameRisk (L2Dens)
open RoughRisk (Family rough)

variable {f g : ℝ → ℝ} {n j k : ℕ} {V : ℝ}

/-- A part g of f: 0 ≤ g ≤ f on [0,1]. -/
structure Part (f g : ℝ → ℝ) : Prop where
  meas : Measurable g
  nonneg : ∀ x ∈ Set.Ioc (0:ℝ) 1, 0 ≤ g x
  le : ∀ x ∈ Set.Ioc (0:ℝ) 1, g x ≤ f x

theorem Part.int_one (p : Part f g) (h : L2Dens f) : IntegrableOn g (Set.Ioc 0 1) := by
  refine h.int_one.mono' p.meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (p.nonneg x hx)]; exact p.le x hx

theorem Part.int_two (p : Part f g) (h : L2Dens f) : IntegrableOn (fun x => g x ^ 2) (Set.Ioc 0 1) := by
  refine h.int_two.mono' (p.meas.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (p.nonneg x hx) (p.le x hx) 2

theorem Part.int_diff (p : Part f g) (h : L2Dens f) : IntegrableOn (fun x => (f x - g x)^2) (Set.Ioc 0 1) := by
  refine h.int_two.mono' ((h.meas.sub p.meas).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := p.nonneg x hx
  have h2 := p.le x hx
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

theorem Part.int_sub (p : Part f g) (h : L2Dens f) : IntegrableOn (fun x => f x - g x) (Set.Ioc 0 1) :=
  h.int_one.sub (p.int_one h)

theorem in_unit (hk : k < 2^j) {x : ℝ} (hx : x ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j)) : x ∈ Set.Ioc (0:ℝ) 1 :=
  cell_sub hk ⟨hx.1, hx.2.le⟩

/-- The squared distance of f from the one of its part. -/
theorem Part.rest_le (p : Part f g) (h : L2Dens f) (hk : k < 2^j) :
    rest f (j,k) ≤ 2 * rest g (j,k) + 2 * mass (fun x => (f x - g x)^2) (j,k) := by
  have i1 := p.int_one h
  have i2 := p.int_two h
  set c := 2^j * mass g (j,k) with hc
  have e := rest_const i1 i2 hk c
  rw [sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at e
  refine (rest_le_const h.int_one h.int_two hk c).trans ?_
  have i3 := sub_sq_int i1 i2 c
  rw [← e, ← mass_two i3 (p.int_diff h) hk]
  refine mass_mono (sub_sq_int h.int_one h.int_two c) (two_int i3 (p.int_diff h)) hk fun x _ => ?_
  nlinarith [sq_nonneg ((g x - c) - (f x - g x))]

/-- **The price of a bin that is cut.** -/
theorem Part.price_cut (p : Part f g) (h : L2Dens f) (i4 : IntegrableOn (fun x => g x ^ 4) (Set.Ioc 0 1))
    (hk : k < 2^j) {s : ℝ} (hs : Real.log n / n = s) (h0 : 0 < s)
    (hc : price f n (j,k) < rest f (j,k)) : price f n (j,k) ≤
      10 * s^(2/3:ℝ) * wild g (j,k)^(1/3:ℝ) + 4 * mass (fun x => (f x - g x)^2) (j,k) := by
  have i1 := p.int_one h
  obtain ⟨hr, hw, h1, h2⟩ := rest_ineq_of p.nonneg i1 (p.int_two h) i4 hk
  have h3 := p.rest_le h hk
  have hD : 0 ≤ mass (fun x => (f x - g x)^2) (j,k) := setIntegral_nonneg (cell_meas _) fun _ _ => sq_nonneg _
  have hm : 0 ≤ mass g (j,k) := setIntegral_nonneg (cell_meas _) fun x hx => p.nonneg x (cell_sub hk hx)
  have hy := mass_young (p.int_sub h) (p.int_diff h) hk s
  have e1 : mass f (j,k) = mass g (j,k) + mass (fun x => f x - g x) (j,k) := by
    rw [← mass_add i1 (p.int_sub h) hk]; congr 1; funext x; ring
  have hm2 : 0 ≤ mass (fun x => f x - g x) (j,k) :=
    setIntegral_nonneg (cell_meas _) fun x hx => sub_nonneg.mpr (p.le x (cell_sub hk hx))
  have hX : 0 ≤ s^(2/3:ℝ) * wild g (j,k)^(1/3:ℝ) := by positivity
  have hd : (0:ℝ) < 2^j := by positivity
  have hq : 0 ≤ s * (2^j * mass (fun x => f x - g x) (j,k)) := by positivity
  rw [price_eq, hs] at hc ⊢
  rw [e1] at hc ⊢
  rcases le_total (s * (2^j * (mass g (j,k) + mass (fun x => f x - g x) (j,k))) + s^2 * 2^j)
    (4 * mass (fun x => (f x - g x)^2) (j,k)) with h4 | h4
  · refine h4.trans (le_add_of_nonneg_left ?_)
    rw [mul_assoc]; positivity
  have h5 : s * (2^j * mass g (j,k)) + s^2 * 2^j < 4 * rest g (j,k) := by
    rw [mul_add, mul_add] at hc h4; linarith
  obtain ⟨h6, h7⟩ := cube_price (B := 16 * wild g (j,k)) h0 (by positivity) hd (by linarith)
    (by calc _ = 16 * rest g (j,k)^2 := by ring
          _ ≤ 16 * ((2^j)⁻¹ * wild g (j,k)) := by gcongr
          _ = _ := by ring) h5
  have key {y : ℝ} (h5 : y^3 ≤ s^2 * (16 * wild g (j,k))) : y ≤ 3 * (s^(2/3:ℝ) * wild g (j,k)^(1/3:ℝ)) := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (h5.trans ?_)
    rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast h0.le, ← Real.rpow_mul_natCast hw]
    norm_num
    nlinarith [mul_nonneg (sq_nonneg s) hw]
  have h8 := key h6
  have h9 := key h7
  rw [mul_add, mul_add, mul_assoc 10]
  linarith

/-- The squared distances of short intervals. -/
theorem Part.fine (p : Part f g) (h : L2Dens f) (i4 : IntegrableOn (fun x => g x ^ 4) (Set.Ioc 0 1))
    (hk : k < 2^j) {d : ℝ} (hd0 : 0 < d) (hd : ((2:ℝ)^j)⁻¹ ≤ d^2) :
    rest g (j,k) ≤ d^(2/3:ℝ) * wild g (j,k)^(1/3:ℝ) * (1 + ∫ x in (0:ℝ)..1, f x ^ 2) := by
  have i2 := p.int_two h
  obtain ⟨hr, hw, -, h2⟩ := rest_ineq_of p.nonneg (p.int_one h) i2 i4 hk
  have h3 : rest g (j,k) ≤ ∫ x in (0:ℝ)..1, f x ^ 2 := by
    calc _ ≤ mass (fun x => g x ^ 2) (j,k) := sub_le_self _ (by positivity)
      _ ≤ mass (fun x => f x ^ 2) (j,k) := mass_mono i2 h.int_two hk fun x hx =>
          pow_le_pow_left₀ (p.nonneg x (in_unit hk hx)) (p.le x (in_unit hk hx)) 2
      _ ≤ _ := by
          rw [intervalIntegral.integral_of_le zero_le_one]
          exact setIntegral_mono_set h.int_two (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ (cell_sub hk))
  set F := ∫ x in (0:ℝ)..1, f x ^ 2
  have hF : 0 ≤ F := hr.trans h3
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hd0.le, ← Real.rpow_mul_natCast hw]
  norm_num
  have h4 : F ≤ (1+F)^3 := by nlinarith [pow_nonneg hF 3, sq_nonneg F]
  calc rest g (j,k)^3 = rest g (j,k)^2 * rest g (j,k) := by ring
    _ ≤ (d^2 * wild g (j,k)) * (1+F)^3 := by
        gcongr
        · exact h2.trans (by gcongr)
        · exact h3.trans h4

/-- **A tree for a split density** f = g + (f-g). -/
theorem split_tree (h : L2Dens f) (p : Part f g) (i4 : IntegrableOn (fun x => g x ^ 4) (Set.Ioc 0 1))
    (hV : ∀ S, Family S → rough (SquareRisk.sq g) S ≤ V) (hn : 2 ≤ n) :
    ∃ T, IsTree n T ∧ cost f n T ≤ 260 * (1 + ∫ x in (0:ℝ)..1, f x ^ 2) * Real.log n *
      ((Real.log n / n)^(2/3:ℝ) * V + (∫ x in (0:ℝ)..1, (f x - g x)^2) + 1/n) := by
  obtain ⟨hL, hs, hs1, hL1, -⟩ := rate_facts hn
  have hV0 := nonneg_of_rough hV
  have hn0 : (0:ℝ) < n := by positivity
  set F := ∫ x in (0:ℝ)..1, f x ^ 2
  have hF : 0 ≤ F := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  set D := ∫ x in (0:ℝ)..1, (f x - g x)^2 with hD
  have hD0 : 0 ≤ D := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  set s := Real.log n / n with hsd
  set r := s^(2/3:ℝ) with hrd
  have hr0 : 0 < r := by positivity
  have hwi {j k : ℕ} (hk : k < 2^j) : 0 ≤ wild g (j,k)^(1/3:ℝ) :=
    Real.rpow_nonneg (rest_ineq_of p.nonneg (p.int_one h) (p.int_two h) i4 hk).2.1 _
  have hDi (i) : 0 ≤ mass (fun x => (f x - g x)^2) i := setIntegral_nonneg (cell_meas _) fun _ _ => sq_nonneg _
  obtain ⟨T, hT, hc⟩ := any_tree h hn
    (a := fun i => 10 * r * wild g i^(1/3:ℝ) + 4 * mass (fun x => (f x - g x)^2) i) (A := 10 * r * V + 4 * D)
    (E := 2 * ((1/(n:ℝ))^(2/3:ℝ) * V * (1+F)) + 2 * D)
    (fun j k hk => add_nonneg (mul_nonneg (by positivity) (hwi hk)) (mul_nonneg (by norm_num) (hDi _)))
    (fun j k hk => p.price_cut h i4 hk hsd.symm hs)
    (fun j => by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, mass_sum (p.int_diff h)]
      gcongr; exact level_rough hV Subset.rfl)
    (fun j hj => by
      calc _ ≤ ∑ k ∈ range (2^j), (2 * ((1/(n:ℝ))^(2/3:ℝ) * wild g (j,k)^(1/3:ℝ) * (1+F)) +
            2 * mass (fun x => (f x - g x)^2) (j,k)) := sum_le_sum fun k hk => by
              have hk := mem_range.mp hk
              linarith [p.rest_le h hk, p.fine h i4 hk (by positivity) hj]
        _ ≤ _ := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, ← mul_sum, mass_sum (p.int_diff h)]
          gcongr; exact level_rough hV Subset.rfl)
  refine ⟨T, hT, hc.trans ?_⟩
  have h1 : (1/(n:ℝ))^(2/3:ℝ) ≤ 9/4 * (Real.log n * r) := by
    calc _ ≤ (3/2 * s)^(2/3:ℝ) := by
          gcongr
          rw [hsd, ← mul_div_assoc]; gcongr
      _ = (3/2)^(2/3:ℝ) * r := by rw [Real.mul_rpow (by norm_num) hs.le]
      _ ≤ (3/2)^(1:ℝ) * r := by gcongr <;> norm_num
      _ ≤ (3/2 * Real.log n) * (3/2 * r) := by
          rw [Real.rpow_one]; exact le_mul_of_one_le_left (by positivity) hL1
      _ = _ := by ring
  have h2 : D ≤ 3/2 * Real.log n * D := le_mul_of_one_le_left hD0 hL1
  have h3 : 2 * s = 2 * Real.log n * (1/n) := by rw [hsd]; ring
  calc _ ≤ 2 * Real.log n * (1/n) + 25 * Real.log n * (10 * r * V + 4 * D) +
        (2 * (9/4 * (Real.log n * r) * V * (1+F)) + 2 * (3/2 * Real.log n * D)) := by rw [h3]; gcongr
    _ = Real.log n * (250 * (r*V) + 103 * D + 2 * (1/n)) + 9/2 * (Real.log n * (r*V)) * (1+F) := by ring
    _ ≤ Real.log n * (250 * (r*V) + 103 * D + 2 * (1/n)) * (1+F) + 9/2 * (Real.log n * (r*V)) * (1+F) :=
        add_le_add (le_mul_of_one_le_right (by positivity) (by linarith)) le_rfl
    _ = (1+F) * Real.log n * (254.5 * (r*V) + 103 * D + 2 * (1/n)) := by ring
    _ ≤ (1+F) * Real.log n * (260 * (r*V) + 260 * D + 260 * (1/n)) := by gcongr <;> norm_num
    _ = _ := by ring

/-- From a tree to the mean loss, for a cost of this kind. -/
theorem absorb_split {lam c F U K : ℝ} (hn : 2 ≤ n) (hlam : 0 ≤ lam) (hF : 0 ≤ F) (hU : 1/(n:ℝ) ≤ 3/2 * U)
    (h : c ≤ K * (1+F) * Real.log n * U) :
    100 * lam * c + 32 / n^4 * (1 + F) ≤ (100 * K * lam + 72) * (1+F) * Real.log n * U := by
  obtain ⟨hL, -, -, hL1, -⟩ := rate_facts hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h4 : 32 / (n:ℝ)^4 ≤ 32 * (1/n) := by
    rw [mul_one_div]; gcongr; exact le_self_pow₀ hn1 (by norm_num)
  have hU0 : 0 ≤ U := by have : 0 < 1/(n:ℝ) := by positivity
                         linarith
  calc _ ≤ 100 * lam * (K * (1+F) * Real.log n * U) + 32 * ((3/2 * Real.log n) * (3/2 * U)) * (1+F) := by
        gcongr
        exact h4.trans (by gcongr; exact hU.trans (le_mul_of_one_le_left (by positivity) hL1))
    _ = _ := by ring

end OracleCount.PrunedTree.Good
