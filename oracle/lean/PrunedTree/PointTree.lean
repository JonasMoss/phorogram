import PrunedTree.SplitTree

/-! # A bound at each point gives a bound for the tree

Let g be a part of f, and let T be the tree of g: an interval is cut if the squared distance of g is above the price of
g. Suppose that there is an integrable function u with s g(x) / |I| + s² / |I|² ≤ u(x) for each interval I that is cut
and almost each x in it, where s = log n / n. Then the cost of T for f is at most a multiple of s + ∫u + ∫(f-g)². There is no
factor log n for the number of levels, since the price of all cuts is at most the price of the leaves. -/

open MeasureTheory Finset
noncomputable section
namespace OracleCount.PrunedTree.Good
open TameRisk (L2Dens)

variable {f g u : ℝ → ℝ} {n j k J : ℕ}

/-- The intervals of level j that are leaves. -/
def stops (g : ℝ → ℝ) (n j : ℕ) : Finset ℕ := reach g n j \ cuts g n j

theorem cuts_reach (j : ℕ) : cuts g n j ⊆ reach g n j := by
  classical
  rw [cuts_eq]; exact filter_subset _ _

theorem stops_sub (j : ℕ) : stops g n j ⊆ range (2^j) := sdiff_subset.trans (reach_sub j)

/-- The sum over all leaves of the first J levels. -/
def leafSum (g : ℝ → ℝ) (n J : ℕ) (φ : ℕ × ℕ → ℝ) : ℝ :=
  ∑ j ∈ range J, ∑ k ∈ stops g n j, φ (j,k) + ∑ k ∈ reach g n J, φ (J,k)

/-- If φ(I) is c(I) and the sum over the halves, then φ([0,1]) is the sum of c over the cuts and of φ over the leaves. -/
theorem tree_split {φ c : ℕ × ℕ → ℝ} (h : ∀ j k, k < 2^j → φ (j,k) = c (j,k) + (φ (j+1, 2*k) + φ (j+1, 2*k+1)))
    (J : ℕ) : φ (0,0) = ∑ i ∈ down g n J, c i + leafSum g n J φ := by
  classical
  induction J with
  | zero => simp [down, leafSum, reach]
  | succ J ih =>
    rw [ih, leafSum, leafSum, down_sum, down_sum, sum_range_succ, sum_range_succ, reach_sum (fun k => φ (J+1,k))]
    have e : ∑ k ∈ reach g n J, φ (J,k) = ∑ k ∈ stops g n J, φ (J,k) + ∑ k ∈ cuts g n J, φ (J,k) :=
      (sum_sdiff (cuts_reach J)).symm
    have e2 : ∑ k ∈ cuts g n J, φ (J,k) = ∑ k ∈ cuts g n J, c (J,k) +
        ∑ k ∈ cuts g n J, (φ (J+1, 2*k) + φ (J+1, 2*k+1)) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun k hk => h J k (mem_range.mp (cuts_sub J hk))
    rw [e, e2]; ring

theorem leafSum_add (φ ψ : ℕ × ℕ → ℝ) : leafSum g n J (fun i => φ i + ψ i) = leafSum g n J φ + leafSum g n J ψ := by
  simp only [leafSum, sum_add_distrib]; ring

/-- The leaves are disjoint, and make up [0,1]. -/
theorem leafSum_mass (hu : IntegrableOn u (Set.Ioc 0 1)) (J : ℕ) :
    leafSum g n J (mass u) = ∫ x in (0:ℝ)..1, u x := by
  have h := tree_split (g := g) (n := n) (φ := mass u) (c := fun _ => 0)
    (fun j k hk => by rw [zero_add]; exact mass_split hu hk) J
  rw [sum_const_zero, zero_add] at h
  rw [← h]; simp [mass, cell, intervalIntegral.integral_of_le]

/-- **The price of all cuts is at most the one of the leaves.** -/
theorem price_leaves (h : L2Dens f) (J : ℕ) : ∑ i ∈ down g n J, price f n i ≤ leafSum g n J (price f n) := by
  have e := tree_split (g := g) (n := n) (φ := price f n)
    (c := fun i => price f n i - (price f n (i.1+1, 2*i.2) + price f n (i.1+1, 2*i.2+1))) (fun j k _ => by ring) J
  have h0 := price_nonneg h (n := n) (j := 0) (k := 0) (by simp)
  have h1 : ∑ i ∈ down g n J, (price f n i - (price f n (i.1+1, 2*i.2) + price f n (i.1+1, 2*i.2+1))) ≤
      ∑ i ∈ down g n J, -price f n i := sum_le_sum fun i hi => by
    have hk := mem_range.mp (cuts_sub _ (mem_down.mp hi).2)
    have e2 : price f n (i.1+1, 2*i.2) + price f n (i.1+1, 2*i.2+1) =
        2 * price f n i + 2^(i.1+1) * (Real.log n^2 / n^2) := by
      have : mass f i = mass f (i.1, i.2) := rfl
      simp only [price]; rw [this, mass_split h.int_one hk, pow_succ]; ring
    have : 0 ≤ 2^(i.1+1) * (Real.log n^2 / n^2) := by positivity
    linarith
  rw [sum_neg_distrib] at h1
  linarith

/-- The cost of the tree of g for f. -/
theorem cost_leaves (h : L2Dens f) (J : ℕ) :
    cost f n (down g n J) ≤ leafSum g n J (fun i => rest f i + price f n i) := by
  have e := tree_split (g := g) (n := n) (φ := rest f) (c := fun i => coef f i ^ 2) (fun j k hk => rest_split h hk) J
  rw [cost, bias, ← rest_top h, leafSum_add]
  linarith [price_leaves h (g := g) (n := n) J]

/-- The price of f from the one of g. -/
theorem Part.price_le (p : Part f g) (h : L2Dens f) (hk : k < 2^j) :
    price f n (j,k) ≤ 2 * price g n (j,k) + mass (fun x => (f x - g x)^2) (j,k) := by
  have hy := mass_young (p.int_sub h) (p.int_diff h) hk (Real.log n / n)
  have e1 : mass f (j,k) = mass g (j,k) + mass (fun x => f x - g x) (j,k) := by
    rw [← mass_add (p.int_one h) (p.int_sub h) hk]; congr 1; funext x; ring
  have hm : 0 ≤ mass g (j,k) := setIntegral_nonneg (cell_meas _) fun x hx => p.nonneg x (cell_sub hk hx)
  have h0 : 0 ≤ Real.log n / n * (2^j * mass g (j,k)) :=
    mul_nonneg (div_nonneg (Real.log_natCast_nonneg n) n.cast_nonneg) (by positivity)
  rw [price_eq, price_eq, e1, mul_add, mul_add]; linarith

/-- A bound outside of finitely many points is enough. -/
theorem mass_mono_off {g u : ℝ → ℝ} (E : Finset ℝ) (hg : IntegrableOn g (Set.Ioc 0 1))
    (hu : IntegrableOn u (Set.Ioc 0 1)) (hk : k < 2^j)
    (h : ∀ x ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j), x ∉ E → g x ≤ u x) : mass g (j,k) ≤ mass u (j,k) := by
  refine setIntegral_mono_on_ae (hg.mono_set (cell_sub hk)) (hu.mono_set (cell_sub hk)) (cell_meas _) ?_
  have h1 : ∀ᵐ x : ℝ, x ∉ (insert (((k:ℝ)+1)/2^j) E : Finset ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp ((Finset.finite_toSet _).measure_zero _)
  filter_upwards [h1] with x hx hx2
  rw [Finset.mem_insert, not_or] at hx
  exact h x ⟨hx2.1, lt_of_le_of_ne hx2.2 hx.1⟩ hx.2

/-- **From points to the tree.** -/
theorem point_tree (h : L2Dens f) (p : Part f g) (hn : 2 ≤ n) (E : Finset ℝ) {G : ℝ} (hG : 0 ≤ G)
    (hg : ∀ x ∈ Set.Ioo (0:ℝ) 1, x ∉ E → g x ^ 2 ≤ G * (n^2 + u x)) (hu : IntegrableOn u (Set.Ioc 0 1))
    (hc : ∀ j k, k < 2^j → price g n (j,k) < rest g (j,k) → ∀ x ∈ Set.Ioo ((k:ℝ)/2^j) (((k:ℝ)+1)/2^j), x ∉ E →
      Real.log n / n * g x * 2^j + (Real.log n / n * 2^j)^2 ≤ u x) :
    ∃ T, IsTree n T ∧ cost f n T ≤
      (16 + 20 * G) * (Real.log n / n + (∫ x in (0:ℝ)..1, max 0 (u x)) + ∫ x in (0:ℝ)..1, (f x - g x)^2) := by
  classical
  obtain ⟨hL, hs, hs1, hL1, -⟩ := rate_facts hn
  have hn0 : (0:ℝ) < n := by positivity
  set s := Real.log n / n with hsd
  set J := Nat.log 2 (n^2) + 1 with hJd
  have hn2 : n^2 ≠ 0 := by positivity
  have hJ : ∀ j < J, 2^j ≤ n^2 := fun j hj => Nat.pow_le_of_le_log hn2 (by omega)
  have hJ2 : n^2 < 2^J := Nat.lt_pow_succ_log_self (by norm_num) _
  refine ⟨down g n J, down_isTree hJ, (cost_leaves h J).trans ?_⟩
  set v : ℝ → ℝ := fun x => max 0 (u x) with hv
  have hv0 (x) : 0 ≤ v x := le_max_left _ _
  have hvi : IntegrableOn v (Set.Ioc 0 1) := integrableOn_zero.sup hu
  set q : ℝ → ℝ := fun x => (f x - g x)^2 with hq
  have hqi : IntegrableOn q (Set.Ioc 0 1) := p.int_diff h
  have hmv (i) : 0 ≤ mass v i := setIntegral_nonneg (cell_meas _) fun _ _ => hv0 _
  have hmq (i) : 0 ≤ mass q i := setIntegral_nonneg (cell_meas _) fun _ _ => sq_nonneg _
  have i1 := p.int_one h
  have i2 := p.int_two h
  -- the children of a cut
  have half {j k : ℕ} (hk : k ∈ reach g n (j+1)) : k < 2^(j+1) ∧ k/2 < 2^j ∧
      price g n (j,k/2) < rest g (j,k/2) ∧ ∀ x ∈ Set.Ioo ((k:ℝ)/2^(j+1)) (((k:ℝ)+1)/2^(j+1)),
        x ∉ E → s * g x * 2^j + (s * 2^j)^2 ≤ v x := by
    obtain ⟨h1, h2⟩ := mem_filter.mp hk
    have h1 := mem_range.mp h1
    have h3 := mem_range.mp (cuts_sub j h2)
    refine ⟨h1, h3, cuts_lt h2, fun x hx hE => (hc j (k/2) h3 (cuts_lt h2) x ?_ hE).trans (le_max_right _ _)⟩
    have hd : (0:ℝ) < 2^j := by positivity
    have a1 : 2*((k/2:ℕ):ℝ) ≤ k := by exact_mod_cast Nat.mul_div_le k 2
    have a2 : (k:ℝ) + 1 ≤ 2*((k/2:ℕ):ℝ) + 2 := by exact_mod_cast (by omega : k + 1 ≤ 2*(k/2)+2)
    rw [Set.mem_Ioo, pow_succ, div_lt_iff₀ (by positivity), lt_div_iff₀ (by positivity)] at hx
    rw [Set.mem_Ioo, div_lt_iff₀ hd, lt_div_iff₀ hd]
    constructor <;> linarith [hx.1, hx.2]
  have pr {j k : ℕ} (hk : k ∈ reach g n (j+1)) : price g n (j+1,k) ≤ 4 * mass v (j+1,k) := by
    obtain ⟨h1, -, -, h2⟩ := half hk
    have e : price g n (j+1,k) = mass (fun x => s * 2^(j+1) * g x + (s * 2^(j+1))^2) (j+1,k) := by
      rw [mass_add (i1.const_mul _) (integrableOn_const (by simp)) h1, mass_mul, mass_const, price_eq, ← hsd]
      field_simp
    rw [e, ← mass_mul]
    refine mass_mono_off E ((i1.const_mul _).add (integrableOn_const (by simp))) (hvi.const_mul 4) h1 fun x hx hE => ?_
    have := h2 x hx hE
    have hgx : 0 ≤ s * g x * 2^j := mul_nonneg (mul_nonneg hs.le (p.nonneg x (in_unit h1 hx))) (by positivity)
    change s * 2^(j+1) * g x + (s * 2^(j+1))^2 ≤ 4 * v x
    rw [pow_succ]; nlinarith
  -- one leaf
  have leaf0 (k) (hk : k ∈ stops g n 0) : rest f (0,k) + price f n (0,k) ≤ 6 * s + 2 * mass q (0,k) := by
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hk
    have hk0 : k = 0 := by simpa [reach] using h1
    subst hk0
    have h3 : rest g (0,0) ≤ price g n (0,0) := not_lt.mp fun h3 => h2 (by rw [cuts_eq]; exact mem_filter.mpr ⟨h1, h3⟩)
    have hm : mass f (0,0) = 1 := by
      have := h.mass
      rw [intervalIntegral.integral_of_le zero_le_one] at this
      simpa [mass, cell] using this
    have h4 : mass g (0,0) ≤ mass f (0,0) := mass_mono i1 h.int_one (by simp) fun x hx => p.le x (in_unit (by simp) hx)
    have h5 : price f n (0,0) ≤ 2 * s := by rw [price_eq, hm, ← hsd]; nlinarith
    have h6 : price g n (0,0) ≤ price f n (0,0) := by rw [price_eq, price_eq]; gcongr
    linarith [p.rest_le h (j := 0) (k := 0) (by simp)]
  have leaf1 (j k) (hk : k ∈ stops g n (j+1)) : rest f (j+1,k) + price f n (j+1,k) ≤
      16 * mass v (j+1,k) + 3 * mass q (j+1,k) := by
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hk
    have h3 : rest g (j+1,k) ≤ price g n (j+1,k) :=
      not_lt.mp fun h3 => h2 (by rw [cuts_eq]; exact mem_filter.mpr ⟨h1, h3⟩)
    have h4 := (half h1).1
    linarith [p.rest_le h h4, p.price_le (n := n) h h4, pr h1]
  have leafJ (k) (hk : k ∈ reach g n J) : rest f (J,k) + price f n (J,k) ≤
      (8 + 20 * G) * mass v (J,k) + 3 * mass q (J,k) := by
    obtain ⟨h1, -, -, h2⟩ := half hk
    have h3 : rest g (J,k) ≤ 10 * G * mass v (J,k) := by
      calc _ ≤ mass (fun x => g x ^ 2) (J,k) := sub_le_self _ (by positivity)
        _ ≤ mass (fun x => 10 * G * v x) (J,k) := mass_mono_off (insert 1 E) i2 (hvi.const_mul _) h1 fun x hx hE => ?_
        _ = _ := mass_mul _ _ _
      rw [Finset.mem_insert, not_or] at hE
      have hx1 := in_unit h1 hx
      have g0 := p.nonneg x hx1
      have h4 := h2 x hx hE.2
      have h5 : (n:ℝ) ≤ 3 * (s * 2^(Nat.log 2 (n^2))) := by
        have a1 : (n:ℝ)^2 ≤ 2 * 2^(Nat.log 2 (n^2)) := by
          have : ((n^2:ℕ):ℝ) ≤ ((2^J:ℕ):ℝ) := by exact_mod_cast hJ2.le
          rw [hJd] at this; push_cast at this; rw [pow_succ (2:ℝ)] at this; linarith
        have a2 : s * n^2 = Real.log n * n := by rw [hsd]; field_simp
        have a3 := mul_le_mul_of_nonneg_left a1 hs.le
        nlinarith
      have h6 : (n:ℝ)^2 ≤ 9 * v x := by
        have a1 : (n:ℝ)^2 ≤ (3 * (s * 2^(Nat.log 2 (n^2))))^2 := by gcongr
        have a2 : 0 ≤ s * g x * 2^(Nat.log 2 (n^2)) := by positivity
        linarith
      have h7 : u x ≤ v x := le_max_right _ _
      calc g x ^ 2 ≤ G * (n^2 + u x) := hg x ⟨hx1.1, lt_of_le_of_ne hx1.2 hE.1⟩ hE.2
        _ ≤ G * (10 * v x) := by gcongr; linarith
        _ = _ := by ring
    linarith [p.rest_le h h1, p.price_le (n := n) h h1, pr hk]
  set V := ∫ x in (0:ℝ)..1, v x
  set D := ∫ x in (0:ℝ)..1, q x
  have hV : leafSum g n J (mass v) = V := leafSum_mass hvi J
  have hD : leafSum g n J (mass q) = D := leafSum_mass hqi J
  have hV0 : 0 ≤ V := intervalIntegral.integral_nonneg_of_forall zero_le_one hv0
  have hD0 : 0 ≤ D := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have hc0 : #(stops g n 0) ≤ 1 := by
    have := card_le_card (stops_sub (g := g) (n := n) 0); simpa using this
  have main : leafSum g n J (fun i => rest f i + price f n i) ≤
      6 * s + leafSum g n J (fun i => (16 + 20 * G) * mass v i + 3 * mass q i) := by
    rw [leafSum, leafSum, hJd, sum_range_succ' (fun j => ∑ k ∈ stops g n j, (rest f (j,k) + price f n (j,k))),
      sum_range_succ' (fun j => ∑ k ∈ stops g n j, ((16 + 20 * G) * mass v (j,k) + 3 * mass q (j,k)))]
    have b1 : ∑ j ∈ range (Nat.log 2 (n^2)), ∑ k ∈ stops g n (j+1), (rest f (j+1,k) + price f n (j+1,k)) ≤
        ∑ j ∈ range (Nat.log 2 (n^2)), ∑ k ∈ stops g n (j+1),
          ((16 + 20 * G) * mass v (j+1,k) + 3 * mass q (j+1,k)) :=
      sum_le_sum fun j _ => sum_le_sum fun k hk => by nlinarith [leaf1 j k hk, mul_nonneg hG (hmv (j+1,k))]
    have b2 : ∑ k ∈ reach g n J, (rest f (J,k) + price f n (J,k)) ≤
        ∑ k ∈ reach g n J, ((16 + 20 * G) * mass v (J,k) + 3 * mass q (J,k)) :=
      sum_le_sum fun k hk => by nlinarith [leafJ k hk, hmv (J,k)]
    have b3 : ∑ k ∈ stops g n 0, (rest f (0,k) + price f n (0,k)) ≤
        6 * s + ∑ k ∈ stops g n 0, ((16 + 20 * G) * mass v (0,k) + 3 * mass q (0,k)) := by
      calc _ ≤ ∑ k ∈ stops g n 0, (6 * s + ((16 + 20 * G) * mass v (0,k) + 3 * mass q (0,k))) :=
            sum_le_sum fun k hk => by nlinarith [leaf0 k hk, hmv (0,k), hmq (0,k), mul_nonneg hG (hmv (0,k))]
        _ ≤ _ := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul]
            have : (#(stops g n 0) : ℝ) ≤ 1 := by exact_mod_cast hc0
            have := mul_le_mul_of_nonneg_right this (show 0 ≤ 6 * s by linarith)
            linarith
    linarith
  have e : leafSum g n J (fun i => (16 + 20 * G) * mass v i + 3 * mass q i) = (16 + 20 * G) * V + 3 * D := by
    rw [← hV, ← hD]; simp only [leafSum, sum_add_distrib, mul_add, mul_sum]; ring
  refine main.trans ?_
  rw [e]
  nlinarith [mul_nonneg hG hs.le, mul_nonneg hG hD0]

end OracleCount.PrunedTree.Good
