module

public import MeshExcess.UpperPoint

/-! # Rounding the knots to even points

`oracle/notes/wip/mesh-upper.md`, section 4 (Lemma 4). Every odd knot of the taxed partition
moves one step to the left. `round_le`: the cost grows by at most a constant times
η `weight` + η M + δ `taxedBase`. -/

open Set
noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpRisk
variable {η δ : ℝ} {i j k m M : ℕ} {g : ℕ → ℝ}

/-- The rounded chain is a chain of the coarse mesh. -/
theorem opt_half_le (c c' : ℕ → ℕ → ℝ) (n : ℕ) : opt c' (n/2) ≤
    binSum c (fun i j => if i/2 = j/2 then 0 else c' (i/2) (j/2)) n := by
  induction n using chain_ind c with
  | h0 => simp [binSum_zero, opt_zero]
  | hs n hn ih =>
    rw [binSum_pos _ _ hn]
    split_ifs with h
    · rw [← h]; linarith
    · have h1 := prev_lt c hn
      have := opt_le c' (show prev c n / 2 < n / 2 by omega)
      linarith

/-- Shift of the point. -/
def ush (k : ℕ) : ℝ := -((k%2 : ℕ):ℝ)

/-- Change of the path at the point. -/
def xsh (g : ℕ → ℝ) (k : ℕ) : ℝ := -((k%2 : ℕ):ℝ) * g (k-1)

theorem mod_cases (k : ℕ) : ((k%2 : ℕ):ℝ) = 0 ∨ ((k%2 : ℕ):ℝ) = 1 := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

theorem half_cast (k : ℕ) : ((2*(k/2) : ℕ):ℝ) = k + ush k := by
  have h : 2*(k/2) + k%2 = k := Nat.div_add_mod k 2
  have h2 : ((2*(k/2) : ℕ):ℝ) + ((k%2 : ℕ):ℝ) = k := by exact_mod_cast h
  unfold ush; linarith

theorem half_psum (g : ℕ → ℝ) (k : ℕ) : psum g (2*(k/2)) = psum g k + xsh g k := by
  unfold xsh
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [show 2*(k/2) = k by omega, h]; simp
  · obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k-1, by omega⟩
    rw [show 2*((p+1)/2) = p by omega, h, psum_succ, Nat.add_sub_cancel]; simp

theorem xsh_sq_le (g : ℕ → ℝ) (k : ℕ) : xsh g k ^ 2 ≤ g (k-1) ^ 2 := by
  unfold xsh
  rcases mod_cases k with h | h <;> rw [h]
  · simpa using sq_nonneg (g (k-1))
  · simp

theorem ush_abs_le (k : ℕ) : |ush k| ≤ 1 := by
  unfold ush
  rcases mod_cases k with h | h <;> rw [h] <;> simp

/-- The square term of a rounded bin. -/
theorem square_change {n nh S y v : ℝ} (hn : 0 < n) (hh : 0 < nh) (h1 : n ≤ 2*nh)
    (e : nh = n + v) (hv : v^2 ≤ 1) : (S+y)^2/nh ≤
      S^2/n + 2*(S/n)*y - (S/n)^2*v + 4*(y^2/n) + 4*((S/n)^2/n) := by
  have e1 : (S+y)^2/nh = S^2/n + 2*(S/n)*y - (S/n)^2*v + (y - S/n*v)^2/nh := by
    subst e; field_simp; ring
  have h2 : (y - S/n*v)^2/nh ≤ (4*(y^2 + (S/n)^2))/n := by
    rw [div_le_div_iff₀ hh hn]
    have h3 : (y - S/n*v)^2 ≤ 2*(y^2 + (S/n)^2) := by
      have h4 : (S/n*v)^2 ≤ (S/n)^2 := by
        rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) hv
      nlinarith [sq_nonneg (y + S/n*v)]
    have h5 : 0 ≤ 2*(y^2 + (S/n)^2) := by positivity
    calc _ ≤ 2*(y^2 + (S/n)^2) * (2*nh) := by gcongr
      _ = _ := by ring
  have e2 : (4*(y^2 + (S/n)^2))/n = 4*(y^2/n) + 4*((S/n)^2/n) := by ring
  linarith

/-- Extra cost of one rounded bin. -/
def extra (η : ℝ) (g : ℕ → ℝ) (i j : ℕ) : ℝ :=
  2*(slope g i j * (xsh g j - xsh g i)) + (-slope g i j ^ 2) * (ush j - ush i) +
    8/((j:ℝ) - i) * (xsh g i ^ 2 + xsh g j ^ 2) + 4*(slope g i j ^ 2/((j:ℝ) - i)) +
    7/12 * (η^2 * ((j:ℝ) - i)^2)

theorem round_bin (η : ℝ) (g : ℕ → ℝ) (h : i < j) :
    (if i/2 = j/2 then 0 else baseCost η g (2*(i/2)) (2*(j/2))) ≤
      baseCost η g i j + extra η g i j := by
  have hn := len_pos h
  have hn1 := one_le_len h
  split_ifs with h1
  · -- the bin has one cell and vanishes
    have h2 : j = i + 1 := by omega
    have h3 : i%2 = 0 := by omega
    have h4 : j%2 = 1 := by omega
    have e1 : (j:ℝ) - i = 1 := by rw [h2]; push_cast; ring
    have e2 : slope g i j = g i := by
      unfold slope; rw [e1, h2, psum_succ]; ring
    have e3 : xsh g j = - g i := by
      unfold xsh; rw [h4, h2, Nat.add_sub_cancel]; push_cast; ring
    have e4 : xsh g i = 0 := by unfold xsh; rw [h3]; simp
    have e5 : ush j = -1 := by unfold ush; rw [h4]; simp
    have e6 : ush i = 0 := by unfold ush; rw [h3]; simp
    have e7 : psum g j - psum g i = g i := by rw [h2, psum_succ]; ring
    unfold baseCost extra
    rw [e1, e2, e3, e4, e5, e6, e7]
    nlinarith [sq_nonneg (g i), sq_nonneg η]
  · have h2 : 2*(i/2) + 2 ≤ 2*(j/2) := by omega
    have h2' : ((2*(i/2) : ℕ):ℝ) + 2 ≤ ((2*(j/2) : ℕ):ℝ) := by exact_mod_cast h2
    have hui := mod_cases i
    have huj := mod_cases j
    unfold baseCost
    rw [half_cast, half_cast] at h2' ⊢
    rw [half_psum, half_psum]
    set n := (j:ℝ) - i with hndef
    have hv : (ush j - ush i)^2 ≤ 1 := by
      unfold ush; rcases hui with h | h <;> rcases huj with h' | h' <;> rw [h, h'] <;> norm_num
    have hv1 := abs_le.1 (abs_le_of_sq_le_sq (a := ush j - ush i) (b := 1)
      (by rwa [one_pow]) zero_le_one)
    have e1 : (j:ℝ) + ush j - (i + ush i) = n + (ush j - ush i) := by rw [hndef]; ring
    have e2 : psum g j + xsh g j - (psum g i + xsh g i) =
        (psum g j - psum g i) + (xsh g j - xsh g i) := by ring
    rw [e1, e2]
    set v := ush j - ush i
    have hh : 2 ≤ n + v := by linarith
    have h3 := square_change (S := psum g j - psum g i) (y := xsh g j - xsh g i) hn
      (by linarith : 0 < n + v) (by linarith [hv1.1]) rfl hv
    have h4 : (n+v)^3 ≤ n^3 + 7*n^2 := by
      have h5 : (n+v)^3 ≤ (n+1)^3 := pow_le_pow_left₀ (by linarith) (by linarith [hv1.2]) 3
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg η)
    have h6 : 4*((xsh g j - xsh g i)^2/n) ≤ 8/n*(xsh g i ^ 2 + xsh g j ^ 2) := by
      have h7 : (xsh g j - xsh g i)^2/n ≤ 2*(xsh g i ^ 2 + xsh g j ^ 2)/n := by
        gcongr; nlinarith [sq_nonneg (xsh g j + xsh g i)]
      have h8 : 8/n*(xsh g i ^ 2 + xsh g j ^ 2) = 4*(2*(xsh g i ^ 2 + xsh g j ^ 2)/n) := by ring
      rw [h8]; linarith
    unfold extra slope
    linarith

theorem square_eq (g : ℕ → ℝ) (h : i < j) :
    ((j:ℝ) - i) * slope g i j ^ 2 = (psum g j - psum g i)^2/((j:ℝ) - i) := by
  have := len_pos h
  unfold slope; field_simp

theorem square_le_base (η : ℝ) (g : ℕ → ℝ) (h : i < j) :
    ((j:ℝ) - i) * slope g i j ^ 2 ≤ baseCost η g i j := by
  have := len_pos h
  rw [square_eq g h]; unfold baseCost
  have : 0 ≤ η^2 * ((j:ℝ) - i)^3 / 12 := by positivity
  linarith

/-- The terms at one knot. All λ, slopes and lengths are those of the taxed partition. -/
theorem knot_terms {a b s t x u η : ℝ} (hη : 0 < η) (ha : 0 < a) (hb : 0 < b)
    (h1 : 1 ≤ 2*η*(a*b)) (h2 : |t - s| ≤ 3/2*η*(a+b)) (h3 : 1/a + 1/b ≤ 2*η*(a+b))
    (hu : |u| ≤ 1) :
    -((t - s)*x) ≤ 3/4*η*((a+b) + (a+b)*x^2) ∧
    -((-t^2 - -s^2)*u) ≤ 3*η*((a*s^2 + b*t^2) + (a+b)) + 9/4*(η^2*(a+b)^2) ∧
    s^2/a + t^2/b ≤ 4*η*(a*s^2 + b*t^2) + 18*η*(η^2*(a+b)^3) := by
  have hl : 0 < a + b := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h4 : -((t-s)*x) ≤ |t-s| * |x| := by rw [← abs_mul]; exact neg_le_abs _
    have h5 : |x| ≤ (1+x^2)/2 := by nlinarith [sq_nonneg (|x|-1), sq_abs x]
    have h6 := mul_le_mul h2 h5 (abs_nonneg _) (by positivity)
    linarith
  · have h4 : -((-t^2 - -s^2)*u) ≤ |t-s| * |t+s| := by
      have e : -((-t^2 - -s^2)*u) = (t-s)*(t+s)*u := by ring
      rw [e, ← abs_mul]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hu
    have h5 : (a+b)*|t+s| ≤ 2*((a*s^2 + b*t^2) + (a+b)) + 3/2*η*(a+b)^2 := by
      have hs := abs_nonneg s
      have ht := abs_nonneg t
      have q1 : 2*|s| ≤ s^2 + 1 := by nlinarith [sq_nonneg (|s|-1), sq_abs s]
      have q2 : 2*|t| ≤ t^2 + 1 := by nlinarith [sq_nonneg (|t|-1), sq_abs t]
      have r1 := mul_le_mul_of_nonneg_left q1 ha.le
      have r2 := mul_le_mul_of_nonneg_left q2 hb.le
      have r3 : 0 ≤ a*s^2 := by positivity
      have r4 : 0 ≤ b*t^2 := by positivity
      have r5 := mul_le_mul_of_nonneg_left h2 hl.le
      rcases le_total a b with hab | hab
      · have h6 : |t+s| ≤ 2*|t| + |t-s| := by
          calc |t+s| = |2*t - (t-s)| := by ring_nf
            _ ≤ |2*t| + |t-s| := abs_sub _ _
            _ = _ := by rw [abs_mul, abs_two]
        have h7 := mul_le_mul_of_nonneg_left h6 hl.le
        have h8 := mul_le_mul_of_nonneg_right hab ht
        nlinarith
      · have h6 : |t+s| ≤ 2*|s| + |t-s| := by
          calc |t+s| = |2*s + (t-s)| := by ring_nf
            _ ≤ |2*s| + |t-s| := abs_add_le _ _
            _ = _ := by rw [abs_mul, abs_two]
        have h7 := mul_le_mul_of_nonneg_left h6 hl.le
        have h8 := mul_le_mul_of_nonneg_right hab hs
        nlinarith
    have h6 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (t+s))
    have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 3/2*η by positivity)
    nlinarith
  · have hd : (t-s)^2 ≤ (3/2*η*(a+b))^2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    have w1 : s^2 ≤ 2*t^2 + 2*(3/2*η*(a+b))^2 := by nlinarith [sq_nonneg (2*t - s)]
    have w2 : t^2 ≤ 2*s^2 + 2*(3/2*η*(a+b))^2 := by nlinarith [sq_nonneg (2*s - t)]
    have ia : t^2/a ≤ 2*η*(b*t^2) := by
      rw [div_le_iff₀ ha]
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
      linarith
    have ib : s^2/b ≤ 2*η*(a*s^2) := by
      rw [div_le_iff₀ hb]
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg s)
      linarith
    have z1 : s^2/a ≤ 2*(t^2/a) + 2*(3/2*η*(a+b))^2*(1/a) := by
      calc s^2/a ≤ (2*t^2 + 2*(3/2*η*(a+b))^2)/a := by gcongr
        _ = _ := by ring
    have z2 : t^2/b ≤ 2*(s^2/b) + 2*(3/2*η*(a+b))^2*(1/b) := by
      calc t^2/b ≤ (2*s^2 + 2*(3/2*η*(a+b))^2)/b := by gcongr
        _ = _ := by ring
    have z3 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2*(3/2*η*(a+b))^2 by positivity)
    have z4 : 0 ≤ η*(η^2*(a+b)^3) := by positivity
    nlinarith

/-- The sum of the extra costs. -/
theorem extra_sum (hη : 0 < η) (hη2 : η^2 = δ^3) (hδ : 0 < δ) (hηδ : η ≤ δ) (hδη : δ^2 ≤ η)
    (g : ℕ → ℝ) (hm : 0 < m) (hM : M = 2*m) (hML : 1 ≤ 2*η*(M:ℝ)^2) :
    binSum (taxCost η g) (extra η g) M ≤
      8000 * (η * weight η g M + η * M + δ * taxedBase η g M) := by
  set c := taxCost η g with hc
  have hM0 : 0 < M := by omega
  have hMe : M%2 = 0 := by omega
  have x0 : xsh g 0 = 0 := by simp [xsh]
  have xM : xsh g M = 0 := by simp [xsh, hMe]
  have u0 : ush 0 = 0 := by simp [ush]
  have uM : ush M = 0 := by simp [ush, hMe]
  -- sums over the partition
  let P (i j : ℕ) : ℝ := ((j:ℝ) - i) * slope g i j ^ 2
  have hP : binSum c P M ≤ taxedBase η g M := binSum_mono fun i j h _ => square_le_base η g h
  have hP2 : knotSum c (fun i k j => P i k + P k j) M ≤ 2 * taxedBase η g M :=
    (knotSum_pair_le fun i j h _ => by have := len_pos h; positivity).trans (by linarith)
  have hl := knotSum_length c M
  have h3 := cube_sum η g M
  have hF := taxedBase_nonneg η g M
  have hW : 0 ≤ weight η g M :=
    knotSum_nonneg fun _ _ _ h1 h2 _ => mul_nonneg (len_pos (h1.trans h2)).le (sq_nonneg _)
  have hM' : (0:ℝ) ≤ M := Nat.cast_nonneg _
  have sqb (a : ℝ) (ha : 0 ≤ a) : η^2*a^2 ≤ δ/2*(η^2*a^3) + δ^2/2*a := by
    rw [hη2]
    have : 0 ≤ δ^2*a*(δ*a-1)^2 := by positivity
    nlinarith
  have hl2 : η^2 * knotSum c (fun i _ j => ((j:ℝ) - i)^2) M ≤
      48*δ*taxedBase η g M + δ^2*M := by
    rw [← knotSum_mul]
    have h4 : knotSum c (fun i _ j => η^2*((j:ℝ) - i)^2) M ≤
        knotSum c (fun i _ j => δ/2*(η^2*((j:ℝ) - i)^3) + δ^2/2*((j:ℝ) - i)) M :=
      knotSum_mono fun i k j a b _ => sqb _ (len_pos (a.trans b)).le
    rw [knotSum_add, knotSum_mul _ (fun i _ j => η^2*((j:ℝ) - i)^3),
      knotSum_mul _ (fun i _ j => ((j:ℝ) - i)^3), knotSum_mul _ (fun i _ j => (j:ℝ) - i)] at h4
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ δ/2 by positivity)
    have h6 := mul_le_mul_of_nonneg_left hl (show 0 ≤ δ^2/2 by positivity)
    linarith
  -- the facts at each knot
  have key {i k j : ℕ} (h1 : i < k) (h2 : k < j) (ho : c i k + c k j ≤ c i j) (x : ℝ) :=
    let t := tax_knot hη g h1 h2 ho
    knot_terms (s := slope g i k) (t := slope g k j) (x := x) (u := ush k) hη
      (len_pos h1) (len_pos h2) t.1
      (by rw [show ((k:ℝ) - i) + ((j:ℝ) - k) = (j:ℝ) - i by ring]; exact t.2.1)
      (by rw [show ((k:ℝ) - i) + ((j:ℝ) - k) = (j:ℝ) - i by ring]; exact t.2.2) (ush_abs_le k)
  have len (i k j : ℕ) : ((k:ℝ) - i) + ((j:ℝ) - k) = (j:ℝ) - i := by ring
  -- the five parts
  have t1 : binSum c (fun i j => slope g i j * (xsh g j - xsh g i)) M ≤
      3/4*η*(2*M + weight η g M) := by
    rw [sum_by_parts c _ _ x0 xM, ← neg_one_mul, ← knotSum_mul]
    have h4 : knotSum c (fun i k j => -1*((slope g k j - slope g i k) * xsh g k)) M ≤
        knotSum c (fun i k j => 3/4*η*(((j:ℝ) - i) + ((j:ℝ) - i) * g (k-1) ^ 2)) M := by
      refine knotSum_mono' fun i k j a b _ ho => ?_
      have h5 := (key a b ho (xsh g k)).1
      rw [len] at h5
      have h6 := mul_le_mul_of_nonneg_left (xsh_sq_le g k) (len_pos (a.trans b)).le
      have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 3/4*η by positivity)
      linarith
    rw [knotSum_mul _ (fun i k j => ((j:ℝ) - i) + ((j:ℝ) - i) * g (k-1) ^ 2),
      knotSum_add _ (fun i _ j => (j:ℝ) - i)] at h4
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold weight; linarith
  have t2 : binSum c (fun i j => (-slope g i j ^ 2) * (ush j - ush i)) M ≤
      3*η*(2*taxedBase η g M + 2*M) + 9/4*(48*δ*taxedBase η g M + δ^2*M) := by
    rw [sum_by_parts c (fun i j => -slope g i j ^ 2) _ u0 uM, ← neg_one_mul, ← knotSum_mul]
    have h4 : knotSum c (fun i k j => -1*((-slope g k j ^ 2 - -slope g i k ^ 2) * ush k)) M ≤
        knotSum c (fun i k j => 3*η*((P i k + P k j) + ((j:ℝ) - i)) +
          9/4*(η^2*((j:ℝ) - i)^2)) M := by
      refine knotSum_mono' fun i k j a b _ ho => ?_
      have h5 := (key a b ho 0).2.1
      rw [len] at h5
      simp only [P]; linarith
    rw [knotSum_add, knotSum_mul _ (fun i k j => (P i k + P k j) + ((j:ℝ) - i)),
      knotSum_add _ (fun i k j => P i k + P k j),
      knotSum_mul _ (fun i _ j => η^2*((j:ℝ) - i)^2),
      knotSum_mul _ (fun i _ j => ((j:ℝ) - i)^2)] at h4
    have h5 := mul_le_mul_of_nonneg_left (add_le_add hP2 hl) (show 0 ≤ 3*η by positivity)
    linarith
  have t3 : binSum c (fun i j => 8/((j:ℝ) - i) * (xsh g i ^ 2 + xsh g j ^ 2)) M ≤
      16*η*weight η g M := by
    rw [binSum_ends c (fun i j => 8/((j:ℝ) - i)) (fun k => xsh g k ^ 2) (by simp [x0])
      (by simp [xM])]
    have h4 : knotSum c (fun i k j => xsh g k ^ 2 * (8/((k:ℝ) - i) + 8/((j:ℝ) - k))) M ≤
        knotSum c (fun i k j => 16*η*(((j:ℝ) - i) * g (k-1) ^ 2)) M := by
      refine knotSum_mono' fun i k j a b _ ho => ?_
      have h5 := (tax_knot hη g a b ho).2.2
      have hl0 := len_pos (a.trans b)
      have h6 : 8/((k:ℝ) - i) + 8/((j:ℝ) - k) ≤ 16*η*((j:ℝ) - i) := by
        have e : 8/((k:ℝ) - i) + 8/((j:ℝ) - k) = 8*(1/((k:ℝ) - i) + 1/((j:ℝ) - k)) := by ring
        rw [e]; linarith
      calc _ ≤ xsh g k ^ 2 * (16*η*((j:ℝ) - i)) :=
            mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
        _ ≤ g (k-1) ^ 2 * (16*η*((j:ℝ) - i)) :=
            mul_le_mul_of_nonneg_right (xsh_sq_le g k) (by positivity)
        _ = _ := by ring
    rwa [knotSum_mul] at h4
  have t4 : binSum c (fun i j => slope g i j ^ 2/((j:ℝ) - i)) M ≤ 1738*η*taxedBase η g M := by
    have h4 := binSum_le_knotSum (c := c) (f := fun i j => slope g i j ^ 2/((j:ℝ) - i)) hM0
      fun i j h _ => by have := len_pos h; positivity
    have h5 : knotSum c (fun i k j => slope g i k ^ 2/((k:ℝ) - i) +
        slope g k j ^ 2/((j:ℝ) - k)) M ≤
        knotSum c (fun i k j => 4*η*(P i k + P k j) + 18*η*(η^2*((j:ℝ) - i)^3)) M := by
      refine knotSum_mono' fun i k j a b _ ho => ?_
      have h5 := (key a b ho 0).2.2
      rwa [len] at h5
    rw [knotSum_add _ (fun i k j => 4*η*(P i k + P k j)),
      knotSum_mul _ (fun i k j => P i k + P k j),
      knotSum_mul _ (fun i _ j => η^2*((j:ℝ) - i)^3),
      knotSum_mul _ (fun i _ j => ((j:ℝ) - i)^3)] at h5
    have h6 := mul_le_mul_of_nonneg_left hP2 (show 0 ≤ 4*η by positivity)
    have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 18*η by positivity)
    have h8 : (if prev c M = 0 then slope g 0 M ^ 2/((M:ℝ) - (0:ℕ)) else 0) ≤
        2*η*taxedBase η g M := by
      split_ifs with hp
      · have e : taxedBase η g M = baseCost η g 0 M := by
          rw [taxedBase, binSum_pos _ _ hM0, ← hc, hp, binSum_zero, zero_add]
        have h9 := square_le_base η g hM0
        rw [← e] at h9
        have hMp : (0:ℝ) < M := by exact_mod_cast hM0
        simp only [Nat.cast_zero, sub_zero] at h9 ⊢
        rw [div_le_iff₀ hMp]
        have a1 := mul_le_mul_of_nonneg_right hML (sq_nonneg (slope g 0 M))
        have a2 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ 2*η*(M:ℝ) by positivity)
        linarith
      · positivity
    linarith
  have t5 : binSum c (fun i j => η^2 * ((j:ℝ) - i)^2) M ≤ 6*δ*taxedBase η g M + δ^2/2*M := by
    have h4 : binSum c (fun i j => η^2 * ((j:ℝ) - i)^2) M ≤
        binSum c (fun i j => 6*δ*baseCost η g i j + δ^2/2*((j:ℝ) - i)) M := by
      refine binSum_mono fun i j h _ => ?_
      have hn := len_pos h
      have h5 := sqb _ hn.le
      have h6 : 0 ≤ δ*((psum g j - psum g i)^2 / ((j:ℝ) - i)) := by positivity
      unfold baseCost; linarith
    rw [binSum_add, binSum_mul _ (baseCost η g), binSum_mul _ (fun i j => (j:ℝ) - i),
      binSum_telescope c (fun j => (j:ℝ)) M, Nat.cast_zero, sub_zero] at h4
    exact h4
  unfold extra
  rw [binSum_add, binSum_add, binSum_add, binSum_add, binSum_mul, binSum_mul _ _ 4,
    binSum_mul _ (fun i j => η^2 * ((j:ℝ) - i)^2)]
  have f1 := mul_le_mul_of_nonneg_right hηδ hF
  have f2 := mul_le_mul_of_nonneg_right hδη hM'
  have f3 : 0 ≤ δ*taxedBase η g M := by positivity
  have f4 : 0 ≤ η*(M:ℝ) := by positivity
  have f5 : 0 ≤ η*weight η g M := by positivity
  linarith

/-- **Lemma 4.** -/
theorem round_le (hη : 0 < η) (hη2 : η^2 = δ^3) (hδ : 0 < δ) (hηδ : η ≤ δ) (hδη : δ^2 ≤ η)
    (g : ℕ → ℝ) (hm : 0 < m) (hM : M = 2*m) (hML : 1 ≤ 2*η*(M:ℝ)^2) :
    opt (fun i j => baseCost η g (2*i) (2*j)) m ≤ taxedBase η g M +
      8000 * (η * weight η g M + η * M + δ * taxedBase η g M) := by
  have h1 := opt_half_le (taxCost η g) (fun i j => baseCost η g (2*i) (2*j)) M
  rw [show M/2 = m by omega] at h1
  refine h1.trans ?_
  have h2 : binSum (taxCost η g) (fun i j => if i/2 = j/2 then 0 else
      baseCost η g (2*(i/2)) (2*(j/2))) M ≤
      binSum (taxCost η g) (fun i j => baseCost η g i j + extra η g i j) M :=
    binSum_mono fun i j h _ => round_bin η g h
  rw [binSum_add] at h2
  have h3 := extra_sum hη hη2 hδ hηδ hδη g hm hM hML
  refine h2.trans ?_
  unfold taxedBase at h3 ⊢
  linarith

end OracleCount.MeshExcess
