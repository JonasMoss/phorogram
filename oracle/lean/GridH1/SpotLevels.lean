module

public import GridH1.NoEmpty
public import GridH1.SpotCharge
public import GridH1.ZeroPoint

/-! # The levels in one interval

For every ε > 0 the levels in [A,B] sum to at most ε n^{4/15} G^{1/5} in mean, up to a constant
for each pair of bins and a power of log n. The constant is the number k₁ of scales that are given
away: the level for the constant c = 1 is at most k₁ plus the level for c = 2^k₁, and the visits
of the scales above k₁ are few. -/

open MeasureTheory Set Filter Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {lo hi A B : ℝ} {n G : ℕ}

theorem locLev_shift (f g : ℝ → ℝ) (k₁ n G K a b : ℕ) :
    locLev f g 1 n G K a b ≤ k₁ + locLev f g (2^k₁) n G K a b := by
  refine Nat.sInf_le ?_
  rcases locLev_fits f g (2^k₁) n G K a b with h | ⟨m, hm, h1, h2, h3⟩
  · exact .inl (h.trans (Nat.le_add_left _ _))
  set j := locLev f g (2^k₁) n G K a b
  refine .inr ⟨m, hm, h1, h2.trans ?_, h3.trans (le_of_eq ?_)⟩
  · have h4 : (2:ℝ)^k₁ ≤ 32^k₁ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    calc 2^k₁*m/((G:ℝ)^2*n)*32^j = 2^k₁*(m/((G:ℝ)^2*n)*32^j) := by ring
      _ ≤ 32^k₁*(m/((G:ℝ)^2*n)*32^j) := by gcongr
      _ = _ := by rw [pow_add]; ring
  · rw [pow_add]; ring

theorem spot_shell (s : Spot f lo hi A B) :
    ∃ lo' hi' : ℝ, 0 < lo' ∧ 1 ≤ hi' ∧ Shell f g lo' hi' A B 1 1 := by
  set E := ∫ x in A..B, g x ^ 2
  refine ⟨min lo 1, max 1 (max hi E), lt_min s.pos one_pos, le_max_left _ _, ?_⟩
  exact { lo_pos := lt_min s.pos one_pos, lo_one := min_le_right _ _, hi_one := le_max_left _ _,
          a_pos := one_pos, rho_pos := one_pos, left := s.left, lt := s.lt, right := s.right
          len := by linarith [s.left, s.right]
          small := by norm_num
          low := fun x hx => by rw [mul_one]; exact (min_le_left _ _).trans (s.lower x hx)
          high := fun x hx => by
            rw [mul_one]
            exact (s.upper x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
          energy := by
            rw [one_pow, mul_one, div_one]
            exact (le_max_right _ _).trans (le_max_right _ _) }

/-- **The levels in [A,B] above the scale k₁ are few.** -/
theorem spot_levels (hf : Dens f g) (s : Spot f lo hi A B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k₁ : ℕ) (C b : ℝ), 0 ≤ C ∧ 0 < b ∧ ∀ (n G K : ℕ), 0 < G → 0 < n →
    (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) → (G:ℝ) < n*b →
    Cov f g (2^k₁) n G K A B (ε*gridOrder n G + C*((1+log n)^3*K)) := by
  obtain ⟨l, h, hl, hh, sh⟩ := spot_shell (g := g) s
  obtain ⟨C, hC, hcov⟩ := cov_shell_dens hl hh
  have hh0 : 0 < h := by linarith
  let D (c : ℝ) := C*(√((1:ℝ)^(8/5:ℝ)/(l^2*c)) + √((h/(l^5*c))^(1/5:ℝ)))
  have ht : Tendsto (fun k : ℕ => D (2^k)) atTop (nhds 0) := by
    have hp : Tendsto (fun k : ℕ => (2:ℝ)^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num)
    have h1 : Tendsto (fun k : ℕ => √((1:ℝ)^(8/5:ℝ)/(l^2*2^k))) atTop (nhds 0) := by
      have := (tendsto_const_nhds (x := (1:ℝ)^(8/5:ℝ))).div_atTop
        (hp.const_mul_atTop (show 0 < l^2 by positivity))
      simpa using this.sqrt
    have h2 : Tendsto (fun k : ℕ => √((h/(l^5*2^k))^(1/5:ℝ))) atTop (nhds 0) := by
      have := ((tendsto_const_nhds (x := h)).div_atTop
        (hp.const_mul_atTop (show 0 < l^5 by positivity))).rpow_const (p := 1/5)
        (.inr (by norm_num))
      rw [zero_rpow (by norm_num)] at this
      simpa using this.sqrt
    simpa [D] using (h1.add h2).const_mul C
  obtain ⟨k₁, hk⟩ := (ht.eventually_le_const hε).exists
  refine ⟨k₁, C, l, hC, hl, fun n G K hG hn hGn hGl => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hJ := gridOrder_nonneg (n := n) (G := G)
  set c : ℝ := 2^k₁ with hc
  have hc0 : 0 < c := by positivity
  let R₁ := 1/(l*(c*n*(l*1)/G^2))
  let Y := h*1^3*1^2/(l^4*(c*(l*1)/(G^2*n)))
  let R₂ := Y^(1/5:ℝ)
  have hR₁ : 0 < R₁ := by positivity
  have hY : 0 < Y := by positivity
  have hR₂ : 0 < R₂ := by positivity
  have hR5 : R₂^5 = Y := by
    simp only [R₂]; rw [← rpow_mul_natCast hY.le]; norm_num
  have h1 := hcov n G K hG hn ((n:ℝ)^(1/3:ℝ)) (by positivity) hf sh
    (by rw [mul_one, mul_one, ← rpow_mul_natCast hn'.le]; norm_num) hc0 (add_pos hR₁ hR₂) (by
      change R₁^5 + Y ≤ _
      rw [← hR5]
      exact pow_add_pow_le hR₁.le hR₂.le (by norm_num))
  refine h1.mono ?_
  have h3 := length_term (α := 1) (r := 1) (C₀ := 1) hc0 hl one_pos hn hG (by rwa [one_mul])
    one_pos
  have h4 := energy_term (α := 1) (r := 1) hc0 hl hh0 hn hG one_pos
  simp only [one_rpow, mul_one] at h3 h4
  have h5 : √((n:ℝ)^(1/3:ℝ)*(R₁+R₂)) ≤ (√((1:ℝ)^(8/5:ℝ)/(l^2*c)) +
      √((h/(l^5*c))^(1/5:ℝ)))*gridOrder n G := by
    rw [mul_add, add_mul]
    refine (root_add (by positivity) (by positivity)).trans (add_le_add ?_ ?_)
    · simpa only [R₁, one_rpow, mul_one] using h3
    · refine le_trans (le_of_eq ?_) h4.le
      simp only [R₂, Y, one_pow, mul_one]
  have h6 : crowd n G (l*1) = 1 := ite_eq_left (by rwa [mul_one])
  rw [h6, one_mul, mul_add]
  refine add_le_add ?_ le_rfl
  calc _ ≤ C*((√((1:ℝ)^(8/5:ℝ)/(l^2*c)) + √((h/(l^5*c))^(1/5:ℝ)))*gridOrder n G) := by gcongr
    _ = D c*gridOrder n G := by simp only [D]; ring
    _ ≤ _ := by gcongr

/-- **Powers of log n are small against the order**, uniformly in G. -/
theorem log_small {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, 0 < G →
    (n:ℝ)^(1/3:ℝ) ≤ G → C*(1+log n)^5 ≤ ε*gridOrder n G := by
  obtain ⟨D, hD, h⟩ := log_pow_le 5 (show (0:ℝ) < 1/6 by norm_num)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/6:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (C*D/ε), eventually_gt_atTop 0] with n h1 hn G hG hT
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h2 := le_gridOrder hn hG (T := (n:ℝ)^(1/3:ℝ)) (by positivity)
    (by rw [← rpow_natCast, ← rpow_mul hn'.le]; norm_num) hT
  rw [div_le_iff₀ hε] at h1
  have e : (n:ℝ)^(1/6:ℝ)*(n:ℝ)^(1/6:ℝ) = (n:ℝ)^(1/3:ℝ) := by rw [← rpow_add hn']; norm_num
  calc C*(1+log n)^5 ≤ C*(D*(n:ℝ)^(1/6:ℝ)) := by gcongr; exact h n hn
    _ = C*D*(n:ℝ)^(1/6:ℝ) := by ring
    _ ≤ (n:ℝ)^(1/6:ℝ)*ε*(n:ℝ)^(1/6:ℝ) := by gcongr
    _ = ε*(n:ℝ)^(1/3:ℝ) := by rw [← e]; ring
    _ ≤ _ := by gcongr

/-- The number of scales. -/
theorem scales_exist (hn : 0 < n) (hG : 0 < G) (hGn : G ≤ n) :
    ∃ K : ℕ, 32*((G:ℝ)*(n+1)) ≤ 16^K ∧ (K:ℝ) ≤ 10*(1+log n) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hG1 : (1:ℝ) ≤ G := by exact_mod_cast hG
  have hlog0 := log_natCast_nonneg n
  have h16 : (1:ℝ) ≤ 32*((G:ℝ)*(n+1)) := by nlinarith
  obtain ⟨K, hK1, hK2⟩ := log_power h16
  refine ⟨K, hK1.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) K), ?_⟩
  have h1 : 32*((G:ℝ)*(n+1)) ≤ 2^6*(n:ℝ)^2 := by
    have : (G:ℝ) ≤ n := by exact_mod_cast hGn
    nlinarith
  have h2 := log_le_log (by linarith) h1
  have e : log (2^6*(n:ℝ)^2) = 6*log 2 + 2*log n := by
    rw [log_mul (by norm_num) (by positivity), log_pow, log_pow]; push_cast; ring
  rw [e] at h2
  linarith [log_two_lt_d9]

/-- If one of two neighbouring bins is always occupied, then each pair has an observation. -/
theorem full_of_mass {P : Bins} {X : Fin n → ℝ} {m : ℕ} {k : ℕ → ℕ} (s : GridSeq P G m k)
    (h : ∀ l x r, (l,x) ∈ P → (x,r) ∈ P → 0 < sampleMass X l x ∨ 0 < sampleMass X x r) :
    Full X G m k := by
  intro i hi
  have key {l r : ℝ} (h : 0 < sampleMass X l r) : ∃ p, l ≤ X p ∧ X p < r := by
    by_contra! hc
    refine h.ne' ?_
    unfold sampleMass
    rw [Finset.sum_eq_zero fun p _ => ite_eq_right fun h' => (hc p h'.1).not_gt h'.2, zero_div]
  have h1 := grid_le G (s.lt i (by omega)).le
  have h2 := grid_le G (s.lt (i+1) (by omega)).le
  rcases h _ _ _ (s.mem i (by omega)) (s.mem (i+1) (by omega)) with h | h
  · obtain ⟨p, h3, h4⟩ := key h
    exact ⟨p, h3, h4.trans_le h2⟩
  · obtain ⟨p, h3, h4⟩ := key h
    exact ⟨p, h1.trans h3, h4⟩

end OracleCount.GridH1
