import MenuOrder.Moved
import MenuOrder.Round
import MenuOrder.Energy

/-! # Every knot moved to an allowed knot nearby: one sample

Each interior grid point k moves to a place ρ k with |ρ k - k| ≤ 1/4 (lengths in cells). The change of the
loss is bounded by sums over the knots of the taxed partition (`near_sum`). The terms of first order in the
mean curve cancel, since the integral of f² - 2af + a² over the short stretch is that of (f - a)². -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {n N : ℕ} {X : Fin n → ℝ} {S : Set ℝ} {A : ℝ} {ρ : ℕ → ℝ} {Ξ : ℕ → ℝ}

/-- Change of the integral of (ν f - a)² when k moves to ρ k. -/
def seg (f : ℝ → ℝ) (n N : ℕ) (ρ : ℕ → ℝ) (a : ℝ) (k : ℕ) : ℝ :=
  (sqAt f n N (ρ k) - sqAt f n N k) - (2*(a*(levAt f n N (ρ k) - levAt f n N k)) - a^2*(ρ k - k))

/-- Change of the noise when k moves to ρ k. -/
def mov (f : ℝ → ℝ) (X : Fin n → ℝ) (N : ℕ) (ρ : ℕ → ℝ) (k : ℕ) : ℝ := noiAt f X N (ρ k) - noiAt f X N k

/-- Energy of the two cells at k. -/
def twoE (f' : ℝ → ℝ) (N k : ℕ) : ℝ := ∫ x in gp N (k-1)..gp N (k+1), f' x ^ 2

theorem twoE_nonneg (f' : ℝ → ℝ) (N k : ℕ) : 0 ≤ twoE f' N k :=
  intervalIntegral.integral_nonneg (gp_mono N (by omega)) fun _ _ => sq_nonneg _

theorem lev_close (hD : Dens f f') (hN : 0 < N) {k : ℕ} (hk : 0 < k) {x : ℝ}
    (hx : x ∈ Icc (gp N (k-1)) (gp N (k+1))) :
    (nu n N * f x - lev f n N k)^2 ≤ 2*(nu n N^2/N) * twoE f' N k := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hν : 0 ≤ nu n N := Real.sqrt_nonneg _
  have e1 : gp N (k+1) - gp N k = 1/N := by unfold gp; push_cast; ring
  have e2 : gp N (k+1) - gp N (k-1) = 2/N := by
    obtain ⟨l, rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
    rw [show l+1-1 = l from rfl]; unfold gp; push_cast; ring
  have hc := hD.cont
  have hE := twoE_nonneg f' N k
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := gp N k) (b := gp N (k+1))
    (C := √(2/N * twoE f' N k)) (f := fun y => f x - f y) fun y hy => by
      rw [uIoc_of_le (gp_mono N k.le_succ)] at hy
      rw [Real.norm_eq_abs]
      refine Real.abs_le_sqrt ?_
      have := incr_sq hD hx (y := y) ⟨(gp_mono N (by omega)).trans hy.1.le, hy.2⟩
      rwa [e2] at this
  have e3 : ∫ y in gp N k..gp N (k+1), (f x - f y) = 1/N * f x - (prim f (gp N (k+1)) - prim f (gp N k)) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _), prim_sub hc,
      intervalIntegral.integral_const, e1, smul_eq_mul]
  rw [e3, e1, Real.norm_eq_abs, abs_of_pos (show (0:ℝ) < 1/N by positivity)] at h1
  have e4 : nu n N * f x - lev f n N k =
      nu n N * N * (1/N * f x - (prim f (gp N (k+1)) - prim f (gp N k))) := by
    unfold lev; field_simp
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at h2
  rw [e4, mul_pow]
  calc _ ≤ (nu n N * N)^2 * (2/N * twoE f' N k * (1/N)^2) := by gcongr
    _ = _ := by field_simp

theorem seg_le (hD : Dens f f') (hN : 0 < N) {k : ℕ} (hk : 0 < k) (hρ : |ρ k - k| ≤ 1/4) {a O : ℝ}
    (ha : |lev f n N k - a| ≤ O) :
    |seg f n N ρ a k| ≤ O^2/2 + nu n N^2/N * twoE f' N k := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hν2 := nu_sq n N
  have hc := hD.cont
  have hE := twoE_nonneg f' N k
  have hρ' := abs_le.1 hρ
  have e : seg f n N ρ a k = N * ∫ x in gp N k..ρ k/N, (nu n N * f x - a)^2 := by
    have hc2 : Continuous fun x => f x ^ 2 := by fun_prop
    have i1 : IntervalIntegrable (fun x => nu n N^2 * f x^2) volume (gp N k) (ρ k/N) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun x => 2*a*nu n N * f x) volume (gp N k) (ρ k/N) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have e1 : ∀ x, (nu n N * f x - a)^2 = nu n N^2 * f x^2 - 2*a*nu n N * f x + a^2 := fun x => by ring
    simp only [e1]
    rw [intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const, intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, ← prim_sub hc]
    have e2 := intervalIntegral.integral_interval_sub_left (μ := volume) (hc2.intervalIntegrable 0 (ρ k/N))
      (hc2.intervalIntegrable 0 (gp N k))
    rw [← e2, hν2]
    unfold seg sqAt levAt gp
    field_simp
    ring
  have hseg : ∀ x ∈ uIoc (gp N k) (ρ k/N), x ∈ Icc (gp N (k-1)) (gp N (k+1)) := fun x hx => by
    have h1 : gp N (k-1) = (k-1)/N := by
      obtain ⟨l, rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
      unfold gp; push_cast; simp
    have h2 : gp N (k+1) = (k+1)/N := by unfold gp; push_cast; rfl
    have h3 : gp N k = k/N := rfl
    have m1 : gp N (k-1) ≤ min (gp N k) (ρ k/N) := by
      rw [h1, h3]; exact le_min (by gcongr; linarith) (by gcongr; linarith)
    have m2 : max (gp N k) (ρ k/N) ≤ gp N (k+1) := by
      rw [h2, h3]; exact max_le (by gcongr; linarith) (by gcongr; linarith)
    exact ⟨m1.trans hx.1.le, hx.2.trans m2⟩
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := gp N k) (b := ρ k/N)
    (C := 2*O^2 + 4*(nu n N^2/N) * twoE f' N k) (f := fun x => (nu n N * f x - a)^2) fun x hx => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h2 := lev_close (n := n) hD hN hk (hseg x hx)
      have h3 : (lev f n N k - a)^2 ≤ O^2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
      nlinarith [sq_nonneg ((nu n N * f x - lev f n N k) - (lev f n N k - a))]
  have e3 : |ρ k/N - gp N k| = |ρ k - k|/N := by
    unfold gp; rw [← sub_div, abs_div, abs_of_pos hN']
  rw [Real.norm_eq_abs, e3] at h1
  rw [e, abs_mul, abs_of_pos hN']
  have h4 : 0 ≤ 2*O^2 + 4*(nu n N^2/N) * twoE f' N k := by positivity
  calc _ ≤ N * ((2*O^2 + 4*(nu n N^2/N) * twoE f' N k) * (|ρ k - k|/N)) := by gcongr
    _ = (2*O^2 + 4*(nu n N^2/N) * twoE f' N k) * |ρ k - k| := by field_simp
    _ ≤ (2*O^2 + 4*(nu n N^2/N) * twoE f' N k) * (1/4) := by gcongr
    _ = _ := by ring

/-- Summation by parts for terms that depend on the bin and one of its ends. -/
theorem binSum_parts (c : ℕ → ℕ → ℝ) (G : ℕ → ℕ → ℕ → ℝ) {m : ℕ} (h0 : ∀ i j, G i j 0 = 0)
    (hm : ∀ i j, G i j m = 0) :
    binSum c (fun i j => G i j j - G i j i) m = knotSum c (fun i k j => G i k k - G k j k) m := by
  have key : binSum c (fun i j => G i j j - G i j i) m =
      knotSum c (fun i k j => G i k k - G k j k) m + G (prev c m) m m := by
    clear hm
    induction m using chain_ind c with
  | h0 => rw [binSum_zero, knotSum_zero, h0]; ring
  | hs m hm ih =>
    rw [knotSum_pos _ _ hm, binSum_pos _ _ hm]
    split_ifs with hp
    · linear_combination ih
    · have h1 : prev c m = 0 := by omega
      rw [h1, knotSum_zero, binSum_zero, h0]; ring
  rw [key, hm, add_zero]

theorem wvar_knots (c : ℕ → ℕ → ℝ) (α : ℕ → ℝ) (hΞ0 : ∀ l, 0 ≤ Ξ l) (M : ℕ) :
    knotSum c (fun i _ j => wvar α Ξ j - wvar α Ξ i) M ≤ 2 * wvar α Ξ M := by
  have h4 : knotSum c (fun i _ j => wvar α Ξ j - wvar α Ξ i) M =
      knotSum c (fun i k j => (wvar α Ξ k - wvar α Ξ i) + (wvar α Ξ j - wvar α Ξ k)) M :=
    knotSum_congr fun _ _ _ _ _ _ => by ring
  have h5 := knotSum_pair_le (c := c) (f := fun i j => wvar α Ξ j - wvar α Ξ i) (m := M)
    fun i j h _ => sub_nonneg.2 (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono h.le) fun l _ _ => mul_nonneg (abs_nonneg _) (hΞ0 l))
  rw [binSum_telescope] at h5
  have : wvar α Ξ 0 = 0 := by simp [wvar]
  rw [h4]; linarith

theorem square_diff {p q u O W : ℝ} (hO : 0 ≤ O) (hpq : |q - p| ≤ 2*O) (hu : |u| ≤ 1/4) (hp : O*p^2 ≤ W) :
    |(q^2-p^2)*u| ≤ 1/2*O + O^2 + 1/2*W := by
  have q1 : |q+p| ≤ 2*|p| + 2*O := by
    rw [show q+p = 2*p + (q-p) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ hpq)
    rw [abs_mul, abs_of_pos two_pos]
  have q2 : 2*|p| ≤ 1 + p^2 := by rw [← sq_abs]; nlinarith [sq_nonneg (|p|-1)]
  have q3 := mul_le_mul_of_nonneg_left q2 hO
  calc |(q^2-p^2)*u| = |q-p| * |q+p| * |u| := by rw [← abs_mul, ← abs_mul]; ring_nf
    _ ≤ 2*O * (2*|p| + 2*O) * (1/4) := by gcongr
    _ ≤ _ := by linarith

/-- The terms at one knot, as numbers. -/
theorem knot_core {q r s t x u O E W a b : ℝ} (hO : 0 ≤ O) (g1 : |q| ≤ O^2/2 + E) (g2 : |r| ≤ O^2/2 + E)
    (h4 : |t - s| ≤ 2*O) (h5 : 1/a + 1/b ≤ 2*O) (k2 : |(t^2-s^2)*u| ≤ 1/2*O + O^2 + 1/2*W) :
    (q + (2*(s*x) - s^2*u)) - (r + (2*(t*x) - t^2*u)) + x^2*(6/a + 6/b) ≤
      5/2*O + (14*(O*x^2) + (2*O^2 + (2*E + 1/2*W))) := by
  have g3 := (le_abs_self _).trans g1
  have g4 := (neg_le_abs _).trans g2
  have k1 : 2*(s*x) - 2*(t*x) ≤ 2*O + 2*(O*x^2) := by
    have h6 : -(t - s)*x ≤ 2*O*|x| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_neg]; gcongr
    have h7 : 2*|x| ≤ 1 + x^2 := by rw [← sq_abs]; nlinarith [sq_nonneg (|x|-1)]
    have := mul_le_mul_of_nonneg_left h7 hO
    linarith
  have k3 : x^2 * (6/a + 6/b) ≤ 12*(O*x^2) := by
    have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 6*x^2 by positivity)
    calc _ = 6*x^2*(1/a + 1/b) := by ring
      _ ≤ _ := by linarith
  have := (le_abs_self _).trans k2
  linarith

/-- First order terms of the bin (i,j) at its end p. -/
def lin (f : ℝ → ℝ) (X : Fin n → ℝ) (N : ℕ) (ρ : ℕ → ℝ) (i j p : ℕ) : ℝ :=
  seg f n N ρ (MeshExcess.slope (lev f n N) i j) p + (2*(MeshExcess.slope (noi f X N) i j * mov f X N ρ p) -
    MeshExcess.slope (noi f X N) i j ^2*(ρ p - p))

/-- The terms at one knot. -/
theorem knot_terms (hD : Dens f f') (hN : 0 < N) (hΞ : Dominates Ξ (noi f X N) N) {i k j : ℕ}
    (hρ : |ρ k - k| ≤ 1/4) (h1 : i < k) (h2 : k < j) (h3 : j ≤ N)
    (ho : taxed A (lev f n N) (noi f X N) i k + taxed A (lev f n N) (noi f X N) k j ≤
      taxed A (lev f n N) (noi f X N) i j) :
    lin f X N ρ i k k - lin f X N ρ k j k + mov f X N ρ k ^2 * (6/((k:ℝ)-i) + 6/((j:ℝ)-k)) ≤
    5/2*(osc (lev f n N) i k + osc (lev f n N) k j) +
      (14*((osc (lev f n N) i k + osc (lev f n N) k j)*mov f X N ρ k^2) +
      (2*(osc (lev f n N) i k + osc (lev f n N) k j)^2 + (2*(nu n N^2/N*twoE f' N k) +
        1/2*(wvar (lev f n N) Ξ j - wvar (lev f n N) Ξ i)))) := by
  obtain ⟨h4, h5⟩ := taxed_knot h1 h2 ho
  have o1 := osc_nonneg (lev f n N) i k
  have o2 := osc_nonneg (lev f n N) k j
  have hO := add_nonneg o1 o2
  have hk : 0 < k := i.zero_le.trans_lt h1
  have a1 : |lev f n N k - MeshExcess.slope (lev f n N) i k| ≤ osc (lev f n N) i k := by
    rw [abs_sub_comm]; exact slope_near h1 (Finset.mem_Icc.2 ⟨h1.le, le_rfl⟩)
  have a2 : |lev f n N k - MeshExcess.slope (lev f n N) k j| ≤ osc (lev f n N) k j := by
    rw [abs_sub_comm]; exact slope_near h2 (Finset.mem_Icc.2 ⟨le_rfl, h2.le⟩)
  have g1 := seg_le (n := n) hD hN hk hρ (a1.trans (le_add_of_nonneg_right o2))
  have g2 := seg_le (n := n) hD hN hk hρ (a2.trans (le_add_of_nonneg_left o1))
  have dom {t : ℝ} (h : ∀ l ∈ Finset.Ico i j, t^2 ≤ Ξ l) :=
    range_mul_le (α := lev f n N) h1 h2 (sq_nonneg t) h
  have k2 : |(MeshExcess.slope (noi f X N) k j^2 - MeshExcess.slope (noi f X N) i k^2)*(ρ k - k)| ≤
      1/2*(osc (lev f n N) i k + osc (lev f n N) k j) + (osc (lev f n N) i k + osc (lev f n N) k j)^2 +
      1/2*(wvar (lev f n N) Ξ j - wvar (lev f n N) Ξ i) := by
    rcases le_total (k-i) (j-k) with hab | hab
    · rw [← abs_neg, ← neg_mul, neg_sub]
      exact square_diff hO (by rw [abs_sub_comm]; exact h4) hρ (dom fun l hl => by
        rw [Finset.mem_Ico] at hl; exact hΞ k j l h2 h3 (by omega) (by omega))
    · exact square_diff hO h4 hρ (dom fun l hl => by
        rw [Finset.mem_Ico] at hl; exact hΞ i k l h1 (h2.le.trans h3) (by omega) (by omega))
  unfold lin
  exact knot_core (x := mov f X N ρ k) hO g1 g2 h4 h5 k2

end OracleCount.MenuOrder
