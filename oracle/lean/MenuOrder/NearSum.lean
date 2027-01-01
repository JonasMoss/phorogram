import MenuOrder.NearSample

/-! # Every knot moved to an allowed knot nearby: the sum over the bins

`near_sum`: the least loss with allowed knots near every grid point against the taxed partition of the grid. -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {n N : ℕ} {X : Fin n → ℝ} {S : Set ℝ} {A : ℝ} {ρ : ℕ → ℝ} {Ξ : ℕ → ℝ}

/-- Squared noise of the moves, weighted with the range of the mean curve. -/
def moveW (A : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (N : ℕ) (ρ : ℕ → ℝ) : ℝ :=
  knotSum (taxed A (lev f n N) (noi f X N))
    (fun i k j => (osc (lev f n N) i k + osc (lev f n N) k j) * mov f X N ρ k ^ 2) N

/-- One bin. -/
theorem near_bin {i j : ℕ} (h : i < j) (hi : |ρ i - i| ≤ 1/4) (hj : |ρ j - j| ≤ 1/4) (X : Fin n → ℝ) :
    ρ i < ρ j ∧ binAt f X N (ρ i) (ρ j) ≤ base (lev f n N) (noi f X N) i j +
      ((rest f n N j - rest f n N i) + ((lin f X N ρ i j j - lin f X N ρ i j i) +
      (6/((j:ℝ)-i) * (mov f X N ρ i^2 + mov f X N ρ j^2) +
        2*(MeshExcess.slope (noi f X N) i j^2/((j:ℝ)-i))))) := by
  have h1 := one_le_len h
  have hi' := abs_le.1 hi
  have hj' := abs_le.1 hj
  have hL : 0 < (j:ℝ) - i := by linarith
  have hlt : ρ i < ρ j := by linarith
  refine ⟨hlt, (binAt_le (f := f) (N := N) h hlt X).trans ?_⟩
  set s := MeshExcess.slope (noi f X N) i j
  set a := MeshExcess.slope (lev f n N) i j
  set x := mov f X N ρ i with hx
  set y := mov f X N ρ j with hy
  set v := (ρ j - j) - (ρ i - i) with hv
  have h2 : (y - x - s*v)^2/(ρ j - ρ i) ≤ 6/((j:ℝ)-i) * (x^2 + y^2) + 2*(s^2/((j:ℝ)-i)) := by
    have v1 : v^2 ≤ 1/4 := by
      have : |v| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith
      rw [← sq_abs]; nlinarith [abs_nonneg v]
    have q1 : (y - x - s*v)^2 ≤ 3*x^2 + 3*y^2 + s^2 := by
      have : s^2*v^2 ≤ s^2*(1/4) := mul_le_mul_of_nonneg_left v1 (sq_nonneg s)
      nlinarith [sq_nonneg (x+y), sq_nonneg (y - s*v*(-1)), sq_nonneg (x - s*v), sq_nonneg (y + s*v),
        sq_nonneg (x + s*v), sq_nonneg (y - s*v)]
    have hd : ((j:ℝ)-i)/2 ≤ ρ j - ρ i := by linarith
    calc (y - x - s*v)^2/(ρ j - ρ i) ≤ (3*x^2 + 3*y^2 + s^2)/(((j:ℝ)-i)/2) := by gcongr
      _ = _ := by field_simp; ring
  have e : first a s (ρ j - j) y (levAt f n N (ρ j) - levAt f n N j)
        (sqAt f n N (ρ j) - psum (fun l => lev f n N l ^ 2) j) -
       first a s (ρ i - i) x (levAt f n N (ρ i) - levAt f n N i)
        (sqAt f n N (ρ i) - psum (fun l => lev f n N l ^ 2) i) =
      (rest f n N j - rest f n N i) + (lin f X N ρ i j j - lin f X N ρ i j i) := by
    unfold lin seg first
    rw [sqAt_nat, sqAt_nat]
    ring
  change base (lev f n N) (noi f X N) i j + (first a s (ρ j - j) y _ _ - first a s (ρ i - i) x _ _) +
    (y - x - s*v)^2/(ρ j - ρ i) ≤ _
  rw [e]
  linarith

theorem ends_zero {f : ℝ → ℝ} {X : Fin n → ℝ} {k : ℕ} (h : ρ k = k) (a : ℝ) :
    mov f X N ρ k = 0 ∧ seg f n N ρ a k = 0 := by
  constructor
  · unfold mov; rw [h, sub_self]
  · unfold seg; rw [h]; ring

/-- A sum over the knots is a sum over the grid points. -/
theorem knot_sums (c : ℕ → ℕ → ℝ) (h : ℕ → ℕ → ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ Finset.Ico 1 M, knotSum c (fun i q j => if q = k then h i q j else 0) M = knotSum c h M := by
  rw [← knot_total]
  refine Finset.sum_subset (fun k hk => ?_) fun k hk hk' => ?_
  · rw [Finset.mem_Ico] at hk; exact Finset.mem_Icc.2 ⟨hk.1, hk.2.le⟩
  · have : k = M := by rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico] at hk'; omega
    subst this
    rcases knot_cases c k k with h1 | ⟨i, j, h1, h2, h3, -⟩
    · exact h1 h
    · omega

/-- **The moved partition against the taxed partition.** -/
theorem near_sum (hD : Dens f f') (hn : 0 < n) (hN : 0 < N) (hΞ : Dominates Ξ (noi f X N) N)
    (hΞ0 : ∀ l, 0 ≤ Ξ l) (h0 : ρ 0 = 0) (h1 : ρ N = N) (hρ : ∀ k ≤ N, |ρ k - k| ≤ 1/4)
    (hS : ∀ k ≤ N, ρ k / N ∈ S) :
    n * knotLoss f X S ≤ rest f n N N + (chainBase A (lev f n N) (noi f X N) N + (5 * var (lev f n N) N +
      (2*(nu n N^2/N) * ∑ k ∈ Finset.Ico 1 N, twoE f' N k + (14 * moveW A f X N ρ +
      (18 * ranges A (lev f n N) (noi f X N) N + (25 * wvar (lev f n N) Ξ N +
        2 * (chainBase A (lev f n N) (noi f X N) N / (N:ℝ)^2))))))) := by
  set α := lev f n N with hα
  set g := noi f X N with hg
  set c := taxed A α g with hc
  have onle {j : ℕ} (h : On c N j) : j ≤ N := h.le
  have h2 := menu_chain hD.cont hn hN X (c := c) h0 h1 (fun j hj hj0 =>
    (near_bin (f := f) (N := N) (prev_lt c hj0) (hρ _ ((prev_lt c hj0).le.trans (onle hj))) (hρ _ (onle hj)) X).1.le)
    fun q hq => hS q (onle hq)
  have h3 : binSum c (fun i j => if ρ i = ρ j then 0 else binAt f X N (ρ i) (ρ j)) N ≤
      binSum c (fun i j => base α g i j + ((rest f n N j - rest f n N i) +
        ((lin f X N ρ i j j - lin f X N ρ i j i) +
        (6/((j:ℝ)-i) * (mov f X N ρ i^2 + mov f X N ρ j^2) +
          2*(MeshExcess.slope g i j^2/((j:ℝ)-i)))))) N := by
    refine binSum_mono fun i j h hj => ?_
    obtain ⟨a, b⟩ := near_bin (f := f) (N := N) h (hρ i (h.le.trans hj)) (hρ j hj) X
    rw [ite_eq_right a.ne]; exact b
  have z0 := fun a => ends_zero (f := f) (X := X) (N := N) (k := 0) (by simpa using h0) a
  have zN := fun a => ends_zero (f := f) (X := X) (N := N) (k := N) h1 a
  have l0 (i j : ℕ) : lin f X N ρ i j 0 = 0 := by
    unfold lin; rw [(z0 0).1, (z0 _).2, h0]; simp
  have lN (i j : ℕ) : lin f X N ρ i j N = 0 := by
    unfold lin; rw [(zN 0).1, (zN _).2, h1]; simp
  rw [binSum_add, binSum_add, binSum_add, binSum_add, binSum_telescope, binSum_parts _ _ l0 lN,
    binSum_ends c (fun i j => 6/((j:ℝ) - i)) (fun k => mov f X N ρ k^2)
      (by simp only [(z0 0).1]; norm_num) (by simp only [(zN 0).1]; norm_num),
    binSum_mul _ (fun i j => MeshExcess.slope g i j ^ 2/((j:ℝ) - i)), rest_zero] at h3
  have h4 := slopes_le (A := A) (α := α) hΞ hN hΞ0
  have h5 : knotSum c (fun i k j => lin f X N ρ i k k - lin f X N ρ k j k) N +
      knotSum c (fun i k j => mov f X N ρ k^2 * (6/((k:ℝ)-i) + 6/((j:ℝ)-k))) N ≤
      knotSum c (fun i k j => 5/2*(osc α i k + osc α k j) +
        (14*((osc α i k + osc α k j)*mov f X N ρ k^2) + (2*(osc α i k + osc α k j)^2 +
        (2*(nu n N^2/N)*twoE f' N k + 1/2*(wvar α Ξ j - wvar α Ξ i))))) N := by
    rw [← knotSum_add]
    refine knotSum_mono' fun i k j a b hj ho => ?_
    refine (knot_terms hD hN hΞ (hρ k (b.le.trans hj)) a b hj ho).trans (le_of_eq ?_)
    ring
  rw [knotSum_add, knotSum_add, knotSum_add, knotSum_add, knotSum_mul c (fun i k j => osc α i k + osc α k j),
    knotSum_mul c (fun i k j => (osc α i k + osc α k j)*mov f X N ρ k^2),
    knotSum_mul c (fun i k j => (osc α i k + osc α k j)^2), knotSum_mul c (fun _ k _ => twoE f' N k),
    knotSum_mul c (fun i k j => wvar α Ξ j - wvar α Ξ i)] at h5
  have h6 := jumps_le c α N
  have h7 := wvar_knots c α hΞ0 N
  have h8 : knotSum c (fun _ k _ => twoE f' N k) N ≤ ∑ k ∈ Finset.Ico 1 N, twoE f' N k := by
    rw [← knot_sums]
    refine Finset.sum_le_sum fun k _ => ?_
    rcases knot_cases c k N with h | ⟨i, j, -, -, -, -, h, -⟩
    · rw [h fun _ q _ => twoE f' N q]; exact twoE_nonneg f' N k
    · exact (h fun _ q _ => twoE f' N q).le
  have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 2*(nu n N^2/N) by positivity)
  have e1 : chainBase A α g N = binSum c (base α g) N := rfl
  have e2 : ranges A α g N = knotSum c (fun i k j => (osc α i k + osc α k j)^2) N := rfl
  have e3 : moveW A f X N ρ = knotSum c (fun i k j => (osc α i k + osc α k j)*mov f X N ρ k^2) N := rfl
  rw [← e1] at h3
  rw [← e2, ← e3] at h5
  linarith

end OracleCount.MenuOrder
