module

public import PhiFinite.FirmPath

/-! # A knot of the optimal chain moves to the end of the window

Stage 9 of `oracle/notes/phi-law-finite.md`, for 9.6(d). The bins may be short here.

* `quiet_slope`: on a quiet path the slopes near the window are at most δ^(-1/16).
* `tiny`: what is small for small δ.
* `shift_cost`: the change of the cost of two bins if their common point moves.
* `end_cost`: a knot in the window with λ ≤ Y is the only one, and it can be moved to the left end
  at a small cost.
* `kink_move`: the kink at p and the kink at the left end are nearly equal. -/

open MeasureTheory ProbabilityTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e Y θ : ℝ} {a i j p N M : ℕ} {g : ℕ → ℝ}

/-- The bound for the steps of a quiet path. -/
def calm (δ : ℝ) : ℝ := δ^(-(1/16) : ℝ)

theorem calm_one (hδ : 0 < δ) (h1 : δ ≤ 1) : 1 ≤ calm δ :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ h1 (by norm_num)

/-- √δ times two powers of the largest step is small. -/
theorem tiny (x : ℝ) (hx : 0 < x) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    √δ * calm δ^2 ≤ x := by
  refine ⟨min 1 (x^(8/3 : ℝ)), lt_min one_pos (Real.rpow_pos_of_pos hx _), min_le_left _ _,
    fun δ hδ h => ?_⟩
  have e : √δ * calm δ^2 = δ^(3/8 : ℝ) := by
    rw [calm, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]
    norm_num
  rw [e]
  calc δ^(3/8 : ℝ) ≤ (x^(8/3 : ℝ))^(3/8 : ℝ) :=
        Real.rpow_le_rpow hδ.le (h.trans (min_le_right _ _)) (by norm_num)
    _ = x := by rw [← Real.rpow_mul hx.le]; norm_num

/-- On a quiet path the noise between two points near the window is at most θ times the length. -/
theorem quiet_psum (hq : Quiet δ Y a g) (hδ : 0 < δ) (hij : i ≤ j)
    (h1 : δ * ((a:ℝ) - i) ≤ 2*Y+1) (h2 : δ * ((j:ℝ) - a) ≤ 2*Y+1) :
    |psum g j - psum g i| ≤ calm δ * ((j:ℝ) - i) := by
  rw [psum_sub g hij]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ l ∈ Finset.Ico i j, |g l| ≤ calm δ := fun l hl => by
    obtain ⟨hl1, hl2⟩ := Finset.mem_Ico.1 hl
    have h3 : (i:ℝ) ≤ l := by exact_mod_cast hl1
    have h4 : (l:ℝ) ≤ j := by exact_mod_cast hl2.le
    refine hq l ?_
    rcases abs_cases ((l:ℝ) - a) with ⟨h5, -⟩ | ⟨h5, -⟩ <;> rw [h5]
    · exact (mul_le_mul_of_nonneg_left (by linarith) hδ.le).trans h2
    · exact (mul_le_mul_of_nonneg_left (by linarith) hδ.le).trans h1
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans (le_of_eq ?_)
  rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hij, mul_comm]

theorem quiet_slope (hq : Quiet δ Y a g) (hδ : 0 < δ) (hij : i < j)
    (h1 : δ * ((a:ℝ) - i) ≤ 2*Y+1) (h2 : δ * ((j:ℝ) - a) ≤ 2*Y+1) :
    |MeshExcess.slope g i j| ≤ calm δ := by
  have h := len_pos hij
  rw [MeshExcess.slope, abs_div, abs_of_pos h, div_le_iff₀ h]
  exact quiet_psum hq hδ hij.le h1 h2

/-! ### Two bins with a moving point -/

theorem square_shift {L L' q z s s' : ℝ} (h1 : L - q ≠ 0) (h2 : L' + q ≠ 0) :
    (s*L - z)^2/(L-q) + (s'*L' + z)^2/(L'+q) = s^2*L + s'^2*L' +
      (s - s') * ((s+s')*q - 2*z) + (s*q - z)^2/(L-q) + (z - s'*q)^2/(L'+q) := by
  field_simp
  ring

theorem square_small {s q z t D N : ℝ} (hs : |s| ≤ t) (hq : 0 ≤ q) (hqN : q ≤ N)
    (hz : |z| ≤ t*q) (hD : 0 < D) : (s*q - z)^2/D ≤ 4*N^2*t^2*(1/D) := by
  have ht : 0 ≤ t := (abs_nonneg s).trans hs
  have h1 : |s*q - z| ≤ 2*t*N := by
    calc |s*q - z| ≤ |s*q| + |z| := abs_sub _ _
      _ ≤ t*q + t*q := add_le_add (by rw [abs_mul, abs_of_nonneg hq]; gcongr) hz
      _ ≤ 2*t*N := by nlinarith
  have h2 : (s*q - z)^2 ≤ (2*t*N)^2 := sq_le_sq' (by linarith [neg_abs_le (s*q-z)])
    ((le_abs_self _).trans h1)
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (h2.trans (by ring_nf; rfl)) hD.le

theorem cube_small {η B L L' q N : ℝ} (hq : 0 ≤ q) (hD : 0 ≤ L - q) (hL : 0 ≤ L') (hqN : q ≤ N)
    (hη : 0 ≤ η) (h : η*(L+L') ≤ B) : η^2*(L-q)^3/12 + η^2*(L'+q)^3/12 ≤
      η^2*L^3/12 + η^2*L'^3/12 + B^2*N := by
  have u1 : (L-q)^3 ≤ L^3 := pow_le_pow_left₀ hD (by linarith) 3
  have u2 : (L'+q)^3 ≤ L'^3 + 3*(q*(L+L')^2) := by
    have h1 : (L'+q)^2 ≤ (L+L')^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : (L'+q)^3 = L'^3 + q*(3*L'^2 + 3*L'*q + q^2) := by ring
    have h3 : 3*L'^2 + 3*L'*q + q^2 ≤ 3*(L'+q)^2 := by nlinarith [mul_nonneg hL hq, sq_nonneg q]
    rw [h2]
    nlinarith [mul_le_mul_of_nonneg_left (h3.trans (by linarith : _ ≤ 3*(L+L')^2)) hq]
  have u3 : η^2*(q*(L+L')^2) ≤ B^2*N := by
    calc _ = (η*(L+L'))^2*q := by ring
      _ ≤ B^2*N := by
        have : 0 ≤ η*(L+L') := mul_nonneg hη (by linarith)
        gcongr
  have u4 : 0 ≤ η^2 := sq_nonneg _
  have v1 := mul_le_mul_of_nonneg_left u1 u4
  have v2 := mul_le_mul_of_nonneg_left u2 u4
  have v3 : 0 ≤ η^2*(q*(L+L')^2) := by positivity
  linarith

theorem cross_small {s s' q z t B N : ℝ} (hs : |s| ≤ t) (hs' : |s'| ≤ t) (hq : 0 ≤ q) (hqN : q ≤ N)
    (hz : |z| ≤ t*q) (hB : |s' - s| ≤ 3/2*B) :
    (s - s') * ((s+s')*q - 2*z) ≤ 6*B*N*t := by
  have ht : 0 ≤ t := (abs_nonneg s).trans hs
  have hB0 : 0 ≤ 3/2*B := (abs_nonneg _).trans hB
  have u2 : |(s+s')*q - 2*z| ≤ 4*(t*N) := by
    calc |(s+s')*q - 2*z| ≤ |(s+s')*q| + |2*z| := abs_sub _ _
      _ ≤ (t+t)*q + 2*(t*q) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hq, abs_two]
          exact add_le_add (mul_le_mul_of_nonneg_right
            ((abs_add_le _ _).trans (add_le_add hs hs')) hq) (by linarith)
      _ ≤ 4*(t*N) := by linarith [mul_le_mul_of_nonneg_left hqN ht]
  calc _ ≤ |(s - s') * ((s+s')*q - 2*z)| := le_abs_self _
    _ = |s' - s| * |(s+s')*q - 2*z| := by rw [abs_mul, abs_sub_comm]
    _ ≤ 3/2*B * (4*(t*N)) := mul_le_mul hB u2 (abs_nonneg _) hB0
    _ = _ := by ring

/-- The sum of the four errors. -/
theorem shift_sum {r w Y N θ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hw : 0 < w) (hw1 : w ≤ 1) (hY : 1 ≤ Y)
    (hN : 0 ≤ N) (hθ : 1 ≤ θ) :
    (r*Y)^2*N + 6*(r*Y)*N*θ + (4*N^2*θ^2*(4*r*Y/w) + 4*N^2*θ^2*(2*r*Y/w)) + 4*r*Y/w + 2*(r*Y) ≤
      (r * θ^2) * (Y^2*N + 6*Y*N + 24*N^2*Y/w + 6*Y/w) := by
  have hθ2 : θ ≤ θ^2 := by nlinarith
  have hθ3 : 1 ≤ θ^2 := by nlinarith
  have hS : 0 < Y/w := by positivity
  have hS1 : Y ≤ Y/w := by rw [le_div_iff₀ hw]; nlinarith
  have k1 : (r*Y)^2*N ≤ r*(θ^2*(Y^2*N)) := by
    calc (r*Y)^2*N = r*(r*(Y^2*N)) := by ring
      _ ≤ _ := by gcongr; linarith
  have k2 : 6*(r*Y)*N*θ ≤ r*(θ^2*(6*Y*N)) := by
    calc 6*(r*Y)*N*θ = r*(θ*(6*Y*N)) := by ring
      _ ≤ _ := by gcongr
  have k4 : 4*r*Y/w + 2*(r*Y) ≤ r*(θ^2*(6*Y/w)) := by
    calc 4*r*Y/w + 2*(r*Y) ≤ 4*r*Y/w + 2*(r*(Y/w)) := by gcongr
      _ = r*(1*(6*Y/w)) := by ring
      _ ≤ _ := by gcongr
  have fin : (r * θ^2) * (Y^2*N + 6*Y*N + 24*N^2*Y/w + 6*Y/w) = r*(θ^2*(Y^2*N)) +
      r*(θ^2*(6*Y*N)) + (4*N^2*θ^2*(4*r*Y/w) + 4*N^2*θ^2*(2*r*Y/w)) + r*(θ^2*(6*Y/w)) := by ring
  rw [fin]
  linarith

/-- The new cost of the two bins (i, p), (p, j) if p moves to a. -/
theorem shift_cost (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 < e) (he1 : e ≤ 1) (hY : 1 ≤ Y)
    (hia : i < a) (hap : a < p) (hpN : p < a + N) (hpj : p < j)
    (hlen : δ * ((j:ℝ) - i) ≤ Y) (hθ : 1 ≤ θ)
    (hκ : |MeshExcess.slope g p j - MeshExcess.slope g i p| ≤ 3/2 * (δ * √δ) * ((j:ℝ) - i))
    (hr1 : 1/((p:ℝ) - i) ≤ 2*√δ*Y/√e) (hr2 : 1/((j:ℝ) - p) ≤ 2*√δ*Y/√e)
    (hN : 2*(N:ℝ) ≤ (p:ℝ) - i) (hs : |MeshExcess.slope g i p| ≤ θ)
    (hs' : |MeshExcess.slope g p j| ≤ θ) (hz : |psum g p - psum g a| ≤ θ * ((p:ℝ) - a)) :
    finCost δ e 0 g i a + finCost δ e 0 g a j - (finCost δ e 0 g i p + finCost δ e 0 g p j) ≤
      (√δ * θ^2) * (Y^2*N + 6*Y*N + 24*N^2*Y/√e + 6*Y/√e) := by
  have hr := Real.sqrt_pos.2 hδ
  have hw := Real.sqrt_pos.2 he
  have hw1 : √e ≤ 1 := Real.sqrt_le_one.mpr he1
  have hrδ : √δ*√δ = δ := Real.mul_self_sqrt hδ.le
  have hwe : √e*√e = e := Real.mul_self_sqrt he.le
  have a1 := len_pos hia
  have a2 := len_pos hap
  have a3 := len_pos hpj
  have a4 : (p:ℝ) - a ≤ N := by
    have : (p:ℝ) ≤ a + N := by exact_mod_cast hpN.le
    linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (p:ℝ) - i := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : ℝ, L' = (j:ℝ) - p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (p:ℝ) - a := ⟨_, rfl⟩
  obtain ⟨z, hzz⟩ : ∃ z : ℝ, z = psum g p - psum g a := ⟨_, rfl⟩
  obtain ⟨s, hss⟩ : ∃ s, s = MeshExcess.slope g i p := ⟨_, rfl⟩
  obtain ⟨s', hss'⟩ : ∃ s', s' = MeshExcess.slope g p j := ⟨_, rfl⟩
  have b1 : (a:ℝ) - i = L - q := by rw [hL, hq]; ring
  have b2 : (j:ℝ) - a = L' + q := by rw [hL', hq]; ring
  have b3 : (j:ℝ) - i = L + L' := by rw [hL, hL']; ring
  have hLp : 0 < L := by rw [hL]; linarith
  have hLp' : 0 < L' := by rw [hL']; exact a3
  have c1 : psum g p - psum g i = s*L := by
    rw [hss, MeshExcess.slope, hL, div_mul_cancel₀]; rw [← hL]; exact hLp.ne'
  have c2 : psum g j - psum g p = s'*L' := by
    rw [hss', MeshExcess.slope, hL', div_mul_cancel₀]; rw [← hL']; exact hLp'.ne'
  have c3 : psum g a - psum g i = s*L - z := by rw [← c1, hzz]; ring
  have c4 : psum g j - psum g a = s'*L' + z := by rw [← c2, hzz]; ring
  rw [← hL] at hN hr1
  rw [← hL'] at hr2
  rw [← hss] at hs hκ
  rw [← hss'] at hs' hκ
  rw [← hzz, ← hq] at hz
  rw [← hq] at a2 a4
  rw [b3] at hκ hlen
  have hD : 0 < L - q := b1 ▸ a1
  have hD2 : L/2 ≤ L - q := by linarith
  have hD' : 0 < L' + q := by linarith
  have r1 : 1/(L-q) ≤ 4*√δ*Y/√e := by
    calc 1/(L-q) ≤ 1/(L/2) := one_div_le_one_div_of_le (by linarith) hD2
      _ = 2*(1/L) := by field_simp
      _ ≤ 2*(2*√δ*Y/√e) := by linarith
      _ = _ := by ring
  have r2 : 1/(L'+q) ≤ 1/L' := one_div_le_one_div_of_le hLp' (by linarith)
  have hηΛ : δ*√δ*(L+L') ≤ √δ*Y := by nlinarith
  have hηΛ0 : 0 ≤ δ*√δ*(L+L') := by positivity
  -- squares
  have t1 := square_shift (L := L) (L' := L') (q := q) (z := z) (s := s) (s' := s') hD.ne' hD'.ne'
  have t2 := square_small hs a2.le a4 hz hD
  have t3 : (z - s'*q)^2/(L'+q) ≤ 4*N^2*θ^2*(1/(L'+q)) := by
    rw [show (z - s'*q)^2 = (s'*q - z)^2 by ring]
    exact square_small hs' a2.le a4 hz hD'
  have hN0 : (0:ℝ) ≤ N := N.cast_nonneg
  have hY0 : 0 < Y := by linarith
  have t4 := cross_small hs hs' a2.le a4 hz (B := √δ*Y) (hκ.trans (by linarith))
  have t5 := cube_small a2.le hD.le hLp'.le a4 (unit_pos hδ).le hηΛ
  -- taxes
  have t6 : √e*(δ*√δ)*(L-q)*(flagF g i + flagF g a) + √e*(δ*√δ)*(L'+q)*(flagF g a + flagF g j) ≤
      2*(√δ*Y) := by
    have v1 := flagF_le_one g i
    have v2 := flagF_le_one g a
    have v3 := flagF_le_one g j
    have w0 : 0 ≤ √e*(δ*√δ) := by positivity
    calc _ ≤ √e*(δ*√δ)*(L-q)*2 + √e*(δ*√δ)*(L'+q)*2 := by gcongr <;> linarith
      _ = √e*(2*(δ*√δ*(L+L'))) := by ring
      _ ≤ 1*(2*(√δ*Y)) := by gcongr
      _ = _ := one_mul _
  have t7 : 0 ≤ √e*(δ*√δ)*L*(flagF g i + flagF g p) + √e*(δ*√δ)*L'*(flagF g p + flagF g j) := by
    have v1 := flagF_nonneg g i
    have v2 := flagF_nonneg g p
    have v3 := flagF_nonneg g j
    positivity
  have t8 : e/(L-q) + e/(L'+q) ≤ e/L + e/L' + 4*√δ*Y/√e := by
    have u1 : e/(L-q) ≤ 4*√δ*Y/√e := by
      rw [div_eq_mul_one_div]
      calc e*(1/(L-q)) ≤ 1*(4*√δ*Y/√e) := by gcongr
        _ = _ := one_mul _
    have u2 : e/(L'+q) ≤ e/L' := div_le_div_of_nonneg_left he.le hLp' (by linarith)
    have : 0 ≤ e/L := by positivity
    linarith
  have hE : √δ ≤ 1 := Real.sqrt_le_one.mpr hδ1
  have hS := shift_sum hr hE hw hw1 hY hN0 hθ
  have k3 : 4*N^2*θ^2*(1/(L-q)) + 4*N^2*θ^2*(1/(L'+q)) ≤
      4*N^2*θ^2*(4*√δ*Y/√e) + 4*N^2*θ^2*(2*√δ*Y/√e) :=
    add_le_add (mul_le_mul_of_nonneg_left r1 (by positivity))
      (mul_le_mul_of_nonneg_left (r2.trans hr2) (by positivity))
  have m1 : (s*L)^2/L = s^2*L := by field_simp
  have m2 : (s'*L')^2/L' = s'^2*L' := by field_simp
  have goal : finCost δ e 0 g i a + finCost δ e 0 g a j -
      (finCost δ e 0 g i p + finCost δ e 0 g p j) =
      ((δ*√δ)^2*(L-q)^3/12 + (δ*√δ)^2*(L'+q)^3/12 -
        ((δ*√δ)^2*L^3/12 + (δ*√δ)^2*L'^3/12)) +
      ((s*L - z)^2/(L-q) + (s'*L' + z)^2/(L'+q) - ((s*L)^2/L + (s'*L')^2/L')) +
      (e/(L-q) + e/(L'+q) - (e/L + e/L')) +
      (√e*(δ*√δ)*(L-q)*(flagF g i + flagF g a) + √e*(δ*√δ)*(L'+q)*(flagF g a + flagF g j) -
        (√e*(δ*√δ)*L*(flagF g i + flagF g p) + √e*(δ*√δ)*L'*(flagF g p + flagF g j))) := by
    simp only [finCost, baseCost, Pi.zero_apply]
    rw [b1, b2, ← hL, ← hL', c1, c2, c3, c4]
    ring
  rw [goal, m1, m2]
  refine le_trans ?_ hS
  linarith

/-! ### The optimal chain -/

/-- A bin next to a knot with λ ≤ Y is longer than two windows. -/
theorem long_near {L A : ℝ} {N : ℕ} (hN : 0 < N) (hL : 0 < L) (h : 1/L ≤ A) (hA : A * (4*N) ≤ 1) :
    2*(N:ℝ) ≤ L := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.2 hN
  rw [div_le_iff₀ hL] at h
  by_contra hc
  push Not at hc
  have h1 : 0 < A := by
    by_contra h2
    nlinarith
  nlinarith [mul_lt_mul_of_pos_left hc h1]

/-- **A knot moves to the end of the window.** If λ ≤ Y at the knot p in the window, then it is the
only knot there, and the least cost without knots in the open window is at most γ larger. -/
theorem end_cost : ∀ (e Y γ : ℝ) (N : ℕ), 0 < e → e ≤ 1 → 1 ≤ Y → 0 < γ → 0 < N →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (M a : ℕ) (S : Set ℕ) (g : ℕ → ℝ) (i p j : ℕ), 0 < δ → δ ≤ δ₀ →
      Even M → Even a → (∀ k ∈ S, Odd k) → Quiet δ Y a g → Next (chain δ e S M g) i p →
      Next (chain δ e S M g) p j → a < p → p < a + N → δ * ((j:ℝ) - i) ≤ Y →
        i < a ∧ a + N ≤ j ∧ cost δ e (S ∪ Ioo a (a+N)) M g ≤ cost δ e S M g + γ := by
  intro e Y γ N he he1 hY hγ hN
  have hw := Real.sqrt_pos.2 he
  have hN' : (0:ℝ) < N := Nat.cast_pos.2 hN
  have hY0 : 0 < Y := by linarith
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = Y^2*N + 6*Y*N + 24*N^2*Y/√e + 6*Y/√e := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  obtain ⟨δ₁, h1, h11, h12⟩ :=
    tiny (min (γ/C) (√e/(8*N*Y))) (lt_min (by positivity) (by positivity))
  refine ⟨δ₁, h1, fun δ M a S g i p j hδ hδ1 hM ha hS hq hip hpj hap hpN hlen => ?_⟩
  have hδ2 := hδ1.trans h11
  have ht := h12 δ hδ hδ1
  have hθ := calm_one hδ hδ2
  have hr := Real.sqrt_pos.2 hδ
  have hb := wall_site hδ he hS M g
  set c := finCost δ e (wall δ e S M g) g with hc
  have hp0 : 0 < p := by omega
  have hj0 : 0 < j := by have := hpj.2.2.1; omega
  have e1 : p = prev c j := next_prev hpj
  have e2 : i = prev c p := next_prev hip
  obtain ⟨-, k2, k3⟩ := knot_shape hδ he he1 hb g hj0 e1 hp0 e2
  have lip := len_pos hip.2.2.1
  have lpj := len_pos hpj.2.2.1
  have hbd : 2 * (δ * √δ) * ((j:ℝ) - i) / √e ≤ 2*√δ*Y/√e := by
    refine div_le_div_of_nonneg_right ?_ hw.le
    calc _ = 2*√δ*(δ * ((j:ℝ) - i)) := by ring
      _ ≤ 2*√δ*Y := by gcongr
  have r1 : 1/((p:ℝ) - i) ≤ 2*√δ*Y/√e := by
    have : 0 < 1/((j:ℝ) - p) := by positivity
    linarith
  have r2 : 1/((j:ℝ) - p) ≤ 2*√δ*Y/√e := by
    have : 0 < 1/((p:ℝ) - i) := by positivity
    linarith
  have hA : 2*√δ*Y/√e * (4*N) ≤ 1 := by
    have h2 : √δ ≤ √e/(8*N*Y) := by
      refine le_trans ?_ (ht.trans (min_le_right _ _))
      nlinarith [one_le_pow₀ hθ (n := 2)]
    rw [le_div_iff₀ (by positivity)] at h2
    rw [div_mul_eq_mul_div, div_le_one hw]
    linarith
  have n1 := long_near hN lip r1 hA
  have n2 := long_near hN lpj r2 hA
  have hpN' : (p:ℝ) < a + N := by exact_mod_cast hpN
  have hap' : (a:ℝ) < p := by exact_mod_cast hap
  have hia : i < a := by
    have : (i:ℝ) < a := by linarith
    exact_mod_cast this
  have hNj : a + N ≤ j := by
    have : ((a + N : ℕ):ℝ) ≤ j := by push_cast; linarith
    exact_mod_cast this
  have hia' : (i:ℝ) < a := by exact_mod_cast hia
  have hNj' : (a:ℝ) + N ≤ j := by exact_mod_cast hNj
  refine ⟨hia, hNj, ?_⟩
  -- distances
  have d1 : δ * ((a:ℝ) - i) ≤ 2*Y+1 := by
    have : δ * ((a:ℝ) - i) ≤ δ * ((j:ℝ) - i) := by gcongr; linarith
    linarith
  have d2 : δ * ((j:ℝ) - a) ≤ 2*Y+1 := by
    have : δ * ((j:ℝ) - a) ≤ δ * ((j:ℝ) - i) := by gcongr
    linarith
  have d3 : δ * ((p:ℝ) - a) ≤ 2*Y+1 := by
    have : δ * ((p:ℝ) - a) ≤ δ * ((j:ℝ) - a) := by gcongr; linarith
    linarith
  have d0 : δ * ((a:ℝ) - a) ≤ 2*Y+1 := by rw [sub_self, mul_zero]; linarith
  have main := shift_cost hδ hδ2 he he1 hY hia hap hpN hpj.2.2.1 hlen hθ k2 r1 r2 n1
    (quiet_slope hq hδ hip.2.2.1 d1 d3) (quiet_slope hq hδ hpj.2.2.1 (by
      have : δ * ((a:ℝ) - p) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ.le (by linarith)
      linarith) d2) (quiet_psum hq hδ hap.le d0 d3)
  rw [← hC] at main
  have small : √δ * calm δ^2 * C ≤ γ := by
    have := ht.trans (min_le_left _ _)
    rwa [le_div_iff₀ hC0] at this
  -- cut and paste
  have ww : ∀ k, k ≤ a ∨ a + N ≤ k → wall δ e (S ∪ Ioo a (a+N)) M g k = wall δ e S M g k := by
    intro k hk
    have : k ∈ S ∪ Ioo a (a+N) ↔ k ∈ S := by
      simp only [Set.mem_union, Set.mem_Ioo]
      constructor
      · rintro (h | h)
        · exact h
        · omega
      · exact Or.inl
    unfold wall
    by_cases h : k ∈ S
    · rw [ite_eq_left (this.2 h), ite_eq_left h]
    · rw [ite_eq_right fun h' => h (this.1 h'), ite_eq_right h]
  have eq : ∀ x y, y ≤ a ∨ a + N ≤ y →
      finCost δ e (wall δ e (S ∪ Ioo a (a+N)) M g) g x y = c x y := by
    intro x y hy
    rw [hc, finCost_site, finCost_site δ e (wall δ e S M g), ww y hy]
  have zz : ∀ k ∈ chain δ e S M g, wall δ e S M g k = 0 := fun k hk =>
    wall_zero δ e M g (wall_avoid hδ he hS hM g k hk)
  have o1 := next_opt hip
  have o2 := next_opt hpj
  rw [← hc] at o1 o2
  have paste := cut_paste (c := c) (c' := finCost δ e (wall δ e (S ∪ Ioo a (a+N)) M g) g)
    (i := i) (j := j) (m := M) (X := c i a + c a j) hpj.2.1
    (fun x y _ hy => (eq x y (.inl (by omega))).le)
    (fun x y hx hy _ => (eq x y (.inr (by omega))).le) (by
      have h1 := opt_le (finCost δ e (wall δ e (S ∪ Ioo a (a+N)) M g) g) (show a < j by omega)
      have h2 := opt_le (finCost δ e (wall δ e (S ∪ Ioo a (a+N)) M g) g) hia
      rw [eq _ _ (.inr hNj)] at h1
      rw [eq _ _ (.inl le_rfl)] at h2
      linarith)
  have v1 : c i a = finCost δ e 0 g i a := by rw [hc, finCost_site, hb.2 a ha, add_zero]
  have v2 : c a j = finCost δ e 0 g a j := by rw [hc, finCost_site, zz j hpj.2.1, add_zero]
  have v3 : c i p = finCost δ e 0 g i p := by rw [hc, finCost_site, zz p hpj.1, add_zero]
  have v4 : c p j = finCost δ e 0 g p j := by rw [hc, finCost_site, zz j hpj.2.1, add_zero]
  rw [v1, v2] at paste
  rw [v3] at o1
  rw [v4] at o2
  change opt _ M ≤ opt c M + γ
  linarith

/-- The kink at p and the kink at the left end of the window are nearly equal. -/
theorem kink_move : ∀ (ρ Y ε : ℝ) (N : ℕ), 0 < ρ → 1 ≤ Y → 0 < ε → 0 < N →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (δ : ℝ) (M a : ℕ) (g : ℕ → ℝ) (i p j : ℕ), 0 < δ → δ ≤ δ₀ →
      Quiet δ Y a g → Outer δ ρ Y a N M g i j → a ≤ p → p < a + N → p < j ∧
        ρ/4 ≤ δ * ((j:ℝ) - p) ∧ |kink δ g i p j - kink δ g i a j| ≤ ε := by
  intro ρ Y ε N hρ hY hε hN
  have hN' : (0:ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨δ₁, h1, h11, h12⟩ := tiny (min (ε*ρ/(16*N)) (ρ/(4*N)))
    (lt_min (by positivity) (by positivity))
  refine ⟨δ₁, h1, fun δ M a g i p j hδ hδ1 hq hO hap hpN => ?_⟩
  obtain ⟨o1, o2, -, o4, o5, o6, o7, -, -⟩ := hO
  have hδ2 := hδ1.trans h11
  have ht := h12 δ hδ hδ1
  have hθ := calm_one hδ hδ2
  have hr := Real.sqrt_pos.2 hδ
  have hrδ : √δ*√δ = δ := Real.mul_self_sqrt hδ.le
  have hr1 : √δ ≤ 1 := Real.sqrt_le_one.mpr hδ2
  have hθ2 := one_le_pow₀ hθ (n := 2)
  have hs1 : √δ ≤ √δ * calm δ^2 := le_mul_of_one_le_right hr.le hθ2
  have hδN : δ * N ≤ ρ/4 := by
    have h2 : √δ ≤ ρ/(4*N) := hs1.trans (ht.trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h2
    have : δ * N ≤ √δ * N := by
      gcongr
      nlinarith
    linarith
  have hap' : (a:ℝ) ≤ p := by exact_mod_cast hap
  have hpN' : (p:ℝ) < a + N := by exact_mod_cast hpN
  obtain ⟨q, hqq⟩ : ∃ q : ℝ, q = (p:ℝ) - a := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by linarith
  have hqN : q ≤ N := by linarith
  have hδq : δ * q ≤ ρ/4 := (mul_le_mul_of_nonneg_left hqN hδ.le).trans hδN
  have hpj' : ρ/4 ≤ δ * ((j:ℝ) - p) := by
    have : δ * ((j:ℝ) - p) = δ * ((j:ℝ) - a) - δ * q := by rw [hqq]; ring
    linarith
  have lpj : (0:ℝ) < (j:ℝ) - p := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hδ.le (not_lt.1 h)
    linarith
  have hpj : p < j := by
    have : (p:ℝ) < j := by linarith
    exact_mod_cast this
  refine ⟨hpj, hpj', ?_⟩
  have lia := len_pos o1
  have laj : (0:ℝ) < (j:ℝ) - a := by linarith
  have d0 : δ * ((a:ℝ) - a) ≤ 2*Y+1 := by rw [sub_self, mul_zero]; linarith
  have d3 : δ * ((p:ℝ) - a) ≤ 2*Y+1 := by
    have : δ * ((p:ℝ) - a) ≤ δ * ((j:ℝ) - a) := by gcongr
    linarith
  have s1 := quiet_slope hq hδ o1 (by linarith) d0
  have s2 := quiet_slope hq hδ (show a < j by omega) d0 (by linarith)
  have hz := quiet_psum hq hδ hap d0 d3
  obtain ⟨z, hzz⟩ : ∃ z : ℝ, z = psum g p - psum g a := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = MeshExcess.slope g i a := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s', s' = MeshExcess.slope g a j := ⟨_, rfl⟩
  have c1 : psum g a - psum g i = s*((a:ℝ) - i) := by
    rw [hs, MeshExcess.slope, div_mul_cancel₀ _ lia.ne']
  have c2 : psum g j - psum g a = s'*((j:ℝ) - a) := by
    rw [hs', MeshExcess.slope, div_mul_cancel₀ _ laj.ne']
  have lip : (0:ℝ) < (p:ℝ) - i := by linarith
  have e1 : MeshExcess.slope g i p - s = (z - s*q)/((p:ℝ) - i) := by
    rw [MeshExcess.slope, show psum g p - psum g i = s*((a:ℝ) - i) + z by rw [← c1, hzz]; ring,
      eq_div_iff lip.ne', sub_mul, div_mul_cancel₀ _ lip.ne', hqq]
    ring
  have e2 : MeshExcess.slope g p j - s' = (s'*q - z)/((j:ℝ) - p) := by
    rw [MeshExcess.slope, show psum g j - psum g p = s'*((j:ℝ) - a) - z by rw [← c2, hzz]; ring,
      eq_div_iff lpj.ne', sub_mul, div_mul_cancel₀ _ lpj.ne', hqq]
    ring
  rw [← hs] at s1
  rw [← hs'] at s2
  rw [← hzz, ← hqq] at hz
  have hθ0 : 0 < calm δ := by linarith
  have key : ∀ x : ℝ, |x| ≤ calm δ → ∀ D : ℝ, 0 < D → ρ/4 ≤ δ * D →
      |x*q - z|/D ≤ 8*N*calm δ*δ/ρ := by
    intro x hx D hD hρD
    have f1 : |x*q - z| ≤ 2*(calm δ*N) := by
      calc |x*q - z| ≤ |x*q| + |z| := abs_sub _ _
        _ ≤ calm δ*N + calm δ*N := add_le_add (by rw [abs_mul, abs_of_nonneg hq0]; gcongr)
            (hz.trans (by gcongr))
        _ = _ := by ring
    rw [div_le_div_iff₀ hD hρ]
    calc |x*q - z| * ρ ≤ 2*(calm δ*N)*(4*(δ*D)) := by gcongr; linarith
      _ = _ := by ring
  have g1 := key s s1 _ lip (by
    have : δ * ((a:ℝ) - i) ≤ δ * ((p:ℝ) - i) := by gcongr
    linarith)
  have g2 := key s' s2 _ lpj hpj'
  have e3 : |MeshExcess.slope g i p - s| = |s*q - z|/((p:ℝ) - i) := by
    rw [e1, abs_div, abs_of_pos lip, abs_sub_comm]
  have e4 : |MeshExcess.slope g p j - s'| = |s'*q - z|/((j:ℝ) - p) := by
    rw [e2, abs_div, abs_of_pos lpj]
  have e5 : kink δ g i p j - kink δ g i a j =
      ((MeshExcess.slope g p j - s') - (MeshExcess.slope g i p - s))/√δ := by
    rw [kink, kink, ← hs, ← hs']; ring
  rw [e5, abs_div, abs_of_pos hr, div_le_iff₀ hr]
  refine (abs_sub _ _).trans ?_
  rw [e3, e4]
  have f2 := ht.trans (min_le_left _ _)
  rw [le_div_iff₀ (by positivity)] at f2
  have f3 : 16*N*calm δ*√δ ≤ ε*ρ := by
    have : calm δ ≤ calm δ^2 := by nlinarith
    calc 16*N*calm δ*√δ ≤ 16*N*calm δ^2*√δ := by gcongr
      _ = √δ*calm δ^2*(16*N) := by ring
      _ ≤ _ := f2
  have f4 : 8*N*calm δ*δ/ρ + 8*N*calm δ*δ/ρ ≤ ε*√δ := by
    rw [← add_div, div_le_iff₀ hρ]
    calc _ = 16*N*calm δ*√δ*√δ := by rw [mul_assoc (16*N*calm δ), hrδ]; ring
      _ ≤ ε*ρ*√δ := by gcongr
      _ = _ := by ring
  linarith

end OracleCount.PhiFinite
