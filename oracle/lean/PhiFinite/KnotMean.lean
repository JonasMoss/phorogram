module

public import PhiFinite.Knot

/-! # The mean of the least cost

(2.2) in `oracle/notes/phi-law-finite.md`: the mean of the least cost over the length δM is at most
4δM (`mean_price`). The bins of the test chain have nearly equal lengths, between 3/4 and 9/4, and
even ends (`evenPos`). -/

open MeasureTheory Set
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e : ℝ} {g : ℕ → ℝ} {i j M N : ℕ}

/-- The point j of N nearly equal parts of [0,M], rounded down to an even point. -/
def evenPos (M N j : ℕ) : ℕ := 2 * (j * M / (2 * N))

theorem evenPos_even (M N j : ℕ) : Even (evenPos M N j) := even_two_mul _

theorem evenPos_zero (M N : ℕ) : evenPos M N 0 = 0 := by simp [evenPos]

theorem evenPos_last (hN : 0 < N) (hM : Even M) : evenPos M N N = M := by
  obtain ⟨a, rfl⟩ := hM
  rw [evenPos, show N*(a+a) = 2*N*a by ring, Nat.mul_div_cancel_left _ (by omega)]
  ring

theorem evenPos_near (hN : 0 < N) (j : ℕ) :
    (j:ℝ)*(M/N) - 2 < evenPos M N j ∧ (evenPos M N j : ℝ) ≤ j*(M/N) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h1 : 2*N*(j*M/(2*N)) ≤ j*M := Nat.mul_div_le _ _
  have h2 : j*M < 2*N*(j*M/(2*N)) + 2*N := Nat.lt_mul_div_succ _ (by omega)
  have h1' : 2*(N:ℝ)*((j*M/(2*N) : ℕ) : ℝ) ≤ j*M := by exact_mod_cast h1
  have h2' : (j:ℝ)*M < 2*N*((j*M/(2*N) : ℕ) : ℝ) + 2*N := by exact_mod_cast h2
  rw [evenPos, Nat.cast_mul, Nat.cast_ofNat, ← mul_div_assoc]
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hN']; linarith
  · rw [le_div_iff₀ hN']; linarith

/-- The least cost is at most that of any chain. -/
theorem opt_le_chain (c : ℕ → ℕ → ℝ) (p : ℕ → ℕ) (h0 : p 0 = 0) (hp : ∀ j < N, p j < p (j+1)) :
    opt c (p N) ≤ ∑ j ∈ Finset.range N, c (p j) (p (j+1)) := by
  induction N with
  | zero => rw [h0, opt_zero, Finset.sum_range_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h1 := opt_le c (hp N N.lt_succ_self)
    have h2 := ih fun j hj => hp j (by omega)
    linarith

/-- The cost of a bin of length between 3/4 and 9/4. -/
theorem bin_price (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) (he1 : e ≤ 1) (h : i < j)
    (h1 : 3/4 ≤ δ * ((j:ℝ) - i)) (h2 : δ * ((j:ℝ) - i) ≤ 9/4) (g : ℕ → ℝ) :
    finCost δ e 0 g i j ≤ 3 + (psum g j - psum g i)^2 / ((j:ℝ) - i) := by
  have hn := len_pos h
  have hr : √δ ≤ 3/8 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hw : √e ≤ 1 := Real.sqrt_le_one.mpr he1
  have hrδ : √δ^2 = δ := Real.sq_sqrt hδ.le
  have f1 := flagF_nonneg g i
  have f2 := flagF_nonneg g j
  have f : flagF g i + flagF g j ≤ 2 := by linarith [flagF_le_one g i, flagF_le_one g j]
  simp only [finCost, baseCost, Pi.zero_apply, add_zero]
  set n := (j:ℝ) - i
  have a1 : (δ*√δ)^2*n^3/12 ≤ (9/4)^3/12 := by
    rw [mul_pow, hrδ, show δ^2*δ*n^3 = (δ*n)^3 by ring]; gcongr
  have a2 : e/n ≤ 1/6 := by
    rw [div_le_iff₀ hn]
    have : 1/8*n ≥ δ*n := mul_le_mul_of_nonneg_right hδ1 hn.le
    linarith
  have a3 : √e*(δ*√δ)*n*(flagF g i + flagF g j) ≤ 27/16 := by
    calc √e*(δ*√δ)*n*(flagF g i + flagF g j) = √e*√δ*(δ*n)*(flagF g i + flagF g j) := by ring
      _ ≤ 1*(3/8)*(9/4)*2 := by gcongr
      _ = _ := by norm_num
  linarith

/-- (2.2). The mean of the least cost, F_* ≤ 4ℓ. -/
theorem mean_price {δ e : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) (_he : 0 < e) (he1 : e ≤ 1) {M : ℕ}
    (hM : Even M) (hl : 1 ≤ δ * M) {b : (ℕ → ℝ) → ℕ → ℝ} (hb : ∀ g, Site (b g)) :
    ∫⁻ g, ENNReal.ofReal (opt (finCost δ e (b g) g) M) ∂gaussLaw ≤
      ENNReal.ofReal (4 * (δ * M)) := by
  obtain ⟨N, hN⟩ : ∃ N, N = ⌊δ*M⌋₊ := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.le_floor (by exact_mod_cast hl)
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN1
  have hNl : (N:ℝ) ≤ δ*M := by rw [hN]; exact Nat.floor_le (by linarith)
  have hNu : δ*M < N + 1 := by rw [hN]; exact Nat.lt_floor_add_one _
  have x1 : 1 ≤ δ*(M/N) := by rw [← mul_div_assoc, le_div_iff₀ (by linarith)]; linarith
  have x2 : δ*(M/N) ≤ 2 := by rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; linarith
  set p := evenPos M N
  have len (j : ℕ) : 3/4 ≤ δ*((p (j+1) : ℝ) - p j) ∧ δ*((p (j+1) : ℝ) - p j) ≤ 9/4 := by
    obtain ⟨h1, h2⟩ := evenPos_near (M := M) (N := N) hN1 j
    obtain ⟨h3, h4⟩ := evenPos_near (M := M) (N := N) hN1 (j+1)
    push_cast at h3 h4
    have h5 : δ*((M:ℝ)/N - 2) ≤ δ*((p (j+1) : ℝ) - p j) :=
      mul_le_mul_of_nonneg_left (by linarith) hδ.le
    have h6 : δ*((p (j+1) : ℝ) - p j) ≤ δ*((M:ℝ)/N + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hδ.le
    constructor <;> linarith
  have lt (j : ℕ) : p j < p (j+1) := by
    have h1 : 0 < δ*((p (j+1) : ℝ) - p j) := by linarith [(len j).1]
    have h2 := pos_of_mul_pos_right h1 hδ.le
    exact_mod_cast sub_pos.1 h2
  let R (g : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.range N,
    (3 + (∑ l ∈ Finset.Ico (p j) (p (j+1)), g l)^2 / ((p (j+1) : ℝ) - p j))
  have hR (g : ℕ → ℝ) : opt (finCost δ e (b g) g) M ≤ R g := by
    have h1 := opt_le_chain (finCost δ e (b g) g) p (evenPos_zero M N) (N := N) fun j _ => lt j
    rw [show p N = M from evenPos_last hN1 hM] at h1
    refine h1.trans (Finset.sum_le_sum fun j _ => ?_)
    rw [finCost_site, (hb g).2 _ (evenPos_even M N (j+1)), add_zero, ← psum_sub g (lt j).le]
    exact bin_price hδ hδ1 he1 (lt j) (len j).1 (len j).2 g
  have hI (j : ℕ) : Integrable (fun g : ℕ → ℝ =>
      3 + (∑ l ∈ Finset.Ico (p j) (p (j+1)), g l)^2 / ((p (j+1) : ℝ) - p j)) gaussLaw :=
    (integrable_const _).add ((gaussLaw_sum_sq_integrable _).div_const _)
  have hm : ∫ g, R g ∂gaussLaw = 4*N := by
    simp only [R]
    rw [integral_finsetSum _ fun j _ => hI j]
    have h1 (j : ℕ) : ∫ g : ℕ → ℝ, (3 + (∑ l ∈ Finset.Ico (p j) (p (j+1)), g l)^2 /
        ((p (j+1) : ℝ) - p j)) ∂gaussLaw = 4 := by
      rw [integral_add (integrable_const _) ((gaussLaw_sum_sq_integrable _).div_const _),
        integral_div, gaussLaw_sum_sq, Nat.card_Ico, Nat.cast_sub (lt j).le,
        div_self (len_pos (lt j)).ne']
      simp; norm_num
    simp only [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have h0 (g : ℕ → ℝ) : 0 ≤ R g := Finset.sum_nonneg fun j _ => by
    have := len_pos (lt j); positivity
  calc _ ≤ ∫⁻ g, ENNReal.ofReal (R g) ∂gaussLaw :=
        lintegral_mono fun g => ENNReal.ofReal_le_ofReal (hR g)
    _ = ENNReal.ofReal (∫ g, R g ∂gaussLaw) := (ofReal_integral_eq_lintegral_ofReal
        (integrable_finsetSum _ fun j _ => hI j) (ae_of_all _ h0)).symm
    _ ≤ _ := by rw [hm]; exact ENNReal.ofReal_le_ofReal (by linarith)

end OracleCount.PhiFinite
