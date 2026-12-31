import MenuOrder.Tax

/-! # One flagged knot against a second sample

The noise Z has the same sums as g away from the knot k and at k, and k is not flagged for Z. So the
optimum for Z is lower than that for g by the tax of k. The chain of Z, used for g, shows that Z has
knots near k with a comparable total range (`compare`). -/

open Set
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess

variable {α g Z : ℕ → ℝ} {A H : ℝ} {k R M : ℕ}

/-- Total range of α on the bins at the knots q with k - R ≤ q ≤ k + R. -/
def nearby (A : ℝ) (α : ℕ → ℝ) (k R M : ℕ) (g : ℕ → ℝ) : ℝ :=
  knotSum (taxed A α g) (fun i q j => if k ≤ q + R ∧ q ≤ k + R then osc α i q + osc α q j else 0) M

/-- The range of α on the two bins at k, if k is a knot. -/
def jump (A : ℝ) (α : ℕ → ℝ) (k M : ℕ) (g : ℕ → ℝ) : ℝ :=
  knotSum (taxed A α g) (fun i q j => if q = k then osc α i q + osc α q j else 0) M

theorem pair_nonneg (α : ℕ → ℝ) (i q j : ℕ) : 0 ≤ osc α i q + osc α q j :=
  add_nonneg (osc_nonneg _ _ _) (osc_nonneg _ _ _)

theorem nearby_nonneg (A : ℝ) (α : ℕ → ℝ) (k R M : ℕ) (g : ℕ → ℝ) : 0 ≤ nearby A α k R M g := by
  refine knotSum_nonneg fun i q j _ _ _ => ?_
  split_ifs
  · exact pair_nonneg α i q j
  · exact le_rfl

theorem jump_nonneg (A : ℝ) (α : ℕ → ℝ) (k M : ℕ) (g : ℕ → ℝ) : 0 ≤ jump A α k M g := by
  refine knotSum_nonneg fun i q j _ _ _ => ?_
  split_ifs
  · exact pair_nonneg α i q j
  · exact le_rfl

theorem nearby_le (A : ℝ) (α : ℕ → ℝ) (k R M : ℕ) (g : ℕ → ℝ) :
    nearby A α k R M g ≤ 2 * var α M := by
  refine le_trans (knotSum_mono fun i q j _ _ _ => ?_) (jumps_le (taxed A α g) α M)
  split_ifs
  · exact le_rfl
  · exact pair_nonneg α i q j

theorem jump_le_var (A : ℝ) (α : ℕ → ℝ) (k M : ℕ) (g : ℕ → ℝ) :
    jump A α k M g ≤ 2 * var α M := by
  refine le_trans (knotSum_mono fun i q j _ _ _ => ?_) (jumps_le (taxed A α g) α M)
  split_ifs
  · exact le_rfl
  · exact pair_nonneg α i q j

/-- The chain of Z used for g. -/
theorem compare_up (hR : R < k) (hM : k + R < M)
    (hx : ∀ q, (q + R ≤ k ∨ k + R ≤ q) → psum Z q = psum g q)
    (hf : ∀ q, (q + R < k ∨ k + R < q) → mark A Z q = mark A g q)
    (hd : ∀ q, |psum g q - psum Z q| ≤ H) :
    opt (taxed A α g) M ≤ opt (taxed A α Z) M + (3 + 6*H^2) * nearby A α k R M Z := by
  let x (q : ℕ) : ℝ := psum g q - psum Z q
  let f (q : ℕ) : ℝ := mark A g q - mark A Z q
  let y (q : ℕ) : ℝ := 2 * x q ^ 2
  have x0 : x 0 = 0 := by simp only [x]; rw [hx 0 (Or.inl (by omega)), sub_self]
  have xM : x M = 0 := by simp only [x]; rw [hx M (Or.inr hM.le), sub_self]
  have f0 : f 0 = 0 := by simp only [f]; rw [hf 0 (Or.inl (by omega)), sub_self]
  have fM : f M = 0 := by simp only [f]; rw [hf M (Or.inr hM), sub_self]
  have y0 : y 0 = 0 := by simp only [y, x0]; ring
  have yM : y M = 0 := by simp only [y, xM]; ring
  set c := taxed A α Z with hc
  -- bin by bin
  have h1 : binSum c (taxed A α g) M ≤ binSum c (fun i j => c i j +
      (2 * (MeshExcess.slope Z i j * (x j - x i)) + (1 / ((j:ℝ) - i) * (y i + y j) +
        osc α i j * (f i + f j)))) M := by
    refine binSum_mono fun i j h _ => ?_
    have h2 := len_pos h
    have e : taxed A α g i j = c i j + (2 * (MeshExcess.slope Z i j * (x j - x i)) +
        ((x j - x i)^2 * (1 / ((j:ℝ) - i)) + osc α i j * (f i + f j))) := by
      simp only [hc, taxed, base, MeshExcess.slope, x, f]
      field_simp; ring
    have h3 : (x j - x i)^2 ≤ y i + y j := by
      simp only [y]; nlinarith [sq_nonneg (x j + x i)]
    have h4 := mul_le_mul_of_nonneg_right h3 (one_div_pos.2 h2).le
    rw [e]; linarith
  rw [binSum_add, binSum_add, binSum_mul, binSum_add, binSum_self, sum_by_parts _ _ _ x0 xM,
    binSum_ends _ _ _ y0 yM, binSum_ends _ _ _ f0 fM] at h1
  -- knot by knot
  have h2 : knotSum c (fun i q j => (-2) * ((MeshExcess.slope Z q j - MeshExcess.slope Z i q) * x q) +
      (y q * (1 / ((q:ℝ) - i) + 1 / ((j:ℝ) - q)) + f q * (osc α i q + osc α q j))) M ≤
      knotSum c (fun i q j => (3 + 6*H^2) *
        (if k ≤ q + R ∧ q ≤ k + R then osc α i q + osc α q j else 0)) M := by
    refine knotSum_mono' fun i q j hiq hqj _ ho => ?_
    obtain ⟨h4, h5⟩ := taxed_knot hiq hqj ho
    have hl := pair_nonneg α i q j
    set l := osc α i q + osc α q j
    split_ifs with hw
    · have hxq : |x q| ≤ H := hd q
      have hH : 0 ≤ H := (abs_nonneg _).trans hxq
      have h6 : -2 * ((MeshExcess.slope Z q j - MeshExcess.slope Z i q) * x q) ≤ 2 * (2*l*H) := by
        have h7 : |(MeshExcess.slope Z q j - MeshExcess.slope Z i q) * x q| ≤ 2*l*H := by
          rw [abs_mul]; exact mul_le_mul h4 hxq (abs_nonneg _) (by positivity)
        have := neg_abs_le ((MeshExcess.slope Z q j - MeshExcess.slope Z i q) * x q)
        linarith
      have h8 : y q ≤ 2*H^2 := by
        have : x q ^ 2 ≤ H^2 := by rw [← sq_abs (x q)]; exact pow_le_pow_left₀ (abs_nonneg _) hxq 2
        simp only [y]; linarith
      have h9 : y q * (1 / ((q:ℝ) - i) + 1 / ((j:ℝ) - q)) ≤ 2*H^2 * (2*l) := by
        refine mul_le_mul h8 h5 ?_ (by positivity)
        have := len_pos hiq; have := len_pos hqj; positivity
      have h10 : f q ≤ 1 := by
        have := mark_le_one A g q; have := mark_nonneg A Z q; simp only [f]; linarith
      have h11 : f q * l ≤ l := mul_le_of_le_one_left hl h10
      have h12 : 0 ≤ l * (2*H^2 - 4*H + 2) := by
        have : 0 ≤ 2*H^2 - 4*H + 2 := by nlinarith [sq_nonneg (H - 1)]
        positivity
      linarith
    · have hw' : q + R < k ∨ k + R < q := by omega
      have e1 : x q = 0 := by
        simp only [x]; rw [hx q (hw'.imp le_of_lt le_of_lt), sub_self]
      have e2 : f q = 0 := by simp only [f]; rw [hf q hw', sub_self]
      simp only [y, e1, e2]
      linarith
  rw [knotSum_add, knotSum_add, knotSum_mul, knotSum_mul] at h2
  have h3 := opt_le_binSum c (taxed A α g) M
  unfold nearby
  linarith

/-- **A flagged knot k of g with neighbours far from k.** -/
theorem compare (hR : R < k)
    (hx : ∀ q, (q + R ≤ k ∨ k + R ≤ q ∨ q = k) → psum Z q = psum g q)
    (hf : ∀ q, (q + R < k ∨ k + R < q) → mark A Z q = mark A g q)
    (hd : ∀ q, |psum g q - psum Z q| ≤ H) (h1 : mark A g k = 1) (h0 : mark A Z k = 0)
    {i j : ℕ} (hi : i + R < k) (hj : k + R < j) (hjM : j ≤ M)
    (hb : ∀ f f' : ℕ → ℕ → ℝ, (∀ a b, a < b → b ≤ M → (b ≤ i ∨ j ≤ a) → f a b = f' a b) →
      binSum (taxed A α g) f M - binSum (taxed A α g) f' M =
        (f i k - f' i k) + (f k j - f' k j)) :
    osc α i k + osc α k j ≤ (3 + 6*H^2) * nearby A α k R M Z := by
  have h2 := compare_up (α := α) hR (hj.trans_le hjM)
    (fun q hq => hx q (hq.imp_right Or.inl)) hf hd
  have h3 := opt_le_binSum (taxed A α g) (taxed A α Z) M
  have h4 := hb (taxed A α Z) (taxed A α g) fun a b hab _ h => by
    have ha : a + R < k ∨ k + R < a := by omega
    have hb' : b + R < k ∨ k + R < b := by omega
    unfold taxed base
    rw [hx a (by omega), hx b (by omega), hf a ha, hf b hb']
  have e1 : taxed A α Z i k - taxed A α g i k = -(osc α i k) := by
    unfold taxed base
    rw [hx i (by omega), hx k (by omega), hf i (by omega), h1, h0]; ring
  have e2 : taxed A α Z k j - taxed A α g k j = -(osc α k j) := by
    unfold taxed base
    rw [hx j (by omega), hx k (by omega), hf j (by omega), h1, h0]; ring
  rw [e1, e2, binSum_self] at h4
  linarith

end OracleCount.MenuOrder
