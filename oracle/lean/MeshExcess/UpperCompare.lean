module

public import MeshExcess.UpperCost

/-! # One taxed knot against a second path

`oracle/notes/wip/mesh-upper.md`, Lemma 6. The path Z agrees with g away from the knot k and has
no tax at k. So the optimum for Z is lower than that for g by the tax of k. The chain of Z, used
for g, shows that Z has knots near k with a comparable total length (`compare_knot`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.MeshExcess
open SharpRisk
variable {η H : ℝ} {g Z : ℕ → ℝ} {k R M : ℕ}

/-- Total length of the bins at the knots q with k - R < q ≤ k + R. -/
def near (η : ℝ) (k R M : ℕ) (g : ℕ → ℝ) : ℝ :=
  knotSum (taxCost η g) (fun i q j => if k < q + R ∧ q ≤ k + R then (j:ℝ) - i else 0) M

theorem near_nonneg (η : ℝ) (k R M : ℕ) (g : ℕ → ℝ) : 0 ≤ near η k R M g := by
  refine knotSum_nonneg fun i q j h1 h2 _ => ?_
  split_ifs
  · exact (len_pos (h1.trans h2)).le
  · exact le_rfl

theorem near_le (η : ℝ) (k R M : ℕ) (g : ℕ → ℝ) : near η k R M g ≤ 2 * M := by
  refine le_trans (knotSum_mono fun i q j h1 h2 _ => ?_) (knotSum_length (taxCost η g) M)
  split_ifs
  · exact le_rfl
  · exact (len_pos (h1.trans h2)).le

/-- The chain of Z used for g. -/
theorem compare_up (hη : 0 < η) (hR : R ≤ k) (hM : k + R < M)
    (hx : ∀ q, (q + R ≤ k ∨ k + R ≤ q) → psum Z q = psum g q)
    (hf : ∀ q, (q + R ≤ k ∨ k + R < q) → flag Z q = flag g q)
    (hd : ∀ q, |psum g q - psum Z q| ≤ H) :
    opt (taxCost η g) M ≤ opt (taxCost η Z) M + η * ((3 + 6*H^2) * near η k R M Z) := by
  let x (q : ℕ) : ℝ := psum g q - psum Z q
  let f (q : ℕ) : ℝ := flag g q - flag Z q
  let y (q : ℕ) : ℝ := 2 * x q ^ 2
  have x0 : x 0 = 0 := by simp only [x]; rw [hx 0 (Or.inl (by omega)), sub_self]
  have xM : x M = 0 := by simp only [x]; rw [hx M (Or.inr hM.le), sub_self]
  have f0 : f 0 = 0 := by simp only [f]; rw [hf 0 (Or.inl (by omega)), sub_self]
  have fM : f M = 0 := by simp only [f]; rw [hf M (Or.inr hM), sub_self]
  have y0 : y 0 = 0 := by simp only [y, x0]; ring
  have yM : y M = 0 := by simp only [y, xM]; ring
  set c := taxCost η Z with hc
  -- bin by bin
  have h1 : binSum c (taxCost η g) M ≤ binSum c (fun i j => c i j +
      (2 * (slope Z i j * (x j - x i)) + (1 / ((j:ℝ) - i) * (y i + y j) +
        η * ((j:ℝ) - i) * (f i + f j)))) M := by
    refine binSum_mono fun i j h _ => ?_
    have h2 := len_pos h
    have e : taxCost η g i j = c i j + (2 * (slope Z i j * (x j - x i)) +
        ((x j - x i)^2 * (1 / ((j:ℝ) - i)) + η * ((j:ℝ) - i) * (f i + f j))) := by
      simp only [hc, taxCost, baseCost, slope, x, f]
      field_simp; ring
    have h3 : (x j - x i)^2 ≤ y i + y j := by
      simp only [y]; nlinarith [sq_nonneg (x j + x i)]
    have h4 := mul_le_mul_of_nonneg_right h3 (one_div_pos.2 h2).le
    rw [e]; linarith
  rw [binSum_add, binSum_add, binSum_mul, binSum_add, binSum_self, sum_by_parts _ _ _ x0 xM,
    binSum_ends _ _ _ y0 yM, binSum_ends _ _ _ f0 fM] at h1
  -- knot by knot
  have h2 : knotSum c (fun i q j => (-2) * ((slope Z q j - slope Z i q) * x q) +
      (y q * (1 / ((q:ℝ) - i) + 1 / ((j:ℝ) - q)) +
        f q * (η * ((q:ℝ) - i) + η * ((j:ℝ) - q)))) M ≤
      knotSum c (fun i q j => (η * (3 + 6*H^2)) *
        (if k < q + R ∧ q ≤ k + R then (j:ℝ) - i else 0)) M := by
    refine knotSum_mono' fun i q j hiq hqj _ ho => ?_
    obtain ⟨-, h4, h5⟩ := tax_knot hη Z hiq hqj ho
    have hl := len_pos (hiq.trans hqj)
    split_ifs with hw
    · have hxq : |x q| ≤ H := hd q
      have h6 : -2 * ((slope Z q j - slope Z i q) * x q) ≤ 2 * (3/2*η*((j:ℝ)-i) * H) := by
        have h7 : |(slope Z q j - slope Z i q) * x q| ≤ 3/2*η*((j:ℝ)-i) * H := by
          rw [abs_mul]; exact mul_le_mul h4 hxq (abs_nonneg _) (by positivity)
        have := neg_abs_le ((slope Z q j - slope Z i q) * x q)
        linarith
      have h8 : y q ≤ 2*H^2 := by
        have : x q ^ 2 ≤ H^2 := by rw [← sq_abs (x q)]; exact pow_le_pow_left₀ (abs_nonneg _) hxq 2
        simp only [y]; linarith
      have h9 : y q * (1 / ((q:ℝ) - i) + 1 / ((j:ℝ) - q)) ≤ 2*H^2 * (2*η*((j:ℝ)-i)) := by
        refine mul_le_mul h8 h5 ?_ (by positivity)
        have := len_pos hiq; have := len_pos hqj; positivity
      have h10 : f q ≤ 1 := by
        have := flag_le_one g q; have := flag_nonneg Z q; simp only [f]; linarith
      have h11 : f q * (η * ((q:ℝ) - i) + η * ((j:ℝ) - q)) ≤ η * ((j:ℝ) - i) := by
        have e : η * ((q:ℝ) - i) + η * ((j:ℝ) - q) = η * ((j:ℝ) - i) := by ring
        rw [e]; exact mul_le_of_le_one_left (by positivity) h10
      have h12 : 0 ≤ η*((j:ℝ)-i) * (2*H^2 - 3*H + 2) := by
        have : 0 ≤ 2*H^2 - 3*H + 2 := by nlinarith [sq_nonneg (4*H - 3)]
        positivity
      linarith
    · have hw' : q + R ≤ k ∨ k + R < q := by omega
      have e1 : x q = 0 := by
        simp only [x]; rw [hx q (hw'.imp_right le_of_lt), sub_self]
      have e2 : f q = 0 := by simp only [f]; rw [hf q hw', sub_self]
      simp only [y, e1, e2]
      linarith
  rw [knotSum_add, knotSum_add, knotSum_mul, knotSum_mul] at h2
  have h3 := opt_le_binSum c (taxCost η g) M
  unfold near
  linarith

/-- **Lemma 6.** A taxed knot k of g with neighbours i and j. -/
theorem compare_knot (hη : 0 < η) (hR : R ≤ k)
    (hx : ∀ q, (q + R ≤ k ∨ k + R ≤ q ∨ q = k) → psum Z q = psum g q)
    (hf : ∀ q, (q + R ≤ k ∨ k + R < q) → flag Z q = flag g q)
    (hd : ∀ q, |psum g q - psum Z q| ≤ H) (h1 : flag g k = 1) (h0 : flag Z k = 0)
    {i j : ℕ} (hi : i + R ≤ k) (hj : k + R < j) (hjM : j ≤ M)
    (hb : ∀ f f' : ℕ → ℕ → ℝ, (∀ a b, a < b → b ≤ M → (b ≤ i ∨ j ≤ a) → f a b = f' a b) →
      binSum (taxCost η g) f M - binSum (taxCost η g) f' M =
        (f i k - f' i k) + (f k j - f' k j)) :
    (j:ℝ) - i ≤ (3 + 6*H^2) * near η k R M Z := by
  have h2 := compare_up hη hR (hj.trans_le hjM)
    (fun q hq => hx q (hq.imp_right Or.inl)) hf hd
  have h3 := opt_le_binSum (taxCost η g) (taxCost η Z) M
  have h4 := hb (taxCost η Z) (taxCost η g) fun a b hab _ h => by
    have ha : a + R ≤ k ∨ k + R < a := by omega
    have hb' : b + R ≤ k ∨ k + R < b := by omega
    unfold taxCost baseCost
    rw [hx a (by omega), hx b (by omega), hf a ha, hf b hb']
  have e1 : taxCost η Z i k - taxCost η g i k = -(η * ((k:ℝ) - i)) := by
    unfold taxCost baseCost
    rw [hx i (by omega), hx k (by omega), hf i (by omega), h1, h0]; ring
  have e2 : taxCost η Z k j - taxCost η g k j = -(η * ((j:ℝ) - k)) := by
    unfold taxCost baseCost
    rw [hx j (by omega), hx k (by omega), hf j (by omega), h1, h0]; ring
  rw [e1, e2, binSum_self] at h4
  refine le_of_mul_le_mul_left ?_ hη
  linarith

end OracleCount.MeshExcess
