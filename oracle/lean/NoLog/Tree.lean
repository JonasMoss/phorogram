import NoLog.Potential

/-! # The sum over the tree

`vsup N φ` is the largest sum of φ over pairwise disjoint intervals among the words with fewer than N letters. The theorem
`tree_sum` bounds the sum of all |I| v_I by a constant and `vsup` of |I| G_I^p. In the induction, g is the largest
roughness G met so far, up to a factor 2. If G jumps above 2g, the part with `vsup` pays for the new potential. -/

noncomputable section
namespace NoLog
open SampleTree

/-- The largest sum over disjoint intervals of the first N levels. -/
def vsup : ℕ → (Node → ℝ) → ℝ
  | 0, _ => 0
  | N + 1, φ => max (φ []) (vsup N (fun I => φ (false :: I)) + vsup N (fun I => φ (true :: I)))

lemma vsup_nonneg (N : ℕ) {φ : Node → ℝ} (h : ∀ I, 0 ≤ φ I) : 0 ≤ vsup N φ := by
  cases N with
  | zero => exact le_rfl
  | succ N => exact le_max_of_le_left (h _)

lemma vsup_mul (N : ℕ) {c : ℝ} (hc : 0 ≤ c) (φ : Node → ℝ) : vsup N (fun I => c * φ I) = c * vsup N φ := by
  induction N generalizing φ with
  | zero => simp [vsup]
  | succ N ih => rw [vsup, vsup, ih fun I => φ (false :: I), ih fun I => φ (true :: I), ← mul_add, mul_max_of_nonneg _ _ hc]

/-- Two intervals of which none contains the other. -/
def Apart (I J : Node) : Prop := ¬ I <+: J ∧ ¬ J <+: I

/-- The largest sum is taken at some family. -/
lemma vsup_eq (N : ℕ) (φ : Node → ℝ) :
    ∃ S : Finset Node, (S : Set Node).Pairwise Apart ∧ vsup N φ = ∑ I ∈ S, φ I := by
  induction N generalizing φ with
  | zero => exact ⟨∅, by simp, by simp [vsup]⟩
  | succ N ih =>
    obtain ⟨S, h1, h2⟩ := ih fun I => φ (false :: I)
    obtain ⟨T, h3, h4⟩ := ih fun I => φ (true :: I)
    rw [vsup]
    rcases max_choice (φ []) (vsup N (fun I => φ (false :: I)) + vsup N (fun I => φ (true :: I))) with h | h
    · exact ⟨{[]}, by simp, by simpa using h⟩
    · refine ⟨S.image (false :: ·) ∪ T.image (true :: ·), ?_, ?_⟩
      · intro I hI J hJ hne
        simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe] at hI hJ
        rcases hI with ⟨I, hI, rfl⟩ | ⟨I, hI, rfl⟩ <;> rcases hJ with ⟨J, hJ, rfl⟩ | ⟨J, hJ, rfl⟩
        · simpa [Apart, List.cons_prefix_cons] using h1 hI hJ fun e => hne (by rw [e])
        · simp [Apart, List.cons_prefix_cons]
        · simp [Apart, List.cons_prefix_cons]
        · simpa [Apart, List.cons_prefix_cons] using h3 hI hJ fun e => hne (by rw [e])
      · rw [h, h2, h4, Finset.sum_union, Finset.sum_image (by simp), Finset.sum_image (by simp)]
        rw [Finset.disjoint_left]; simp

/-- What the tree lemma needs to know. R, y, u, G and v belong to the intervals. -/
structure Flow (q K : ℝ) (R y u G v : Node → ℝ) : Prop where
  R0 : ∀ I, 0 ≤ R I
  y0 : ∀ I, 0 ≤ y I
  G0 : ∀ I, 0 ≤ G I
  u1 : ∀ I, -1 ≤ u I
  u2 : ∀ I, u I ≤ 1
  Rl : ∀ I, R (I ++ [false]) = 2 * (1 + u I) * R I
  Rr : ∀ I, R (I ++ [true]) = 2 * (1 - u I) * R I
  yl : ∀ I, y (I ++ [false]) = (1 + u I) * y I / 2
  yr : ∀ I, y (I ++ [true]) = (1 - u I) * y I / 2
  rough : ∀ I, ∀ g ≥ 1, G I ≤ 2 * g → 1/4 ≤ |u I| → y I * (R I / g^(2/3:ℝ))^3 ≤ 64
  low : ∀ I, ∀ g ≥ 1, G I ≤ 2 * g → R I / g^(2/3:ℝ) ≤ 1 → v I ≤ K * g^q * (R I / g^(2/3:ℝ))
  high : ∀ I, ∀ g ≥ 1, G I ≤ 2 * g → 1 ≤ R I / g^(2/3:ℝ) → v I ≤ K * g^q * (1 / (R I / g^(2/3:ℝ))^2)
  few : ∀ I, ∀ g ≥ 1, G I ≤ 2 * g → v I ≤ K * g^q * y I^(2/3:ℝ)

variable {p q K : ℝ} {R y u G v : Node → ℝ}

lemma Flow.tail (h : Flow q K R y u G v) (c : Bool) : Flow q K (fun I => R (c :: I)) (fun I => y (c :: I))
    (fun I => u (c :: I)) (fun I => G (c :: I)) (fun I => v (c :: I)) :=
  ⟨fun _ => h.R0 _, fun _ => h.y0 _, fun _ => h.G0 _, fun _ => h.u1 _, fun _ => h.u2 _, fun I => h.Rl (c :: I),
    fun I => h.Rr (c :: I), fun I => h.yl (c :: I), fun I => h.yr (c :: I), fun _ => h.rough _, fun _ => h.low _,
    fun _ => h.high _, fun _ => h.few _⟩

/-- **The sum over the tree.** -/
theorem tree_sum (hqp : q < p) (hK : 0 < K) (N : ℕ) (h : Flow q K R y u G v) {g : ℝ} (hg : 1 ≤ g) :
    ∑ I ∈ words N, (1/2:ℝ)^I.length * v I ≤ 960 * K * g^q * psi (R [] / g^(2/3:ℝ)) (y []) +
      960 * K / (2^(p-q) - 1) * g^(-(p-q)) * vsup N fun I => (1/2:ℝ)^I.length * G I^p := by
  have hL : 0 < (2:ℝ)^(p-q) - 1 := sub_pos.2 (Real.one_lt_rpow one_lt_two (sub_pos.2 hqp))
  set L := 960 * K / ((2:ℝ)^(p-q) - 1) with hLdef
  have hL0 : 0 < L := by positivity
  induction N generalizing R y u G v g with
  | zero =>
    have := psi_nonneg (div_nonneg (h.R0 []) (by positivity : 0 ≤ g^(2/3:ℝ))) (h.y0 [])
    simp only [words, Finset.sum_empty, vsup, mul_zero, add_zero]; positivity
  | succ N ih =>
    set φ : Node → ℝ := fun I => (1/2:ℝ)^I.length * G I^p with hφ
    have hφ0 : ∀ I, 0 ≤ φ I := fun I => mul_nonneg (by positivity) (Real.rpow_nonneg (h.G0 I) _)
    have hV := vsup_nonneg (N+1) hφ0
    -- no jump
    have key : ∀ g : ℝ, 1 ≤ g → G [] ≤ 2 * g → ∑ I ∈ words (N+1), (1/2:ℝ)^I.length * v I ≤
        960 * K * g^q * psi (R [] / g^(2/3:ℝ)) (y []) + L * g^(-(p-q)) * vsup (N+1) φ := fun g hg hG => by
      have g0 : 0 < g := by linarith
      have hgq : 0 < K * g^q := by positivity
      have a0 := ih (h.tail false) hg
      have a1 := ih (h.tail true) hg
      have e : ∀ c, vsup N (fun I => φ (c :: I)) = 1/2 * vsup N fun I => (1/2:ℝ)^I.length * G (c :: I)^p := fun c => by
        rw [← vsup_mul N (by norm_num)]; congr 1; funext I; simp only [hφ, List.length_cons, pow_succ]; ring
      have a2 : vsup N (fun I => φ (false :: I)) + vsup N (fun I => φ (true :: I)) ≤ vsup (N+1) φ := le_max_right _ _
      rw [e, e] at a2
      have a3 := psi_step (v := v [] / (K * g^q)) (div_nonneg (h.R0 []) (by positivity : 0 ≤ g^(2/3:ℝ))) (h.y0 [])
        (h.u1 []) (h.u2 []) (h.rough [] g hg hG)
        (fun hr => by rw [div_le_iff₀' hgq]; exact h.low [] g hg hG hr)
        (fun hr => by rw [div_le_iff₀' hgq]; exact h.high [] g hg hG hr)
        (by rw [div_le_iff₀' hgq]; exact h.few [] g hg hG)
      rw [div_le_iff₀' hgq] at a3
      have b1 := h.Rl []; have b2 := h.Rr []; have b3 := h.yl []; have b4 := h.yr []
      simp only [List.nil_append] at b1 b2 b3 b4
      rw [b1, b3, mul_div_assoc] at a0
      rw [b2, b4, mul_div_assoc] at a1
      have a4 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ L * g^(-(p-q)))
      rw [sum_words]
      simp only [List.length_nil, pow_zero, one_mul, List.length_cons, pow_succ, mul_assoc, mul_left_comm _ (1/2:ℝ),
        ← Finset.mul_sum] at *
      linarith
    rcases le_or_gt (G []) (2 * g) with hG | hG
    · exact key g hg hG
    -- a jump
    have g0 : 0 < g := by linarith
    have G1 : 1 ≤ G [] := by linarith
    have G0 : 0 < G [] := by linarith
    refine (key (G []) G1 (by linarith)).trans ?_
    have c1 : psi (R [] / (G [])^(2/3:ℝ)) (y []) ≤ 1 := psi_le_one (div_nonneg (h.R0 []) (by positivity))
    have c2 : (G [])^p ≤ vsup (N+1) φ := by
      refine le_trans (le_of_eq ?_) (le_max_left _ _); simp [hφ]
    have c3 : (G [])^q ≤ (G [])^(-(p-q)) * vsup (N+1) φ := by
      calc (G [])^q = (G [])^(-(p-q)) * (G [])^p := by rw [← Real.rpow_add G0]; congr 1; ring
        _ ≤ _ := by gcongr
    have c4 : (2:ℝ)^(p-q) * (G [])^(-(p-q)) ≤ g^(-(p-q)) := by
      have : (G [])^(-(p-q)) ≤ (2*g)^(-(p-q)) := Real.rpow_le_rpow_of_nonpos (by positivity) hG.le (by linarith)
      rw [Real.mul_rpow zero_le_two g0.le, Real.rpow_neg zero_le_two] at this
      have h2 : (0:ℝ) < 2^(p-q) := by positivity
      calc _ ≤ (2:ℝ)^(p-q) * ((2^(p-q))⁻¹ * g^(-(p-q))) := by gcongr
        _ = _ := by field_simp
    have c5 : 0 ≤ psi (R [] / g^(2/3:ℝ)) (y []) := psi_nonneg (div_nonneg (h.R0 []) (by positivity)) (h.y0 [])
    have c6 : 960 * K = L * ((2:ℝ)^(p-q) - 1) := by rw [hLdef]; field_simp
    calc _ ≤ 960 * K * (G [])^q * 1 + L * (G [])^(-(p-q)) * vsup (N+1) φ := by gcongr
      _ ≤ 960 * K * ((G [])^(-(p-q)) * vsup (N+1) φ) + L * (G [])^(-(p-q)) * vsup (N+1) φ := by rw [mul_one]; gcongr
      _ = L * ((2:ℝ)^(p-q) * (G [])^(-(p-q))) * vsup (N+1) φ := by rw [c6]; ring
      _ ≤ L * g^(-(p-q)) * vsup (N+1) φ := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

end NoLog
