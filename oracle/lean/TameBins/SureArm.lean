module

public import TameBins.SureNear
import Mathlib.Tactic

/-!
# The family of blocks of an arm

`arm_fam`: the shells `j < N` of an arm have `λ ≥ Λ`, and the sum of `λ^(2/3)` is at most `K T`. Then all
shells but the last few are a family of blocks with small sums: the shells with `λ ≥ n^(1/10)` are near,
the others are far.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open Edge (Slow lam mass Kind)
open Edge.Dense (off)

variable {J : ℤ} {k : Kind} {p q r n N : ℕ} {f : ℝ → ℝ} {D : Set ℝ} {z σ : ℝ}

theorem shells_union (hσ : σ = 1 ∨ σ = -1) (h1 : p ≤ q) (h2 : q ≤ r) :
    Shells z σ J k p q ∪ Shells z σ J k q r = Shells z σ J k p r := by
  have le {i j : ℕ} (h : i ≤ j) : spanL J k i j ≤ spanR J k i j := by
    cases k <;> exact two_le (by omega)
  have m1 : (2 : ℝ) ^ (J + p) ≤ 2 ^ (J + q) := two_le (by omega)
  have m2 : (2 : ℝ) ^ (J + q) ≤ 2 ^ (J + r) := two_le (by omega)
  have m3 : (2 : ℝ) ^ (J - q) ≤ 2 ^ (J - p) := two_le (by omega)
  have m4 : (2 : ℝ) ^ (J - r) ≤ 2 ^ (J - q) := two_le (by omega)
  rcases hσ with rfl | rfl
  · simp only [Shells, Img, lft_one (le h1), lft_one (le h2), lft_one (le (h1.trans h2)),
      rgt_one (le h1), rgt_one (le h2), rgt_one (le (h1.trans h2))]
    cases k <;> simp only [spanL, spanR]
    · rw [union_comm]; exact Ico_union_Ico_eq_Ico (by linarith) (by linarith)
    · exact Ico_union_Ico_eq_Ico (by linarith) (by linarith)
  · simp only [Shells, Img, lft_neg (le h1), lft_neg (le h2), lft_neg (le (h1.trans h2)),
      rgt_neg (le h1), rgt_neg (le h2), rgt_neg (le (h1.trans h2))]
    cases k <;> simp only [spanL, spanR]
    · exact Ico_union_Ico_eq_Ico (by linarith) (by linarith)
    · rw [union_comm]; exact Ico_union_Ico_eq_Ico (by linarith) (by linarith)

theorem shells_empty (hσ : σ = 1 ∨ σ = -1) : Shells z σ J k p p = ∅ := by
  have e : spanL J k p p = spanR J k p p := by cases k <;> rfl
  rcases hσ with rfl | rfl
  · rw [Shells, Img, e, lft_one le_rfl, rgt_one le_rfl, Ico_self]
  · rw [Shells, Img, e, lft_neg le_rfl, rgt_neg le_rfl, Ico_self]

/-- Blocks of `m` shells together. -/
theorem shells_iUnion (hσ : σ = 1 ∨ σ = -1) (m w : ℕ) :
    (⋃ b ∈ Finset.range w, Shells z σ J k (p + b * m) (p + b * m + m)) =
      Shells z σ J k p (p + w * m) := by
  induction w with
  | zero => simp [shells_empty hσ]
  | succ w ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert, ih, union_comm,
      shells_union hσ (by omega) (by omega)]
    congr 1; ring

theorem Fam.weaken {M M' : ℕ → ℝ} {A A' : Set (Fin n → ℝ)} {U : Set ℝ} {c q p β : ℝ}
    (h : Fam f D n M A U c q p β) (hM : ∀ k, M k ≤ M' k) (hM' : ∀ k, 0 ≤ M' k) (hA : A' ⊆ A) :
    Fam f D n M' A' U c q p β := by
  obtain ⟨I, s, s', Z, Y, B, k1, k2, k3, k4⟩ := h
  exact ⟨I, s, s', Z, Y, B, k1, k2, fun i hi =>
    ⟨⟨(k3 i hi).link.lt, (k3 i hi).link.sub, (k3 i hi).link.cont,
      (k3 i hi).link.loc.mono hM hM' le_rfl le_rfl le_rfl, (k3 i hi).link.dom⟩,
      (k3 i hi).loc.mono hM hM' le_rfl le_rfl le_rfl,
      (k3 i hi).swap.mono fun X h h' => h (hA h')⟩, k4⟩

/-- The parameters: `n^(1/100)` parts of a near shell, `n^(3/10)` shells in a far block and runs of
`n^(1/10)` shells. -/
structure Params (n : ℕ) (ε K l : ℝ) (q m R : ℕ) : Prop where
  l_one : 1 ≤ l
  q_pos : 0 < q
  R_pos : 0 < R
  runs : 2 * R ≤ m
  small : 8 * (n : ℝ) ^ (-(7 / 8 * (1 / 100)) : ℝ) ≤ 1
  part : 25 * (q * (n : ℝ) ^ (1 / 100 : ℝ)) ^ 3 ≤ l
  sums : ∀ (T : ℝ) (N₁ w : ℕ), 0 < T → T ≤ K * n → (n : ℝ) ^ (2 / 3 : ℝ) ≤ K * T →
    (N₁ : ℝ) * l ^ (2 / 3 : ℝ) ≤ K * T → (w : ℝ) * m ≤ K * T →
      (N₁ : ℝ) * q + w ≤ ε * T ∧
      9 * (K * T) ^ 2 / q + w * (m * l) ^ 2 ≤ ε * (n : ℝ) ^ (-(1 / 200) : ℝ) * T ^ 2 ∧
      24 * (n : ℝ) ^ (-(7 / 8 * (1 / 100)) : ℝ) * (K * T) + w * (2 * (R * l)) ≤ ε * T ∧
      (N₁ : ℝ) * (q * (n : ℝ) ^ (-4 : ℝ)) + 0 ≤ 1 / (n : ℝ) ^ 2 ∧ m * l ≤ ε * T

theorem params {ε K : ℝ} (hε : 0 < ε) (hK : 0 < K) : ∀ᶠ n : ℕ in atTop,
    Params n ε K ((n : ℝ) ^ (1 / 10 : ℝ)) ⌈(n : ℝ) ^ (1 / 100 : ℝ)⌉₊ ⌈(n : ℝ) ^ (3 / 10 : ℝ)⌉₊
      (runLen (1 / 10) n) := by
  set ε' := min (ε / 2) (1 / K) with hε'
  have hε'0 : 0 < ε' := by positivity
  have ev {P : ℝ → Prop} (h : ∀ᶠ x in atTop, P x) : ∀ᶠ n : ℕ in atTop, P n :=
    tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [ev (rpow_dom (show (6 / 100 : ℝ) < 1 / 10 by norm_num) 200 one_pos),
    pow_small (show (0 : ℝ) < 7 / 8 * (1 / 100) by norm_num) (show 0 < min (1 / 8) (ε / (48 * K)) by positivity),
    ev (rpow_dom (show (1 / 10 : ℝ) < 3 / 10 by norm_num) 4 one_pos),
    ev (rpow_dom (show (1 / 100 : ℝ) < 1 / 15 by norm_num) (2 * K) hε'0),
    pow_small (show (0 : ℝ) < 1 / 200 by norm_num) (show 0 < ε / (18 * K ^ 2) by positivity),
    pow_small (show (0 : ℝ) < 3 / 10 by norm_num) (show 0 < ε / (2 * K) by positivity),
    ev (rpow_dom (show (101 / 200 : ℝ) < 2 / 3 by norm_num) (4 * K ^ 2) hε),
    pow_small (show (0 : ℝ) < 1 / 10 by norm_num) (show 0 < ε / (8 * K) by positivity),
    ev (rpow_dom (show (2 / 5 : ℝ) < 2 / 3 by norm_num) (2 * K) hε),
    eventually_ge_atTop 1] with n e1 e2 e3 e5 e6 e7 e8 e9 e10 hn
  have hn0 : 0 < n := hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have pw (a b : ℝ) : (n : ℝ) ^ a * (n : ℝ) ^ b = (n : ℝ) ^ (a + b) := (Real.rpow_add hn' a b).symm
  have pp (a : ℝ) : 0 < (n : ℝ) ^ a := Real.rpow_pos_of_pos hn' a
  have ceil {a : ℝ} (ha : 0 ≤ a) : (⌈(n : ℝ) ^ a⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ a := by
    have h1 := Nat.ceil_lt_add_one (pp a).le
    have h2 := Real.one_le_rpow hn1 ha
    linarith
  have hl1 : 1 ≤ (n : ℝ) ^ (1 / 10 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hq0 : 0 < ⌈(n : ℝ) ^ (1 / 100 : ℝ)⌉₊ := Nat.ceil_pos.2 (pp _)
  have hq1 : (n : ℝ) ^ (1 / 100 : ℝ) ≤ ⌈(n : ℝ) ^ (1 / 100 : ℝ)⌉₊ := Nat.le_ceil _
  have hq2 : (⌈(n : ℝ) ^ (1 / 100 : ℝ)⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 100 : ℝ) := ceil (by norm_num)
  have hm1 : (n : ℝ) ^ (3 / 10 : ℝ) ≤ ⌈(n : ℝ) ^ (3 / 10 : ℝ)⌉₊ := Nat.le_ceil _
  have hm2 : (⌈(n : ℝ) ^ (3 / 10 : ℝ)⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 10 : ℝ) := ceil (by norm_num)
  have hR0 : 0 < runLen (1 / 10) n := Nat.ceil_pos.2 (pp _)
  have hR2 : (runLen (1 / 10) n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 10 : ℝ) := ceil (by norm_num)
  generalize ⌈(n : ℝ) ^ (1 / 100 : ℝ)⌉₊ = q at *
  generalize ⌈(n : ℝ) ^ (3 / 10 : ℝ)⌉₊ = m at *
  generalize runLen (1 / 10) n = R at *
  have hRm : 2 * R ≤ m := by
    have : (2 : ℝ) * R ≤ m := by linarith
    exact_mod_cast this
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  refine ⟨hl1, hq0, hR0, hRm, by linarith [e2.trans (min_le_left _ _)], ?_,
    fun T N₁ w hT hTn hTK h1 hw' => ?_⟩
  · calc 25 * (q * (n : ℝ) ^ (1 / 100 : ℝ)) ^ 3
        ≤ 25 * (2 * (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ)) ^ 3 := by gcongr
      _ = 200 * (n : ℝ) ^ (6 / 100 : ℝ) := by
        rw [mul_assoc, pw, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 100 + 1 / 100 : ℝ)),
          ← Real.rpow_mul hn'.le]
        norm_num; ring
      _ ≤ _ := by rw [one_mul] at e1; exact e1
  rw [← Real.rpow_mul hn'.le, show (1 / 10 * (2 / 3) : ℝ) = 1 / 15 by norm_num] at h1
  have nearc : (N₁ : ℝ) * q ≤ ε' * T := by
    refine le_of_mul_le_mul_right ?_ (pp (1 / 15))
    calc (N₁ : ℝ) * q * (n : ℝ) ^ (1 / 15 : ℝ) = N₁ * (n : ℝ) ^ (1 / 15 : ℝ) * q := by ring
      _ ≤ K * T * (2 * (n : ℝ) ^ (1 / 100 : ℝ)) := by gcongr
      _ = 2 * K * (n : ℝ) ^ (1 / 100 : ℝ) * T := by ring
      _ ≤ ε' * (n : ℝ) ^ (1 / 15 : ℝ) * T := by gcongr
      _ = _ := by ring
  have hwK : (w : ℝ) ≤ K * T * (n : ℝ) ^ (-(3 / 10) : ℝ) := by
    rw [Real.rpow_neg hn'.le, ← div_eq_mul_inv, le_div_iff₀ (pp _)]
    exact (mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg w)).trans hw'
  set l := (n : ℝ) ^ (1 / 10 : ℝ) with hl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc (N₁ : ℝ) * q + w ≤ ε / 2 * T + ε / 2 * T := by
          refine add_le_add (nearc.trans (by gcongr; exact min_le_left _ _)) (hwK.trans ?_)
          rw [le_div_iff₀ (by positivity)] at e7
          nlinarith
      _ = ε * T := by ring
  · have h1 : 9 * (K * T) ^ 2 / q ≤ ε / 2 * (n : ℝ) ^ (-(1 / 200) : ℝ) * T ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at e6
      have h2 : (n : ℝ) ^ (-(1 / 200) : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) * (n : ℝ) ^ (-(1 / 200) : ℝ) = 1 := by
        rw [pw, pw]; norm_num
      have h3 : 18 * K ^ 2 ≤ ε * ((n : ℝ) ^ (-(1 / 200) : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ)) := by
        have h4 := mul_le_mul_of_nonneg_left e6
          (mul_pos (pp (-(1 / 200))) (pp (1 / 100))).le
        calc 18 * K ^ 2 = ((n : ℝ) ^ (-(1 / 200) : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) *
              (n : ℝ) ^ (-(1 / 200) : ℝ)) * (18 * K ^ 2) := by rw [h2, one_mul]
          _ ≤ _ := by linarith
      calc 9 * (K * T) ^ 2 = 18 * K ^ 2 * (T ^ 2 / 2) := by ring
        _ ≤ ε * ((n : ℝ) ^ (-(1 / 200) : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ)) * (T ^ 2 / 2) := by gcongr
        _ = ε / 2 * (n : ℝ) ^ (-(1 / 200) : ℝ) * T ^ 2 * (n : ℝ) ^ (1 / 100 : ℝ) := by ring
        _ ≤ _ := by gcongr
    have h2 : (w : ℝ) * (m * l) ^ 2 ≤ ε / 2 * (n : ℝ) ^ (-(1 / 200) : ℝ) * T ^ 2 := by
      have h3 : (n : ℝ) ^ (3 / 10 : ℝ) * l ^ 2 = (n : ℝ) ^ (101 / 200 : ℝ) * (n : ℝ) ^ (-(1 / 200) : ℝ) := by
        rw [sq, pw, pw, pw]; norm_num
      have h4 : 4 * K * (n : ℝ) ^ (101 / 200 : ℝ) ≤ ε * T := by
        refine le_of_mul_le_mul_left ?_ hK
        calc K * (4 * K * (n : ℝ) ^ (101 / 200 : ℝ)) = 4 * K ^ 2 * (n : ℝ) ^ (101 / 200 : ℝ) := by ring
          _ ≤ ε * (n : ℝ) ^ (2 / 3 : ℝ) := e8
          _ ≤ ε * (K * T) := by gcongr
          _ = _ := by ring
      calc (w : ℝ) * (m * l) ^ 2 = w * m * (m * l ^ 2) := by ring
        _ ≤ K * T * (2 * (n : ℝ) ^ (3 / 10 : ℝ) * l ^ 2) := by gcongr
        _ = 4 * K * (n : ℝ) ^ (101 / 200 : ℝ) * (n : ℝ) ^ (-(1 / 200) : ℝ) * T / 2 := by
          linear_combination 2 * K * T * h3
        _ ≤ ε * T * (n : ℝ) ^ (-(1 / 200) : ℝ) * T / 2 := by
          have := pp (-(1 / 200)); gcongr
        _ = _ := by ring
    linarith
  · have h1 : 24 * (n : ℝ) ^ (-(7 / 8 * (1 / 100)) : ℝ) * (K * T) ≤ ε / 2 * T := by
      have h2 := e2.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h2
      nlinarith
    have h2 : (w : ℝ) * (2 * (R * l)) ≤ ε / 2 * T := by
      have h3 : (n : ℝ) ^ (-(3 / 10) : ℝ) * (l * l) = (n : ℝ) ^ (-(1 / 10) : ℝ) := by
        rw [pw, pw]; norm_num
      rw [le_div_iff₀ (by positivity)] at e9
      calc (w : ℝ) * (2 * (R * l)) ≤ K * T * (n : ℝ) ^ (-(3 / 10) : ℝ) * (2 * (2 * l * l)) := by
            have := pp (-(3 / 10)); gcongr
        _ = 4 * K * T * (n : ℝ) ^ (-(1 / 10) : ℝ) := by linear_combination 4 * K * T * h3
        _ ≤ _ := by nlinarith
    linarith
  · have h1 : (N₁ : ℝ) * q ≤ n := by
      refine nearc.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) hT.le).trans ?_)
      rw [one_div_mul_eq_div, div_le_iff₀ hK]; linarith
    calc (N₁ : ℝ) * (q * (n : ℝ) ^ (-4 : ℝ)) + 0 = N₁ * q * (n : ℝ) ^ (-4 : ℝ) := by ring
      _ ≤ (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-4 : ℝ) := by rw [Real.rpow_one]; have := pp (-4); gcongr
      _ ≤ (n : ℝ) ^ (-2 : ℝ) := by
        rw [pw]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = _ := by rw [Real.rpow_neg hn'.le, one_div]; norm_num
  · have h2 : (n : ℝ) ^ (3 / 10 : ℝ) * l = (n : ℝ) ^ (2 / 5 : ℝ) := by rw [pw]; norm_num
    refine le_of_mul_le_mul_left ?_ hK
    calc K * (m * l) ≤ K * (2 * (n : ℝ) ^ (3 / 10 : ℝ) * l) := by gcongr
      _ = 2 * K * (n : ℝ) ^ (2 / 5 : ℝ) := by linear_combination 2 * K * h2
      _ ≤ ε * (n : ℝ) ^ (2 / 3 : ℝ) := e10
      _ ≤ ε * (K * T) := by gcongr
      _ = _ := by ring

/-- **The family of an arm.** -/
theorem arm_fam : ∃ (Λ B : ℝ) (M : ℕ → ℝ), 2 ≤ Λ ∧ 0 < B ∧ (∀ i, 0 ≤ M i) ∧ ∀ (k : Kind) (J : ℤ)
    (f : ℝ → ℝ) (D : Set ℝ) (z σ : ℝ), σ = 1 ∨ σ = -1 → Density f → IsDomain f D →
    Slow (vf f z σ) (k.arm J) → k.arm J ⊆ vD D z σ → (law (vf f z σ)).real (k.arm J) ≤ 1 / 2 →
    (∀ (n i j : ℕ), i ≤ j → lam (vf f z σ) n (place J k j) ≤ lam (vf f z σ) n (place J k i)) →
    ∀ ε K : ℝ, 0 < ε → 0 < K → ∀ᶠ n : ℕ in atTop, ∀ (N : ℕ) (T : ℝ), 1 ≤ N → N ≤ K * T → N ≤ n → 0 < T →
      T ≤ K * n → (n : ℝ) ^ (2 / 3 : ℝ) ≤ K * T → (∀ j < N, Λ ≤ lam (vf f z σ) n (place J k j)) →
      (k = .pole → 4 * (B * Real.log n) ^ 2 < mass (vf f z σ) n (place J .pole (N - 1))) →
      ∑ j ∈ Finset.range N, lam (vf f z σ) n (place J k j) ^ (2 / 3 : ℝ) ≤ K * T →
      ∃ (G : Set (Fin n → ℝ)) (N₂ : ℕ), (samples f n).real Gᶜ ≤ 3 / (n : ℝ) ^ 2 ∧ N₂ ≤ N ∧
        Fam f D n M G (Shells z σ J k 0 N₂) (ε * T) (ε * (n : ℝ) ^ (-(1 / 200) : ℝ) * T ^ 2) (ε * T)
          (1 / (n : ℝ) ^ 2) ∧ n * (law f).real (Shells z σ J k N₂ N) ≤ ε * T := by
  obtain ⟨Λ, B, hΛ, hB, HG⟩ := far_good
  obtain ⟨M, hM, HL⟩ := blk_link
  have hcM (i : ℕ) : 0 ≤ cutMom i := by unfold cutMom; positivity
  refine ⟨Λ, B, fun i => M i + cutMom i, hΛ, hB, fun i => add_nonneg (hM i) (hcM i),
    fun k J f D z σ hσ hf hD hs hID hI hanti ε K hε hK => ?_⟩
  have hg := view_density (z := z) hσ hf
  have hT0 := place_mem J k 0
  have hφ := hs.pos _ hT0.1 hT0.2
  have P0 := mul_pos hT0.2 hφ
  filter_upwards [HG k J (vf f z σ) (vD D z σ) (1 / 10) hg (view_domain hσ hD) hs hID hI (by norm_num),
    HL f D hf hD (1 / 100) (by norm_num), params hε hK, tendsto_natCast_atTop_atTop.eventually
      (rpow_dom (show (1 / 10 : ℝ) < 1 by norm_num) 1 P0), eventually_ge_atTop 1]
    with n HG HL HP e4 hn N T hN hNK hNn hT hTn hTK hΛN hpole hsum
  have hn0 : 0 < n := hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨G₀, g1, g2⟩ := HG N hN hNn hΛN hpole
  generalize ⌈(n : ℝ) ^ (1 / 100 : ℝ)⌉₊ = q at *
  generalize ⌈(n : ℝ) ^ (3 / 10 : ℝ)⌉₊ = m at *
  generalize runLen (1 / 10) n = R at *
  have hL0 : (n : ℝ) ^ (1 / 10 : ℝ) ≤ lam (vf f z σ) n (place J k 0) := by
    rw [lam]; rw [Real.rpow_one] at e4; linarith
  generalize (n : ℝ) ^ (1 / 10 : ℝ) = l at *
  have hm0 : 0 < m := by have := HP.R_pos; have := HP.runs; omega
  -- the near shells
  classical
  obtain ⟨N₁, n0, n1, n2, n3⟩ : ∃ N₁, 1 ≤ N₁ ∧ N₁ ≤ N ∧
      (∀ j < N₁, l ≤ lam (vf f z σ) n (place J k j)) ∧
      ∀ j, N₁ ≤ j → j < N → lam (vf f z σ) n (place J k j) ≤ l := by
    by_cases h : ∃ j, j < N ∧ lam (vf f z σ) n (place J k j) < l
    · refine ⟨Nat.find h, Nat.one_le_iff_ne_zero.2 fun h0 => ?_, (Nat.find_spec h).1.le,
        fun j hj => ?_, fun j hj _ => (hanti n _ _ hj).trans (Nat.find_spec h).2.le⟩
      · have := (Nat.find_spec h).2
        rw [h0] at this; linarith
      · have := Nat.find_min h hj
        push Not at this
        exact this (hj.trans (Nat.find_spec h).1)
    · push Not at h
      exact ⟨N, hN, le_rfl, h, fun j h1 h2 => absurd h1 (by omega)⟩
  obtain ⟨w, hwm, hwm'⟩ : ∃ w, N₁ + w * m ≤ N ∧ N - (N₁ + w * m) ≤ m := by
    have h1 := Nat.div_mul_le_self (N - N₁) m
    have h2 := Nat.lt_div_mul_add (a := N - N₁) hm0
    exact ⟨(N - N₁) / m, by omega, by omega⟩
  have hLn (j) (hj : j ∈ Finset.range N) : 0 ≤ lam (vf f z σ) n (place J k j) ^ (2 / 3 : ℝ) :=
    Real.rpow_nonneg (by linarith [hΛN j (Finset.mem_range.1 hj)]) _
  have hsum₁ : ∑ j ∈ Finset.range N₁, lam (vf f z σ) n (place J k j) ^ (2 / 3 : ℝ) ≤ K * T :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 n1)
      fun j hj _ => hLn j hj).trans hsum
  have hl0 : 0 ≤ l := by linarith [HP.l_one]
  have h1 : (N₁ : ℝ) * l ^ (2 / 3 : ℝ) ≤ K * T := by
    refine le_trans ?_ hsum₁
    rw [← nsmul_eq_mul, ← Finset.card_range N₁, ← Finset.sum_const, Finset.card_range]
    exact Finset.sum_le_sum fun j hj => Real.rpow_le_rpow hl0 (n2 j (Finset.mem_range.1 hj))
      (by norm_num)
  have h2 : (w : ℝ) * m ≤ K * T := by
    refine le_trans ?_ hNK
    exact_mod_cast (show w * m ≤ N by omega)
  obtain ⟨s1, s2, s3, s4, s5⟩ := HP.sums T N₁ w hT hTn hTK h1 h2
  have near := near_all (A := {X | vX X z σ ∈ G₀}) (M := M) (q := q) hσ hf hn0 hs hI HL HP.q_pos
    (by norm_num) HP.small (N := N₁) (fun j hj => HP.part.trans (n2 j hj)) hsum₁
  have far := far_all (A := {X | vX X z σ ∈ G₀}) (m := m) (R := R) (w := w) (p := N₁) (l := l) hσ hf hn0
    hs hID HP.R_pos HP.runs HP.l_one (fun j h1 h2 => n3 j h1 (by omega)) fun X hX i h1 h2 =>
      g2 _ hX i (by omega) (by omega)
  have hU1 : (⋃ j ∈ Finset.range N₁, Shells z σ J k j (j + 1)) = Shells z σ J k 0 N₁ := by
    have := shells_iUnion (J := J) (k := k) (z := z) (p := 0) hσ 1 N₁
    simpa using this
  rw [hU1] at near
  rw [shells_iUnion hσ] at far
  have hd : Disjoint (Shells z σ J k 0 N₁) (Shells z σ J k N₁ (N₁ + w * m)) := by
    rcases (Nat.le_add_right N₁ (w * m)).eq_or_lt with h | h
    · rw [← h, shells_empty hσ]; exact disjoint_empty _
    · exact shells_disjoint hσ (by omega) h le_rfl
  have fam := (near.weaken (M' := fun i => M i + cutMom i) (fun i => by linarith [hcM i])
    (fun i => add_nonneg (hM i) (hcM i)) Subset.rfl).union
    (far.weaken (M' := fun i => M i + cutMom i) (fun i => by linarith [hM i])
      (fun i => add_nonneg (hM i) (hcM i)) Subset.rfl) hd
  rw [shells_union hσ (Nat.zero_le _) (by omega)] at fam
  refine ⟨{X | vX X z σ ∈ G₀}, N₁ + w * m, ?_, hwm, fam.mono s1 s2 s3 s4, ?_⟩
  · refine le_trans ?_ g1
    have := hf.prob_samples n
    have := hg.prob_samples n
    have h3 := (view_samples (n := n) hσ hf z).measure_preimage_le G₀ᶜ
    exact ENNReal.toReal_mono (measure_ne_top _ _) h3
  · rcases hwm.eq_or_lt with h | h
    · rw [h, shells_empty hσ, measureReal_empty, mul_zero]; positivity
    have hle : spanL J k (N₁ + w * m) N ≤ spanR J k (N₁ + w * m) N := (span_lt h).le
    have := hf.prob
    calc n * (law f).real (Shells z σ J k (N₁ + w * m) N)
        ≤ n * (law f).real (Icc (lft z σ (spanL J k (N₁ + w * m) N) (spanR J k (N₁ + w * m) N))
          (rgt z σ (spanL J k (N₁ + w * m) N) (spanR J k (N₁ + w * m) N))) :=
          mul_le_mul_of_nonneg_left (measureReal_mono Ico_subset_Icc_self (measure_ne_top _ _)) hn'.le
      _ ≤ ∑ j ∈ Finset.Ico (N₁ + w * m) N, lam (vf f z σ) n (place J k j) := by
          rw [view_real hσ hf hle]; exact span_mass hg hs h.le
      _ ≤ ∑ j ∈ Finset.Ico (N₁ + w * m) N, l := Finset.sum_le_sum fun j hj => by
          have := Finset.mem_Ico.1 hj
          exact n3 j (by omega) this.2
      _ ≤ m * l := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          gcongr
      _ ≤ _ := s5

end TameBins.Sure
