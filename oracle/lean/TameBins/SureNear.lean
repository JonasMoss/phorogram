module

public import TameBins.SureSpan
import Mathlib.Tactic

/-!
# The shells of an arm as a family of blocks

Near shells are divided into `q` equal parts (`near_one`, `near_all`), far shells are put together to
blocks of `m` shells (`far_all`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount (Batch draw)
open Edge (Slow lam mass Kind)
open Edge.Dense (off)

variable {J : ℤ} {k : Kind} {p q j n N : ℕ} {f g : ℝ → ℝ} {D : Set ℝ} {z σ ρ : ℝ} {M : ℕ → ℝ}
  {A : Set (Fin n → ℝ)}

/-- What `blk_link` gives for one `n`. -/
def Links (f : ℝ → ℝ) (D : Set ℝ) (n : ℕ) (M : ℕ → ℝ) (ρ : ℝ) : Prop := ∀ φ s a b : ℝ, Blk f n ρ φ s a b →
  ∃ Z Y : Batch → ℝ, ∃ Bad : Set (Fin n → ℝ), Link f D n M a b (esize n φ (8 * s) a b) Z ∧
    Loc f n M a b (8 * (n : ℝ) ^ (-(7 / 8 * ρ)) * esize n φ (8 * s) a b) Y ∧
    (samples f n).real Bad ≤ (n : ℝ) ^ (-4 : ℝ) ∧ ∀ᵐ X ∂samples f n, X ∉ Bad →
      (∀ t, Gap.IsBest f D X t → ∃ z ∈ t, z.1 ∈ Icc a b) ∧
      ∀ g : ℕ → ℝ, (∀ k, |g k| ≤ 1) → Swap f D g X a b (6 * Y (draw n X))

/-- The parts of an interval cover its image. -/
theorem parts_cover (hσ : σ = 1 ∨ σ = -1) {T x : ℝ} (hT : 0 < T) (hq : 0 < q)
    (hx : x ∈ Img z σ T (2 * T)) :
    ∃ i < q, x ∈ Img z σ (T + i * (T / q)) (T + i * (T / q) + T / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h0 : 0 < T / q := by positivity
  have e : (q : ℝ) * (T / q) = T := by field_simp
  rcases hσ with rfl | rfl
  · rw [Img, lft_one (by linarith), rgt_one (by linarith)] at hx
    obtain ⟨⟨j, hj⟩, h⟩ := mem_iUnion.1 (blocks_cover (u := z + T) hT hq
      (show x ∈ Ico (z + T) (z + T + T) by rwa [show z + T + T = z + 2 * T by ring]))
    refine ⟨j, hj, ?_⟩
    rw [Img, lft_one (by linarith), rgt_one (by linarith)]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · rw [Img, lft_neg (by linarith), rgt_neg (by linarith)] at hx
    obtain ⟨⟨j, hj⟩, h⟩ := mem_iUnion.1 (blocks_cover (u := z - 2 * T) hT hq
      (show x ∈ Ico (z - 2 * T) (z - 2 * T + T) by rwa [show z - 2 * T + T = z - T by ring]))
    refine ⟨q - 1 - j, by omega, ?_⟩
    have e1 : ((q - 1 - j : ℕ) : ℝ) = q - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [Img, lft_neg (by linarith), rgt_neg (by linarith), e1]
    have e2 : ((q : ℝ) - 1 - j) * (T / q) = T - T / q - j * (T / q) := by rw [sub_mul, sub_mul, e]; ring
    rw [e2]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **One near shell**, divided into `q` parts. -/
theorem near_one (hσ : σ = 1 ∨ σ = -1) (hf : Density f) (hn : 0 < n) (hs : Slow (vf f z σ) (k.arm J))
    (hI : (law (vf f z σ)).real (k.arm J) ≤ 1 / 2) (hL : Links f D n M ρ) (hq : 0 < q) (hρ : 0 ≤ ρ)
    (h8 : 8 * (n : ℝ) ^ (-(7 / 8 * ρ)) ≤ 1)
    (hl : 25 * (q * (n : ℝ) ^ ρ) ^ 3 ≤ lam (vf f z σ) n (place J k j)) :
    Fam f D n M A (Shells z σ J k j (j + 1)) q
      (9 * (lam (vf f z σ) n (place J k j) ^ (2 / 3 : ℝ)) ^ 2 / q)
      (24 * (n : ℝ) ^ (-(7 / 8 * ρ)) * lam (vf f z σ) n (place J k j) ^ (2 / 3 : ℝ))
      (q * (n : ℝ) ^ (-4 : ℝ)) := by
  set T := place J k j with hT
  set l := lam (vf f z σ) n T with hld
  set w := (n : ℝ) ^ (-(7 / 8 * ρ)) with hw
  have hw0 : 0 ≤ w := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hT0 : 0 < T := place_pos J k j
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : 0 < T / q := by positivity
  have e : (q : ℝ) * (T / q) = T := by field_simp
  have hg := view_density (z := z) hσ hf
  have top {i : ℕ} (hi : i < q) : T + i * (T / q) + T / q ≤ 2 * T := by
    have h1 : (i : ℝ) + 1 ≤ q := by exact_mod_cast hi
    have := mul_le_mul_of_nonneg_right h1 h0.le
    rw [e] at this; linarith
  have bot (i : ℕ) : T ≤ T + i * (T / q) := le_add_of_nonneg_right (by positivity)
  have one (i) (hi : i ∈ Finset.range q) : Fam f D n M A
      (Img z σ (T + i * (T / q)) (T + i * (T / q) + T / q)) 1 ((3 * l ^ (2 / 3 : ℝ) / q) ^ 2)
      (8 * w * (3 * l ^ (2 / 3 : ℝ) / q)) ((n : ℝ) ^ (-4 : ℝ)) := by
    obtain ⟨h1, h2⟩ := shell_part hg hs hn (place_mem J k j) (two_place J k j) hI hq1 hρ hl (bot i)
      (top (Finset.mem_range.1 hi))
    obtain ⟨h3, h4⟩ := h1.view hσ
    rw [← h4] at h2
    obtain ⟨Z, Y, Bad, l1, l2, l3, l4⟩ := hL _ _ _ _ h3
    have hB : Block f D n M A (_, _) _ _ Z Y Bad :=
      ⟨l1, l2, l4.mono fun X h _ h' => (h h').2⟩
    have p0 := l1.loc.pos
    exact (hB.fam (mul_le_of_le_one_left p0.le h8)).mono le_rfl (by gcongr) (by gcongr) l3
  have hU : Shells z σ J k j (j + 1) = ⋃ i ∈ Finset.range q,
      Img z σ (T + i * (T / q)) (T + i * (T / q) + T / q) := by
    rw [Shells, spanL_one, spanR_one]
    refine subset_antisymm (fun x hx => ?_) (iUnion₂_subset fun i hi => ?_)
    · obtain ⟨i, hi, h⟩ := parts_cover hσ hT0 hq hx
      exact mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, h⟩
    · exact img_mono hσ (by linarith) (bot i) (top (Finset.mem_range.1 hi))
  rw [hU]
  refine (Fam.biUnion (Finset.range q) one fun i _ i' _ hii => ?_).mono ?_ ?_ ?_ ?_
  · rcases lt_or_gt_of_ne hii with h | h
    · refine img_disjoint hσ (by linarith) (by linarith) ?_
      have h1 : (i : ℝ) + 1 ≤ i' := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_right h1 h0.le
      linarith
    · refine (img_disjoint hσ (by linarith) (by linarith) ?_).symm
      have h1 : (i' : ℝ) + 1 ≤ i := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_right h1 h0.le
      linarith
  · simp
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine le_of_eq ?_; field_simp; ring
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine le_of_eq ?_; field_simp; ring
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem sq_sum_le_sum {ι : Type*} (I : Finset ι) {x : ι → ℝ} (h : ∀ i ∈ I, 0 ≤ x i) :
    ∑ i ∈ I, x i ^ 2 ≤ (∑ i ∈ I, x i) ^ 2 := by
  rw [sq (∑ i ∈ I, x i), Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum h hi) (h i hi)

/-- **The near shells.** -/
theorem near_all (hσ : σ = 1 ∨ σ = -1) (hf : Density f) (hn : 0 < n) (hs : Slow (vf f z σ) (k.arm J))
    (hI : (law (vf f z σ)).real (k.arm J) ≤ 1 / 2) (hL : Links f D n M ρ) (hq : 0 < q) (hρ : 0 ≤ ρ)
    (h8 : 8 * (n : ℝ) ^ (-(7 / 8 * ρ)) ≤ 1) {W : ℝ}
    (hl : ∀ j < N, 25 * (q * (n : ℝ) ^ ρ) ^ 3 ≤ lam (vf f z σ) n (place J k j))
    (hW : ∑ j ∈ Finset.range N, lam (vf f z σ) n (place J k j) ^ (2 / 3 : ℝ) ≤ W) :
    Fam f D n M A (⋃ j ∈ Finset.range N, Shells z σ J k j (j + 1)) (N * q) (9 * W ^ 2 / q)
      (24 * (n : ℝ) ^ (-(7 / 8 * ρ)) * W) (N * (q * (n : ℝ) ^ (-4 : ℝ))) := by
  have hw0 : 0 ≤ (n : ℝ) ^ (-(7 / 8 * ρ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h0 (j) (hj : j ∈ Finset.range N) : 0 ≤ lam (vf f z σ) n (place J k j) ^ (2 / 3 : ℝ) :=
    Real.rpow_nonneg (le_trans (by positivity) (hl j (Finset.mem_range.1 hj))) _
  refine (Fam.biUnion (Finset.range N) (fun j hj => near_one hσ hf hn hs hI hL hq hρ h8
    (hl j (Finset.mem_range.1 hj))) fun i _ i' _ hii => ?_).mono ?_ ?_ ?_ ?_
  · rcases lt_or_gt_of_ne hii with h | h
    · exact shells_disjoint hσ (by omega) (by omega) h
    · exact (shells_disjoint hσ (by omega) (by omega) h).symm
  · simp
  · rw [← Finset.sum_div, ← Finset.mul_sum]
    gcongr
    refine (sq_sum_le_sum _ h0).trans ?_
    exact pow_le_pow_left₀ (Finset.sum_nonneg h0) hW 2
  · rw [← Finset.mul_sum]; gcongr
  · simp

/-- **The far shells.** -/
theorem far_all (hσ : σ = 1 ∨ σ = -1) (hf : Density f) (hn : 0 < n) (hs : Slow (vf f z σ) (k.arm J))
    (hD : k.arm J ⊆ vD D z σ) {m R w : ℕ} (hR : 0 < R) (hm : 2 * R ≤ m) {l : ℝ} (hl : 1 ≤ l)
    (hlam : ∀ j, p ≤ j → j < p + w * m → lam (vf f z σ) n (place J k j) ≤ l)
    (hA : ∀ X ∈ A, ∀ i, p ≤ i → i + R ≤ p + w * m → ∃ j, i ≤ j ∧ j < i + R ∧ ∀ a b,
      a ≤ place J k j → 2 * place J k j ≤ b → Icc a b ⊆ k.arm J →
        Cut (vf f z σ) (vD D z σ) (vX X z σ) a b (place J k j) (2 * place J k j)) :
    Fam f D n cutMom A (⋃ b ∈ Finset.range w, Shells z σ J k (p + b * m) (p + b * m + m)) w
      (w * (m * l) ^ 2) (w * (2 * (R * l))) 0 := by
  have hb {b : ℕ} (h : b < w) : b * m + m ≤ w * m := by
    calc b * m + m = (b + 1) * m := by ring
      _ ≤ w * m := Nat.mul_le_mul_right m h
  refine (Fam.biUnion (Finset.range w) (fun b h => far_one (p := p + b * m) hσ hf hn hs hD hR hm hl
    (fun j h1 h2 => hlam j (by omega) (by have := hb (Finset.mem_range.1 h); omega))
    fun X hX i h1 h2 => hA X hX i (by omega) (by have := hb (Finset.mem_range.1 h); omega))
    fun i _ i' _ hii => ?_).mono ?_ ?_ ?_ ?_
  · have hm0 : 0 < m := by omega
    have key {i i' : ℕ} (h : i < i') : p + i * m + m ≤ p + i' * m := by
      have : (i + 1) * m ≤ i' * m := Nat.mul_le_mul_right m h
      rw [add_mul] at this; omega
    rcases lt_or_gt_of_ne hii with h | h
    · exact shells_disjoint hσ (by omega) (by omega) (key h)
    · exact (shells_disjoint hσ (by omega) (by omega) (key h)).symm
  all_goals simp

end TameBins.Sure
