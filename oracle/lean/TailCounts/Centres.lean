module

public import TailCounts.Force
public import TailCounts.Hits

/-! # Each accurate centre has its own occupied bin -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount
open TailCounts (hits)

variable {n N : ℕ} {X : Fin n → ℝ} {B : Bins} {f q : ℝ → ℝ} {x r K m τ ξ x₁ : ℝ}

theorem sampleMass_eq_hits (X : Fin n → ℝ) (l r : ℝ) : sampleMass X l r = hits X (Ico l r) / n := by
  unfold sampleMass hits
  congr 1
  exact Finset.sum_congr rfl fun k _ => by simp [indicator, mem_Ico]

/-- q t is a point at expected count t to the right of ξ, for 0 ≤ t ≤ T. -/
def IsQuantile (f : ℝ → ℝ) (n : ℕ) (ξ T : ℝ) (q : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → t ≤ T → ξ ≤ q t ∧ n * mass f ξ (q t) = t

theorem IsQuantile.lt {T s t : ℝ} (hq : IsQuantile f n ξ T q) (hf : SquareDensity f) (hs : 0 ≤ s)
    (hst : s < t) (ht : t ≤ T) : q s < q t := by
  by_contra! h
  have h1 := (hq s hs (hst.le.trans ht)).2
  have h2 := (hq t (hs.trans hst.le) ht).2
  have := mul_le_mul_of_nonneg_left (hf.mass_mono (le_refl ξ) h) (Nat.cast_nonneg (α := ℝ) n)
  linarith

theorem IsQuantile.mass {T s t : ℝ} (hq : IsQuantile f n ξ T q) (hf : SquareDensity f) (hs : 0 ≤ s)
    (hst : s < t) (ht : t ≤ T) : n * mass f (q s) (q t) = t - s := by
  have h1 := hq s hs (hst.le.trans ht)
  have h2 := hq t (hs.trans hst.le) ht
  have := hf.mass_split h1.1 (hq.lt hf hs hst ht).le
  rw [← this, mul_add] at h2
  linarith

/-- An observation between two consecutive centres, at expected count at least K from both. -/
theorem exists_between (hq : IsQuantile f n ξ (6 * K * N) q) (hf : SquareDensity f) (hK : 0 < K)
    {i : ℕ} (hi : i < N) (hg : Accurate f X K (q (6 * K * i))) :
    ∃ k, q (6 * K * i) ≤ X k ∧ X k < q (6 * K * (i + 1 : ℕ)) ∧
      K ≤ n * mass f (q (6 * K * i)) (X k) ∧ K ≤ n * mass f (X k) (q (6 * K * (i + 1 : ℕ))) := by
  have hT : 6 * K * (i + 1 : ℕ) ≤ 6 * K * N :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (by positivity)
  have hi0 : 0 ≤ 6 * K * (i : ℝ) := by positivity
  push_cast at hT ⊢
  set t := 6 * K * (i : ℝ)
  have hT' : t + 6 * K ≤ 6 * K * N := by simp only [t]; linarith
  rw [show 6 * K * ((i : ℝ) + 1) = t + 6 * K by simp only [t]; ring]
  have m1 := hq.mass hf hi0 (show t < t + K by linarith) (by linarith)
  have m5 := hq.mass hf hi0 (show t < t + 5 * K by linarith) (by linarith)
  have m6 := hq.mass hf (show 0 ≤ t + 5 * K by linarith) (show t + 5 * K < t + 6 * K by linarith) hT'
  have l1 := hq.lt hf hi0 (show t < t + K by linarith) (by linarith)
  have l5 := hq.lt hf hi0 (show t < t + 5 * K by linarith) (by linarith)
  have l6 := hq.lt hf (show 0 ≤ t + 5 * K by linarith) (show t + 5 * K < t + 6 * K by linarith) hT'
  have a1 := (abs_le.mp (hg.right _ l1 (by linarith))).2
  have a5 := (abs_le.mp (hg.right _ l5 (by linarith))).1
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at m1; linarith
    · exact_mod_cast h
  have hlt : hits X (Ico (q t) (q (t + K))) < hits X (Ico (q t) (q (t + 5 * K))) := by
    rw [sampleMass_eq_hits] at a1 a5
    rw [← div_lt_div_iff_of_pos_right hn]
    have h1 : mass f (q t) (q (t + K)) = K / n := by rw [eq_div_iff hn.ne']; linarith
    have h5 : mass f (q t) (q (t + 5 * K)) = 5 * (K / n) := by
      rw [mul_div_assoc', eq_div_iff hn.ne']; linarith
    have : 0 < K / n := by positivity
    rw [h1] at a1; rw [h5] at a5
    linarith
  obtain ⟨k, hk, hk'⟩ := exists_mem_diff hlt
  have hge : q (t + K) ≤ X k := by
    by_contra! h; exact hk' ⟨hk.1, h⟩
  refine ⟨k, hk.1, hk.2.trans l6, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (hf.mass_mono (le_refl (q t)) hge) hn.le
    linarith
  · have := mul_le_mul_of_nonneg_left (hf.mass_mono hk.2.le (le_refl (q (t + 6 * K)))) hn.le
    linarith

/-- **k accurate centres force k occupied bins.** The centres are 6K apart in expected count.
Every sufficiently good fit is covered, with an explicit tolerance. -/
theorem LineNear.card_le_occupied (h : LineNear f X τ B) (hf : SquareDensity f)
    (hs : TailShape f x₁) (hn : 0 < n) (hK : 0 < K) (hm_eq : m = mass f 0 1) (hm0 : 0 < m)
    (hacc : ∀ l ≤ 0, |sampleMass X l 1 - mass f l 1| ≤ mass f l 1 / 20)
    (hξ₁ : x₁ ≤ ξ) (hξ : 1 + 20 / m ^ 4 ≤ ξ) (hq : IsQuantile f n ξ (6 * K * N) q)
    (h3 : ∀ x ≥ ξ, n * mass f x (3 * x) < K) (hτ : τ ≤ m ^ 4 / 20)
    (S : Finset ℕ) (hS : ∀ i ∈ S, i < N ∧ Accurate f X K (q (6 * K * i)) ∧
      τ < min (q (6 * K * i) / 2) (K / (n * (f (q (6 * K * i) / 2) + 1))) *
        f (q (6 * K * i)) ^ 2 / 100) :
    S.card ≤ occupied X B := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hb : ∀ i ∈ S, ∃ k, ∃ e ∈ B, X k ∈ Ico e.1 e.2 ∧
      q (6 * K * i) ≤ X k ∧ X k < q (6 * K * (i + 1 : ℕ)) ∧
      K ≤ n * mass f (q (6 * K * i)) (X k) ∧
      K ≤ n * mass f (X k) (q (6 * K * (i + 1 : ℕ))) := by
    intro i hi
    obtain ⟨k, hk⟩ := exists_between hq hf hK (hS i hi).1 (hS i hi).2.1
    obtain ⟨e, he, hm⟩ := h.1.covers k
    exact ⟨k, e, he, hm, hk⟩
  choose! k e heB hm hk using hb
  have hcap (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) : e i ≠ e j := by
    intro heq
    have mi := hm i hi
    have mj := hm j hj
    rw [heq] at mi
    have hjN := (hS j hj).1
    have hq0 (a : ℕ) (ha : a ≤ N) := hq (6 * K * a) (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast ha) (by positivity))
    have hstep : q (6 * K * (i + 1 : ℕ)) ≤ q (6 * K * j) := by
      rcases (show i + 1 ≤ j from hij).eq_or_lt with h' | h'
      · rw [h']
      · exact (hq.lt hf (by positivity) (by gcongr) (by gcongr)).le
    have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have p1 := (hk j hj).2.2.1
    have hxr : q (6 * K * j) < (e j).2 := (hk j hj).1.trans_lt mj.2
    have hlx : (e j).1 < q (6 * K * j) := (mi.1.trans_lt (hk i hi).2.1).trans_le hstep
    refine h.no_straddle hf hs hn hK hm_eq hm0 hacc (hξ₁.trans (hq0 j hjN.le).1)
      (hξ.trans (hq0 j hjN.le).1) (hS j hj).2.1 (h3 _ (hq0 j hjN.le).1) hτ (hS j hj).2.2
      (heB j hj) hlx hxr ?_ ?_
    · exact (hk i hi).2.2.2.trans (mul_le_mul_of_nonneg_left (hf.mass_mono mi.1 hstep) hnR)
    · exact p1.trans (mul_le_mul_of_nonneg_left (hf.mass_mono le_rfl mj.2.le) hnR)
  refine Finset.card_le_card_of_injOn e (fun i hi => ?_) fun i hi j hj heq => ?_
  · refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨heB i hi, ?_⟩)
    rw [sampleMass_card]
    have : 0 < (Finset.univ.filter fun k => X k ∈ Ico (e i).1 (e i).2).card :=
      Finset.card_pos.mpr ⟨k i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm i hi⟩⟩
    positivity
  · rcases lt_trichotomy i j with h' | h' | h'
    · exact (hcap i j hi hj h' heq).elim
    · exact h'
    · exact (hcap j i hj hi h' heq.symm).elim

end OracleCount
