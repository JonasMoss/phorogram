module

public import TameBins.ProfileRhoLarge
public import TameBins.SparseMain
import Mathlib.Tactic

/-!
# `ρ` for small strength: the sparse law

In the example with exponent `21 / 20` the regions with strength below `s` and below `(1 - κ) s`
both follow the sparse law. The window is the difference.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile.Rho
open Real (exp log)
open OracleCount (Bins sampleMass)
open TameBins.Exhaust (seg)
open TameBins.Sparse (place Frame lastIn)

variable {n : ℕ} {f : ℝ → ℝ} {D : Set ℝ} {ρ : ℕ → ℝ → ℝ} {k : ℕ}
  {M η z r₀ Y α β s lam₀ lam₁ : ℝ} {r₁ : EReal}

/-! ## Counting by the last observation -/

/-- The number of bins with `k` observations and the last one in `T`. -/
def lastOf (T : Set ℝ) (X : Fin n → ℝ) (P : Bins) (k : ℕ) : ℕ :=
  {e ∈ (P : Set (ℝ × ℝ)) | n * sampleMass X e.1 e.2 = k ∧
    ∃ i, X i ∈ Ico e.1 e.2 ∧ X i ∈ T ∧ ∀ j, X j ∈ Ico e.1 e.2 → X j ≤ X i}.ncard

theorem lastAt_eq (X : Fin n → ℝ) (P : Bins) (k : ℕ) :
    lastAt f r₀ r₁ (Ioo α β) X P k = lastOf (between f n r₀ r₁ α β) X P k := by
  simp only [lastAt, lastOf, between, mem_ofPred_eq, and_assoc]

/-- The bins of a part of the line, sorted by their contents. -/
theorem allAt_eq (X : Fin n → ℝ) (P : Bins) : allAt f r₀ r₁ (Ioo α β) X P =
    ∑ k ∈ Finset.range n, lastOf (between f n r₀ r₁ α β) X P (k + 1) := by
  classical
  let S : Finset (ℝ × ℝ) := P.filter fun e => ∃ i, X i ∈ Ico e.1 e.2 ∧ X i ∈ seg r₀ r₁ ∧
    place f n r₀ (X i) ∈ Ioo α β ∧ ∀ j, X j ∈ Ico e.1 e.2 → X j ≤ X i
  let c : ℝ × ℝ → ℕ := fun e => (Finset.univ.filter fun i => X i ∈ Ico e.1 e.2).card
  have hc : ∀ e ∈ S, (n : ℝ) * sampleMass X e.1 e.2 = c e ∧ 1 ≤ c e ∧ c e ≤ n := by
    intro e he
    obtain ⟨-, i, hi, -⟩ := Finset.mem_filter.1 he
    have hn : (n : ℝ) ≠ 0 := by have := i.pos; positivity
    refine ⟨?_, Finset.card_pos.2 ⟨i, by simpa using hi⟩, ?_⟩
    · rw [OracleCount.sampleMass_card, mul_div_cancel₀ _ hn]
    · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have h1 : allAt f r₀ r₁ (Ioo α β) X P = S.card := by
    rw [allAt, ← Set.ncard_coe_finset]; congr 1; ext e; simp [S]
  rw [h1, Finset.card_eq_sum_card_fiberwise (f := fun e => c e - 1) (t := Finset.range n)
    fun e he => by
      have := (hc e he).2
      simp only [Finset.coe_range, mem_Iio]; omega]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lastOf, ← Set.ncard_coe_finset]
  congr 1; ext e
  simp only [Finset.coe_filter, mem_ofPred_eq, between]
  constructor
  · rintro ⟨h2, h3⟩
    obtain ⟨h4, h5, -⟩ := hc e h2
    obtain ⟨h6, i, h7, h8, h9, h10⟩ := Finset.mem_filter.1 h2
    exact ⟨h6, by rw [h4]; congr 1; omega, i, h7, ⟨h8, h9⟩, h10⟩
  · rintro ⟨h2, h3, i, h4, ⟨h5, h6⟩, h7⟩
    have h8 : e ∈ S := Finset.mem_filter.2 ⟨h2, i, h4, h5, h6, h7⟩
    have h9 := (hc e h8).1
    rw [h3] at h9
    have h9 : k + 1 = c e := by exact_mod_cast h9
    exact ⟨h8, by omega⟩

/-- Two disjoint parts of the line that hold the same observations as `T`. -/
theorem lastOf_add {T T₁ T₂ : Set ℝ} (X : Fin n → ℝ) (P : Bins) (k : ℕ)
    (h : ∀ i, X i ∈ T ↔ X i ∈ T₁ ∨ X i ∈ T₂) (hd : Disjoint T₁ T₂) :
    lastOf T X P k = lastOf T₁ X P k + lastOf T₂ X P k := by
  rw [lastOf, lastOf, lastOf, ← Set.ncard_union_eq ?_ (P.finite_toSet.subset (sep_subset _ _))
    (P.finite_toSet.subset (sep_subset _ _))]
  · congr 1; ext e
    constructor
    · rintro ⟨h1, h2, i, h3, h4, h5⟩
      rcases (h i).1 h4 with h6 | h6
      · exact .inl ⟨h1, h2, i, h3, h6, h5⟩
      · exact .inr ⟨h1, h2, i, h3, h6, h5⟩
    · rintro (⟨h1, h2, i, h3, h4, h5⟩ | ⟨h1, h2, i, h3, h4, h5⟩)
      · exact ⟨h1, h2, i, h3, (h i).2 (.inl h4), h5⟩
      · exact ⟨h1, h2, i, h3, (h i).2 (.inr h4), h5⟩
  · refine Set.disjoint_left.2 ?_
    rintro e ⟨-, -, i, h3, h4, h5⟩ ⟨-, -, j, h6, h7, h8⟩
    have h9 : X i = X j := le_antisymm (h8 i h3) (h5 j h6)
    exact Set.disjoint_left.1 hd h4 (h9 ▸ h7)

theorem tally_split {a b : ℝ} (hab : a < b) (hJ : between f n r₀ r₁ α β = Ioo a b)
    (X : Fin n → ℝ) (P : Bins) (hX : ∀ i, X i ≠ b) (k : ℕ) :
    (lastOf (between f n r₀ r₁ α β) X P k : ℝ) = lastIn a ⊤ X P k - lastIn b ⊤ X P k := by
  have h := lastOf_add (T := seg a ⊤) (T₁ := Ioo a b) (T₂ := seg b ⊤) X P k (fun i => by
    simp only [seg, mem_ofPred_eq, EReal.coe_lt_coe_iff, EReal.coe_lt_top, and_true, mem_Ioo]
    rcases lt_trichotomy (X i) b with h | h | h
    · simp [h, h.not_gt]
    · exact absurd h (hX i)
    · simp [h, h.not_gt, hab.trans h]) (Set.disjoint_left.2 fun x h1 h2 =>
      h1.2.not_gt (EReal.coe_lt_coe_iff.1 h2.1))
  rw [hJ, show (lastIn a ⊤ X P k : ℝ) = lastOf (seg a ⊤) X P k from rfl,
    show (lastIn b ⊤ X P k : ℝ) = lastOf (seg b ⊤) X P k from rfl, h]
  push_cast; ring

/-! ## Bounds for each `k`, and for the sum -/

theorem sparse_parts {u : ℕ → ℝ} {γ Y δ : ℝ} (hu : ∀ k, n ≤ k → u k = 0)
    (h : ∑' k, |u k - γ * sparse (k + 1) * Y| ≤ δ) :
    (∀ k, |u k - γ * sparse (k + 1) * Y| ≤ δ) ∧
      |∑ k ∈ Finset.range n, u k - γ * Y| ≤ δ := by
  have h1 : HasSum u (∑ k ∈ Finset.range n, u k) := hasSum_sum_of_ne_finset_zero fun k hk =>
    hu k (by simpa using hk)
  have h2 : HasSum (fun k => γ * sparse (k + 1) * Y) (γ * 1 * Y) :=
    (Greedy.hasSum_sparse.mul_left γ).mul_right Y
  have h3 := h1.sub h2
  have h4 := h3.summable.abs
  refine ⟨fun k => (h4.le_tsum k fun _ _ => abs_nonneg _).trans h, ?_⟩
  rw [mul_one] at h3
  rw [← h3.tsum_eq]
  refine le_trans ?_ h
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun k =>
    u k - γ * sparse (k + 1) * Y) (by simpa only [Real.norm_eq_abs] using h4)

/-- All sizes at once: the window follows the sparse law. -/
theorem tally_sparse {a b γ Ya Yb δ : ℝ} (hab : a < b) (hJ : between f n r₀ r₁ α β = Ioo a b)
    (X : Fin n → ℝ) (P : Bins) (hX : ∀ i, X i ≠ b)
    (h1 : ∑' k, |(lastIn a ⊤ X P (k + 1) : ℝ) - γ * sparse (k + 1) * Ya| ≤ δ)
    (h2 : ∑' k, |(lastIn b ⊤ X P (k + 1) : ℝ) - γ * sparse (k + 1) * Yb| ≤ δ) (k : ℕ) :
    |(tallyAt f r₀ r₁ (Ioo α β) X P k : ℝ) - γ * (if k = 0 then 1 else sparse k) * (Ya - Yb)| ≤
      2 * δ := by
  have h0 : ∀ c : ℝ, ∀ k, n ≤ k → (lastIn c ⊤ X P (k + 1) : ℝ) = 0 := fun c k hk => by
    rw [Sparse.Prob.lastIn_eq_zero c ⊤ X P (by omega), Nat.cast_zero]
  obtain ⟨a1, a2⟩ := sparse_parts (h0 a) h1
  obtain ⟨b1, b2⟩ := sparse_parts (h0 b) h2
  rcases k with - | k
  · rw [tallyAt, ite_eq_left rfl, ite_eq_left rfl, allAt_eq]
    push_cast
    simp only [tally_split hab hJ X P hX, Finset.sum_sub_distrib]
    rw [abs_le] at a2 b2 ⊢
    constructor <;> linarith [a2.1, a2.2, b2.1, b2.2]
  · rw [tallyAt, ite_eq_right (by omega), ite_eq_right (by omega), lastAt_eq,
      tally_split hab hJ X P hX]
    have a1 := abs_le.1 (a1 k)
    have b1 := abs_le.1 (b1 k)
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, b1.1, b1.2]

/-! ## The region below a level -/

/-- **One region of the example** with small strength. -/
theorem region_sparse {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ lam ∈ Ioc 0 δ,
    ∀ᶠ n in atTop, Fail univ (ex (21 / 20)) n (fun X P =>
      ∑' k, |(lastIn (spot (21 / 20) n lam) ⊤ X P (k + 1) : ℝ) -
        √(exp 1) / 2 * sparse (k + 1) * (amp (21 / 20) n * lam ^ (1 - 1 / (21 / 20) : ℝ))| ≤
          ε * (amp (21 / 20) n * lam ^ (1 - 1 / (21 / 20) : ℝ))) ≤ ε := by
  have hs : (1 : ℝ) < 21 / 20 := by norm_num
  obtain ⟨δ, h0, -, h⟩ := Sparse.frame_goal ε hε
  refine ⟨δ, h0, fun lam hl => ?_⟩
  have hp : 0 < lam ^ (1 - 1 / (21 / 20) : ℝ) := Real.rpow_pos_of_pos hl.1 _
  refine h (ex (21 / 20)) univ 0 (fun n => spot (21 / 20) n lam) (fun _ => ⊤) _ ?_ ?_ ?_
  · filter_upwards [eventually_reach hs lam] with n hn
    have h3 := frame_ex hs hn.1 hl.1 hn.2
    exact { h3 with small := fun x hx => (h3.small x hx).trans hl.2 }
  · have := (amp_small hs).mul_const (lam ^ (1 - 1 / (21 / 20) : ℝ))
    rw [zero_mul] at this
    exact this.congr fun n => by ring
  · filter_upwards [amp_ge hs (r := 9 / 10) (by norm_num)
      (1 / lam ^ (1 - 1 / (21 / 20) : ℝ))] with n h1
    rwa [div_mul_eq_mul_div, div_le_iff₀ hp, one_mul] at h1

/-- **Small strength** (Lemma 15). -/
theorem Approx.small (h : Approx ρ) (k : ℕ) {κ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) :
    Tendsto (fun s : ℝ => avg (21 / 20) ((1 - κ) * s) s (ρ k)) (𝓝[>] 0)
      (𝓝 (√(exp 1) / 2 * if k = 0 then 1 else sparse k)) := by
  have hs : (1 : ℝ) < 21 / 20 := by norm_num
  have hs' : (21 / 20 : ℝ) < 3 / 2 := by norm_num
  have hd := density_ex hs
  set θ : ℝ := 1 - 1 / (21 / 20) with hθ
  have hθ0 : 0 < θ := by rw [hθ]; norm_num
  set c : ℝ := 1 - (1 - κ) ^ θ with hc
  have hc0 : 0 < c := sub_pos.2 (Real.rpow_lt_one (by linarith [hκ.2]) (by linarith [hκ.1]) hθ0)
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  set ε := min (1 / 4) (min (η / 4) (η * c / 8)) with hε
  have hε0 : 0 < ε := by positivity
  have e1 : ε ≤ 1 / 4 := min_le_left _ _
  have e2 : ε ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε ≤ η * c / 8 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ, h0, h1⟩ := region_sparse hε0
  filter_upwards [Ioo_mem_nhdsGT h0] with s hsδ
  have hs0 : 0 < s := hsδ.1
  have h2 : 0 < (1 - κ) * s := mul_pos (by linarith [hκ.2]) hs0
  have h3 : (1 - κ) * s < s := by nlinarith [hκ.1]
  obtain ⟨n, a1, a2, hn, h4, a3⟩ := ((h1 s ⟨hs0, hsδ.2.le⟩).and
    ((h1 _ ⟨h2, h3.le.trans hsδ.2.le⟩).and
      (h.example_law (M := 2 * s) hs hs' h2 h3 (by linarith) k hε0
        (show (0 : ℝ) < 1 / 4 by norm_num)))).exists
  have h5 : s < 2 * s := by linarith
  have hQ : ∀ᵐ X ∂samples (ex (21 / 20)) n, ∀ i, X i ≠ spot (21 / 20) n ((1 - κ) * s) := by
    refine ae_samples hd n (P := fun x => x ≠ _) ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (spot (21 / 20) n ((1 - κ) * s)))]
      with x hx _ using hx
  obtain ⟨X, P, ⟨b1, b2, b3⟩, hX⟩ := exists_fit hd (isDomain_univ _)
    ((fail_and hd).trans_lt ((add_le_add a1 ((fail_and hd).trans (add_le_add a2 a3))).trans_lt
      (by linarith))) hQ
  have hA := amp_pos hs hn
  set Ya := amp (21 / 20) n * s ^ θ with hYa
  set Yb := amp (21 / 20) n * ((1 - κ) * s) ^ θ with hYb
  have hYa0 : 0 < Ya := mul_pos hA (Real.rpow_pos_of_pos hs0 _)
  have h6 : Yb = (1 - c) * Ya := by
    rw [hYb, hYa, hc, Real.mul_rpow (by linarith [hκ.2]) hs0.le]; ring
  have h7 : far (21 / 20) (2 * s) ((1 - κ) * s) n - far (21 / 20) (2 * s) s n = c * Ya := by
    rw [far, far, ← mul_sub, sub_sub_sub_cancel_left, mul_sub, ← hθ, ← hYa, ← hYb, h6]; ring
  have h8 : Yb ≤ Ya := by rw [h6]; nlinarith
  have hbt := between_ex hs hn h2 h3 h5 h4
  have hab : spot (21 / 20) n s < spot (21 / 20) n ((1 - κ) * s) := by
    have l1 : s ≤ n * (21 / 20 - 1) := h5.le.trans h4
    rw [← strength_lt_iff hs hn (le_spot hs hs0 l1) (le_spot hs h2 (h3.le.trans l1)),
      strength_spot hs hs0 l1, strength_spot hs h2 (h3.le.trans l1)]
    exact h3
  have h9 := tally_sparse hab hbt X P hX b1 (b2.trans (mul_le_mul_of_nonneg_left h8 hε0.le)) k
  set q : ℝ := √(exp 1) / 2 * if k = 0 then 1 else sparse k
  set v := avg (21 / 20) ((1 - κ) * s) s (ρ k)
  rw [h7] at b3
  rw [show Ya - Yb = c * Ya by rw [h6]; ring] at h9
  have h10 : c * Ya * |v - q| ≤ c * Ya * (η / 2) := by
    rw [← abs_of_pos (mul_pos hc0 hYa0), ← abs_mul, abs_of_pos (mul_pos hc0 hYa0)]
    have h11 : ε * Ya ≤ η * c / 8 * Ya := by gcongr
    have h12 : ε * (c * Ya) ≤ η / 4 * (c * Ya) := by gcongr
    rw [abs_le] at b3 h9 ⊢
    constructor <;> linarith [b3.1, b3.2, h9.1, h9.2]
  rw [Real.dist_eq]
  exact (le_of_mul_le_mul_left h10 (mul_pos hc0 hYa0)).trans_lt (half_lt_self hη)

/-- **Proposition 13 with Lemmas 14 and 15.** -/
theorem _root_.TameBins.Profile.profile_of (h : ErrorLawGoal) (h' : ManyGoal) : ProfileGoal := by
  obtain ⟨ρ, hρ⟩ := exists_rho h
  refine ⟨ρ, hρ.cont, fun k _ hl => hρ.mem k hl, fun _ hl => hρ.pos h' hl, fun _ hl => hρ.sum hl,
    hρ.large, fun k κ hκ => ?_, fun ε M hε hM f D z r₀ r₁ Y α β hw k η hη => hρ.law hε hM hw k hη⟩
  have h1 := hρ.small k hκ
  simp only [avg] at h1
  norm_num at h1 ⊢
  exact h1

end TameBins.Profile.Rho
