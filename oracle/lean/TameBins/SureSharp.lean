module

public import TameBins.SureChord
public import TameBins.SureWeakStep
import Mathlib.Tactic

/-!
# Flat convex or concave pieces: the exact exponent

`sharp_tail`: off an event with probability at most `3 / n ^ 3` at most `C θ ν ^ (2/3)` bins meet a flat
piece with `ν ≥ n ^ (1/8)` observations in mean, if `f` is convex or concave there and changes by at
most `θ ^ 3 f`. For `θ = 1` this is every such piece, and `sharp_flats` is its price.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount (tailLaw Batch draw meets meets_union)
open Rest (inside)
open Cutting (pt sl pt_succ)

variable {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {u w φ θ : ℝ}

theorem AtMost.union {S S' : Set ℝ} {c c' : ℝ} {X : Fin n → ℝ} (h : AtMost D f S c X)
    (h' : AtMost D f S' c' X) : AtMost D f (S ∪ S') (c + c') X := by
  obtain ⟨τ, k1, k2⟩ := h
  obtain ⟨τ', k3, k4⟩ := h'
  refine ⟨min τ τ', lt_min k1 k3, fun B hB => ?_⟩
  refine (Nat.cast_le.mpr (meets_union X B S S')).trans ?_
  push_cast
  exact add_le_add (k2 B (hB.mono (min_le_left _ _))) (k4 B (hB.mono (min_le_right _ _)))

theorem AtMost.sum {ι : Type*} (I : Finset ι) {S : ι → Set ℝ} {c : ι → ℝ} {X : Fin n → ℝ}
    (h : ∀ i ∈ I, AtMost D f (S i) (c i) X) : AtMost D f (⋃ i ∈ I, S i) (∑ i ∈ I, c i) X := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun B _ => by simp [meets, OracleCount.meetBins]⟩
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self _ _)).union (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem ae_fine (hf : Density f) (D : Set ℝ) (n : ℕ) : ∀ᵐ X ∂samples f n, Fine D X := by
  filter_upwards [ae_injective f n, Finite.ae_not_last hf D n] with X h1 h2 using ⟨h1, h2⟩

/-- An envelope bounds the bins that meet the interval. -/
theorem atMost_env (hf : Density f) (hD : IsDomain f D) (hn : 0 < n) {X : Fin n → ℝ}
    (hX : Fine D X) {a b y : ℝ} (hab : a < b) (hI : Icc a b ⊆ D) (h : Zone.Envelops f X a b y) :
    AtMost D f (Ico a b) (y + 2) X := by
  refine atMost_of_best hf hD.interval ⟨a, hI ⟨le_rfl, hab.le⟩⟩ hX fun c hc => ?_
  obtain ⟨s, h1, rfl⟩ := Gap.exists_core hf hD.closed hn hc
  have h2 : (hits X (Ico a b) (Gap.cells n s) : ℝ) ≤ inside (Icc a b) s + 2 := by
    exact_mod_cast hit_core hab h1.1
  linarith [h.core D hI s h1]

theorem rpow_dom {p q : ℝ} (h : p < q) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, C * x ^ p ≤ ε * x ^ q := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 h)).eventually_ge_atTop (C / ε), eventually_gt_atTop 0]
    with x hx h0
  have p1 : 0 < x ^ p := Real.rpow_pos_of_pos h0 _
  rw [div_le_iff₀ hε] at hx
  calc C * x ^ p ≤ x ^ (q - p) * ε * x ^ p := by gcongr
    _ = ε * (x ^ (q - p) * x ^ p) := by ring
    _ = _ := by rw [← Real.rpow_add h0]; ring_nf

/-- The orders of magnitude, for `μ` large. -/
theorem sharp_orders {θ : ℝ} (hθ : 0 < θ) (C₂ ν₀ : ℝ) : ∀ᶠ μ : ℝ in atTop,
    ∃ m : ℕ, (m : ℝ) + 2 ≤ μ ∧ μ / (m + 2) ≤ μ ^ (4 / 5 : ℝ) ∧ √((m + 2) * μ) ≤ θ * μ ^ (2 / 3 : ℝ) ∧
      2 * (m : ℝ) ≤ θ * μ ^ (2 / 3 : ℝ) ∧
      C₂ * (4 * μ ^ (4 / 5 : ℝ)) ^ (7 / 10 : ℝ) ≤ θ * μ ^ (2 / 3 : ℝ) ∧
      μ ^ (3 / 5 : ℝ) ≤ μ / 4 / (4 * (m + 2)) ∧ ν₀ ≤ μ ^ (3 / 5 : ℝ) ∧ (m : ℝ) ≤ μ ^ (1 / 5 : ℝ) + 1 := by
  filter_upwards [rpow_dom (show (1 / 5 : ℝ) < 1 by norm_num) 2 one_pos,
    rpow_dom (show (3 / 5 : ℝ) < 2 / 3 by norm_num) 2 hθ,
    rpow_dom (show (1 / 5 : ℝ) < 2 / 3 by norm_num) 4 hθ,
    rpow_dom (show (14 / 25 : ℝ) < 2 / 3 by norm_num) (C₂ * 4 ^ (7 / 10 : ℝ)) hθ,
    rpow_dom (show (3 / 5 : ℝ) < 4 / 5 by norm_num) 32 one_pos,
    (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 5 by norm_num)).eventually_ge_atTop ν₀,
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 5 by norm_num)).eventually_ge_atTop 3,
    eventually_gt_atTop 0] with μ h1 h2 h3 h4 h5 h6 h7 h0
  set q := μ ^ (1 / 5 : ℝ) with hq
  have q0 : 0 < q := by linarith
  have k1 := Nat.le_ceil q
  have k2 := Nat.ceil_lt_add_one q0.le
  set m := ⌈q⌉₊
  have km : (m : ℝ) + 2 ≤ 2 * q := by linarith
  have hm0 : (0 : ℝ) < m + 2 := by positivity
  rw [Real.rpow_one, one_mul] at h1
  have e1 : μ ^ (4 / 5 : ℝ) * q = μ := by
    rw [hq, ← Real.rpow_add h0]; norm_num
  have p4 : 0 < μ ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos h0 _
  have e2 : (μ ^ (3 / 5 : ℝ)) ^ 2 = q * μ := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_add_one h0.ne']; norm_num
  refine ⟨m, by linarith, ?_, ?_, by linarith, ?_, ?_, h6, by linarith⟩
  · rw [div_le_iff₀ hm0]; nlinarith
  · refine le_trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) h2
    rw [mul_pow, e2]; nlinarith
  · refine le_trans (le_of_eq ?_) h4
    rw [Real.mul_rpow (by norm_num) p4.le, ← Real.rpow_mul h0.le]; norm_num; ring
  · rw [le_div_iff₀ (by positivity), le_div_iff₀ (by norm_num)]
    rw [one_mul] at h5
    have : 0 < μ ^ (3 / 5 : ℝ) := Real.rpow_pos_of_pos h0 _
    calc _ = μ ^ (3 / 5 : ℝ) * (16 * ((m : ℝ) + 2)) := by ring
      _ ≤ μ ^ (3 / 5 : ℝ) * (16 * (2 * q)) := by gcongr
      _ = (32 * μ ^ (3 / 5 : ℝ)) * q := by ring
      _ ≤ μ ^ (4 / 5 : ℝ) * q := by gcongr
      _ = μ := e1

theorem Good.subset (h : Good f u w) (hD : IsDomain f D) : Icc u (u + w) ⊆ D := fun x hx => by
  obtain ⟨α, β, h1, h2, -, h4⟩ := h.open'
  by_contra h5
  exact (h4 x ⟨by linarith [hx.1], by linarith [hx.2]⟩).ne' (hD.support x h5)

/-- **The exact exponent.** -/
theorem sharp_tail : ∃ C : ℝ, 0 < C ∧ ∀ f, Density f → ∀ θ, 0 < θ → θ ≤ 1 → ∀ᶠ n : ℕ in atTop,
    ∀ D, IsDomain f D → ∀ u w, Good f u w → Bent f (Icc u (u + w)) →
      |f (u + w) - f u| ≤ θ ^ 3 * f u → cut n ≤ size f n u w →
        (samples f n).real {X | ¬AtMost D f (Ico u (u + w)) (C * θ * size f n u w ^ (2 / 3 : ℝ)) X} ≤
          3 / (n : ℝ) ^ 3 := by
  obtain ⟨M, hM, hE⟩ := env
  obtain ⟨C₂, c, ν₀, hC₂, hc, hν₀, hW⟩ := weak_all (show (2 / 3 : ℝ) < 7 / 10 by norm_num)
  have hM2 := hM 2
  refine ⟨4 * (3 * (1 + M 2) + 4), by positivity, fun f hf θ hθ hθ1 => ?_⟩
  have ho := sharp_orders hθ C₂ ν₀
  obtain ⟨μ₀, hμ₀⟩ := eventually_atTop.1 ho
  have hcut : Tendsto cut atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [sum_dev hf hM (show (0 : ℝ) < 1 / 120 by norm_num) (show 0 < 3 * θ by positivity) hθ,
    exp_pow_le 3 (show 0 < 3 / 40 * c by positivity) one_pos, hcut.eventually_ge_atTop (max μ₀ 1),
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 120 by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop (3 : ℝ), eventually_gt_atTop 0]
    with n hdev hexp hcn hn3 hn D hD u w hg hB hV hν
  have := hf.prob_samples n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu := hg.at_pos
  have hw := hg.pos
  set ν := size f n u w with hνd
  set μ := n * (2 * f u) * w with hμ
  obtain ⟨b1, b2⟩ := hg.mass hf hw le_rfl le_rfl
  have μ1 : ν ≤ μ := by
    have := mul_le_mul_of_nonneg_left b2 hn0.le
    rw [hνd, size, hμ]; linarith
  have μ2 : μ ≤ 4 * ν := by
    have := mul_le_mul_of_nonneg_left b1 hn0.le
    rw [hνd, size, hμ]; linarith
  have μc : cut n ≤ μ := hν.trans μ1
  have hμ1 : 1 ≤ μ := (le_max_right _ _).trans (hcn.trans μc)
  have hμ0 : 0 < μ := by linarith
  obtain ⟨m, o1, o2, o3, o4, o5, o6, o7, o8⟩ := hμ₀ μ ((le_max_left _ _).trans (hcn.trans μc))
  set T := μ ^ (2 / 3 : ℝ) with hT
  have T0 : 0 < T := Real.rpow_pos_of_pos hμ0 _
  set ℓ := w / ((m : ℝ) + 2) with hℓ
  have hC : Cutting f n m u w θ μ ℓ := ⟨hg, hB, hV, hθ, hθ1, hμ, hℓ, o1⟩
  have ℓ0 := hC.len_pos
  have hI := hg.subset hD
  have hIj {j : ℕ} (hj : j < m) : Icc (pt u ℓ (j + 1)) (pt u ℓ (j + 1) + ℓ) ⊆ D := by
    rw [← pt_succ]
    exact (Icc_subset_Icc (hC.pt_mem (by omega)).1 (hC.pt_mem (show j + 1 + 1 ≤ m + 2 by omega)).2).trans hI
  obtain ⟨z1, z2⟩ := hC.sizes_sum hn
  have B1 {j : ℕ} (hj : j < m) : 1 ≤ (1 + Zone.units n (2 * f u) (sl f m u θ ℓ j) (pt u ℓ (j + 1))
      (pt u ℓ (j + 1) + ℓ)) * (n * (2 * f u) * (pt u ℓ (j + 1) + ℓ - pt u ℓ (j + 1))) := by
    obtain ⟨k1, -, -, -, k5⟩ := hC.block hj
    have h1 : 0 ≤ Zone.units n (2 * f u) (sl f m u θ ℓ j) (pt u ℓ (j + 1)) (pt u ℓ (j + 1) + ℓ) :=
      div_nonneg (by linarith) (Zone.unit_pos hn (by positivity) k1).le
    rw [add_sub_cancel_left]; nlinarith
  have hZex (j : ℕ) : ∃ Z : Batch → ℝ, j < m → IsEnv f n (pt u ℓ (j + 1)) (pt u ℓ (j + 1) + ℓ) Z ∧
      Mom f n Z M (esize n (2 * f u) (sl f m u θ ℓ j) (pt u ℓ (j + 1)) (pt u ℓ (j + 1) + ℓ)) := by
    by_cases hj : j < m
    · obtain ⟨k1, k2, k3, k4, k5⟩ := hC.block hj
      obtain ⟨Z, hZ⟩ := hE f (2 * f u) (sl f m u θ ℓ j) (pt u ℓ (j + 1)) (pt u ℓ (j + 1) + ℓ) n hn hf
        (by linarith) (by positivity) k1 (by rwa [add_sub_cancel_left]) k3 k4 (B1 hj)
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose Z hZ using hZex
  have hmn : m ≤ n := by
    have h1 : (n : ℝ) * ∫ x in u..u + w, f x ≤ n := by
      have h2 := hg.real hf n
      have := hf.tail
      have h3 : (tailLaw f).real (Ico u (u + w)) ≤ 1 := measureReal_le_one
      rw [size] at h2; rw [← h2]; nlinarith
    have h2 : μ ≤ 4 * n := μ2.trans (by rw [hνd, size]; linarith)
    -- `m ≤ μ / 16`
    have h3 : (16 : ℝ) * (m + 2) ≤ μ := by
      have h4 : 1 ≤ μ ^ (3 / 5 : ℝ) := hν₀.trans o7
      have h5 := h4.trans o6
      rw [le_div_iff₀ (by positivity), le_div_iff₀ (by norm_num)] at h5
      linarith
    have : (m : ℝ) ≤ n := by linarith
    exact_mod_cast this
  obtain ⟨c₀, d1, d2⟩ := hdev T T0 ℕ (Finset.range m)
    (fun j => Ico (pt u ℓ (j + 1)) (pt u ℓ (j + 1) + ℓ)) Z
    (fun j => esize n (2 * f u) (sl f m u θ ℓ j) (pt u ℓ (j + 1)) (pt u ℓ (j + 1) + ℓ))
    (fun i _ j _ hij => by
      have key (i j : ℕ) (h : i < j) : Disjoint (Ico (pt u ℓ (i + 1)) (pt u ℓ (i + 1) + ℓ))
          (Ico (pt u ℓ (j + 1)) (pt u ℓ (j + 1) + ℓ)) := by
        refine disjoint_left.2 fun x hx hy => ?_
        have h1 : pt u ℓ (i + 1) + ℓ ≤ pt u ℓ (j + 1) := by
          rw [← pt_succ, pt, pt]
          have : ((i + 1 + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
          gcongr
        exact absurd (hx.2.trans_le (h1.trans hy.1)) (lt_irrefl _)
      rcases lt_or_gt_of_ne hij with h | h
      exacts [key i j h, (key j i h).symm])
    (fun j hj => (hZ j (Finset.mem_range.1 hj)).1.meas)
    (fun j hj => (hZ j (Finset.mem_range.1 hj)).1.nonneg)
    (fun j hj => Real.sqrt_pos.2 (by linarith [B1 (Finset.mem_range.1 hj)]))
    (fun j hj => (hZ j (Finset.mem_range.1 hj)).2) (by rwa [Finset.card_range])
    (fun j hj => by
      refine (z1 j (Finset.mem_range.1 hj)).trans ?_
      have h1 : (μ / (m + 2)) ^ (2 / 3 : ℝ) ≤ μ ^ (8 / 15 : ℝ) := by
        calc _ ≤ (μ ^ (4 / 5 : ℝ)) ^ (2 / 3 : ℝ) := by gcongr
          _ = _ := by rw [← Real.rpow_mul hμ0.le]; norm_num
      have h2 : (n : ℝ) ^ (1 / 60 : ℝ) ≤ μ ^ (2 / 15 : ℝ) := by
        have := Real.rpow_le_rpow (cut_nonneg n) μc (show (0 : ℝ) ≤ 2 / 15 by norm_num)
        rw [cut, ← Real.rpow_mul hn0.le] at this
        norm_num at this ⊢; exact this
      have h3 : (n : ℝ) ^ (1 / 60 : ℝ) = (n : ℝ) ^ (1 / 120 : ℝ) * (n : ℝ) ^ (1 / 120 : ℝ) := by
        rw [← Real.rpow_add hn0]; norm_num
      have h4 : (3 : ℝ) ≤ (n : ℝ) ^ (1 / 120 : ℝ) := hn3
      have h5 : T = μ ^ (2 / 15 : ℝ) * μ ^ (8 / 15 : ℝ) := by
        rw [hT, ← Real.rpow_add hμ0]; norm_num
      have h6 : 0 < μ ^ (8 / 15 : ℝ) := Real.rpow_pos_of_pos hμ0 _
      rw [Real.rpow_neg hn0.le, ← div_eq_inv_mul, le_div_iff₀ (by linarith), h5]
      calc _ ≤ 3 * μ ^ (8 / 15 : ℝ) * (n : ℝ) ^ (1 / 120 : ℝ) := by gcongr
        _ ≤ ((n : ℝ) ^ (1 / 120 : ℝ) * (n : ℝ) ^ (1 / 120 : ℝ)) * μ ^ (8 / 15 : ℝ) := by
            rw [mul_right_comm]; gcongr
        _ ≤ _ := by rw [← h3]; gcongr)
    (z2.trans (by linarith))
  -- the two end blocks
  have hK : 0 < m + 2 := by omega
  have ends (i : Fin (m + 2)) : (samples f n).real {X | ¬AtMost D f
      (Ico (u + i * (w / (m + 2 : ℕ))) (u + i * (w / (m + 2 : ℕ)) + w / (m + 2 : ℕ))) (θ * T) X} ≤
        1 / (n : ℝ) ^ 3 := by
    obtain ⟨k1, k2, k3⟩ := hg.block (n := n) hf hK i
    rw [← hνd] at k2 k3
    set σ := size f n (u + i * (w / (m + 2 : ℕ))) (w / (m + 2 : ℕ))
    have h1 : μ ^ (3 / 5 : ℝ) ≤ σ := by
      refine o6.trans (le_trans ?_ k2)
      push_cast; gcongr; linarith
    have h2 : σ ≤ 4 * μ ^ (4 / 5 : ℝ) := by
      refine k3.trans ?_
      push_cast
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ o2) (by norm_num)
      gcongr
    have h0 : 0 < μ ^ (3 / 5 : ℝ) := Real.rpow_pos_of_pos hμ0 _
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      ((hW D f hf hD.interval _ _ k1 n (o7.trans h1)).trans (le_trans ?_ hexp))
    · refine fun X (hX : ¬_) h => hX (AtMost.mono h subset_rfl (le_trans ?_ o5))
      have : 0 ≤ σ := h0.le.trans h1
      change C₂ * σ ^ (7 / 10 : ℝ) ≤ _
      gcongr
    · refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [one_mul]
      calc (n : ℝ) ^ (3 / 40 * c) = ((cut n) ^ (3 / 5 : ℝ)) ^ c := by
            rw [cut, ← Real.rpow_mul hn0.le, ← Real.rpow_mul hn0.le]; norm_num
        _ ≤ (μ ^ (3 / 5 : ℝ)) ^ c := by have := cut_nonneg n; gcongr
        _ ≤ _ := by gcongr
  set i₀ : Fin (m + 2) := ⟨0, hK⟩
  set i₁ : Fin (m + 2) := ⟨m + 1, by omega⟩
  set E₀ := {X | ¬AtMost D f (Ico (u + i₀ * (w / (m + 2 : ℕ)))
    (u + i₀ * (w / (m + 2 : ℕ)) + w / (m + 2 : ℕ))) (θ * T) (n := n) X}
  set E₁ := {X | ¬AtMost D f (Ico (u + i₁ * (w / (m + 2 : ℕ)))
    (u + i₁ * (w / (m + 2 : ℕ)) + w / (m + 2 : ℕ))) (θ * T) (n := n) X}
  set E₂ := {X : Fin n → ℝ | θ * T ≤ |∑ j ∈ Finset.range m, Z j (draw n X) - c₀|}
  have hsub : ∀ᵐ X ∂samples f n,
      X ∈ {X | ¬AtMost D f (Ico u (u + w)) (4 * (3 * (1 + M 2) + 4) * θ * ν ^ (2 / 3 : ℝ)) X} →
        X ∈ E₀ ∪ E₁ ∪ E₂ := by
    have hne : ∀ᵐ X ∂samples f n, ∀ j ∈ Finset.range m, ∀ k, X k ≠ pt u ℓ (j + 1) ∧
        X k ≠ pt u ℓ (j + 1) + ℓ := by
      rw [Finset.eventually_all]
      intro j _
      filter_upwards [Envelope.ae_ne hf n (pt u ℓ (j + 1)), Envelope.ae_ne hf n (pt u ℓ (j + 1) + ℓ)]
        with X h1 h2 k using ⟨h1 k, h2 k⟩
    filter_upwards [hne, ae_fine hf D n] with X hne hX hXc
    by_contra h
    simp only [mem_union, not_or, E₀, E₁, E₂, mem_ofPred_eq, not_not, not_le, abs_lt] at h
    obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
    have h4 := AtMost.sum (D := D) (f := f) (Finset.range m)
      (S := fun j => Ico (pt u ℓ (j + 1)) (pt u ℓ (j + 1) + ℓ)) (X := X)
      (c := fun j => Z j (draw n X) + 2) fun j hj => atMost_env hf hD hn hX (by linarith)
        (hIj (Finset.mem_range.1 hj)) ((hZ j (Finset.mem_range.1 hj)).1.sample X hX.1
          (fun k => (hne j hj k).1) fun k => (hne j hj k).2)
    refine hXc (((h0.union h1).union h4).mono (fun x hx => ?_) ?_)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (blocks_cover hw hK hx)
      rcases Nat.eq_zero_or_pos i with h5 | h5
      · rw [show i = i₀ from Fin.ext h5] at hi; exact .inl (.inl hi)
      · rcases (Nat.lt_succ_iff_lt_or_eq.1 i.2) with h6 | h6
        · refine .inr (mem_iUnion₂.2 ⟨i - 1, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), ?_⟩)
          have e : ((i : ℕ) - 1 + 1) = i := by omega
          rw [e, pt, hℓ]
          push_cast at hi; exact hi
        · rw [show i = i₁ from Fin.ext h6] at hi; exact .inl (.inr hi)
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h5 : (1 + M 2) * ∑ j ∈ Finset.range m, esize n (2 * f u) (sl f m u θ ℓ j) (pt u ℓ (j + 1))
          (pt u ℓ (j + 1) + ℓ) ≤ (1 + M 2) * (3 * θ * T) :=
        mul_le_mul_of_nonneg_left (z2.trans (by linarith)) (by positivity)
      have h6 : T ≤ 4 * ν ^ (2 / 3 : ℝ) := by
        have hν0 : 0 ≤ ν := by linarith [cut_nonneg n]
        calc T ≤ (4 * ν) ^ (2 / 3 : ℝ) := by rw [hT]; gcongr
          _ = 4 ^ (2 / 3 : ℝ) * ν ^ (2 / 3 : ℝ) := Real.mul_rpow (by norm_num) hν0
          _ ≤ 4 ^ (1 : ℝ) * ν ^ (2 / 3 : ℝ) := by gcongr <;> norm_num
          _ = _ := by rw [Real.rpow_one]
      have h7 : (3 * (1 + M 2) + 4) * θ * T ≤ (3 * (1 + M 2) + 4) * θ * (4 * ν ^ (2 / 3 : ℝ)) := by
        gcongr
      linarith
  refine (real_mono_ae hsub).trans ((measureReal_union_le _ _).trans ?_)
  have h1 := measureReal_union_le (μ := samples f n) E₀ E₁
  have h2 : (n : ℝ) ^ (-3 : ℝ) = 1 / (n : ℝ) ^ 3 := by
    rw [Real.rpow_neg hn0.le, one_div]; norm_cast
  rw [h2] at d2
  have h3 : 3 / (n : ℝ) ^ 3 = 1 / (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 3 + 1 / (n : ℝ) ^ 3 := by ring
  have h4 : (samples f n).real E₀ ≤ 1 / (n : ℝ) ^ 3 := ends i₀
  have h5 : (samples f n).real E₁ ≤ 1 / (n : ℝ) ^ 3 := ends i₁
  have h6 : (samples f n).real E₂ ≤ 1 / (n : ℝ) ^ 3 := d2
  rw [h3]
  linarith

/-- **The price of flat pieces of one density**, with the exact exponent. -/
theorem sharp_flats (hf : Density f) : Flats (2 / 3) fun g S => g = f ∧ Bent f S := by
  obtain ⟨C₁, hC₁, h1⟩ := local_price
  obtain ⟨C₂, hC₂, h2⟩ := sharp_tail
  refine ⟨C₁ + C₂ + 1, by positivity, ?_⟩
  filter_upwards [h2 f hf 1 one_pos le_rfl, eventually_gt_atTop 0] with n h2 hn D g hg' hD u w hg hP
  obtain ⟨rfl, hB⟩ := hP
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hreal := hg.real hf n
  have hν0 : 0 ≤ size g n u w := by rw [← hreal]; positivity
  set ν := size g n u w with hν
  have hp : 0 ≤ ν ^ (2 / 3 : ℝ) := by positivity
  rcases le_or_gt ν 1 with h3 | h3
  · refine (price_tally hf D hn measurableSet_Ico).weaken hf subset_rfl zero_le_one (by norm_num) ?_
    rw [hreal]
    exact (le_rpow_small hν0 h3 (by norm_num) (by norm_num)).trans
      (le_mul_of_one_le_left hp (by linarith))
  rcases le_or_gt ν (cut n) with h4 | h4
  · refine (h1 hf hD.interval u w hg n hn h3.le h4).weaken hf subset_rfl (by norm_num) le_rfl ?_
    gcongr; linarith
  have := hf.prob_samples n
  have := hf.tail
  refine ⟨measurableSet_Ico, fun _ => C₂ * 1 * ν ^ (2 / 3 : ℝ), integrable_const _,
    fun _ => by positivity, ?_, fun i X Y _ => ?_, ?_⟩
  · simp only [integral_const, probReal_univ, one_smul]; gcongr; linarith
  · refine le_add_of_nonneg_right (mul_nonneg (cut_nonneg n) (add_nonneg ?_ ?_)) <;>
      exact indicator_nonneg (fun _ _ => by norm_num) _
  · have hu : u ∈ Icc u (u + w) := ⟨le_rfl, by linarith [hg.pos]⟩
    have hw : u + w ∈ Icc u (u + w) := ⟨by linarith [hg.pos], le_rfl⟩
    refine (h2 D hD u w hg hB ?_ h4.le).trans ?_
    · have a1 := hg.flat.ratio _ hu _ hw
      have a2 := hg.flat.ratio _ hw _ hu
      have a3 := hg.at_pos
      rw [abs_le]; constructor <;> linarith
    · rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul]
      have h5 : (tailLaw g).real (Ico u (u + w)) = ν / n := by rw [← hreal]; field_simp
      rw [h5]
      calc 3 / (n : ℝ) ^ 3 ≤ 3 * ν / (n : ℝ) ^ 3 := by gcongr; linarith
        _ = _ := by field_simp

end TameBins.Sure
