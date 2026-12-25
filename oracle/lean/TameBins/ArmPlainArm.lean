module

public import TameBins.ArmPlainGeom
public import TameBins.ArmThin
import Mathlib.Tactic

/-!
# The division of a thin arm

All of a thin arm but a part with a small probability is a compact interval `[α,β]`, a union of
dyadic shells (`exists_core_part`). The errors of the cells have a finite sum (`sum_roots`): it is
at most a constant times the sum of `peak^(1/4)`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Zone.Cell
open Rest (End arm_small law_noAtoms)
open Calc (base side pt_eq abs_side dist_eq shell_times)

variable {f : ℝ → ℝ} {D : Set ℝ} {e : End} {J : ℤ} {Λ s t x y : ℝ} {n : ℕ}

theorem dya_zpow (j : ℤ) : dya ((2 : ℝ) ^ j) = j := by
  have := Int.log_zpow (R := ℝ) (b := 2) one_lt_two j
  push_cast at this; exact this

/-! ## Distances -/

theorem side_cases (e : End) : side e = 1 ∨ side e = -1 := by cases e <;> simp [side]

theorem dist_pt (ht : 0 ≤ t) (e : End) : dist e (pt t e) = t := by
  rw [dist_eq, pt_eq]
  simp only [add_sub_cancel_left, abs_mul, abs_side, one_mul, abs_of_nonneg ht]

/-- The points between two points of the arm. -/
theorem mem_between (hst : s ≤ t) : x ∈ uIcc (pt s e) (pt t e) ↔ ∃ r ∈ Icc s t, x = pt r e := by
  simp only [pt_eq, mem_uIcc, mem_Icc]
  rcases side_cases e with h | h <;> rw [h]
  · constructor
    · rintro (h1 | h1)
      · exact ⟨x - base e, ⟨by linarith, by linarith⟩, by ring⟩
      · exact ⟨x - base e, ⟨by linarith, by linarith⟩, by ring⟩
    · rintro ⟨r, hr, rfl⟩
      exact .inl ⟨by linarith, by linarith⟩
  · constructor
    · rintro (h1 | h1)
      · exact ⟨base e - x, ⟨by linarith, by linarith⟩, by ring⟩
      · exact ⟨base e - x, ⟨by linarith, by linarith⟩, by ring⟩
    · rintro ⟨r, hr, rfl⟩
      exact .inr ⟨by linarith, by linarith⟩

theorem dist_sub (hs : 0 ≤ s) (ht : 0 ≤ t) (e : End) :
    |dist e (pt s e) - dist e (pt t e)| = |pt s e - pt t e| := by
  rw [dist_pt hs, dist_pt ht, pt_eq, pt_eq, show base e + side e * s - (base e + side e * t) =
    side e * (s - t) by ring, abs_mul, abs_side, one_mul]

theorem mon_dist (h : 0 < s) (hst : s ≤ t) : Mon (dist e) (uIcc (pt s e) (pt t e)) := by
  have key : ∀ x ∈ uIcc (pt s e) (pt t e), dist e x = side e * (x - base e) := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := (mem_between hst).1 hx
    rw [dist_pt (h.le.trans hr.1), pt_eq]
    rcases side_cases e with h | h <;> rw [h] <;> ring
  rcases side_cases e with h | h
  · refine .inl fun x hx y hy hxy => ?_
    rw [key x hx, key y hy, h]; linarith
  · refine .inr fun x hx y hy hxy => ?_
    rw [key x hx, key y hy, h]; linarith

theorem ordConnected_arm (e : End) (J : ℤ) : (arm e J).OrdConnected := by
  cases e
  exacts [ordConnected_Ici, ordConnected_Iic, ordConnected_Icc, ordConnected_Icc]

/-- A curved interval around a compact one. -/
theorem exists_around {U : Set ℝ} (hU : IsOpen U)
    (h : ∀ a ∈ U, ∀ b ∈ U, a < b → Curved f a b) {α β : ℝ} (hab : α ≤ β) (hs : Icc α β ⊆ U) :
    ∃ a b, Curved f a b ∧ Icc α β ⊆ Ioo a b := by
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hU α (hs (left_mem_Icc.2 hab))
  obtain ⟨δ, hδ, h2⟩ := Metric.isOpen_iff.1 hU β (hs (right_mem_Icc.2 hab))
  rw [Real.ball_eq_Ioo] at h1 h2
  exact ⟨α - ε / 2, β + δ / 2, h _ (h1 ⟨by linarith, by linarith⟩) _
    (h2 ⟨by linarith, by linarith⟩) (by linarith),
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

/-- **A shell.** `f` is at most the greater value at the ends, and the probability is at most
`peak`. -/
theorem shell_facts (h : Thin f e J Λ) {j : ℤ} (hj : j ∈ shells J e) :
    (∀ x ∈ uIcc (pt (2 ^ j) e) (pt (2 ^ (j + 1)) e),
      f x ≤ max (f (pt (2 ^ j) e)) (f (pt (2 ^ (j + 1)) e))) ∧
    (law f).real (uIcc (pt (2 ^ j) e) (pt (2 ^ (j + 1)) e)) ≤ peak f e j ∧ 0 < peak f e j := by
  obtain ⟨U, hU, hUc, hcv, ht⟩ := h.curved
  obtain ⟨m1, m2⟩ := shell_times hj
  have hs : uIcc (pt (2 ^ j) e) (pt (2 ^ (j + 1)) e) ⊆ U := hUc.uIcc_subset (ht _ m1) (ht _ m2)
  obtain ⟨a, b, hc, hsub⟩ := exists_around hU hcv (inf_le_sup (a := pt (2 ^ j) e)) hs
  have hm := Gap.curved_mono hc
  have k1 : ∀ x ∈ uIcc (pt (2 ^ j) e) (pt (2 ^ (j + 1)) e),
      f x ≤ max (f (pt (2 ^ j) e)) (f (pt (2 ^ (j + 1)) e)) := by
    intro x hx
    have p1 := hsub (left_mem_uIcc (a := pt (2 ^ j) e) (b := pt (2 ^ (j + 1)) e))
    have p2 := hsub (right_mem_uIcc (a := pt (2 ^ j) e) (b := pt (2 ^ (j + 1)) e))
    have p3 := hsub hx
    rcases mem_uIcc.1 hx with hx | hx <;> rcases hm with hm | hm
    · exact le_max_of_le_right (hm.monotoneOn p3 p2 hx.2)
    · exact le_max_of_le_left (hm.antitoneOn p1 p3 hx.1)
    · exact le_max_of_le_left (hm.monotoneOn p3 p1 hx.2)
    · exact le_max_of_le_right (hm.antitoneOn p2 p3 hx.1)
  have hpos : 0 < f (pt (2 ^ j) e) := hc.pos _ (hsub left_mem_uIcc)
  refine ⟨k1, ?_, mul_pos (by positivity) (lt_max_of_lt_left hpos)⟩
  refine (law_le inf_le_sup (le_max_of_le_left hpos.le) k1).trans (le_of_eq ?_)
  have e1 : (pt (2 ^ j) e ⊔ pt (2 ^ (j + 1)) e) - (pt (2 ^ j) e ⊓ pt (2 ^ (j + 1)) e) = 2 ^ j := by
    rw [max_sub_min_eq_abs, pt_eq, pt_eq, show base e + side e * 2 ^ (j + 1) -
      (base e + side e * 2 ^ j) = side e * 2 ^ j by rw [zpow_add_one₀ two_ne_zero]; ring,
      abs_mul, abs_side, one_mul, abs_of_pos (by positivity)]
  rw [e1, peak, mul_comm]

/-! ## The compact part -/

/-- The part of the arm between two dyadic distances. -/
structure IsPart (f : ℝ → ℝ) (e : End) (J : ℤ) (α β : ℝ) : Prop where
  sub : Icc α β ⊆ arm e J
  curved : ∃ a b, Curved f a b ∧ Icc α β ⊆ Ioo a b
  pos : ∀ x ∈ Icc α β, 0 < dist e x
  mon : Mon (dist e) (Icc α β)
  diff : ∀ x ∈ Icc α β, ∀ y ∈ Icc α β, |dist e x - dist e y| = |x - y|
  shell : ∀ x ∈ Ioo α β, dya (dist e x) ∈ shells J e ∧
    x ∈ uIcc (pt (2 ^ dya (dist e x)) e) (pt (2 ^ (dya (dist e x) + 1)) e)

theorem exists_part (h : Thin f e J Λ) (hf : Density f) {ε : ℝ} (hε : 0 < ε) :
    ∃ α β, IsPart f e J α β ∧ (law f).real (arm e J \ Icc α β) ≤ ε := by
  have := hf.prob
  obtain ⟨U, hU, hUc, hcv, htU⟩ := h.curved
  have p2 (j : ℤ) : (0 : ℝ) < 2 ^ j := by positivity
  -- the two sizes
  obtain ⟨u, v, J₁, huv, k1, k2, k3, k4⟩ : ∃ u v J₁ : ℤ, u ≤ v ∧
      Icc ((2 : ℝ) ^ u) (2 ^ v) ⊆ times J e ∧ (∀ j, u ≤ j → j < v → j ∈ shells J e) ∧
      arm e J \ uIcc (pt (2 ^ u) e) (pt (2 ^ v) e) ⊆ arm e J₁ ∧
      (law f).real (arm e J₁) ≤ ε := by
    have hs := (tendsto_pt e).eventually (arm_small hf e hε)
    cases e with
    | top =>
      obtain ⟨J₁, h1, h2⟩ := (hs.and (eventually_ge_atTop J)).exists
      refine ⟨J, J₁, J₁, h2, fun t ht => ht.1, fun j hj _ => hj, ?_, h1⟩
      rintro x ⟨hx, hx'⟩
      by_contra h3
      exact hx' (mem_uIcc.2 (.inl ⟨hx, (not_le.1 h3).le⟩))
    | bot =>
      obtain ⟨J₁, h1, h2⟩ := (hs.and (eventually_ge_atTop J)).exists
      refine ⟨J, J₁, J₁, h2, fun t ht => ht.1, fun j hj _ => hj, ?_, h1⟩
      rintro x ⟨hx, hx'⟩
      by_contra h3
      exact hx' (mem_uIcc.2 (.inr ⟨(not_le.1 h3).le, hx⟩))
    | right z =>
      obtain ⟨J₁, h1, h2⟩ := (hs.and (eventually_le_atBot J)).exists
      refine ⟨J₁, J, J₁, h2, fun t ht => ⟨(p2 _).trans_le ht.1, ht.2⟩, fun j _ hj => hj, ?_, h1⟩
      rintro x ⟨hx, hx'⟩
      refine ⟨hx.1, ?_⟩
      by_contra h3
      exact hx' (mem_uIcc.2 (.inl ⟨(not_le.1 h3).le, hx.2⟩))
    | left z =>
      obtain ⟨J₁, h1, h2⟩ := (hs.and (eventually_le_atBot J)).exists
      refine ⟨J₁, J, J₁, h2, fun t ht => ⟨(p2 _).trans_le ht.1, ht.2⟩, fun j _ hj => hj, ?_, h1⟩
      rintro x ⟨hx, hx'⟩
      refine ⟨?_, hx.2⟩
      by_contra h3
      exact hx' (mem_uIcc.2 (.inr ⟨hx.1, (not_le.1 h3).le⟩))
  have huv2 : (2 : ℝ) ^ u ≤ 2 ^ v := zpow_le_zpow_right₀ one_le_two huv
  have hr {x : ℝ} (hx : x ∈ uIcc (pt (2 ^ u) e) (pt (2 ^ v) e)) :
      ∃ r ∈ Icc ((2 : ℝ) ^ u) (2 ^ v), x = pt r e ∧ 0 < r := by
    obtain ⟨r, hr, rfl⟩ := (mem_between huv2).1 hx
    exact ⟨r, hr, rfl, (p2 u).trans_le hr.1⟩
  have harm {t : ℝ} (ht : t ∈ times J e) : pt t e ∈ arm e J := by
    cases e with
    | top => exact ht
    | bot => exact neg_le_neg ht
    | right z => exact ⟨by simpa [pt] using ht.1.le, by simpa [pt] using ht.2⟩
    | left z => exact ⟨sub_le_sub_left ht.2 z, by simpa [pt] using ht.1.le⟩
  refine ⟨pt (2 ^ u) e ⊓ pt (2 ^ v) e, pt (2 ^ u) e ⊔ pt (2 ^ v) e, ⟨fun x hx => ?_,
    exists_around hU hcv inf_le_sup fun x hx => ?_, fun x hx => ?_, mon_dist (p2 u) huv2,
    fun x hx y hy => ?_, fun x hx => ?_⟩, (measureReal_mono k3).trans k4⟩
  · obtain ⟨r, h1, rfl, -⟩ := hr hx
    exact harm (k1 h1)
  · obtain ⟨r, h1, rfl, -⟩ := hr hx
    exact htU _ (k1 h1)
  · obtain ⟨r, h1, rfl, h2⟩ := hr hx
    rwa [dist_pt h2.le]
  · obtain ⟨r, h1, rfl, h2⟩ := hr hx
    obtain ⟨t, h3, rfl, h4⟩ := hr hy
    exact dist_sub h2.le h4.le e
  · obtain ⟨r, h1, rfl, h2⟩ := hr (Ioo_subset_Icc_self hx)
    rw [dist_pt h2.le]
    obtain ⟨h3, h4⟩ := dya_spec h2
    have h5 : r < 2 ^ v := by
      refine lt_of_le_of_ne h1.2 fun h5 => ?_
      rw [h5] at hx
      rcases le_total (pt (2 ^ u) e) (pt (2 ^ v) e) with h6 | h6
      · rw [sup_eq_right.2 h6] at hx; exact lt_irrefl _ hx.2
      · rw [inf_eq_right.2 h6] at hx; exact lt_irrefl _ hx.1
    refine ⟨k2 _ ?_ ((zpow_lt_zpow_iff_right₀ one_lt_two).1 (h3.trans_lt h5)),
      (mem_between (zpow_le_zpow_right₀ one_le_two (by omega))).2 ⟨r, ⟨h3, h4.le⟩, rfl⟩⟩
    have := dya_mono (p2 u) h2 h1.1
    rwa [dya_zpow] at this

/-! ## The sum of the errors -/

theorem sum_roots : ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (ℤ × ℤ × ℕ)) (A : Set ℤ) (P : ℤ → ℝ),
    (∀ c ∈ S, c.1 ∈ A ∧ 0 < P c.1 ∧ (2 : ℝ) ^ (c.2.1 + 1) * 2 ^ c.1 ≤ 2 * P c.1) →
    (∀ j, 0 ≤ P j) → Summable (fun j : A => P j ^ (1 / 4 : ℝ)) →
      ∑ c ∈ S, ((2 : ℝ) ^ (c.2.1 + 1) * 2 ^ c.1) ^ (1 / 4 : ℝ) * tht ^ (c.2.2 - 1) ≤
        C * ∑' j : A, P j ^ (1 / 4 : ℝ) := by
  have h0 := tht_pos
  have h1 := tht_lt
  have hg := hasSum_geometric_of_lt_one h0.le h1
  have hG (S : Finset ℕ) : ∑ m ∈ S, tht ^ m ≤ (1 - tht)⁻¹ :=
    sum_le_hasSum S (fun _ _ => by positivity) hg
  have hG0 : 0 < (1 - tht)⁻¹ := inv_pos.2 (by linarith)
  refine ⟨4 * (1 - tht)⁻¹ * (1 - tht)⁻¹, by positivity, fun S A P hS hP hs => ?_⟩
  classical
  let m (c : ℤ × ℤ × ℕ) : ℕ := (dya (2 * P c.1) - (c.2.1 + 1 + c.1)).toNat
  have e (c : ℤ × ℤ × ℕ) : (2 : ℝ) ^ (c.2.1 + 1) * 2 ^ c.1 = 2 ^ (c.2.1 + 1 + c.1) :=
    (zpow_add₀ two_ne_zero _ _).symm
  have hm : ∀ c ∈ S, (m c : ℤ) = dya (2 * P c.1) - (c.2.1 + 1 + c.1) := by
    intro c hc
    obtain ⟨-, k2, k3⟩ := hS c hc
    rw [e] at k3
    have := dya_mono (show (0 : ℝ) < 2 ^ (c.2.1 + 1 + c.1) by positivity)
      (show 0 < 2 * P c.1 by positivity) k3
    rw [dya_zpow] at this
    simp only [m]; omega
  let G (d : ℤ × ℕ × ℕ) : ℝ := 4 * P d.1 ^ (1 / 4 : ℝ) * (tht ^ d.2.1 * tht ^ d.2.2)
  let g (c : ℤ × ℤ × ℕ) : ℤ × ℕ × ℕ := (c.1, m c, c.2.2)
  have hterm : ∀ c ∈ S, ((2 : ℝ) ^ (c.2.1 + 1) * 2 ^ c.1) ^ (1 / 4 : ℝ) * tht ^ (c.2.2 - 1) ≤
      G (g c) := by
    intro c hc
    obtain ⟨-, k2, k3⟩ := hS c hc
    have hp : 0 < 2 * P c.1 := by positivity
    have a1 : (2 : ℝ) ^ (c.2.1 + 1) * 2 ^ c.1 ≤ 2 * P c.1 * (tht ^ (2 * m c)) ^ 4 := by
      have a2 : (tht ^ (2 * m c)) ^ 4 = (2 : ℝ) ^ (-(m c : ℤ)) := by
        rw [← pow_mul, show 2 * m c * 4 = 8 * m c by ring, pow_mul, tht_eight, zpow_neg,
          zpow_natCast, one_div, inv_pow]
      rw [a2, e, show c.2.1 + 1 + c.1 = dya (2 * P c.1) + -(m c : ℤ) by rw [hm c hc]; ring,
        zpow_add₀ two_ne_zero]
      gcongr
      exact (dya_spec hp).1
    have a3 : ((2 : ℝ) ^ (c.2.1 + 1) * 2 ^ c.1) ^ (1 / 4 : ℝ) ≤
        2 * P c.1 ^ (1 / 4 : ℝ) * tht ^ m c := by
      refine (Real.rpow_le_rpow (by positivity) a1 (by norm_num)).trans ?_
      rw [Real.mul_rpow hp.le (by positivity), ← Real.rpow_natCast (tht ^ (2 * m c)),
        ← Real.rpow_mul (by positivity), Real.mul_rpow two_pos.le k2.le]
      have a4 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
          _ = 2 := Real.rpow_one 2
      have a5 : (tht ^ (2 * m c)) ^ (((4 : ℕ) : ℝ) * (1 / 4)) ≤ tht ^ m c := by
        norm_num
        exact pow_le_pow_of_le_one h0.le h1.le (by omega)
      gcongr
    have a6 : tht ^ (c.2.2 - 1) ≤ 2 * tht ^ c.2.2 := by
      have a7 : 1 / 2 ≤ tht := by
        rw [← tht_eight]
        exact pow_le_of_le_one h0.le h1.le (by norm_num)
      rcases Nat.eq_zero_or_pos c.2.2 with h | h
      · rw [h]; norm_num
      · obtain ⟨k, hk⟩ : ∃ k, c.2.2 = k + 1 := ⟨c.2.2 - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, pow_succ]
        have : 0 < tht ^ k := by positivity
        nlinarith
    calc _ ≤ 2 * P c.1 ^ (1 / 4 : ℝ) * tht ^ m c * (2 * tht ^ c.2.2) := by gcongr
      _ = _ := by simp only [G, g]; ring
  have hinj : Set.InjOn g S := by
    intro c hc d hd hcd
    simp only [g, Prod.mk.injEq] at hcd
    have h5 := hm c hc
    have h6 := hm d hd
    rw [hcd.2.1, hcd.1] at h5
    exact Prod.ext hcd.1 (Prod.ext (by omega) hcd.2.2)
  have hG' (d) : 0 ≤ G d := by have := hP d.1; positivity
  set A₁ := S.image fun c => c.1
  have hsub : S.image g ⊆ A₁ ×ˢ (S.image m ×ˢ S.image fun c => c.2.2) := by
    intro d hd
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hd
    simp only [Finset.mem_product, g]
    exact ⟨Finset.mem_image_of_mem _ hc, Finset.mem_image_of_mem _ hc,
      Finset.mem_image_of_mem _ hc⟩
  have hA : ∑ j ∈ A₁, P j ^ (1 / 4 : ℝ) ≤ ∑' j : A, P j ^ (1 / 4 : ℝ) := by
    have h7 : ∀ j ∈ A₁, j ∈ A := by
      intro j hj
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hj
      exact (hS c hc).1
    rw [← Finset.sum_subtype_of_mem (fun j => P j ^ (1 / 4 : ℝ)) h7]
    exact hs.sum_le_tsum _ fun j _ => Real.rpow_nonneg (hP j) _
  have hA0 : 0 ≤ ∑ j ∈ A₁, P j ^ (1 / 4 : ℝ) :=
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hP j) _
  calc _ ≤ ∑ c ∈ S, G (g c) := Finset.sum_le_sum hterm
    _ = ∑ d ∈ S.image g, G d := (Finset.sum_image hinj).symm
    _ ≤ ∑ d ∈ A₁ ×ˢ (S.image m ×ˢ S.image fun c => c.2.2), G d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => hG' d
    _ = 4 * (∑ j ∈ A₁, P j ^ (1 / 4 : ℝ)) *
        ((∑ i ∈ S.image m, tht ^ i) * ∑ k ∈ S.image fun c => c.2.2, tht ^ k) := by
        rw [Finset.sum_product, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
    _ ≤ 4 * (∑' j : A, P j ^ (1 / 4 : ℝ)) * ((1 - tht)⁻¹ * (1 - tht)⁻¹) := by
        have h8 := hA0.trans hA
        have h9 := mul_le_mul (hG (S.image m)) (hG (S.image fun c => c.2.2))
          (Finset.sum_nonneg fun _ _ => by positivity) hG0.le
        exact mul_le_mul (by gcongr) h9 (mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
          (Finset.sum_nonneg fun _ _ => by positivity)) (by positivity)
    _ = _ := by ring

end TameBins.Zone.Cell
