module

public import Tolerance.Regions
public import SharpCount.UpsLimit
public import Budget.LimitMeas
import Mathlib.Tactic

/-! # Many up-crossings in steep pieces

`steep_ups`: there is a constant c₂ > 0 such that for every accuracy ρ of the slopes the steep
pieces contain at least c₂ n^{2/3} up-crossings of every partition with small excess, with high
probability. The constant depends on f only. The proof compares the limits of `ups_piece` with
`ups_lower` on one event of positive probability. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance
open GeneralPilot SharpRisk SharpCount Threshold

variable {f : ℝ → ℝ} {n : ℕ} {G : Finset (ℝ × ℝ)}

theorem Mostly.of_ae {P : ∀ n : ℕ, (Fin n → ℝ) → Prop} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ n, ∀ᵐ X ∂sampleLaw f n, P n X) : Mostly f δ P :=
  Mostly.of_bad (Eventually.of_forall fun n => by
    rw [measureReal_def, ae_iff.mp (h n)]; simpa using hδ)

/-- An event of positive probability contains a sample. -/
theorem Mostly.sample (h : H1Density f) {P : ∀ n : ℕ, (Fin n → ℝ) → Prop} {δ : ℝ} (hδ : δ < 1)
    (hP : Mostly f δ P) : ∀ᶠ n : ℕ in atTop, ∃ X, P n X := by
  filter_upwards [hP] with n ⟨E, hE, h1, h2⟩
  have := sampleLaw_prob h n
  rcases E.eq_empty_or_nonempty with h3 | ⟨X, hX⟩
  · rw [h3, compl_empty, probReal_univ] at h1; linarith
  · exact ⟨X, h2 X hX⟩

/-- A partition with small excess exists. -/
theorem exists_excess (f : ℝ → ℝ) (hn : 0 < n) (X : Fin n → ℝ) {e : ℝ} (he : 0 < e) :
    ∃ B, Excess f X B e := by
  have h0 : Nonempty {C : Bins // FreePartition C} := ⟨⟨_, Budget.one_bin_free⟩⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hn' _
  obtain ⟨B, h⟩ := exists_lt_of_ciInf_lt
    (show oracleLoss f X < oracleLoss f X + e*(n:ℝ)^(1/3:ℝ)/n from
      lt_add_of_pos_right _ (by positivity))
  refine ⟨B.1, B.2, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left h.le hn'.le
  rwa [mul_add, mul_div_cancel₀ _ hn'.ne'] at h1

/-- Pieces that share only ends have separate up-crossings. -/
theorem ups_sum_le (hG : Family G) {X : Fin n → ℝ} (hX : ∀ p ∈ G, ∀ i, X i ≠ p.2) (B : Bins) :
    ∑ p ∈ G, ups X B (Icc p.1 p.2) ≤ ups X B (pieces G) := by
  classical
  let F (p : ℝ × ℝ) : Finset (Fin n) :=
    Finset.univ.filter fun i => X i ∈ Icc p.1 p.2 ∧ gap X B (X i) ∈ Ioc (-1:ℝ) 0
  have h1 (p : ℝ × ℝ) : ups X B (Icc p.1 p.2) = (F p).card := by
    rw [ups, ← Set.ncard_coe_finset]; congr 1; ext i; simp [F]
  have hd : (G : Set (ℝ × ℝ)).PairwiseDisjoint F := fun p hp q hq hpq => by
    refine Finset.disjoint_left.mpr fun i hi hi' => ?_
    have h2 := (Finset.mem_filter.mp hi).2.1
    have h3 := (Finset.mem_filter.mp hi').2.1
    rcases hG.sep p hp q hq hpq with h | h
    · exact hX p hp i (le_antisymm h2.2 (h.trans h3.1))
    · exact hX q hq i (le_antisymm h3.2 (h.trans h2.1))
  simp only [h1]
  rw [← Finset.card_biUnion hd, ups, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun i hi => ?_) (Set.toFinite _)
  obtain ⟨p, hp, hi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hi)
  have h2 := (Finset.mem_filter.mp hi).2
  exact ⟨mem_iUnion₂.mpr ⟨p, hp, h2.1⟩, h2.2⟩

theorem ups_le_sum (G : Finset (ℝ × ℝ)) (X : Fin n → ℝ) (B : Bins) (S : ℝ × ℝ → Set ℝ) {A : Set ℝ}
    (hA : A ⊆ ⋃ p ∈ G, S p) : (ups X B A : ℝ) ≤ ∑ p ∈ G, (ups X B (S p) : ℝ) := by
  have hc : SubCount fun A => (ups X B A : ℝ) :=
    ⟨by simp [ups], fun h1 => Nat.cast_le.mpr (ups_mono X B h1),
      fun A A' => by exact_mod_cast ups_union X B A A'⟩
  exact (hc.mono hA).trans (hc.biUnion G S)

theorem Excess.mono {X : Fin n → ℝ} {B : Bins} {e e' : ℝ} (h : Excess f X B e) (he : e ≤ e') :
    Excess f X B e' :=
  ⟨h.1, h.2.trans (by gcongr)⟩

/-- **Many up-crossings in the steep pieces.** -/
theorem steep_ups (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ (K : Finset (ℝ × ℝ)) (c c₂ : ℝ), 0 < c ∧ 0 < c₂ ∧
    (∀ q ∈ K, 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1 ∧ ∀ x ∈ Icc q.1 q.2, 0 < f x) ∧
    ∀ ρ : ℝ, 0 < ρ → ∃ (G : Finset (ℝ × ℝ)) (a : ℝ × ℝ → ℝ),
      (∀ p ∈ G, p.1 < p.2 ∧ c ≤ |a p| ∧ ∃ q ∈ K, q.1 ≤ p.1 ∧ p.2 ≤ q.2) ∧
      ∑ p ∈ G, (∫ x in p.1..p.2, |deriv f x - a p|) ≤ ρ*c ∧
      ∀ δ : ℝ, 0 < δ → ∃ e : ℝ, 0 < e ∧ Mostly f δ fun n X => ∀ B, Excess f X B e →
        c₂*(n:ℝ)^(2/3:ℝ) ≤ ups X B (pieces G) := by
  obtain ⟨c₁, hc₁, hlow⟩ := ups_lower h hne
  obtain ⟨K, c, C, hc, hC, hK, hreg⟩ := exists_steep h (show 0 < c₁/8*(1/8) by positivity)
  refine ⟨K, c, c₁/4, hc, by positivity, hK, fun ρ hρ => ?_⟩
  obtain ⟨G, a, hGF, hG, hGs, hV⟩ := hreg ρ hρ
  refine ⟨G, a, hG, hGs, ?_⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = G.card + 1 := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; positivity
  have hGN : (G.card:ℝ)*(1/N) ≤ 1 := by
    rw [mul_one_div, div_le_one hN0, hN]; linarith
  obtain ⟨v, hv⟩ : ∃ v : ℝ × ℝ → ℝ, v = fun p => countC * ∫ x in p.1..p.2, countRate f x :=
    ⟨_, rfl⟩
  -- all pieces at once
  have hall (δ : ℝ) (hδ : 0 < δ) : ∃ e : ℝ, 0 < e ∧ Mostly f δ fun n X => ∀ B, Excess f X B e →
      ∀ p ∈ G, |(ups X B (Icc p.1 p.2) : ℝ)/(n:ℝ)^(2/3:ℝ) - v p| ≤ c₁/8*(1/N) := by
    have h1 (p) (hp : p ∈ G) := ups_piece h (hGF.mem p hp).1 (hGF.mem p hp).2.1 (hGF.mem p hp).2.2
      (fun x hx => by
        obtain ⟨-, -, q, hq, q1, q2⟩ := hG p hp
        exact (hK q hq).2.2.2 x ⟨q1.trans hx.1, hx.2.trans q2⟩)
      (show 0 < c₁/8*(1/N) by positivity) (show 0 < δ*(1/N) by positivity)
    choose! e e0 e1 using h1
    obtain ⟨m, m0, -, m1⟩ := exists_common G e e0
    refine ⟨m, m0, (Mostly.ball G e1).transfer ?_ (Eventually.of_forall fun n X hX B hB p hp => ?_)⟩
    · calc (G.card:ℝ)*(δ*(1/N)) = δ*(G.card*(1/N)) := by ring
        _ ≤ δ*1 := by gcongr
        _ = δ := mul_one δ
    · rw [hv]; exact hX p hp B (hB.mono (m1 p hp))
  -- the sum of the limits is not small
  have hsum : c₁/2 ≤ ∑ p ∈ G, v p := by
    obtain ⟨e, he, m3⟩ := hall (1/8) (by norm_num)
    have m1 := hlow.mostly (show (0:ℝ) < 1/8 by norm_num)
    have m2 : Mostly f (1/8) fun n X => ∀ B e, Excess f X B e →
        (ups X B (pieces G)ᶜ : ℝ) ≤ c₁/8*(n:ℝ)^(2/3:ℝ) + C*e*(n:ℝ)^(2/3:ℝ) :=
      Mostly.of_mean (P := fun n X v => ∀ B e, Excess f X B e →
        (ups X B (pieces G)ᶜ : ℝ) ≤ v + C*e*(n:ℝ)^(2/3:ℝ)) (by positivity)
        (fun n X v v' hvv h1 B e hB => (h1 B e hB).trans (by linarith)) h hV
    obtain ⟨n, ⟨X, ⟨x1, x2⟩, x3⟩, hn⟩ := ((Mostly.sample h (by norm_num)
      ((m1.and m2).and m3)).and (eventually_gt_atTop 0)).exists
    let e' := min (min e c₁) (c₁/(8*(C+1)))
    have he' : 0 < e' := by positivity
    obtain ⟨B, hB⟩ := exists_excess f hn X he'
    have y1 := x1 B (hB.mono ((min_le_left _ _).trans (min_le_right _ _)))
    have y2 := x2 B e' hB
    have y3 := x3 B (hB.mono ((min_le_left _ _).trans (min_le_left _ _)))
    have hR : 0 < (n:ℝ)^(2/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    set R := (n:ℝ)^(2/3:ℝ)
    have y4 : C*e' ≤ c₁/8 := by
      have h1 : e' ≤ c₁/(8*(C+1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h1
      linarith
    have y5 : (ups X B univ : ℝ) ≤ ups X B (pieces G) + ups X B (pieces G)ᶜ := by
      rw [← union_compl_self (pieces G)]; exact_mod_cast ups_union X B _ _
    have y6 := ups_le_sum G X B (fun p => Icc p.1 p.2) (A := pieces G) Subset.rfl
    have y7 : ∑ p ∈ G, (ups X B (Icc p.1 p.2) : ℝ) ≤ ∑ p ∈ G, (v p + c₁/8*(1/N))*R :=
      Finset.sum_le_sum fun p hp => by
        have := (abs_le.mp (y3 p hp)).2
        rw [← div_le_iff₀ hR]; linarith
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at y7
    have y8 : (G.card:ℝ)*(c₁/8*(1/N)) ≤ c₁/8 := by
      calc (G.card:ℝ)*(c₁/8*(1/N)) = c₁/8*(G.card*(1/N)) := by ring
        _ ≤ c₁/8*1 := by gcongr
        _ = _ := mul_one _
    have y9 := mul_le_mul_of_nonneg_right y8 hR.le
    have y10 := mul_le_mul_of_nonneg_right y4 hR.le
    refine le_of_mul_le_mul_right ?_ hR
    linarith
  intro δ hδ
  obtain ⟨e, he, m1⟩ := hall δ hδ
  have m2 : Mostly f 0 fun n X => ∀ p ∈ G, ∀ i, X i ≠ p.2 := Mostly.of_ae le_rfl fun n => by
    refine (Finset.eventually_all G).mpr fun p _ => ?_
    have := ae_ne h.dens n p.2
    rwa [h.law_ext] at this
  refine ⟨e, he, (m1.and m2).transfer (by linarith) ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn X ⟨x1, x2⟩ B hB
  have hR : 0 < (n:ℝ)^(2/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  set R := (n:ℝ)^(2/3:ℝ)
  have y3 := x1 B hB
  have y6 : ∑ p ∈ G, (ups X B (Icc p.1 p.2) : ℝ) ≤ ups X B (pieces G) := by
    exact_mod_cast ups_sum_le hGF x2 B
  have y7 : ∑ p ∈ G, (v p - c₁/8*(1/N))*R ≤ ∑ p ∈ G, (ups X B (Icc p.1 p.2) : ℝ) :=
    Finset.sum_le_sum fun p hp => by
      have := (abs_le.mp (y3 p hp)).1
      rw [← le_div_iff₀ hR]; linarith
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at y7
  have y8 : (G.card:ℝ)*(c₁/8*(1/N)) ≤ c₁/8 := by
    calc (G.card:ℝ)*(c₁/8*(1/N)) = c₁/8*(G.card*(1/N)) := by ring
      _ ≤ c₁/8*1 := by gcongr
      _ = _ := mul_one _
  refine le_trans ?_ (y7.trans y6)
  exact mul_le_mul_of_nonneg_right (by linarith) hR.le

end OracleCount.Tolerance
