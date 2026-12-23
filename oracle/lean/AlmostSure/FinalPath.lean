module

public import AlmostSure.FinalDeficit
import Mathlib.Tactic

/-! # The deficit for all pilots that are close along the sequence

The null set does not depend on the pilots g, on the error W of their slopes, or on the
partitions. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f : ℝ → ℝ} {τ : ℕ → ℝ}

/-- The slope condition with W alone gives the form with an error ν that W bounds on windows. -/
theorem exists_window_error {d r W : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hW : ∀ x, 0 ≤ W x)
    (h : ∀ᵐ y ∂unitVol, ∀ x ∈ Icc (0:ℝ) 1, |y - x| ≤ t → d y ≤ r y + W x) :
    ∃ ν : ℝ → ℝ, (∀ᵐ y ∂unitVol, d y ≤ r y + ν y) ∧
      ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |y - x| ≤ t → ν y ≤ W x := by
  refine ⟨fun y => sInf (W '' {x ∈ Icc (0:ℝ) 1 | |y - x| ≤ t}), ?_, fun x hx y _ hxy =>
    csInf_le ⟨0, ?_⟩ (mem_image_of_mem _ ⟨hx, hxy⟩)⟩
  · filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with y h1 hy
    rw [← sub_le_iff_le_add']
    refine le_csInf (Set.Nonempty.image _ ⟨y, Ioc_subset_Icc_self hy, by simpa using ht⟩) ?_
    rintro _ ⟨x, ⟨hx, hxy⟩, rfl⟩
    linarith [h1 x hx hxy]
  · rintro _ ⟨x, -, rfl⟩
    exact hW x

/-- **The deficit**, for all close pilots and all near fits along almost every sequence. -/
theorem deficit_ae (h : H1Density f) (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0))
    {r : ℕ → ℝ → ℝ} (h0 : ∀ n x, 0 ≤ r n x) (hri : ∀ n, IntervalIntegrable (r n) volume 0 1)
    (hr : Tendsto (fun n => ∫ x in (0:ℝ)..1, r n x) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂seqLaw f, ∀ g, PathClose f r g → ∀ᶠ n in atTop, ∀ B,
      PilotNear (g n) (first n ω) B (τ n) →
      (ups (first n ω) B univ : ℝ) ≤ occupied (first n ω) B + ε * (n:ℝ)^(2/3:ℝ) := by
  classical
  obtain ⟨hi, hhi0, hhi, hhi'⟩ := exists_max h
  -- the intervals K, then the constants of the sample scale
  obtain ⟨K, hK, hreg⟩ := exists_good h (show 0 < ε/24*(1/2) by positivity)
  obtain ⟨M₀, hM₀, hbud⟩ := budget_ae h
  let εK := ε/(8*(K.card+1))
  have hεK : 0 < εK := by positivity
  have hev (q : ℝ × ℝ) (hq : q ∈ K) := interval_ae h (hK q hq).1 (hK q hq).2.1 (hK q hq).2.2.1
    (hK q hq).2.2.2 hεK
  choose! β' δ' ς' hβ' hδ' hς' hev using hev
  obtain ⟨β, hβ, hβ1, hββ⟩ := exists_common K β' hβ'
  obtain ⟨δ₀, hδ₀, -, hδδ⟩ := exists_common K δ' hδ'
  obtain ⟨ς, hς, -, hςς⟩ := exists_common K ς' hς'
  -- the good intervals G with their slopes
  obtain ⟨G, a, c, C, hc, hC, hG, hslope, hthin⟩ := hreg (δ₀/64) (by positivity)
  have hG1 (p) (hp : p ∈ G) : 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 := by
    obtain ⟨p1, -, q, hq, q1, q2⟩ := hG p hp
    exact ⟨(hK q hq).1.trans q1, p1, q2.trans (hK q hq).2.2.1⟩
  let M := 2*hi
  have hM : 0 < M := by positivity
  obtain ⟨c₁, hc₁, hgain⟩ := card_gain hc hM hβ hβ1
  obtain ⟨e₁, he₁, hthin'⟩ := thin_ae h hC (show 0 < ε/24 by positivity) hthin
  -- the small set for f' and the fixed part of the slope error
  have hfd := h.ac.intervalIntegrable_deriv
  have hDex (n : ℕ) : ∃ D : Finset (ℝ × ℝ), 0 < n → volume.real (⋃ p ∈ D, Icc p.1 p.2) ≤
      32/c*((∫ x in (0:ℝ)..1, r n x) + ∑ p ∈ G, ∫ x in p.1..p.2, |deriv f x - a p|) ∧
      ∀ p ∈ G, ∀ u v, p.1 ≤ u → v ≤ p.2 → 2/(n*M) ≤ v-u → ¬ Icc u v ⊆ (⋃ p ∈ D, Icc p.1 p.2) →
        (∫ x in u..v, (|deriv f x - a p| + r n x)) ≤ c/8*(v-u) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨∅, fun h => (lt_irrefl _ h).elim⟩
    · have hn' : (0:ℝ) < n := by exact_mod_cast hn
      obtain ⟨D, hD⟩ := exists_slope_set hfd (h0 n) (hri n) hc
        (show 0 < 2/(n*M) by positivity) hG1
      exact ⟨D, fun _ => hD⟩
  choose D hD using hDex
  have hDsmall : ∀ᶠ n in atTop, volume.real (⋃ p ∈ D n, Icc p.1 p.2) ≤ δ₀ := by
    filter_upwards [hr.eventually_le_const (show 0 < δ₀/64*c by positivity),
      eventually_gt_atTop 0] with n h1 hn
    refine (hD n hn).1.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hc]
    linarith
  -- the bounds for the intervals of K
  have hev' (q : ℝ × ℝ) (hq : q ∈ K) := hev q hq D (hDsmall.mono fun n hn => hn.trans (hδδ q hq))
  choose! e' he' hev' using hev'
  obtain ⟨e₂, he₂, -, hee⟩ := exists_common K e' he'
  let e := min 1 (min e₁ e₂)
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 := min_le_left _ _
  have hevK : ∀ᵐ ω ∂seqLaw f, ∀ q ∈ K, ∀ᶠ n : ℕ in atTop, ∀ B, Excess f (first n ω) B (e' q) →
      ∀ β'' ≤ β' q, ∀ S : Finset ℝ, (S.card:ℝ) ≤ ς' q*(n:ℝ)^(1/3:ℝ) →
      (badUps f (first n ω) B β'' ((n:ℝ)^(1/3:ℝ)) (D n) S q : ℝ) ≤ εK*(n:ℝ)^(2/3:ℝ) :=
    (ae_ball_iff K.countable_toSet).mpr fun q hq => hev' q hq
  filter_upwards [hbud, hthin', hevK, ae_regular h] with ω w1 w2 w3 w4 g hg
  obtain ⟨W, W1, W2, W3, W4⟩ := hg.slope
  let κ := (3*hi+1)*(2/min 1 (c/8))
  have hκ : 0 < κ := by positivity
  filter_upwards [w1, w2, (Finset.eventually_all K).mpr w3, near_excess_path h hτ hg he hM₀,
    W3, W4.eventually_le_const (show 0 < ς/κ by positivity), hg.ac,
    eventually_gt_atTop 0, cube_atTop.eventually_ge_atTop 1,
    cube_atTop.eventually_ge_atTop (8*(6*G.card)/ε),
    cube_atTop.eventually_ge_atTop (8*(4*(M₀+1)/M)/ε), cube_atTop.eventually_ge_atTop (16/ε),
    hτ.eventually_le_const (show 0 < ε*c₁/16 by positivity), hgain]
    with n w1 w2 w3 w5 W3 e4 hac hn t1 t2 t3 t4 t5 hgain B hB
  obtain ⟨hX, hinj⟩ := w4 n
  set X := first n ω
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT0 : 0 < cube n := by linarith
  have hEx := w5 X w1 B hB
  -- the loss
  have hL : n*histLoss f X B ≤ (M₀+1)*cube n := by
    have h1 : n*histLoss f X B ≤ n*oracleLoss f X + e*cube n := hEx.2
    have h2 := mul_le_mul_of_nonneg_right he1 hT0.le
    linarith
  -- the windows with a large slope error
  have hneg : (n:ℝ)^(-(1/3):ℝ) = 1/cube n := by
    rw [Real.rpow_neg hn'.le]; exact (one_div _).symm
  rw [hneg] at W3
  obtain ⟨ν, hν, hνW⟩ := exists_window_error (d := fun y => |deriv (g n) y - deriv f y|)
    (by positivity) (W2 n) W3
  have hfc := h.ac.continuousOn
  rw [uIcc_of_le zero_le_one] at hfc
  obtain ⟨S, hScard, hbad⟩ := bad_pieces (T := cube n) (W := W n) (ν := ν) hfc h.nonneg hhi
    hfd hac.intervalIntegrable_deriv (hri n) hν (W1 n) (W2 n) t1 hc hνW hG1
    (fun p hp => (hG p hp).2.1) (hD n hn).2
  have hScard' : (S.card:ℝ) ≤ ς*cube n := by
    refine hScard.trans ?_
    calc κ*cube n*(∫ x in (0:ℝ)..1, min 1 (W n x)) ≤ κ*cube n*(ς/κ) :=
          mul_le_mul_of_nonneg_left e4 (by positivity)
      _ = _ := by field_simp
  have hcount := contacts_card (f := f) (K := K) (G := G) (D := D n) (S := S) (T := cube n)
    hB hX hinj h.dens.cont (M := M) (fun x => by simp only [M]; linarith [hhi' x]) hM hβ1 hT0 hc₁
    (fun p hp => ⟨(hG p hp).2.1, (hG p hp).2.2⟩)
    (fun P N u v h a hP hN => hgain X (g n) P (τ n) N u v h a hac hP hN) hbad
  -- collect the terms
  rw [cube_sq]
  have hsum : ∑ q ∈ K, (badUps f X B β (cube n) (D n) S q : ℝ) ≤ ε/8*cube n^2 := by
    have h1 (q) (hq : q ∈ K) : (badUps f X B β (cube n) (D n) S q : ℝ) ≤ εK*cube n^2 := by
      have h2 := w3 q hq B (hEx.mono (((min_le_right _ _).trans (min_le_right _ _)).trans
        (hee q hq))) β (hββ q hq) S
        (hScard'.trans (mul_le_mul_of_nonneg_right (hςς q hq) hT0.le))
      rw [cube_sq] at h2
      exact h2
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simp only [εK]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have s1 := w2 B (hEx.mono ((min_le_right _ _).trans (min_le_left _ _)))
  rw [cube_sq] at s1
  have big {A : ℝ} (hA : 8*A/ε ≤ cube n) : A*cube n ≤ ε/8*cube n^2 := by
    rw [div_le_iff₀ hε] at hA
    have := mul_le_mul_of_nonneg_right hA hT0.le
    linarith
  have s3 : 6*(G.card:ℝ) ≤ ε/8*cube n^2 :=
    le_trans (le_mul_of_one_le_right (by positivity) t1) (big t2)
  have s4 : 4*(n*histLoss f X B)/M ≤ ε/8*cube n^2 := by
    refine le_trans ?_ (big t3)
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hM.le
    linarith
  have s5 : 2*cube n ≤ ε/8*cube n^2 := big (by norm_num; exact t4)
  have s6 : 2*(n:ℝ)^3*τ n/c₁ ≤ ε/8*cube n^2 := by
    rw [cube_seven] at t5
    have e6 : (n:ℝ)^3 = cube n^2*cube n^7 := by rw [← cube_pow n]; ring
    rw [div_le_iff₀ hc₁, e6]
    have := mul_le_mul_of_nonneg_left t5 (sq_nonneg (cube n))
    linarith
  rw [ups_eq hB.1 hX hinj]
  push_cast
  have s7 : 0 ≤ ε*cube n^2 := by positivity
  linarith

end OracleCount.AlmostSure
