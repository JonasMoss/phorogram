module

public import LineCount.Contacts
import Mathlib.Tactic

/-! # The deficit from near optimality between two knots

This is `SharpCount.deficit` for the density itself as the pilot, up to a factor c near one, and for
partitions of [0,1] that are near optimal only between two knots close to 0 and 1. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineCount
open GeneralPilot SharpRisk SharpCount
variable {f : ℝ → ℝ}

theorem ext_const_mul (c : ℝ) (f : ℝ → ℝ) : ext (fun x => c*f x) = fun x => c*ext f x := rfl

/-- A refinement keeps the knots. -/
theorem knot_refine {B P : Bins} {a : ℝ} (h : ∀ e ∈ P, ∃ e' ∈ B, e'.1 ≤ e.1 ∧ e.2 ≤ e'.2)
    (ha : OracleCount.IsKnot B a) : OracleCount.IsKnot P a := fun e he hlt => by
  obtain ⟨e', he', h1, h2⟩ := h e he
  exact h2.trans (ha e' he' (h1.trans_lt hlt))

/-- **The deficit.** For all partitions with small excess that are near optimal between knots a ≤ d
and b ≥ 1-d the number of up-crossings is at most the number of occupied bins plus ε n^{2/3}. -/
theorem deficit_between (h : H1Density f) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ d e : ℝ, 0 < d ∧ d ≤ 1/4 ∧ 0 < e ∧ e ≤ 1 ∧ Mostly f δ fun n X => ∀ (B : Bins) (c a b τ : ℝ),
      Excess f X B e → 1/2 ≤ c → c ≤ 2 → 0 ≤ a → a ≤ d → 1-d ≤ b → b ≤ 1 → (n:ℝ)^3*τ ≤ 1 →
      NearBetween (fun x => c*f x) X B a b τ →
      (ups X B univ : ℝ) ≤ occupied X B + ε * (n:ℝ)^(2/3:ℝ) := by
  classical
  obtain ⟨hi, hhi0, hhi, hhi'⟩ := exists_max h
  -- the ends
  obtain ⟨θ, hθ, hend⟩ := thin_region h (show 0 < ε/16*(δ/5) by positivity)
  let d := min (1/8) (θ/6)
  have hd : 0 < d := by positivity
  have hd8 : d ≤ 1/8 := min_le_left _ _
  have hdθ : 6*d ≤ θ := by
    have : d ≤ θ/6 := min_le_right _ _
    linarith
  have hend := hend (Icc (3*d) (1-3*d)) isClosed_Icc (by
      rw [frontier_Icc (by linarith)]
      exact (Set.toFinite _).measure_zero _) (by
      have h1 : posSet f \ Icc (3*d) (1-3*d) ⊆ Icc 0 (3*d) ∪ Icc (1-3*d) 1 := by
        rintro x ⟨⟨hx, -⟩, hx'⟩
        rcases lt_or_ge x (3*d) with h2 | h2
        · exact .inl ⟨hx.1, h2.le⟩
        · refine .inr ⟨?_, hx.2⟩
          by_contra! h3
          exact hx' ⟨h2, h3.le⟩
      refine (measureReal_mono h1 (measure_union_lt_top measure_Icc_lt_top
        measure_Icc_lt_top).ne).trans ((measureReal_union_le _ _).trans ?_)
      rw [Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le (by linarith)]
      linarith)
  -- the intervals K, then the constants of the sample scale
  obtain ⟨K, hK, hreg⟩ := exists_good h (show 0 < ε/8*(δ/5) by positivity)
  obtain ⟨M₀, hM₀, hbud⟩ := budget_tight h (show 0 < δ/5 by positivity)
  let εK := ε/(8*(K.card+1))
  have hεK : 0 < εK := by positivity
  have hev (q : ℝ × ℝ) (hq : q ∈ K) := interval_events h (hK q hq).1 (hK q hq).2.1 (hK q hq).2.2.1
    (hK q hq).2.2.2 (show 1 ≤ M₀+1 by linarith) hεK (show 0 < δ/(5*(K.card+1)) by positivity)
  choose! β' δ' ς' hβ' hδ' hς' hev using hev
  obtain ⟨β, hβ, hβ1, hββ⟩ := exists_common K β' hβ'
  obtain ⟨δ₀, hδ₀, -, hδδ⟩ := exists_common K δ' hδ'
  -- the good intervals G with their slopes
  obtain ⟨G, a, c, C, hc, hC, hG, hslope, hthin⟩ := hreg (δ₀/32) (by positivity)
  have hG1 (p) (hp : p ∈ G) : 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 := by
    obtain ⟨p1, -, q, hq, q1, q2⟩ := hG p hp
    exact ⟨(hK q hq).1.trans q1, p1, q2.trans (hK q hq).2.2.1⟩
  let M := 2*hi
  have hM : 0 < M := by positivity
  obtain ⟨c₁, hc₁, hgain⟩ := card_between (half_pos hc) hM hβ hβ1
  let e := min 1 (ε/(8*(C+1)))
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : C*e ≤ ε/8 := by
    have h3 : e ≤ ε/(8*(C+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    nlinarith
  -- the small set for f'
  have hfd := h.ac.intervalIntegrable_deriv
  have hr : IntervalIntegrable (fun _ : ℝ => (0:ℝ)) volume 0 1 := by simp
  have hDex (n : ℕ) : ∃ D : Finset (ℝ × ℝ), 0 < n → volume.real (⋃ p ∈ D, Icc p.1 p.2) ≤ δ₀ ∧
      ∀ p ∈ G, ∀ u v, p.1 ≤ u → v ≤ p.2 → 2/(n*M) ≤ v-u → ¬ Icc u v ⊆ (⋃ p ∈ D, Icc p.1 p.2) →
        (∫ x in u..v, (|deriv f x - a p| + 0)) ≤ c/8*(v-u) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨∅, fun h => (lt_irrefl _ h).elim⟩
    · have hn' : (0:ℝ) < n := by exact_mod_cast hn
      obtain ⟨D, hD1, hD2⟩ := exists_slope_set (r := fun _ => 0) hfd (fun _ => le_rfl) hr hc
        (show 0 < 2/(n*M) by positivity) hG1
      refine ⟨D, fun _ => ⟨hD1.trans ?_, hD2⟩⟩
      rw [intervalIntegral.integral_zero, zero_add, div_mul_eq_mul_div, div_le_iff₀ hc]
      linarith
  choose D hD using hDex
  -- the events
  have m1 : Mostly f (δ/5) fun n X => ∀ B e, Excess f X B e →
      (ups X B (⋃ p ∈ G, Icc p.1 p.2)ᶜ : ℝ) ≤ ε/8*(n:ℝ)^(2/3:ℝ) + C*e*(n:ℝ)^(2/3:ℝ) :=
    Mostly.of_mean (P := fun n X v => ∀ B e, Excess f X B e →
      (ups X B (⋃ p ∈ G, Icc p.1 p.2)ᶜ : ℝ) ≤ v + C*e*(n:ℝ)^(2/3:ℝ)) (by positivity)
      (fun n X a b hab hP B e hB => (hP B e hB).trans (by linarith)) h hthin
  have m0 : Mostly f (δ/5) fun n X => ∀ B e, Excess f X B e →
      (ups X B (Icc (3*d) (1-3*d))ᶜ : ℝ) ≤
        ε/16*(n:ℝ)^(2/3:ℝ) + ε/16*(δ/5)*e*(n:ℝ)^(2/3:ℝ) :=
    Mostly.of_mean (P := fun n X v => ∀ B e, Excess f X B e →
      (ups X B (Icc (3*d) (1-3*d))ᶜ : ℝ) ≤ v + ε/16*(δ/5)*e*(n:ℝ)^(2/3:ℝ)) (by positivity)
      (fun n X a b hab hP B e hB => (hP B e hB).trans (by linarith)) h hend
  have m2 : Mostly f (δ/5) fun n X => Budget f M₀ n X := Mostly.of_bad hbud
  have m3 := Mostly.ball K (f := f) (δ := δ/(5*(K.card+1)))
    (P := fun q n X => ∀ B, FreePartition B →
      n * (∫ x in q.1..q.2, (histogram X B x - f x)^2) ≤ (M₀+1)*(n:ℝ)^(1/3:ℝ) →
      ∀ β'' ≤ β' q, ∀ S : Finset ℝ, (S.card:ℝ) ≤ ς' q*(n:ℝ)^(1/3:ℝ) →
      (badUps f X B β'' ((n:ℝ)^(1/3:ℝ)) (D n) S q : ℝ) ≤ εK*(n:ℝ)^(2/3:ℝ))
    fun q hq => hev q hq D (by
      filter_upwards [eventually_gt_atTop 0] with n hn using (hD n hn).1.trans (hδδ q hq))
  refine ⟨d, min e (min 1 (1/δ)), hd, by linarith, by positivity,
    (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  refine (m1.and (m2.and (m3.and (m0.and ((WHP.of_ae (sample_regular h)).mostly
    (show 0 < δ/5 by positivity)))))).transfer ?_ ?_
  · have : K.card*(δ/(5*(K.card+1))) ≤ δ/5 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  filter_upwards [eventually_gt_atTop 0, cube_atTop.eventually_ge_atTop 1,
    cube_atTop.eventually_ge_atTop (8*(6*G.card)/ε),
    cube_atTop.eventually_ge_atTop (8*(4*(M₀+1)/M)/ε), cube_atTop.eventually_ge_atTop (16/ε),
    cube_atTop.eventually_ge_atTop (8*(2/c₁)/ε), cube_atTop.eventually_ge_atTop (1/d),
    hgain] with n hn t1 t2 t3 t4 t5 t6 hgain X
      ⟨e1, e2, e3, e4, hregX, _⟩ B c' a' b' τ hB' hc1 hc2 ha0 had hbd hb1 hτ hnear
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hX (i) : X i ∈ Ioo (0:ℝ) 1 := hregX.mem i
  have hinj := reg_injective hregX
  have hT0 : 0 < cube n := by linarith
  have hB : Excess f X B e := hB'.mono (min_le_left _ _)
  have hEx := hB
  -- the loss
  have hL : n*histLoss f X B ≤ (M₀+1)*cube n := by
    have h1 : n*histLoss f X B ≤ n*oracleLoss f X + e*cube n := hEx.2
    have h2 := mul_le_mul_of_nonneg_right he1 hT0.le
    linarith [e2.1]
  have hfc := h.ac.continuousOn
  rw [uIcc_of_le zero_le_one] at hfc
  obtain ⟨S, hScard, hbad⟩ := bad_pieces (T := cube n) (W := fun _ => 0) (ν := fun _ => 0)
    (r := fun _ => 0) (g := f) hfc h.nonneg hhi hfd hfd hr
    (Eventually.of_forall fun x => by simp) measurable_const (fun _ => le_rfl) t1 hc
    (fun _ _ _ _ _ => le_rfl) hG1 (fun p hp => (hG p hp).2.1) (hD n hn).2
  have hScard' : (S.card:ℝ) ≤ 0 := by simpa using hScard
  have hc0 : 0 < c' := by linarith
  have hcount := contacts_card (f := f) (g := f) (K := K) (G := G) (D := D n) (S := S)
    (T := cube n) (d := d) (U := 2) hB.1 hX hinj h.dens.cont (M := M)
    (fun x => by simp only [M]; linarith [hhi' x]) hM hβ1 hT0 hc₁
    (by rw [div_le_iff₀ hd] at t6; rw [div_le_iff₀ hT0]; linarith)
    (fun p hp => ⟨(hG p hp).2.1, (hG p hp).2.2⟩)
    (fun P N u v h' s hP hh hfine hN => by
      have k1 := knot_refine hfine hnear.1
      have k2 := knot_refine hfine hnear.2.1
      have hab : a' < b' := by linarith
      have hcont : Continuous (ext fun x => c'*f x) := by
        rw [ext_const_mul]; exact continuous_const.mul h.dens.cont
      have hacg : AbsolutelyContinuousOnInterval (fun x => c'*f x) 0 1 := by
        simpa using h.ac.const_mul c'
      refine (hgain X (fun x => c'*f x) P τ a' b' N u v h' (fun x => c'*s x) hacg hP ha0 hab hb1
        ⟨k1, k2, fun D hD => ?_⟩ fun x hx => ?_).trans (by linarith)
      · rw [inside_congr hB.1 hP ha0 hab hb1 hh ⟨hnear.1, hnear.2.1⟩ ⟨k1, k2⟩ hcont]
        exact hnear.2.2 D hD
      · obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hN x hx
        refine ⟨had.trans n1, n2.trans hbd, n3, ?_, n5, ?_, fun h0 => n7 ?_, fun h0 => n8 ?_⟩
        · rw [abs_mul, abs_of_pos hc0]; nlinarith [abs_nonneg (s x)]
        · have h1 : ∀ z, |deriv (fun x => c'*f x) z - c'*s x| = c'*|deriv f z - s x| := fun z => by
            rw [deriv_const_mul_field, ← mul_sub, abs_mul, abs_of_pos hc0]
          simp only [h1]
          rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_pos hc0]
          calc _ ≤ c'*(|s x|/4*(v x - u x)) := mul_le_mul_of_nonneg_left n6 hc0.le
            _ = _ := by ring
        · exact (pos_iff_pos_of_mul_pos h0).mp hc0
        · exact neg_of_mul_neg_right h0 hc0.le) hbad
  -- collect the terms
  rw [cube_sq]
  have hsum : ∑ q ∈ K, (badUps f X B β (cube n) (D n) S q : ℝ) ≤ ε/8*cube n^2 := by
    have h1 (q) (hq : q ∈ K) : (badUps f X B β (cube n) (D n) S q : ℝ) ≤ εK*cube n^2 := by
      have h2 := e3 q hq B hB.1 ((mul_le_mul_of_nonneg_left (loss_interval h X hB.1 (hK q hq).1
        (hK q hq).2.1.le (hK q hq).2.2.1) hn'.le).trans hL) β (hββ q hq) S
        (hScard'.trans (mul_nonneg (hς' q hq).le hT0.le))
      rw [cube_sq] at h2
      exact h2
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simp only [εK]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have s1 := e1 B e hEx
  rw [cube_sq] at s1
  have s2 := mul_le_mul_of_nonneg_right he2 (sq_nonneg (cube n))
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
  have s6 : 2/c₁ ≤ ε/8*cube n^2 :=
    le_trans (le_mul_of_one_le_right (by positivity) t1) (big t5)
  have s7 : (ups X B (Icc 0 (2*d) ∪ Icc (1-2*d) 1) : ℝ) ≤ ε/8*cube n^2 := by
    have h1 := e4 B _ hB'
    have h2 : (ups X B (Icc 0 (2*d) ∪ Icc (1-2*d) 1) : ℝ) ≤ ups X B (Icc (3*d) (1-3*d))ᶜ := by
      refine Nat.cast_le.mpr (ups_mono X B ?_)
      rintro x (hx | hx) hx'
      · linarith [hx.2, hx'.1]
      · linarith [hx.1, hx'.2]
    rw [cube_sq] at h1
    have h3 : ε/16*(δ/5)*(min e (min 1 (1/δ))) ≤ ε/16 := by
      have h4 : min e (min 1 (1/δ)) ≤ 1/δ := (min_le_right _ _).trans (min_le_right _ _)
      calc _ ≤ ε/16*(δ/5)*(1/δ) := by gcongr
        _ = ε/16*(1/5) := by field_simp
        _ ≤ _ := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (cube n))
    linarith
  rw [ups_eq hB.1 hX hinj]
  push_cast
  have s8 : 0 ≤ ε*cube n^2 := by positivity
  linarith

end OracleCount.LineCount
