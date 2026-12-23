module

public import SharpCount.DeficitEvents
public import SharpCount.DeficitSlope
import Mathlib.Tactic

/-! # The deficit (Lemma 8)

For all near fits to a pilot with good slopes the number of up-crossings is at most the number of
occupied bins plus ε n^{2/3}. The difference is the number of contacts, and these are counted by
`contacts_card`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ}

/-- The loss on an interval is at most the loss. -/
theorem loss_interval (h : H1Density f) {n : ℕ} (X : Fin n → ℝ) {B : Bins}
    (hB : FreePartition B) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    (∫ x in l..r, (histogram X B x - f x)^2) ≤ histLoss f X B := by
  rw [← loss_ext hl hlr hr, ← histLoss_ext]
  have hc := h.dens.cont
  exact intervalIntegral.integral_mono_interval hl hlr hr (ae_of_all _ fun _ => sq_nonneg _)
    (hB.integrate X (fun c z => (c - ext f z)^2) fun c => by fun_prop).1

/-- The maximum of a density, as a positive bound for its extension. -/
theorem exists_max (h : H1Density f) : ∃ hi : ℝ, 0 < hi ∧ (∀ x ∈ Icc (0:ℝ) 1, f x ≤ hi) ∧
    ∀ x, ext f x ≤ hi := by
  obtain ⟨hi, hhi⟩ := upper_bound h le_rfl le_rfl
  have h1 : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ max hi 1 := fun x hx => (hhi x hx).trans (le_max_left _ _)
  exact ⟨max hi 1, by positivity, h1, fun x => h1 _ (clip_mem x)⟩

/-- **Lemma 8.** -/
theorem deficit (h : H1Density f)
    {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : CloseP f g)
    (hs : SlopeClose f g) {τ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    WHP f fun n X => ∀ B, PilotNear (g n X) X B (τ n) →
      (ups X B univ : ℝ) ≤ occupied X B + ε * (n:ℝ)^(2/3:ℝ) := by
  classical
  refine WHP.of_mostly fun δ hδ => ?_
  obtain ⟨hi, hhi0, hhi, hhi'⟩ := exists_max h
  obtain ⟨r, ν, W, hS⟩ := hs
  -- the intervals K, then the constants of the sample scale
  obtain ⟨K, hK, hreg⟩ := exists_good h (show 0 < ε/8*(δ/4) by positivity)
  obtain ⟨M₀, hM₀, hbud⟩ := budget_tight h (show 0 < δ/4 by positivity)
  let εK := ε/(8*(K.card+1))
  have hεK : 0 < εK := by positivity
  have hev (q : ℝ × ℝ) (hq : q ∈ K) := interval_events h (hK q hq).1 (hK q hq).2.1 (hK q hq).2.2.1
    (hK q hq).2.2.2 (show 1 ≤ M₀+1 by linarith) hεK (show 0 < δ/(4*(K.card+1)) by positivity)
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
  let e := min 1 (ε/(8*(C+1)))
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : C*e ≤ ε/8 := by
    have h3 : e ≤ ε/(8*(C+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    nlinarith
  -- the small set for f' and the deterministic part of the slope error
  have hfd := h.ac.intervalIntegrable_deriv
  have hDex (n : ℕ) : ∃ D : Finset (ℝ × ℝ), 0 < n → volume.real (⋃ p ∈ D, Icc p.1 p.2) ≤
      32/c*((∫ x in (0:ℝ)..1, r n x) + ∑ p ∈ G, ∫ x in p.1..p.2, |deriv f x - a p|) ∧
      ∀ p ∈ G, ∀ u v, p.1 ≤ u → v ≤ p.2 → 2/(n*M) ≤ v-u → ¬ Icc u v ⊆ (⋃ p ∈ D, Icc p.1 p.2) →
        (∫ x in u..v, (|deriv f x - a p| + r n x)) ≤ c/8*(v-u) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨∅, fun h => (lt_irrefl _ h).elim⟩
    · have hn' : (0:ℝ) < n := by exact_mod_cast hn
      obtain ⟨D, hD⟩ := exists_slope_set hfd (hS.r_nonneg n) (hS.r_int n) hc
        (show 0 < 2/(n*M) by positivity) hG1
      exact ⟨D, fun _ => hD⟩
  choose D hD using hDex
  have hDsmall : ∀ᶠ n in atTop, volume.real (⋃ p ∈ D n, Icc p.1 p.2) ≤ δ₀ := by
    filter_upwards [hS.r_lim.eventually_le_const (show 0 < δ₀/64*c by positivity),
      eventually_gt_atTop 0] with n h1 hn
    refine (hD n hn).1.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hc]
    linarith
  -- the events
  have m1 : Mostly f (δ/4) fun n X => ∀ B e, Excess f X B e →
      (ups X B (⋃ p ∈ G, Icc p.1 p.2)ᶜ : ℝ) ≤ ε/8*(n:ℝ)^(2/3:ℝ) + C*e*(n:ℝ)^(2/3:ℝ) :=
    Mostly.of_mean (P := fun n X v => ∀ B e, Excess f X B e →
      (ups X B (⋃ p ∈ G, Icc p.1 p.2)ᶜ : ℝ) ≤ v + C*e*(n:ℝ)^(2/3:ℝ)) (by positivity)
      (fun n X a b hab hP B e hB => (hP B e hB).trans (by linarith)) h hthin
  have m2 : Mostly f (δ/4) fun n X => Budget f M₀ n X := Mostly.of_bad hbud
  have m3 := Mostly.ball K (f := f) (δ := δ/(4*(K.card+1)))
    (P := fun q n X => ∀ B, FreePartition B →
      n * (∫ x in q.1..q.2, (histogram X B x - f x)^2) ≤ (M₀+1)*(n:ℝ)^(1/3:ℝ) →
      ∀ β'' ≤ β' q, ∀ S : Finset ℝ, (S.card:ℝ) ≤ ς' q*(n:ℝ)^(1/3:ℝ) →
      (badUps f X B β'' ((n:ℝ)^(1/3:ℝ)) (D n) S q : ℝ) ≤ εK*(n:ℝ)^(2/3:ℝ))
    fun q hq => hev q hq D (hDsmall.mono fun n hn => hn.trans (hδδ q hq))
  let κ := (3*hi+1)*(2/min 1 (c/8))
  have hκ : 0 < κ := by positivity
  have w1 : WHP f fun n X => ∫ x in (0:ℝ)..1, min 1 (W n X x) ≤ ς/κ := by
    refine WHP.of_bad fun δ' hδ' => ?_
    filter_upwards [(hS.small (ς/κ) (by positivity)).eventually_le_const hδ'] with n hn
    have := sampleLaw_prob h n
    refine (measureReal_mono (fun X hX => ?_) (measure_ne_top _ _)).trans hn
    exact (not_le.mp hX).le
  have w2 := (w1.and (near_excess h hg h0 hτ he)).and (WHP.of_ae (sample_regular h))
  refine (m1.and (m2.and (m3.and (w2.mostly (show 0 < δ/4 by positivity))))).transfer ?_ ?_
  · have : K.card*(δ/(4*(K.card+1))) ≤ δ/4 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hτ' := hτ.eventually_le_const (show 0 < ε*c₁/16 by positivity)
  filter_upwards [eventually_gt_atTop 0, cube_atTop.eventually_ge_atTop 1,
    cube_atTop.eventually_ge_atTop (8*(6*G.card)/ε),
    cube_atTop.eventually_ge_atTop (8*(4*(M₀+1)/M)/ε), cube_atTop.eventually_ge_atTop (16/ε),
    hτ', hS.bound, hS.window, hgain] with n hn t1 t2 t3 t4 t5 hbound hwin hgain X
      ⟨e1, e2, e3, ⟨e4, e5⟩, hregX, _⟩ B hB
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hX (i) : X i ∈ Ioo (0:ℝ) 1 := hregX.mem i
  have hinj := reg_injective hregX
  have hT0 : 0 < cube n := by linarith
  have hEx := e5 B hB
  -- the loss
  have hL : n*histLoss f X B ≤ (M₀+1)*cube n := by
    have h1 : n*histLoss f X B ≤ n*oracleLoss f X + e*cube n := hEx.2
    have h2 := mul_le_mul_of_nonneg_right he1 hT0.le
    linarith [e2.1]
  -- the windows with a large slope error
  have hneg : (n:ℝ)^(-(1/3):ℝ) = 1/cube n := by
    rw [Real.rpow_neg hn'.le]; exact (one_div _).symm
  rw [hneg] at hwin
  have hfc := h.ac.continuousOn
  rw [uIcc_of_le zero_le_one] at hfc
  obtain ⟨S, hScard, hbad⟩ := bad_pieces (T := cube n) (W := W n X) (ν := ν n X) hfc h.nonneg hhi
    hfd (hS.ac n X).intervalIntegrable_deriv (hS.r_int n) (hbound X)
    ((hS.W_meas n).comp measurable_prodMk_left) (hS.W_nonneg n X) t1 hc
    (fun x hx y hy hxy => hwin X x hx y hy hxy) hG1 (fun p hp => (hG p hp).2.1) (hD n hn).2
  have hScard' : (S.card:ℝ) ≤ ς*cube n := by
    refine hScard.trans ?_
    calc κ*cube n*(∫ x in (0:ℝ)..1, min 1 (W n X x)) ≤ κ*cube n*(ς/κ) :=
          mul_le_mul_of_nonneg_left e4 (by positivity)
      _ = _ := by field_simp
  have hcount := contacts_card (f := f) (K := K) (G := G) (D := D n) (S := S) (T := cube n)
    hB hX hinj h.dens.cont (M := M) (fun x => by simp only [M]; linarith [hhi' x]) hM hβ1 hT0 hc₁
    (fun p hp => ⟨(hG p hp).2.1, (hG p hp).2.2⟩)
    (fun P N u v h a hP hN => hgain X (g n X) P (τ n) N u v h a (hS.ac n X) hP hN) hbad
  -- collect the terms
  rw [cube_sq]
  have hsum : ∑ q ∈ K, (badUps f X B β (cube n) (D n) S q : ℝ) ≤ ε/8*cube n^2 := by
    have h1 (q) (hq : q ∈ K) : (badUps f X B β (cube n) (D n) S q : ℝ) ≤ εK*cube n^2 := by
      have h2 := e3 q hq B hB.1 ((mul_le_mul_of_nonneg_left (loss_interval h X hB.1 (hK q hq).1
        (hK q hq).2.1.le (hK q hq).2.2.1) hn'.le).trans hL) β (hββ q hq) S
        (hScard'.trans (mul_le_mul_of_nonneg_right (hςς q hq) hT0.le))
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

end OracleCount.SharpCount
