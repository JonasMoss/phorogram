module

public import AlmostSure.FewWindows

/-! # Few bins have few up-crossings

`few_bins`: for every ε there are an excess e > 0 and a fraction ς > 0 such that, with large
probability, any ς n^{1/3} bins of any partition of excess e contain together at most ε n^{2/3}
up-crossings. `few_bins_seq` is the case of o(n^{1/3}) bins, where e does not depend on the number
of bins.

The order of the constants: the intervals K, the budget M₀, the constants δ₀ and ς₀ of the
intervals in K, then the good pieces G with slopes of size at least c, then e, ϱ and ς. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f : ℝ → ℝ}

/-- **Few bins** (Lemma 10, part 2), for a small fraction of n^{1/3} bins. -/
theorem few_bins (h : H1Density f) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ e ς : ℝ, 0 < e ∧ 0 < ς ∧ Mostly f δ fun n X => ∀ B, Excess f X B e → ∀ S ⊆ B,
      (S.card:ℝ) ≤ ς*(n:ℝ)^(1/3:ℝ) →
      (ups X B (⋃ b ∈ S, Ico b.1 b.2) : ℝ) ≤ ε*(n:ℝ)^(2/3:ℝ) := by
  classical
  obtain ⟨F, hF0, -, hF⟩ := exists_max h
  -- the intervals K, then the constants of the sample scale
  obtain ⟨K, hK, hreg⟩ := exists_good h (show 0 < ε/4*(δ/3) by positivity)
  obtain ⟨M₀, hM₀, hbud⟩ := budget_tight h (show 0 < δ/3 by positivity)
  let εK := ε/(2*(K.card+1))
  have hεK : 0 < εK := by positivity
  have hev (q : ℝ × ℝ) (hq : q ∈ K) := interval_events h (hK q hq).1 (hK q hq).2.1 (hK q hq).2.2.1
    (hK q hq).2.2.2 (show 1 ≤ M₀+1 by linarith) hεK (show 0 < δ/(3*(K.card+1)) by positivity)
  choose! β' δ' ς' hβ' hδ' hς' hev using hev
  obtain ⟨δ₀, hδ₀, -, hδδ⟩ := exists_common K δ' hδ'
  obtain ⟨ς₀, hς₀, -, hςς⟩ := exists_common K ς' hς'
  -- the good intervals G with their slopes
  obtain ⟨G, a, c, C, hc, hC, hG, hslope, hthin⟩ := hreg (δ₀/32) (by positivity)
  have hG1 (p) (hp : p ∈ G) : 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 := by
    obtain ⟨p1, -, q, hq, q1, q2⟩ := hG p hp
    exact ⟨(hK q hq).1.trans q1, p1, q2.trans (hK q hq).2.2.1⟩
  let e := min 1 (ε/(4*(C+1)))
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : C*e ≤ ε/4 := by
    have h3 : e ≤ ε/(4*(C+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    nlinarith
  -- the length of short parts, and the number of bins
  let y := 80*G.card*(F+1)*(M₀+1)/(c^2*ς₀)
  have hy : 0 ≤ y := by positivity
  let ϱ := 1 + y
  have hϱ : 1 ≤ ϱ := le_add_of_nonneg_right hy
  have hϱ0 : 0 < ϱ := by linarith
  have hlong : G.card*(40*(F+1)/(c^2*ϱ^2)*(M₀+1)) ≤ ς₀/2 := by
    have h1 : y ≤ ϱ^2 := by simp only [ϱ]; nlinarith
    have h2 : 80*G.card*(F+1)*(M₀+1) ≤ ϱ^2*(c^2*ς₀) := (div_le_iff₀ (by positivity)).mp h1
    rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let ς := ς₀/(2*(G.card+1)*(F*ϱ+1))
  have hς : 0 < ς := by positivity
  have hshort : G.card*(ς*(F*ϱ+1)) ≤ ς₀/2 := by
    have h1 : ς*(F*ϱ+1) = ς₀/(2*(G.card+1)) := by simp only [ς]; field_simp
    rw [h1, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- the small set for f'
  have hfd := h.ac.intervalIntegrable_deriv
  have hDex (n : ℕ) : ∃ D : Finset (ℝ × ℝ), 0 < n → volume.real (⋃ p ∈ D, Icc p.1 p.2) ≤ δ₀ ∧
      ∀ p ∈ G, ∀ u v, p.1 ≤ u → v ≤ p.2 → ϱ/cube n ≤ v-u → ¬ Icc u v ⊆ (⋃ p ∈ D, Icc p.1 p.2) →
        (∫ x in u..v, |deriv f x - a p|) ≤ c/8*(v-u) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨∅, fun h => (lt_irrefl _ h).elim⟩
    · have hT : 0 < cube n := by unfold cube; positivity
      obtain ⟨D, h1, h2⟩ := exists_slope_set (r := fun _ => 0) hfd (fun _ => le_rfl)
        intervalIntegrable_const hc (div_pos hϱ0 hT) hG1
      refine ⟨D, fun _ => ⟨h1.trans ?_, by simpa only [add_zero] using h2⟩⟩
      rw [intervalIntegral.integral_zero, zero_add, div_mul_eq_mul_div, div_le_iff₀ hc]
      linarith
  choose D hD using hDex
  have hDsmall : ∀ᶠ n in atTop, volume.real (⋃ p ∈ D n, Icc p.1 p.2) ≤ δ₀ :=
    (eventually_gt_atTop 0).mono fun n hn => (hD n hn).1
  refine ⟨e, ς, he, hς, ?_⟩
  -- the events
  have m1 : Mostly f (δ/3) fun n X => ∀ B e, Excess f X B e →
      (ups X B (⋃ p ∈ G, Icc p.1 p.2)ᶜ : ℝ) ≤ ε/4*(n:ℝ)^(2/3:ℝ) + C*e*(n:ℝ)^(2/3:ℝ) :=
    Mostly.of_mean (P := fun n X v => ∀ B e, Excess f X B e →
      (ups X B (⋃ p ∈ G, Icc p.1 p.2)ᶜ : ℝ) ≤ v + C*e*(n:ℝ)^(2/3:ℝ)) (by positivity)
      (fun n X a b hab hP B e hB => (hP B e hB).trans (by linarith)) h hthin
  have m2 : Mostly f (δ/3) fun n X => Budget f M₀ n X := Mostly.of_bad hbud
  have m3 := Mostly.ball K (f := f) (δ := δ/(3*(K.card+1)))
    (P := fun q n X => ∀ B, FreePartition B →
      n * (∫ x in q.1..q.2, (histogram X B x - f x)^2) ≤ (M₀+1)*(n:ℝ)^(1/3:ℝ) →
      ∀ β'' ≤ β' q, ∀ S : Finset ℝ, (S.card:ℝ) ≤ ς' q*(n:ℝ)^(1/3:ℝ) →
      (badUps f X B β'' ((n:ℝ)^(1/3:ℝ)) (D n) S q : ℝ) ≤ εK*(n:ℝ)^(2/3:ℝ))
    fun q hq => hev q hq D (hDsmall.mono fun n hn => hn.trans (hδδ q hq))
  refine (m1.and (m2.and m3)).transfer ?_ ?_
  · have : K.card*(δ/(3*(K.card+1))) ≤ δ/3 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  filter_upwards [eventually_gt_atTop 0] with n hn X ⟨e1, e2, e3⟩ B hB S hS hScard
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT0 : 0 < cube n := by unfold cube; positivity
  change (S.card:ℝ) ≤ ς*cube n at hScard
  -- the loss
  have hL : n*histLoss f X B ≤ (M₀+1)*cube n := by
    have h1 : n*histLoss f X B ≤ n*oracleLoss f X + e*cube n := hB.2
    have h2 := mul_le_mul_of_nonneg_right he1 hT0.le
    linarith [e2.1]
  have hLi {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
      n*(∫ x in l..r, (histogram X B x - f x)^2) ≤ (M₀+1)*cube n :=
    (mul_le_mul_of_nonneg_left (loss_interval h X hB.1 hl hlr hr) hn'.le).trans hL
  -- the windows
  have hwin (p) (hp : p ∈ G) : ∃ P : Finset ℝ,
      (P.card:ℝ) ≤ (ς*(F*ϱ+1) + 40*(F+1)/(c^2*ϱ^2)*(M₀+1))*cube n ∧
      ∀ x ∈ Icc p.1 p.2, (∃ b ∈ S, x ∈ Ico b.1 b.2) →
        x ∈ (⋃ p ∈ D n, Icc p.1 p.2) ∨ ∃ s ∈ P, cube n*prim (ext f) x ∈ Icc s (s+1) := by
    obtain ⟨p0, p1, p2⟩ := hG1 p hp
    obtain ⟨P, h1, h2⟩ := piece_windows (X := X) (D := ⋃ p ∈ D n, Icc p.1 p.2) h.dens hF hT0
      (cube_pow n).symm hB.1 hS hc (hG p hp).2.1 hϱ p0 p1.le p2 fun u v hu hv hη hsub => by
        have huv : u ≤ v := by have := div_pos hϱ0 hT0; linarith
        refine le_trans (le_of_eq ?_) ((hD n hn).2 p hp u v hu hv hη hsub)
        rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        simp only [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from
          ⟨(p0.trans hu).trans_lt hx.1, (hx.2.trans hv).trans p2⟩)]
    rw [loss_ext p0 p1.le p2] at h1
    refine ⟨P, h1.trans ?_, h2⟩
    have h3 := mul_le_mul_of_nonneg_right hScard (show 0 ≤ F*ϱ+1 by positivity)
    have h4 := mul_le_mul_of_nonneg_left (hLi p0 p1.le p2)
      (show 0 ≤ 40*(F+1)/(c^2*ϱ^2) by positivity)
    linarith
  choose! P hP hP' using hwin
  let R := G.biUnion P
  have hR : (R.card:ℝ) ≤ ς₀*cube n := by
    have h2 : (R.card:ℝ) ≤ ∑ p ∈ G, ((P p).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
    refine (h2.trans (Finset.sum_le_sum hP)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hT0.le
    linarith
  -- every position in the bins is outside G, or bad in an interval of K
  have hsub : (⋃ b ∈ S, Ico b.1 b.2) ⊆ (⋃ p ∈ G, Icc p.1 p.2)ᶜ ∪
      ⋃ q ∈ K, (((⋃ p ∈ D n, Icc p.1 p.2) ∩ Icc q.1 q.2) ∪
        {x ∈ Icc q.1 q.2 | ∃ s ∈ R, cube n*prim f x ∈ Icc s (s+1)}) := by
    intro x hx
    by_cases hxG : x ∈ ⋃ p ∈ G, Icc p.1 p.2
    · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hxG
      obtain ⟨-, -, q, hq, q1, q2⟩ := hG p hp
      obtain ⟨p0, p1, p2⟩ := hG1 p hp
      have hxq : x ∈ Icc q.1 q.2 := ⟨q1.trans hxp.1, hxp.2.trans q2⟩
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
      refine .inr (mem_iUnion₂.mpr ⟨q, hq, ?_⟩)
      rcases hP' p hp x hxp ⟨b, hb, hxb⟩ with h1 | ⟨s, hs, h1⟩
      · exact .inl ⟨h1, hxq⟩
      · rw [SharpCount.prim_ext ⟨p0.trans hxp.1, hxp.2.trans p2⟩] at h1
        exact .inr ⟨hxq, s, Finset.mem_biUnion.mpr ⟨p, hp, hs⟩, h1⟩
    · exact .inl hxG
  have hU := ups_sub X B
  have h1 := (hU.mono hsub).trans (hU.union _ _)
  have h2 := hU.biUnion K fun q => ((⋃ p ∈ D n, Icc p.1 p.2) ∩ Icc q.1 q.2) ∪
    {x ∈ Icc q.1 q.2 | ∃ s ∈ R, cube n*prim f x ∈ Icc s (s+1)}
  have h3 (q) (hq : q ∈ K) : (ups X B (((⋃ p ∈ D n, Icc p.1 p.2) ∩ Icc q.1 q.2) ∪
      {x ∈ Icc q.1 q.2 | ∃ s ∈ R, cube n*prim f x ∈ Icc s (s+1)}) : ℝ) ≤ εK*cube n^2 := by
    refine (hU.union _ _).trans ?_
    have h4 := e3 q hq B hB.1 (hLi (hK q hq).1 (hK q hq).2.1.le (hK q hq).2.2.1) (β' q) le_rfl R
      (hR.trans (mul_le_mul_of_nonneg_right (hςς q hq) hT0.le))
    rw [cube_sq] at h4
    refine le_trans ?_ h4
    unfold badUps
    push_cast
    have : (0:ℝ) ≤ weakUps (β' q) X B (Icc q.1 q.2) := Nat.cast_nonneg _
    change _ ≤ 2*(weakUps (β' q) X B (Icc q.1 q.2):ℝ) + _ +
      (ups X B {x ∈ Icc q.1 q.2 | ∃ s ∈ R, cube n*prim f x ∈ Icc s (s+1)} : ℝ)
    linarith
  have h4 : ∑ q ∈ K, (ups X B (((⋃ p ∈ D n, Icc p.1 p.2) ∩ Icc q.1 q.2) ∪
      {x ∈ Icc q.1 q.2 | ∃ s ∈ R, cube n*prim f x ∈ Icc s (s+1)}) : ℝ) ≤ ε/2*cube n^2 := by
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simp only [εK]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h5 := e1 B e hB
  have h6 := mul_le_mul_of_nonneg_right he2 (sq_nonneg (cube n))
  rw [cube_sq] at h5 ⊢
  linarith

/-- **Few bins** (Lemma 10, part 2), for any number N n = o(n^{1/3}) of bins. The excess e does not
depend on N. -/
theorem few_bins_seq (h : H1Density f) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ ∀ N : ℕ → ℕ, Tendsto (fun n => (N n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) →
      Mostly f δ fun n X => ∀ B, Excess f X B e → ∀ S ⊆ B, S.card ≤ N n →
        (ups X B (⋃ b ∈ S, Ico b.1 b.2) : ℝ) ≤ ε*(n:ℝ)^(2/3:ℝ) := by
  obtain ⟨e, ς, he, hς, h1⟩ := few_bins h hε hδ
  refine ⟨e, he, fun N hN => h1.transfer le_rfl ?_⟩
  filter_upwards [hN.eventually_le_const hς, eventually_gt_atTop 0] with n h2 hn X hX B hB S hS hc
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := by positivity
  rw [div_le_iff₀ hT] at h2
  exact hX B hB S hS ((Nat.cast_le.mpr hc).trans h2)

end OracleCount.AlmostSure
