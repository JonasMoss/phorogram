import Greedy.GrownTameLaw
import Greedy.GrownTinyLow

/-!
# Upper bounds for very small least widths

The matching half of GrownTinyLow.lean, for densities whose derivative has no zero. `tiny_up`: with
w ≤ n^(-1-ε) the best pruning has expected loss at most a constant times (D/n)^(2/3), where
D = 1/(nw) for least squares and D = log(1/(nw)) for the likelihood. No least width in this range is
excluded, and one bound holds for all of them.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised OracleCount.TautString OracleCount.StringSlope

variable {f g F : ℝ → ℝ} {b B K κ : ℝ}

theorem sum_const {X : List ℝ} (c : ℝ) (T : Tree X) (l r : Cut X) :
    T.sum (fun _ _ => c) l r = T.leaves*c := by
  induction T generalizing l r with
  | leaf => simp [Tree.sum, Tree.leaves]
  | node d L R hL hR => simp only [Tree.sum, Tree.leaves, hL, hR]; push_cast; ring

/-- The loss of the histogram with one bin. -/
theorem root_loss (hD : Dens F g) (h1 : prim F 1 = 1) {n : ℕ} (hn : 0 < n) {Y : Fin n → ℝ}
    {l r : Cut (List.ofFn Y)} (hR : Root l r) :
    treeLoss F l .leaf r ≤ ∫ x in (0:ℝ)..1, g x^2 := by
  have a1 := bin_loss hD (l := l) (r := r) (by rw [hR.left, hR.right]; exact zero_lt_one)
  have a2 : err F l r = 0 := by
    unfold err mass
    have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [hR.left, hR.right, hR.none, hR.all, h1]; simp [prim, this]
  rw [a2, hR.left, hR.right] at a1
  change loss F l [] r ≤ _
  simpa using a1

/-- **Stopping a tame tree at width about Δ^(1/3)** gives loss of order Δ^(2/3). -/
theorem tame_loss (hD : Dens F g) (hS : Shape F b B K) (hs : SlopeOn F 0 1 κ) (C : ℝ) :
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ (n : ℕ) (Y : Fin n → ℝ) (w θ Δ : ℝ)
      (s : Cut (List.ofFn Y) → Cut (List.ofFn Y) → ℝ), 0 < n → (s = lsScore ∨ s = logScore) →
      Tame F s w θ C Δ → ∀ (l r : Cut (List.ofFn Y)) (T : Tree (List.ofFn Y)), Root l r →
        Grown (realRule w) (scoreGain s) l T r →
          ∃ P, Prunes P T ∧ treeLoss F l P r ≤ K₂*Δ^(2/3:ℝ) := by
  have hb := hS.pos
  have hB := hS.one_le
  have hκ := hs.pos
  set G := ∫ x in (0:ℝ)..1, g x^2
  have hG : 0 ≤ G := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  set q := κ^2/(128*(B+1)) with hq
  have hq0 : 0 < q := by positivity
  set β := min (1/2) (q/4/(8*K^2/b+1)) with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1/2 := min_le_left _ _
  have hβ2 : 8*K^2/b*β ≤ q/4 := by
    have h1 : β*(8*K^2/b+1) ≤ q/4 := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    linarith
  set E := 1 + 2*(B+1)^2*C + 4/b + 16/b with hE
  set A := max (max 1 (2*C)) (max (max (2*C/(b/2)^2) (128*C/κ^2)) (max (E*C/(q/4)) (C/β))) with hA
  have hA1 : 1 ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hA2 : 2*C ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hA3 : 2*C ≤ A*(b/2)^2 := by
    rw [← div_le_iff₀ (by positivity)]
    exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hA4 : 128*C ≤ A*κ^2 := by
    rw [← div_le_iff₀ (by positivity)]
    exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hA5 : E*C ≤ A*(q/4) := by
    rw [← div_le_iff₀ (by positivity)]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hA6 : C ≤ A*β := by
    rw [← div_le_iff₀ (by positivity)]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hA0 : 0 < A := by linarith
  refine ⟨(G+1)*A^(2/3:ℝ), by positivity, fun n Y w θ Δ s hn hsc h l r T hR hT => ?_⟩
  have hΔ := h.Δ0
  have hC := h.C1
  have hX : List.ofFn Y ≠ [] := by
    intro e; have := congrArg List.length e; simp at this; omega
  have hlr : l.x < r.x := by rw [hR.left, hR.right]; exact zero_lt_one
  set τ := (A*Δ)^(1/3:ℝ) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ3 : τ^3 = A*Δ := by
    rw [hτ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hτ2 : A^(2/3:ℝ)*Δ^(2/3:ℝ) = τ^2 := by
    rw [hτ, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.mul_rpow hA0.le hΔ.le]; norm_num
  rw [mul_assoc, hτ2]
  have hi (a b : ℝ) : IntervalIntegrable F volume a b := hD.cont.intervalIntegrable _ _
  have hi2 (a b : ℝ) : IntervalIntegrable (fun x => F x ^ 2) volume a b :=
    (hD.cont.pow 2).intervalIntegrable _ _
  rcases lt_or_ge 1 τ with h1 | h1
  · -- one bin
    refine ⟨.leaf, .stop _, ?_⟩
    have a1 := root_loss hD hS.total hn hR
    have a3 : 1 ≤ τ^2 := one_le_pow₀ h1.le
    change loss F l [] r ≤ _
    refine a1.trans ?_
    change G ≤ _
    nlinarith
  · have hsmall {L : ℝ} (hL : τ < L) (hL1 : L ≤ 1) : A*Δ ≤ L^3 ∧ A*Δ ≤ L := by
      have h3 : τ^3 ≤ L^3 := by gcongr
      have h4 : L^3 ≤ L := pow_le_of_le_one (hτ0.trans hL).le hL1 (by norm_num)
      rw [hτ3] at h3
      exact ⟨h3, h3.trans h4⟩
    have hθ := h.θΔ
    have hwθ := h.wθ
    have hθL {L : ℝ} (hL : τ < L) (hL1 : L ≤ 1) : 2*θ ≤ L := by
      have := mul_le_mul_of_nonneg_right hA2 hΔ.le
      linarith [(hsmall hL hL1).2]
    have hcut : ∀ l c r : Cut (List.ofFn Y), 0 ≤ l.x → r.x ≤ 1 → τ < r.x-l.x →
        Best (realRule w) (scoreGain s) l c r →
        β*(r.x-l.x) ≤ c.x-l.x ∧ β*(r.x-l.x) ≤ r.x-c.x := fun l c r h0 h1 hL hb' => by
      have hL1 : r.x-l.x ≤ 1 := by linarith
      obtain ⟨s1, s2⟩ := hsmall hL hL1
      refine tame_cut h hS hs hX hsc h0 h1 (by linarith) hb' hβ1 (hθL hL hL1) ?_ ?_ hq hβ2 ?_
      · calc 2*(C*Δ) = 2*C*Δ := by ring
          _ ≤ A*(b/2)^2*Δ := by gcongr
          _ = (b/2)^2*(A*Δ) := by ring
          _ ≤ _ := by gcongr
      · calc 128*(C*Δ) = 128*C*Δ := by ring
          _ ≤ A*κ^2*Δ := by gcongr
          _ = κ^2*(A*Δ) := by ring
          _ ≤ _ := by gcongr
      · rw [← hE]
        calc E*(C*Δ) = E*C*Δ := by ring
          _ ≤ A*(q/4)*Δ := by gcongr
          _ = q/4*(A*Δ) := by ring
          _ ≤ _ := by gcongr
    have hfull : ∀ l r : Cut (List.ofFn Y), 0 ≤ l.x → r.x ≤ 1 → τ < r.x-l.x →
        ∃ c, realRule w l c r := fun l r h0 h1 hL => by
      have := hθL hL (by linarith)
      refine ⟨cutAt _ ((l.x+r.x)/2), ⟨?_, ?_⟩, ?_, ?_⟩
      · change _ < (l.x+r.x)/2; linarith
      · change (l.x+r.x)/2 < _; linarith
      · change _ ≤ (l.x+r.x)/2-_; linarith
      · change _ ≤ _-(l.x+r.x)/2; linarith
    obtain ⟨P, hP, hPl⟩ := even_tree hβ0.le (fun _ _ _ h => h.1) hcut hfull hT hR.left.ge
      hR.right.le (by rw [hR.left, hR.right]; nlinarith)
    refine ⟨P, hP, ?_⟩
    rw [treeLoss_eq (hT.legal.prune hP) (fun _ _ _ h => h.1) hlr (hi _ _) (hi2 _ _)]
    have hβτ : 0 < β*τ := by positivity
    have hCτ : C*Δ ≤ β*τ^3 := by
      rw [hτ3]
      calc C*Δ ≤ A*β*Δ := by gcongr
        _ = _ := by ring
    have hθτ : θ ≤ β*τ := by
      refine hθ.trans (hCτ.trans ?_)
      gcongr
      exact pow_le_of_le_one hτ0.le h1 (by norm_num)
    have hrange : Leaves (fun l r => 0 ≤ l.x ∧ r.x ≤ 1) l P r :=
      (hT.legal.prune hP).leaves (S := fun l r => 0 ≤ l.x ∧ r.x ≤ 1)
        (fun l c r hc h => by
          have := hc.1.1; have := hc.1.2
          exact ⟨⟨h.1, by linarith [h.2]⟩, by linarith [h.1], h.2⟩) ⟨hR.left.ge, hR.right.le⟩
    have a1 := fine_loss hD hR (W := τ) (hPl.mono fun l r h => ⟨by linarith [h.1], h.2⟩)
    have a2 : P.sum (fun l r => err F l r^2/(r.x-l.x)) l r ≤ P.sum (fun _ _ => C*Δ) l r :=
      sum_le ((hPl.and hrange).mono fun l r ⟨⟨h1, _⟩, h2, h3⟩ => by
        rw [div_le_iff₀ (by linarith)]
        exact h.long l r h2 h3 (hθτ.trans h1))
    have a3 := leaves_le (hPl.mono fun _ _ h => h.1)
    rw [hR.left, hR.right, sub_zero] at a3
    have a4 := sum_const (C*Δ) P l r
    have a5 : (P.leaves:ℝ)*(C*Δ) ≤ τ^2 := by
      calc _ ≤ (P.leaves:ℝ)*(β*τ^3) := by gcongr
        _ = P.leaves*(β*τ)*τ^2 := by ring
        _ ≤ 1*τ^2 := by gcongr
        _ = _ := one_mul _
    rw [a4] at a2
    calc _ ≤ τ^2*G + τ^2 := a1.trans (add_le_add_right (a2.trans a5) _)
      _ = _ := by ring

/-- From a bound on a likely event to a bound for the expected loss of the best pruning. -/
theorem best_risk (hf : H1Density f) : ∃ G : ℝ, 0 ≤ G ∧ ∀ (n : ℕ), 0 < n → ∀ (R p : ℝ), 0 ≤ R →
    ∀ (s : ∀ X : List ℝ, Cut X → Cut X → ℝ) (A : ∀ X : List ℝ, Rule X) (Q : (Fin n → ℝ) → Prop),
    (iidLaw (densLaw f) n).real {Y | ¬ Q Y} ≤ p →
    (∀ Y, Q Y → ∀ (l r : Cut (List.ofFn Y)) (T : Tree (List.ofFn Y)), Root l r →
      Grown (A _) (scoreGain (s _)) l T r → ∃ P, Prunes P T ∧ treeLoss (ext f) l P r ≤ R) →
    RiskLe f n (R + G*p) fun X => BestCart f (s X) (A X) := by
  have hprob : IsProbabilityMeasure (densLaw f) := by rw [← hf.law_ext]; exact hf.dens.prob
  obtain ⟨g, hD⟩ : ∃ g, Dens (ext f) g := ⟨_, hf.dens⟩
  set G := ∫ x in (0:ℝ)..1, g x^2
  have hG : 0 ≤ G := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  refine ⟨G, hG, fun n hn R p hR s A Q hp h => ?_⟩
  set μ := iidLaw (densLaw f) n
  set Z := toMeasurable μ {Y | ¬ Q Y}
  have hZ : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hZp : μ.real Z ≤ p := by
    rw [measureReal_def, measure_toMeasurable]; exact hp
  have i1 : Integrable (Z.indicator fun _ => G) μ := (integrable_const _).indicator hZ
  refine ⟨fun Y => R + Z.indicator (fun _ => G) Y, (integrable_const _).add i1, ?_, ?_⟩
  · rw [integral_add (integrable_const _) i1, integral_indicator_const _ hZ]
    simp only [integral_const, probReal_univ, smul_eq_mul]
    nlinarith
  · refine .of_forall fun Y l r P hroot ⟨T, hT, hP⟩ => ?_
    by_cases hY : Y ∈ Z
    · have a1 := hP.2 .leaf (.stop _)
      have a2 := root_loss hD hD.prim_one hn hroot
      rw [treeLoss_ext hroot] at a2
      change _ ≤ R + Z.indicator (fun _ => G) Y
      rw [indicator_of_mem hY]; linarith
    · have hQ : Q Y := by
        by_contra hQ; exact hY (subset_toMeasurable _ _ hQ)
      obtain ⟨P', h1, h2⟩ := h Y hQ l r T hroot hT
      rw [treeLoss_ext hroot] at h2
      change _ ≤ R + Z.indicator (fun _ => G) Y
      rw [indicator_of_notMem hY]; linarith [hP.2 P' h1]

/-- A derivative without a zero keeps f away from flat. -/
theorem steep_slopeOn (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (h : ∀ x ∈ Icc (0:ℝ) 1, derivWithin f (Icc 0 1) x ≠ 0) : ∃ κ, SlopeOn f 0 1 κ := by
  have hd : DifferentiableOn ℝ f (Icc 0 1) := hf.differentiableOn one_ne_zero
  set d := derivWithin f (Icc 0 1) with hdd
  have hc : ContinuousOn d (Icc 0 1) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hda : ∀ x ∈ interior (Icc (0:ℝ) 1), deriv f x = d x := fun x hx => by
    rw [interior_Icc] at hx
    exact ((hd x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).deriv
  have hdi : DifferentiableOn ℝ f (interior (Icc 0 1)) := hd.mono interior_subset
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc.abs
  have hκ : 0 < |d z| := abs_pos.mpr (h z hz)
  refine ⟨|d z|, le_rfl, zero_lt_one, le_rfl, hκ, ?_⟩
  have hsign : (∀ x ∈ Icc (0:ℝ) 1, 0 < d x) ∨ ∀ x ∈ Icc (0:ℝ) 1, d x < 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨x, hx, h1⟩, y, hy, h2⟩ := hcon
    obtain ⟨t, ht, h3⟩ := isPreconnected_Icc.intermediate_value hx hy hc ⟨h1, h2⟩
    exact h t ht h3
  rcases hsign with hp | hp
  · left
    intro x y hx hxy hy
    refine (convex_Icc 0 1).mul_sub_le_image_sub_of_le_deriv hf.continuousOn hdi (fun t ht => ?_)
      x ⟨hx, hxy.trans hy⟩ y ⟨hx.trans hxy, hy⟩ hxy
    have := interior_subset ht
    rw [hda t ht, ← abs_of_pos (hp t this)]; exact hmin this
  · right
    intro x y hx hxy hy
    have := (convex_Icc 0 1).image_sub_le_mul_sub_of_deriv_le hf.continuousOn hdi (C := -|d z|)
      (fun t ht => by
        have h4 := interior_subset ht
        have h5 : |d z| ≤ |d t| := hmin h4
        rw [abs_of_neg (hp t h4)] at h5
        rw [hda t ht]; linarith) x ⟨hx, hxy.trans hy⟩ y ⟨hx.trans hxy, hy⟩ hxy
    linarith

/-- **Rows 3 and 4 of Theorem 2, upper bounds.** Let f be a positive density with a continuous
derivative that has no zero on [0,1], and let ε > 0. For all large n and all least widths
w ≤ n^(-1-ε), the best pruning has expected loss at most K (1/(n^2 w))^(2/3) for least squares and
K (log(1/(nw))/n)^(2/3) for the likelihood. -/
theorem tiny_up (hf : SmoothDensity f) (h : ∀ x ∈ Icc (0:ℝ) 1, derivWithin f (Icc 0 1) x ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ n : ℕ, N ≤ n → ∀ w : ℝ, 0 < w →
      w ≤ (n:ℝ)^(-(1+ε)) →
        RiskLe f n (K*(1/(n^2*w))^(2/3:ℝ)) (fun _ => BestCart f lsScore (realRule w)) ∧
        RiskLe f n (K*(Real.log (1/(n*w))/n)^(2/3:ℝ))
          (fun _ => BestCart f logScore (realRule w)) := by
  obtain ⟨κ, hs₀⟩ := steep_slopeOn hf.smooth h
  obtain ⟨b, B, K, hS⟩ := hf.shape
  have hs := hs₀.ext
  have hB := hS.one_le
  set e := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  obtain ⟨C₀, hC₀, hrare⟩ := (gridErr_rare hf.h1).and hf.h1 (cluster_rare hf.h1 (B := B)
    (fun x hx => by rw [← ext_eq (f := f) hx]; exact hS.upper x hx) hB)
  obtain ⟨C₁, H₁⟩ := tame_ls hf.h1 hS he0 he1
  obtain ⟨C₂, H₂⟩ := tame_log hf.h1 hS he0 he1
  obtain ⟨K₁, hK₁, L₁⟩ := tame_loss hf.h1.dens hS hs C₁
  obtain ⟨K₂, hK₂, L₂⟩ := tame_loss hf.h1.dens hS hs C₂
  obtain ⟨G, hG, HR⟩ := best_risk hf.h1
  obtain ⟨N, hN⟩ := eventually_atTop.mp hrare
  refine ⟨K₁+K₂+G*C₀, max (max N 3) ⌈1/e⌉₊, by positivity, fun n hn w hw hwn => ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn3 : 3 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hne : 1/e ≤ n := Nat.ceil_le.mp ((le_max_right _ _).trans hn)
  have hn3' : (3:ℝ) ≤ n := by exact_mod_cast hn3
  have hn' : (0:ℝ) < n := by linarith
  have hL1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn']; linarith [Real.exp_one_lt_three]
  have hen : 1 ≤ e*n := by rwa [div_le_iff₀ he0, mul_comm] at hne
  have hD : Real.exp (e*Real.log n) ≤ 1/(n*w) := by
    have a1 : (n:ℝ)*w ≤ (n:ℝ)^(-ε) := by
      calc (n:ℝ)*w ≤ n*(n:ℝ)^(-(1+ε)) := by gcongr
        _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-(1+ε)) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hn']; congr 1; ring
    calc Real.exp (e*Real.log n) ≤ Real.exp (ε*Real.log n) := by gcongr; exact min_le_left _ _
      _ = (n:ℝ)^ε := by rw [Real.rpow_def_of_pos hn', mul_comm]
      _ = 1/(n:ℝ)^(-ε) := by rw [Real.rpow_neg hn'.le]; simp
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) a1
  have hDlog : e*Real.log n ≤ Real.log (1/(n*w)) := (Real.le_log_iff_exp_le (by positivity)).mpr hD
  have hwL : w ≤ Real.log n/n := by
    refine hwn.trans ((Real.rpow_le_rpow_of_exponent_le (y := -(1+ε)) (z := -1) (by linarith)
      (by linarith)).trans ?_)
    rw [Real.rpow_neg_one, ← one_div]; gcongr
  -- the bad event costs little
  have small {E : ℝ} (hE : e*Real.log n ≤ E) : G*(C₀/(n:ℝ)^2) ≤ G*C₀*(E/n)^(2/3:ℝ) := by
    have b1 : ((n:ℝ)^3)⁻¹ ≤ E/n := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hn']
      have b2 : e ≤ E := by nlinarith
      calc 1*(n:ℝ) ≤ (e*n)*n := by gcongr
        _ ≤ (e*n)*(n*n) := by gcongr; nlinarith
        _ = e*n^3 := by ring
        _ ≤ E*n^3 := by gcongr
    have b3 := Real.rpow_le_rpow (by positivity) b1 (show (0:ℝ) ≤ 2/3 by norm_num)
    have b4 : (((n:ℝ)^3)⁻¹)^(2/3:ℝ) = 1/(n:ℝ)^2 := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hn'.le, one_div]
      norm_num
    rw [b4] at b3
    calc _ = G*C₀*(1/(n:ℝ)^2) := by ring
      _ ≤ _ := by gcongr
  have hp := hN n hnN
  have e1 : 1/((n:ℝ)*w)/n = 1/(n^2*w) := by field_simp
  have hn0 : 0 < n := by omega
  have hE1 : e*Real.log n ≤ 1/(n*w) := by linarith [Real.add_one_le_exp (e*Real.log n)]
  have pos1 : 0 ≤ (1/((n:ℝ)*w)/n)^(2/3:ℝ) := by positivity
  have pos2 : 0 ≤ (Real.log (1/((n:ℝ)*w))/n)^(2/3:ℝ) :=
    Real.rpow_nonneg (div_nonneg (le_trans (by positivity) hDlog) hn'.le) _
  constructor
  · rw [← e1]
    refine (HR n hn0 (K₁*(1/(n*w)/n)^(2/3:ℝ)) _ (by positivity) (fun _ => lsScore)
      (fun _ => realRule w) _ hp fun Y hY l r T hR hT => ?_).mono ?_ fun _ _ _ _ h => h
    · exact L₁ n Y w _ _ _ hn0 (.inl rfl) (H₁ n hn3 Y hY.1 hY.2 w hw hwL hD) l r T hR hT
    · have := small hE1
      nlinarith [mul_nonneg hK₂ pos1]
  · refine (HR n hn0 (K₂*(Real.log (1/(n*w))/n)^(2/3:ℝ)) _ (by positivity) (fun _ => logScore)
      (fun _ => realRule w) _ hp fun Y hY l r T hR hT => ?_).mono ?_ fun _ _ _ _ h => h
    · exact L₂ n Y w _ _ _ hn0 (.inr rfl) (H₂ n hn3 Y hY.1 hY.2 w hw hwL hDlog) l r T hR hT
    · have := small hDlog
      nlinarith [mul_nonneg hK₁ pos2]

end GrownTree
