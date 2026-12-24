module

public import TautString.NoiseDefs

/-! # Moments of the largest error in a window

`window_all`: the largest error √n |Γ(J)| over the intervals J in a window of probability P is at
most √(P + 1/n) Q, where every moment of Q has a bound that does not depend on n, f and the window.
This is (N) of the note for all natural powers. The method is that of `SharpRisk/Window.lean`: the
dyadic envelope bounds the error itself, so one variable Q serves for all powers. -/

open MeasureTheory ProbabilityTheory Set Real OracleCount.Dyadic
open scoped NNReal ENNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open GeneralPilot SharpRisk

/-- The compensated count has an envelope with moments of all orders. -/
private theorem max_envelope_all {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℝ} {τ : Ω → Finset ℝ} (h : MeshLaws P ε τ) :
    ∃ Q : Ω → ℝ, Measurable Q ∧ (∀ w, 0 ≤ Q w) ∧
      (∀ k : ℕ, Integrable (fun w => Q w ^ k) P ∧ (∫ w, Q w ^ k ∂P) ≤ Tube.momentBound 4 8 k) ∧
      ∀ᵐ w ∂P, ∀ t ∈ Icc (0:ℝ) 1, |preState ε (τ w) t| ≤ Q w := by
  have hy (n : ℕ) : 1 ≤ (n:ℝ)+1 := by simp
  have ht := preState_windowTail h.positive h.measurable h.law h.independent h.times
  choose G hm hp hs using fun n => window_event ht (hy n)
  let bad (n : ℕ) := (G n)ᶜ
  have hm' (n) : MeasurableSet (bad n) := (hm n).compl
  refine ⟨Tube.envelope bad 8, Tube.envelope_measurable bad hm' _,
    fun w => zero_le_one.trans (Tube.envelope_ge_one bad (by norm_num) w),
    Tube.envelope_moment bad (by norm_num) (by norm_num) hm' hp, ?_⟩
  filter_upwards [h.interior, Tube.firstGood_success bad hp] with w hw hgood
  intro t hmem
  refine ((hs _ w (not_not.mp hgood)).global (hy _) h.small (preState_zero hw) hmem).trans ?_
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ (hy _) (by norm_num)) (by norm_num)

/-- `fixed_sample_max4` for all powers. -/
private theorem fixed_sample_all :
    ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ ∀ n : ℕ, 0 < n → ∀ a b ε : ℝ, 0 ≤ a → 0 < b → a+b ≤ 1 →
      b ≤ 1/2 → 0 < ε → ε ≤ 1 → (n:ℝ)*b = 1/ε^2 →
    ∃ Q : (Fin n → ℝ) → ℝ, Measurable Q ∧ (∀ x, 0 ≤ Q x) ∧
      (∀ k : ℕ, Integrable (fun x => Q x ^ k) (iidLaw linearLaw n) ∧
        (∫ x, Q x ^ k ∂iidLaw linearLaw n) ≤ M k) ∧
      ∀ᵐ x ∂iidLaw linearLaw n, ∀ t ∈ Icc (0:ℝ) 1,
        |preState ε (windowJumps a b (sampleTimes n x)) t| ≤ Q x := by
  obtain ⟨C,hC,h⟩ := iid_transfer uniformTime
  refine ⟨fun k => |C * Tube.momentBound 4 8 k|, fun _ => abs_nonneg _, ?_⟩
  intro n hn a b ε ha hb hab hhalf he he' hr
  let P := poissonSample uniformTime (n:ℝ≥0)
  have hmesh := window_mesh_laws (n:ℝ≥0) ha hb hab he he' (by simpa using hr)
  have hle : windowField a b ≤ (inferInstance : MeasurableSpace Batch) :=
    (windowRecord_measurable hmesh).comap_le
  have hprob : IsProbabilityMeasure (P.trim hle) := by
    constructor
    rw [trim_measurableSet_eq hle (@MeasurableSet.univ _ (windowField a b)), measure_univ]
  have ht := hmesh.trim hle (fun _ _ hj => windowJumps_mem hb hj) (windowField_cells a b)
  obtain ⟨Q,hQ,hQ0,hmom,hall⟩ := @max_envelope_all Batch (windowField a b)
    (P.trim hle) hprob ε (windowJumps a b) ht
  let A := Ioc a (a+b)
  have hA : MeasurableSet A := measurableSet_Ioc
  refine ⟨fun x => Q (sampleTimes n x), (hQ.mono hle le_rfl).comp (measurable_sampleTimes _),
    fun _ => hQ0 _, fun k => ?_, ae_sampleTimes hn (ae_of_ae_trim hle hall)⟩
  have hK := hQ.pow_const k
  have hm := hK.mono hle le_rfl
  have hbnd' : (∫ w, Q w ^ k ∂P) ≤ Tube.momentBound 4 8 k :=
    (integral_trim hle hK.stronglyMeasurable).trans_le (hmom k).2
  have hind : IndepFun (fun w => (Q w ^ k, countIn A w)) (countIn Aᶜ) P :=
    indep_of_indep_of_le_left (windowRecord_indep n a hb)
      (hK.prodMk (windowField_count a b)).comap_le
  obtain ⟨hi',hbnd''⟩ := (h n hn).2 (fun w => Q w ^ k) (countIn A) (countIn Aᶜ) _
    hm (integrable_of_integrable_trim hle (hmom k).1) (fun w => pow_nonneg (hQ0 w) k)
    (measurable_countIn hA) (measurable_countIn hA.compl) (ae_of_all _ (size_partition A))
    (countIn_law uniformTime n hA.compl) (outside_rate n ha hb hab hhalf) hind
  constructor
  · have hi'' : Integrable (fun w => Q w ^ k) ((iidLaw linearLaw n).map (sampleTimes n)) := by
      rw [sampleTimes_law, integrable_map_measure hm.aestronglyMeasurable
        (measurable_draw _).aemeasurable]
      exact hi'
    exact hi''.comp_measurable (measurable_sampleTimes n)
  · rw [← integral_map (f := fun w => Q w ^ k) (measurable_sampleTimes n).aemeasurable
        hm.aestronglyMeasurable,
      sampleTimes_law, integral_map (measurable_draw _).aemeasurable hm.aestronglyMeasurable]
    exact hbnd''.trans ((mul_le_mul_of_nonneg_left hbnd' (zero_le_one.trans hC)).trans
      (le_abs_self _))

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {l r x y z p q : ℝ}

/-- `window_pairs` for all powers: a window of probability at most 1/2. -/
private theorem half_window : ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ,
    2 ≤ n → ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 → prim f q - prim f p ≤ 1/2 →
    ∃ Q : (Fin n → ℝ) → ℝ, Measurable Q ∧ (∀ X, 0 ≤ Q X) ∧
      (∀ k : ℕ, Integrable (fun X => Q X ^ k) (iidLaw (densLaw f) n) ∧
        (∫ X, Q X ^ k ∂iidLaw (densLaw f) n) ≤ M k) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ l r, p ≤ l → l ≤ r → r ≤ q →
        |n * massErr f X l r| ≤ 2 * √(n * (prim f q - prim f p) + 1) * Q X := by
  obtain ⟨M, hM, hmax⟩ := fixed_sample_all
  refine ⟨M, hM, fun f g hD n hn2 p q hp hpq hq hP => ?_⟩
  have := hD.prob
  have hn : 0 < n := by omega
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0:ℝ) < n := by linarith
  have hF0 : 0 ≤ prim f p := prim_zero.symm.trans_le (hD.mono hp)
  have hPp : 0 ≤ prim f q - prim f p := sub_nonneg.mpr (hD.mono hpq)
  let b := max (prim f q - prim f p) (1/n)
  let a := min (prim f p) (1-b)
  have hinv : 1/(n:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hn'
  have hb2 : b ≤ 1/2 := max_le hP hinv
  have hbn : 1/(n:ℝ) ≤ b := le_max_right _ _
  have hb : 0 < b := (by positivity : (0:ℝ) < 1/n).trans_le hbn
  have hnb : 1 ≤ (n:ℝ)*b := by
    calc (1:ℝ) = n*(1/n) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hbn hn0.le
  have hbP : (n:ℝ)*b ≤ n*(prim f q - prim f p) + 1 := by
    have h1 : b ≤ (prim f q - prim f p) + 1/n :=
      max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left hPp)
    calc (n:ℝ)*b ≤ n*((prim f q - prim f p) + 1/n) := mul_le_mul_of_nonneg_left h1 hn0.le
      _ = _ := by field_simp
  have ha : 0 ≤ a := le_min hF0 (by linarith)
  have hap : a ≤ prim f p := min_le_left _ _
  have hab : a + b ≤ 1 := by linarith [min_le_right (prim f p) (1-b)]
  have hF1 : prim f q ≤ 1 := (hD.mono hq).trans_eq hD.prim_one
  have haq : prim f q ≤ a + b := by
    rcases min_cases (prim f p) (1-b) with h | h
    · linarith [h.1, le_max_left (prim f q - prim f p) (1/(n:ℝ))]
    · linarith [h.1]
  let ε := (√(n*b))⁻¹
  have hs : 0 < √((n:ℝ)*b) := sqrt_pos.mpr (by positivity)
  have hε : 0 < ε := inv_pos.mpr hs
  have hε2 : ε^2 = ((n:ℝ)*b)⁻¹ := by rw [inv_pow, sq_sqrt (by positivity)]
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by rw [← sqrt_one]; exact sqrt_le_sqrt hnb)
  have hr : (n:ℝ)*b = 1/ε^2 := by rw [hε2, one_div, inv_inv]
  obtain ⟨Q, m, p0, hmom, h⟩ := hmax n hn a b ε ha hb hab hb2 hε hε1 hr
  have hrec := hD.recode_law n
  refine ⟨Q ∘ recode f, m.comp hrec.measurable, fun _ => p0 _, fun k => ⟨?_, ?_⟩, ?_⟩
  · exact hrec.integrable_comp_of_integrable (hmom k).1
  · refine le_of_eq_of_le ?_ (hmom k).2
    rw [← hrec.map_eq, integral_map hrec.measurable.aemeasurable
      (m.pow_const k).aestronglyMeasurable]; rfl
  filter_upwards [hrec.quasiMeasurePreserving.ae h, hD.reg n, hD.positive n,
    ae_ne_time hD n a] with X h1 hreg hpos hne
  rw [recode_times hreg] at h1
  have key {y : ℝ} (hy : p ≤ y) (hyq : y ≤ q) :
      |winExcess f X a y| ≤ √(n*b) * Q (recode f X) := by
    have h2 := hD.mono hy
    have h3 := (hD.mono hyq).trans haq
    have h4 := h1 ((prim f y - a)/b) ⟨div_nonneg (by linarith) hb.le, by
      rw [div_le_one hb]; linarith⟩
    rw [window_state hreg.inj hε hb hr h3, abs_mul, abs_of_pos hε, inv_mul_le_iff₀ hs] at h4
    exact h4
  intro l r hl hlr hrq
  rw [winExcess_sub hD hn hpos hne hlr (hap.trans (hD.mono hl))]
  have k1 := key hl (hlr.trans hrq)
  have k2 := key (hl.trans hlr) hrq
  refine (abs_sub _ _).trans ((add_le_add k2 k1).trans ?_)
  have h7 := mul_le_mul_of_nonneg_right (sqrt_le_sqrt hbP) (p0 (recode f X))
  change _ ≤ 2 * _ * Q (recode f X)
  linarith

/-! ### From half-open intervals to all intervals -/

theorem massErr_gam (hlr : l ≤ r) : massErr f X l r = gam f X false r - gam f X false l := by
  have h : ∀ i, (if l ≤ X i ∧ X i < r then (1:ℝ) else 0) =
      (if X i < r then 1 else 0) - if X i < l then 1 else 0 := fun i => by
    rcases lt_or_ge (X i) l with h | h
    · simp [h, h.trans_le hlr, h.not_ge]
    · simp [h, h.not_gt]
  simp only [massErr, sampleMass, gam, loCdf, Bool.false_eq_true, ite_false, h,
    Finset.sum_sub_distrib]
  ring

theorem massErr_ext (hl : l ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) :
    massErr (ext f) X l r = massErr f X l r := by
  rw [massErr, massErr, prim_clip hl, prim_clip hr]

/-- A bound for the intervals [l, r) in a window holds for all intervals, if there is no
observation at the right end. -/
theorem gapErr_of_mass (hf : H1Density f) {C : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1)
    (hX : ∀ i, X i ≠ q) (h : ∀ l r, p ≤ l → l ≤ r → r ≤ q → |massErr f X l r| ≤ C)
    (hy : y ∈ Icc p q) (hz : z ∈ Icc p q) : gapErr f X y z ≤ C := by
  have key {t : ℝ} (ht : t ∈ Icc p q) (b : Bool) {δ : ℝ} (hδ : 0 < δ) :
      ∃ s ∈ Icc p q, |gam f X false s - gam f X b t| < δ := by
    rcases b with _ | _
    · exact ⟨t, ht, by simpa using hδ⟩
    rcases ht.2.eq_or_lt with h1 | h1
    · refine ⟨t, ht, ?_⟩
      have h2 : upCdf X t = loCdf X t := by
        rw [upCdf, loCdf]; congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [(show X i ≠ t from h1 ▸ hX i).le_iff_lt]
      simpa [gam, h2] using hδ
    · have hc := prim_contOn hf t ⟨hp.trans ht.1, ht.2.trans hq⟩
      have h2 : ∀ᶠ s in 𝓝[>] t, dist (prim f s) (prim f t) < δ :=
        (Metric.continuousWithinAt_iff'.1 hc δ hδ).filter_mono (nhdsWithin_le_iff.2 (by
          filter_upwards [Ioo_mem_nhdsGT h1] with s hs
          exact ⟨(hp.trans ht.1).trans hs.1.le, hs.2.le.trans hq⟩))
      obtain ⟨s, h3, h4, h5⟩ := (h2.and ((upCdf_right X t).and (Ioo_mem_nhdsGT h1))).exists
      refine ⟨s, ⟨ht.1.trans h5.1.le, h5.2.le⟩, ?_⟩
      simp only [gam, Bool.false_eq_true, ite_false, ite_true, h4.1]
      rw [sub_sub_sub_cancel_left, abs_sub_comm]; exact h3
  refine gapErr_le fun b c => le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨s, hs, h1⟩ := key hz b (half_pos hδ)
  obtain ⟨t, ht, h2⟩ := key hy c (half_pos hδ)
  have h3 : |gam f X false s - gam f X false t| ≤ C := by
    rcases le_total t s with ho | ho
    · rw [← massErr_gam ho]; exact h t s ht.1 ho hs.2
    · rw [abs_sub_comm, ← massErr_gam ho]; exact h s t hs.1 ho ht.2
  rw [abs_lt] at h1 h2
  rw [abs_le] at h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **(N), all windows and all powers.** The largest error over the intervals in [p, q] is at most
√(nP + 1) Q / n, where P is the probability of [p, q], and E Q^k ≤ M k for every k. -/
theorem window_all : ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ ∀ f : ℝ → ℝ, H1Density f → ∀ n : ℕ,
    2 ≤ n → ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 →
    ∃ Q : (Fin n → ℝ) → ℝ, Measurable Q ∧ (∀ X, 0 ≤ Q X) ∧
      (∀ k : ℕ, Integrable (fun X => Q X ^ k) (sampleLaw f n) ∧
        (∫ X, Q X ^ k ∂sampleLaw f n) ≤ M k) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ y ∈ Icc p q, ∀ z ∈ Icc p q,
        gapErr f X y z ≤ √(n * (prim f q - prim f p) + 1) * Q X / n := by
  obtain ⟨M, hM, hw⟩ := half_window
  refine ⟨fun k => 4^k * (M k + M k), fun k => mul_nonneg (by positivity) (add_nonneg (hM k) (hM k)),
    fun f hf n hn p q hp hpq hq => ?_⟩
  have hD := hf.dens
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let F := prim (ext f)
  obtain ⟨m, hm, hmF⟩ : ∃ m ∈ Icc p q, F m = (F p + F q)/2 := by
    have h := hD.mono hpq
    have h1 : p ≤ q := hpq
    exact intermediate_value_Icc hpq (prim_cont hD.cont).continuousOn
      ⟨by change F p ≤ F q at h; linarith, by change F p ≤ F q at h; linarith⟩
  have hF0 : 0 ≤ F p := prim_zero.symm.trans_le (hD.mono hp)
  have hF1 : F q ≤ 1 := (hD.mono hq).trans_eq hD.prim_one
  have hpqF : F p ≤ F q := hD.mono hpq
  obtain ⟨Q₁, m₁, n₁, e₁, a₁⟩ := hw _ _ hD n hn p m hp hm.1 (hm.2.trans hq)
    (by change F m - F p ≤ _; linarith)
  obtain ⟨Q₂, m₂, n₂, e₂, a₂⟩ := hw _ _ hD n hn m q (hp.trans hm.1) hm.2 hq
    (by change F q - F m ≤ _; linarith)
  rw [hf.law_ext] at e₁ a₁ e₂ a₂
  have hdom (k : ℕ) (X : Fin n → ℝ) :
      (2*(Q₁ X + Q₂ X))^k ≤ 4^k * (Q₁ X ^ k + Q₂ X ^ k) := by
    rw [mul_pow, show (4:ℝ)^k = 2^k*2^k by rw [← mul_pow]; norm_num, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((add_pow_le (n₁ X) (n₂ X) k).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
      (add_nonneg (pow_nonneg (n₁ X) k) (pow_nonneg (n₂ X) k))
  have hQm : Measurable fun X => 2*(Q₁ X + Q₂ X) := (m₁.add m₂).const_mul 2
  have hi (k : ℕ) := ((e₁ k).1.add (e₂ k).1).const_mul (4^k)
  have hQi (k : ℕ) : Integrable (fun X => (2*(Q₁ X + Q₂ X))^k) (sampleLaw f n) :=
    (hi k).mono' (hQm.pow_const k).aestronglyMeasurable (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (pow_nonneg (by linarith [n₁ X, n₂ X]) k)]; exact hdom k X)
  refine ⟨fun X => 2*(Q₁ X + Q₂ X), hQm, fun X => by linarith [n₁ X, n₂ X], fun k =>
    ⟨hQi k, (integral_mono (hQi k) (hi k) (hdom k)).trans ?_⟩, ?_⟩
  · rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (integral_add (e₁ k).1 (e₂ k).1).trans_le (add_le_add (e₁ k).2 (e₂ k).2)
  have hne := ae_ne_time hD n (F q)
  rw [hf.law_ext] at hne
  filter_upwards [a₁, a₂, hne] with X h1 h2 h3 y hy z hz
  refine gapErr_of_mass hf hp hq (fun i hi => h3 i (congrArg F hi)) (fun l r hl hlr hr => ?_) hy hz
  have hrange {t : ℝ} (h4 : p ≤ t) (h5 : t ≤ q) : t ∈ Icc (0:ℝ) 1 := ⟨hp.trans h4, h5.trans hq⟩
  rw [← prim_clip (hrange hpq le_rfl), ← prim_clip (hrange le_rfl hpq),
    ← massErr_ext (hrange hl (hlr.trans hr)) (hrange (hl.trans hlr) hr), le_div_iff₀ hn0, mul_comm]
  change _ ≤ √(n*(F q - F p) + 1) * _
  rw [← abs_of_pos hn0, ← abs_mul, abs_of_pos hn0]
  have s1 : √(n*(F m - F p) + 1) ≤ √(n*(F q - F p) + 1) :=
    sqrt_le_sqrt (by gcongr; exact hD.mono hm.2)
  have s2 : √(n*(F q - F m) + 1) ≤ √(n*(F q - F p) + 1) :=
    sqrt_le_sqrt (by gcongr; exact hD.mono hm.1)
  have t1 := mul_le_mul_of_nonneg_right s1 (n₁ X)
  have t2 := mul_le_mul_of_nonneg_right s2 (n₂ X)
  have p1 := mul_nonneg (sqrt_nonneg (n*(F q - F p) + 1)) (n₁ X)
  have p2 := mul_nonneg (sqrt_nonneg (n*(F q - F p) + 1)) (n₂ X)
  rcases le_total r m with h | h
  · have := h1 l r hl hlr h
    change _ ≤ 2*√(n*(F m - F p) + 1)*_ at this
    linarith
  rcases le_total m l with h' | h'
  · have := h2 l r h' hlr hr
    change _ ≤ 2*√(n*(F q - F m) + 1)*_ at this
    linarith
  have h4 := h1 l m hl h' le_rfl
  have h5 := h2 m r le_rfl h hr
  change _ ≤ 2*√(n*(F m - F p) + 1)*_ at h4
  change _ ≤ 2*√(n*(F q - F m) + 1)*_ at h5
  have h6 : massErr (ext f) X l r = massErr (ext f) X l m + massErr (ext f) X m r := by
    rw [massErr_gam h', massErr_gam h, massErr_gam hlr]; ring
  rw [h6, mul_add]
  refine (abs_add_le _ _).trans ?_
  linarith

end OracleCount.TautString
