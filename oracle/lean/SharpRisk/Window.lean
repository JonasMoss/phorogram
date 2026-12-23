module

public import SharpRisk.Basic
public import Count.FixedSample

/-! # Window maxima

The largest count error over all subintervals of a window has a fourth moment of the order of the
squared expected count. The constant does not depend on the density. This is Lemma 5 of the note.
The first two theorems repeat `Count/WindowMax.lean` with fourth powers. -/

open MeasureTheory ProbabilityTheory Set Real OracleCount.Dyadic
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount

/-- The fourth power of the compensated count has an integrable envelope. -/
private theorem MeshLaws.max_envelope4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℝ} {τ : Ω → Finset ℝ} (h : MeshLaws P ε τ) :
    ∃ K : Ω → ℝ, Measurable K ∧ (∀ w, 0 ≤ K w) ∧ Integrable K P ∧
      (∫ w, K w ∂P) ≤ Tube.momentBound 4 4096 1 ∧
      ∀ᵐ w ∂P, ∀ t ∈ Icc (0:ℝ) 1, (preState ε (τ w) t)^4 ≤ K w := by
  have hy (n : ℕ) : 1 ≤ (n:ℝ)+1 := by simp
  have ht := preState_windowTail h.positive h.measurable h.law h.independent h.times
  choose G hm hp hs using fun n => window_event ht (hy n)
  let bad (n : ℕ) := (G n)ᶜ
  have hm' (n) : MeasurableSet (bad n) := (hm n).compl
  have hmom := Tube.envelope_moment bad (by norm_num : (0:ℝ) ≤ 4)
    (by norm_num : (0:ℝ) ≤ 4096) hm' hp 1
  simp only [pow_one] at hmom
  refine ⟨Tube.envelope bad 4096, Tube.envelope_measurable bad hm' _,
    fun w => zero_le_one.trans (Tube.envelope_ge_one bad (by norm_num) w), hmom.1, hmom.2, ?_⟩
  filter_upwards [h.interior, Tube.firstGood_success bad hp] with w hw hgood
  intro t hmem
  let n := Tube.firstGood bad w
  have hd := (hs n w (not_not.mp hgood)).global (hy n) h.small (preState_zero hw) hmem
  calc
    _ = |preState ε (τ w) t|^4 := by rw [show 4 = 2*2 by norm_num, pow_mul, pow_mul, sq_abs]
    _ ≤ (8*((n:ℝ)+1))^4 := pow_le_pow_left₀ (abs_nonneg _) hd 4
    _ = 4096 * ((n:ℝ)+1)^4 := by ring
    _ ≤ 4096 * ((n:ℝ)+1)^12 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hy n) (by norm_num)) (by norm_num)

/-- Fourth moment version of `fixed_sample_max`, uniform in n and in the window. -/
theorem fixed_sample_max4 :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 0 < n → ∀ a b ε : ℝ, 0 ≤ a → 0 < b → a+b ≤ 1 → b ≤ 1/2 →
      0 < ε → ε ≤ 1 → (n:ℝ)*b = 1/ε^2 →
    ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ x, 0 ≤ K x) ∧ Integrable K (iidLaw linearLaw n) ∧
      (∫ x, K x ∂iidLaw linearLaw n) ≤ M ∧
      ∀ᵐ x ∂iidLaw linearLaw n, ∀ t ∈ Icc (0:ℝ) 1,
        (preState ε (windowJumps a b (sampleTimes n x)) t)^4 ≤ K x := by
  obtain ⟨C,hC,h⟩ := iid_transfer uniformTime
  refine ⟨|C * Tube.momentBound 4 4096 1|, abs_nonneg _, ?_⟩
  intro n hn a b ε ha hb hab hhalf he he' hr
  let P := poissonSample uniformTime (n:ℝ≥0)
  have hmesh := window_mesh_laws (n:ℝ≥0) ha hb hab he he' (by simpa using hr)
  have hle : windowField a b ≤ (inferInstance : MeasurableSpace Batch) :=
    (windowRecord_measurable hmesh).comap_le
  have hprob : IsProbabilityMeasure (P.trim hle) := by
    constructor
    rw [trim_measurableSet_eq hle (@MeasurableSet.univ _ (windowField a b)), measure_univ]
  have ht := hmesh.trim hle (fun _ _ hj => windowJumps_mem hb hj) (windowField_cells a b)
  obtain ⟨K,hK,hK0,hi,hbnd,hall⟩ := @MeshLaws.max_envelope4 Batch (windowField a b)
    (P.trim hle) hprob ε (windowJumps a b) ht
  have hm := hK.mono hle le_rfl
  have hbnd' : (∫ w, K w ∂P) ≤ Tube.momentBound 4 4096 1 :=
    (integral_trim hle hK.stronglyMeasurable).trans_le hbnd
  let A := Ioc a (a+b)
  have hA : MeasurableSet A := measurableSet_Ioc
  have hind : IndepFun (fun w => (K w, countIn A w)) (countIn Aᶜ) P :=
    indep_of_indep_of_le_left (windowRecord_indep n a hb)
      (hK.prodMk (windowField_count a b)).comap_le
  obtain ⟨hi',hbnd''⟩ := (h n hn).2 K (countIn A) (countIn Aᶜ) _
    hm (integrable_of_integrable_trim hle hi) hK0 (measurable_countIn hA)
    (measurable_countIn hA.compl) (ae_of_all _ (size_partition A))
    (countIn_law uniformTime n hA.compl) (outside_rate n ha hb hab hhalf) hind
  refine ⟨fun x => K (sampleTimes n x), hm.comp (measurable_sampleTimes _), fun _ => hK0 _,
    ?_, ?_, ae_sampleTimes hn (ae_of_ae_trim hle hall)⟩
  · have hi'' : Integrable K ((iidLaw linearLaw n).map (sampleTimes n)) := by
      rw [sampleTimes_law, integrable_map_measure hm.aestronglyMeasurable
        (measurable_draw _).aemeasurable]
      exact hi'
    exact hi''.comp_measurable (measurable_sampleTimes n)
  · rw [← integral_map (measurable_sampleTimes n).aemeasurable hm.aestronglyMeasurable,
      sampleTimes_law, integral_map (measurable_draw _).aemeasurable hm.aestronglyMeasurable]
    exact hbnd''.trans ((mul_le_mul_of_nonneg_left hbnd' (zero_le_one.trans hC)).trans
      (le_abs_self _))

namespace SharpRisk
open scoped Classical
variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {a b x ε : ℝ}

/-- Observations between a and F(x) in probability time, minus their expected number. -/
def winExcess (f : ℝ → ℝ) (X : Fin n → ℝ) (a x : ℝ) : ℝ :=
  (∑ i, if a < prim f (X i) ∧ prim f (X i) < prim f x then (1:ℝ) else 0) - n*(prim f x - a)

/-- The window [a, a+b] of probability time. -/
theorem window_state (hinj : Function.Injective (times f X).2) (hε : 0 < ε) (hb : 0 < b)
    (hn : (n:ℝ)*b = 1/ε^2) (hx : prim f x ≤ a + b) :
    preState ε (windowJumps a b (times f X)) ((prim f x - a)/b) = ε*winExcess f X a x := by
  have h1 : (∑ s ∈ windowJumps a b (times f X), if s < (prim f x - a)/b then (1:ℝ) else 0) =
      ∑ i, if a < prim f (X i) ∧ prim f (X i) < prim f x then (1:ℝ) else 0 := by
    rw [windowJumps, ite_eq_left hinj, Finset.sum_image, Finset.sum_filter]
    · refine Finset.sum_congr rfl fun i _ => ?_
      change (if prim f (X i) ∈ Ioc a (a+b) then
        (if (prim f (X i) - a)/b < (prim f x - a)/b then (1:ℝ) else 0) else 0) = _
      have h2 : (prim f (X i) - a)/b < (prim f x - a)/b ↔ prim f (X i) < prim f x := by
        rw [div_lt_div_iff_of_pos_right hb, sub_lt_sub_iff_right]
      simp only [h2, mem_Ioc]
      by_cases h3 : a < prim f (X i) <;> by_cases h4 : prim f (X i) < prim f x
      · have : prim f (X i) ≤ a+b := h4.le.trans hx
        rw [ite_eq_left ⟨h3, this⟩, ite_eq_left h4, ite_eq_left ⟨h3, h4⟩]
      all_goals simp [h3, h4]
    · intro i _ j _ hij
      refine hinj ?_
      have : (prim f (X i) - a)/b = (prim f (X j) - a)/b := hij
      rw [div_left_inj₀ hb.ne', sub_left_inj] at this
      exact this
  have h2 : (n:ℝ) = 1/ε^2/b := by rw [← hn]; field_simp
  rw [preState, h1, winExcess, h2]
  field_simp

/-- The count error of an interval is a difference of two values of `winExcess`. -/
theorem winExcess_sub (hD : Dens f g) (hn : 0 < n) (hpos : ∀ i, 0 < f (X i))
    (hne : ∀ i, prim f (X i) ≠ a) {l r : ℝ} (hlr : l ≤ r) (ha : a ≤ prim f l) :
    n * massErr f X l r = winExcess f X a r - winExcess f X a l := by
  have : (n:ℝ) ≠ 0 := by positivity
  have h1 : (∑ i, if l ≤ X i ∧ X i < r then (1:ℝ) else 0) =
      (∑ i, if a < prim f (X i) ∧ prim f (X i) < prim f r then (1:ℝ) else 0) -
        ∑ i, if a < prim f (X i) ∧ prim f (X i) < prim f l then (1:ℝ) else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hD.lt_iff' (hpos i)]
    by_cases h : X i < l
    · simp [h, h.trans_le hlr, h.not_ge]
    · have h2 : a < prim f (X i) :=
        (ha.trans (hD.mono (not_lt.mp h))).lt_of_ne (hne i).symm
      simp [h, h2, not_lt.mp h]
  rw [massErr, sampleMass, winExcess, winExcess, h1]
  field_simp
  ring

/-- Almost surely no observation sits at a given probability time. -/
theorem ae_ne_time (hD : Dens f g) (n : ℕ) (a : ℝ) :
    ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ i, prim f (X i) ≠ a := by
  have := hD.prob
  refine ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => densLaw f) i).quasiMeasurePreserving.ae
      (p := fun x => prim f x ≠ a) ?_
  have h3 : ∀ᵐ x ∂uniformTime, x ≠ a := ae_restrict_of_ae (Measure.ae_ne volume _)
  rw [← hD.map] at h3
  exact ae_of_ae_map (prim_cont hD.cont).measurable.aemeasurable h3

/-- Fourth moment of the largest count error over all subintervals of a window. -/
theorem window_pairs : ∃ M : ℝ, 1 ≤ M ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n →
    ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 → prim f q - prim f p ≤ 1/2 →
    ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ X, 0 ≤ K X) ∧ Integrable K (iidLaw (densLaw f) n) ∧
      (∫ X, K X ∂iidLaw (densLaw f) n) ≤ M * (n * (prim f q - prim f p) + 1)^2 ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ l r, p ≤ l → l ≤ r → r ≤ q →
        (n * massErr f X l r)^4 ≤ K X := by
  obtain ⟨M, hM, hmax⟩ := fixed_sample_max4
  refine ⟨16*M+1, by linarith, fun f g hD n hn2 p q hp hpq hq hP => ?_⟩
  have := hD.prob
  have hn : 0 < n := by omega
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0:ℝ) < n := by linarith
  have hF0 : 0 ≤ prim f p := prim_zero.symm.trans_le (hD.mono hp)
  have hF1 : prim f q ≤ 1 := (hD.mono hq).trans_eq hD.prim_one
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
  obtain ⟨K, m, p0, i, e, h⟩ := hmax n hn a b ε ha hb hab hb2 hε hε1 hr
  have hrec := hD.recode_law n
  have hi : Integrable (K ∘ recode f) (iidLaw (densLaw f) n) := hrec.integrable_comp_of_integrable i
  have he : (∫ X, (K ∘ recode f) X ∂iidLaw (densLaw f) n) ≤ M := by
    refine le_of_eq_of_le ?_ e
    rw [← hrec.map_eq, integral_map hrec.measurable.aemeasurable m.aestronglyMeasurable]; rfl
  refine ⟨fun X => 16*(n*b)^2*(K ∘ recode f) X, (m.comp hrec.measurable).const_mul _,
    fun X => mul_nonneg (by positivity) (p0 _), hi.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul]
    have h1 : ((n:ℝ)*b)^2 ≤ (n*(prim f q - prim f p) + 1)^2 :=
      pow_le_pow_left₀ (by positivity) hbP 2
    calc _ ≤ 16*((n:ℝ)*b)^2*M := mul_le_mul_of_nonneg_left he (by positivity)
      _ = 16*M*((n:ℝ)*b)^2 := by ring
      _ ≤ (16*M+1)*((n:ℝ)*b)^2 := by nlinarith [sq_nonneg ((n:ℝ)*b)]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  filter_upwards [hrec.quasiMeasurePreserving.ae h, hD.reg n, hD.positive n,
    ae_ne_time hD n a] with X h1 hreg hpos hne
  rw [recode_times hreg] at h1
  have key {y : ℝ} (hy : p ≤ y) (hyq : y ≤ q) :
      winExcess f X a y ^ 4 ≤ (n*b)^2*K (recode f X) := by
    have h2 := hD.mono hy
    have h3 := (hD.mono hyq).trans haq
    have h4 := h1 ((prim f y - a)/b) ⟨div_nonneg (by linarith) hb.le, by
      rw [div_le_one hb]; linarith⟩
    rw [window_state hreg.inj hε hb hr h3] at h4
    have h5 : ((n:ℝ)*b)^2*ε^4 = 1 := by
      rw [show ε^4 = (ε^2)^2 by ring, hε2]; field_simp
    calc winExcess f X a y ^ 4 = ((n:ℝ)*b)^2*ε^4*winExcess f X a y ^ 4 := by rw [h5, one_mul]
      _ = ((n:ℝ)*b)^2*(ε*winExcess f X a y)^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  intro l r hl hlr hrq
  rw [winExcess_sub hD hn hpos hne hlr (hap.trans (hD.mono hl))]
  have k1 := key hl (hlr.trans hrq)
  have k2 := key (hl.trans hlr) hrq
  change _ ≤ 16*((n:ℝ)*b)^2*K (recode f X)
  have k3 (u v : ℝ) : (u - v)^4 ≤ 8*(u^4 + v^4) := by
    have h6 : (u-v)^2 ≤ 2*(u^2+v^2) := by nlinarith [sq_nonneg (u+v)]
    calc (u-v)^4 = ((u-v)^2)^2 := by ring
      _ ≤ (2*(u^2+v^2))^2 := pow_le_pow_left₀ (sq_nonneg _) h6 2
      _ ≤ _ := by nlinarith [sq_nonneg (u^2-v^2)]
  linarith [k3 (winExcess f X a r) (winExcess f X a l)]

end SharpRisk
end OracleCount
