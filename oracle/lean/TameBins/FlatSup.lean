module

public import Count.FixedSample
public import H1Counts.Charge
public import H1Counts.Local
public import H1Counts.Public
public import TameBins.FlatTube
import Mathlib.Tactic

/-!
# High moments of the largest count error of a uniform sample

`sup_moment`: the largest error of the counts of all intervals, divided by √n, has bounded 32nd
moments. The first part of the file is a copy of the proof in `oracle/lean/Greedy/Window32.lean`,
which is not part of a library of this project and can not be imported.
-/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece
section Window
open OracleCount OracleCount.Dyadic
/-- The 32nd power of the compensated count has an integrable envelope. -/
private theorem max_envelope32 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℝ} {τ : Ω → Finset ℝ} (h : MeshLaws P ε τ) :
    ∃ K : Ω → ℝ, Measurable K ∧ (∀ w, 0 ≤ K w) ∧ Integrable K P ∧
      (∫ w, K w ∂P) ≤ Tube.momentBound 4 (8^12) 3 ∧
      ∀ᵐ w ∂P, ∀ t ∈ Icc (0:ℝ) 1, (preState ε (τ w) t)^32 ≤ K w := by
  have hy (n : ℕ) : 1 ≤ (n:ℝ)+1 := by simp
  have ht := preState_windowTail h.positive h.measurable h.law h.independent h.times
  choose G hm hp hs using fun n => window_event ht (hy n)
  let bad (n : ℕ) := (G n)ᶜ
  have hm' (n) : MeasurableSet (bad n) := (hm n).compl
  have hmom := Tube.envelope_moment bad (by norm_num : (0:ℝ) ≤ 4)
    (by positivity : (0:ℝ) ≤ 8^12) hm' hp 3
  refine ⟨fun w => (Tube.envelope bad (8^12) w)^3,
    (Tube.envelope_measurable bad hm' _).pow_const 3,
    fun w => pow_nonneg (zero_le_one.trans (Tube.envelope_ge_one bad (by norm_num) w)) 3,
    hmom.1, hmom.2, ?_⟩
  filter_upwards [h.interior, Tube.firstGood_success bad hp] with w hw hgood
  intro t hmem
  let n := Tube.firstGood bad w
  have hd := (hs n w (not_not.mp hgood)).global (hy n) h.small (preState_zero hw) hmem
  calc
    _ = |preState ε (τ w) t|^32 := by
      rw [show 32 = 2*16 by decide, pow_mul, pow_mul, sq_abs]
    _ ≤ (8*((n:ℝ)+1))^32 := pow_le_pow_left₀ (abs_nonneg _) hd 32
    _ ≤ (8*((n:ℝ)+1))^(12*3) := pow_le_pow_right₀
      (one_le_mul_of_one_le_of_one_le (by norm_num) (hy n)) (by decide)
    _ = (Tube.envelope bad (8^12) w)^3 := by
      rw [pow_mul, mul_pow]
      rfl

/-- 32nd moment version of `fixed_sample_max`, uniform in n and in the window. -/
private theorem fixed_sample_max32 :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 0 < n → ∀ a b ε : ℝ, 0 ≤ a → 0 < b → a+b ≤ 1 → b ≤ 1/2 →
      0 < ε → ε ≤ 1 → (n:ℝ)*b = 1/ε^2 →
    ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ x, 0 ≤ K x) ∧ Integrable K (iidLaw linearLaw n) ∧
      (∫ x, K x ∂iidLaw linearLaw n) ≤ M ∧
      ∀ᵐ x ∂iidLaw linearLaw n, ∀ t ∈ Icc (0:ℝ) 1,
        (preState ε (windowJumps a b (sampleTimes n x)) t)^32 ≤ K x := by
  obtain ⟨C,hC,h⟩ := iid_transfer uniformTime
  refine ⟨|C * Tube.momentBound 4 (8^12) 3|, abs_nonneg _, ?_⟩
  intro n hn a b ε ha hb hab hhalf he he' hr
  let P := poissonSample uniformTime (n:ℝ≥0)
  have hmesh := window_mesh_laws (n:ℝ≥0) ha hb hab he he' (by simpa using hr)
  have hle : windowField a b ≤ (inferInstance : MeasurableSpace Batch) :=
    (windowRecord_measurable hmesh).comap_le
  have hprob : IsProbabilityMeasure (P.trim hle) := by
    constructor
    rw [trim_measurableSet_eq hle (@MeasurableSet.univ _ (windowField a b)), measure_univ]
  have ht := hmesh.trim hle (fun _ _ hj => windowJumps_mem hb hj) (windowField_cells a b)
  obtain ⟨K,hK,hK0,hi,hbnd,hall⟩ := @max_envelope32 Batch (windowField a b)
    (P.trim hle) hprob ε (windowJumps a b) ht
  have hm := hK.mono hle le_rfl
  have hbnd' : (∫ w, K w ∂P) ≤ Tube.momentBound 4 (8^12) 3 :=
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

private theorem abs_pow32 (x : ℝ) : |x|^32 = x^32 := by
  rw [show 32 = 2*16 by decide, pow_mul, pow_mul, sq_abs]

private theorem sub_pow32 {u v A : ℝ} (hu : u^32 ≤ A) (hv : v^32 ≤ A) :
    (u-v)^32 ≤ 2^32*A := by
  have hm : (max |u| |v|)^32 ≤ A := by
    rcases max_choice |u| |v| with h|h
    · rw [h, abs_pow32]; exact hu
    · rw [h, abs_pow32]; exact hv
  have h : |u-v| ≤ 2*max |u| |v| := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  calc
    (u-v)^32 = |u-v|^32 := (abs_pow32 _).symm
    _ ≤ (2*max |u| |v|)^32 := pow_le_pow_left₀ (abs_nonneg _) h 32
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hm (by positivity)

/-- 32nd moment of the largest count error over all subintervals of a window. -/
theorem window_pairs32 : ∃ M : ℝ, 1 ≤ M ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n →
    ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 → prim f q - prim f p ≤ 1/2 →
    ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ X, 0 ≤ K X) ∧ Integrable K (iidLaw (densLaw f) n) ∧
      (∫ X, K X ∂iidLaw (densLaw f) n) ≤ M * (n * (prim f q - prim f p) + 1)^16 ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ l r, p ≤ l → l ≤ r → r ≤ q →
        (n * massErr f X l r)^32 ≤ K X := by
  obtain ⟨M, hM, hmax⟩ := fixed_sample_max32
  refine ⟨2^32*M+1, le_add_of_nonneg_left (by positivity), fun f g hD n hn2 p q hp hpq hq hP => ?_⟩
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
  refine ⟨fun X => 2^32*(n*b)^16*(K ∘ recode f) X, (m.comp hrec.measurable).const_mul _,
    fun X => mul_nonneg (by positivity) (p0 _), hi.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul]
    have h1 : ((n:ℝ)*b)^16 ≤ (n*(prim f q - prim f p) + 1)^16 :=
      pow_le_pow_left₀ (by positivity) hbP 16
    calc _ ≤ 2^32*((n:ℝ)*b)^16*M := mul_le_mul_of_nonneg_left he (by positivity)
      _ = 2^32*M*((n:ℝ)*b)^16 := by rw [mul_right_comm]
      _ ≤ (2^32*M+1)*((n:ℝ)*b)^16 :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  filter_upwards [hrec.quasiMeasurePreserving.ae h, hD.reg n, hD.positive n,
    ae_ne_time hD n a] with X h1 hreg hpos hne
  rw [recode_times hreg] at h1
  have key {y : ℝ} (hy : p ≤ y) (hyq : y ≤ q) :
      winExcess f X a y ^ 32 ≤ (n*b)^16*K (recode f X) := by
    have h2 := hD.mono hy
    have h3 := (hD.mono hyq).trans haq
    have h4 := h1 ((prim f y - a)/b) ⟨div_nonneg (by linarith) hb.le, by
      rw [div_le_one hb]; linarith⟩
    rw [window_state hreg.inj hε hb hr h3] at h4
    have h5 : ((n:ℝ)*b)^16*ε^32 = 1 := by
      rw [show 32 = 2*16 by decide, pow_mul ε, hε2, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero _ (by positivity))]
    calc winExcess f X a y ^ 32 = ((n:ℝ)*b)^16*ε^32*winExcess f X a y ^ 32 := by
          rw [h5, one_mul]
      _ = ((n:ℝ)*b)^16*(ε*winExcess f X a y)^32 := by rw [mul_pow ε, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  intro l r hl hlr hrq
  rw [winExcess_sub hD hn hpos hne hlr (hap.trans (hD.mono hl))]
  have k1 := key hl (hlr.trans hrq)
  have k2 := key (hl.trans hlr) hrq
  change _ ≤ 2^32*((n:ℝ)*b)^16*K (recode f X)
  rw [mul_assoc]
  exact sub_pow32 k2 k1

end Window

open Filter
open OracleCount (iidLaw massErr sampleMass prim)
open FreeCuts (below)

theorem prim_one' (x : ℝ) : prim (fun _ => 1) x = x := by simp [prim]

theorem mass_below {n : ℕ} (hn : 0 < n) (U : Fin n → ℝ) {l r : ℝ} (h : l ≤ r) :
    n * massErr (fun _ => 1) U l r = (below U r : ℝ) - below U l - n * (r - l) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [massErr, prim_one', prim_one', sampleMass_below U h]
  field_simp

/-- **The largest count error of a uniform sample has high moments.** -/
theorem sup_moment : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∃ q : (Fin n → ℝ) → ℝ, Measurable q ∧
    (∀ U, 0 ≤ q U) ∧ Integrable (fun U => q U ^ 32) (iidLaw uniformLaw n) ∧
    ∫ U, q U ^ 32 ∂iidLaw uniformLaw n ≤ C ∧ ∀ᵐ U ∂iidLaw uniformLaw n, ∀ l r, 0 ≤ l → l ≤ r →
      r ≤ 1 → |(below U r : ℝ) - below U l - n * (r - l)| ≤ √n * q U := by
  obtain ⟨M, hM, H⟩ := window_pairs32
  refine ⟨2^33 * M, by positivity, fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < √(n:ℝ) := sqrt_pos.2 (by linarith)
  have hs2 : √(n:ℝ)^32 = (n:ℝ)^16 := by
    rw [show 32 = 2*16 by decide, pow_mul, sq_sqrt (by linarith)]
  obtain ⟨K₁, m1, p1, i1, e1, h1⟩ := H _ _ dens_one' n hn 0 (1/2) le_rfl (by norm_num) (by norm_num)
    (by rw [prim_one', prim_one']; norm_num)
  obtain ⟨K₂, m2, p2, i2, e2, h2⟩ := H _ _ dens_one' n hn (1/2) 1 (by norm_num) (by norm_num) le_rfl
    (by rw [prim_one', prim_one']; norm_num)
  rw [dens_one] at i1 e1 h1 i2 e2 h2
  simp only [prim_one'] at e1 e2
  have hb : (n * ((1:ℝ)/2 - 0) + 1)^16 ≤ (n:ℝ)^16 := pow_le_pow_left₀ (by positivity) (by linarith) 16
  have hb' : (n * ((1:ℝ) - 1/2) + 1)^16 ≤ (n:ℝ)^16 := pow_le_pow_left₀
    (by have : (0:ℝ) ≤ 1 - 1/2 := by norm_num
        positivity) (by linarith) 16
  let W (U : Fin n → ℝ) : ℝ := 2^32 * (K₁ U + K₂ U) / n^16
  have hW (U) : 0 ≤ W U := div_nonneg (mul_nonneg (by positivity) (add_nonneg (p1 U) (p2 U)))
    (by positivity)
  have hq (U) : (W U ^ ((32:ℕ):ℝ)⁻¹)^32 = W U := Real.rpow_inv_natCast_pow (hW U) (by decide)
  have hWi : Integrable W (iidLaw uniformLaw n) := ((i1.add i2).const_mul _).div_const _
  refine ⟨fun U => W U ^ ((32:ℕ):ℝ)⁻¹, (((m1.add m2).const_mul _).div_const _).pow_const _,
    fun U => Real.rpow_nonneg (hW U) _, by simpa only [hq] using hWi, ?_, ?_⟩
  · simp only [hq]
    simp only [W]
    rw [integral_div, integral_const_mul, integral_add i1 i2, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ M)
    have := mul_le_mul_of_nonneg_left hb' (by linarith : 0 ≤ M)
    linarith
  filter_upwards [h1, h2] with U h1 h2 l r hl hlr hr
  have root {x : ℝ} {K : ℝ} (h : x^32 ≤ K) (hK : K ≤ K₁ U + K₂ U) :
      |x| ≤ √n * W U ^ ((32:ℕ):ℝ)⁻¹ / 2 := by
    rw [le_div_iff₀ two_pos]
    refine le_of_pow_le_pow_left₀ (n := 32) (by decide)
      (mul_nonneg hs.le (Real.rpow_nonneg (hW U) _)) ?_
    rw [mul_pow, mul_pow, hq, hs2, show |x|^32 = x^32 by
      rw [show 32 = 2*16 by decide, pow_mul, pow_mul, sq_abs]]
    simp only [W]
    rw [mul_div_cancel₀ _ (by positivity)]
    linarith
  have a1 {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1/2) :
      |(below U r : ℝ) - below U l - n * (r - l)| ≤ √n * W U ^ ((32:ℕ):ℝ)⁻¹ / 2 := by
    rw [← mass_below hn0 U hlr]
    exact root (h1 l r hl hlr hr) (by linarith [p2 U])
  have a2 {l r : ℝ} (hl : 1/2 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
      |(below U r : ℝ) - below U l - n * (r - l)| ≤ √n * W U ^ ((32:ℕ):ℝ)⁻¹ / 2 := by
    rw [← mass_below hn0 U hlr]
    exact root (h2 l r hl hlr hr) (by linarith [p1 U])
  have h0 : 0 ≤ √n * W U ^ ((32:ℕ):ℝ)⁻¹ := mul_nonneg hs.le (Real.rpow_nonneg (hW U) _)
  rcases le_total r (1/2) with h3 | h3
  · linarith [a1 hl hlr h3]
  rcases le_total (1/2) l with h4 | h4
  · linarith [a2 h4 hlr hr]
  have b1 := abs_le.1 (a1 hl h4 le_rfl)
  have b2 := abs_le.1 (a2 le_rfl h3 hr)
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

end TameBins.FlatPiece
