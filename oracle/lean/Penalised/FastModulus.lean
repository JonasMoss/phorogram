module

public import SharpRisk.Window
public import Penalised.FastExtreme
import Mathlib.Tactic

/-! Local Bernstein modulus for fixed-size samples. The depth-zero Poisson
window estimate is transferred using only the sigma field of that window. -/
open MeasureTheory ProbabilityTheory Set Real OracleCount.Dyadic
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme

private theorem mesh_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε x : ℝ} {τ : Ω → Finset ℝ} (h : MeshLaws P ε τ)
    (hx : 1 ≤ x) :
    ∃ K : Ω → ℝ, Measurable K ∧ (∀ w, 0 ≤ K w) ∧ Integrable K P ∧
      (∫ w, K w ∂P) ≤ 4 * exp (-x) ∧
      ∀ᵐ w ∂P, K w < 1 → ∀ t ∈ Icc (0:ℝ) 1,
        |preState ε (τ w) t| ≤ boundary ε 1 x := by
  have ht := preState_windowTail h.positive h.measurable h.law h.independent h.times
  obtain ⟨G,hm,hp,hg⟩ := window_event ht hx
  refine ⟨Gᶜ.indicator (1 : Ω → ℝ), measurable_const.indicator hm.compl,
    fun w => indicator_nonneg (fun _ _ => zero_le_one) _,
    (integrable_const _).indicator hm.compl, ?_, ?_⟩
  · rw [integral_indicator_one hm.compl]
    exact hp
  filter_upwards [h.interior] with w hw hk t ht'
  have hw' : w ∈ G := by
    by_contra hbad
    simp [hbad] at hk
  have ht0 : t ∈ Icc (left 0 0) (right 0 0) := by simpa [left,right,width]
  simpa [left,width,preState_zero hw] using hg w hw' 0 0 (by decide) t ht0

private theorem fixed_event :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → ∀ n : ℕ, 0 < n →
      ∀ a b ε : ℝ, 0 ≤ a → 0 < b → a+b ≤ 1 → b ≤ 1/2 →
      0 < ε → ε ≤ 1 → (n:ℝ)*b = 1/ε^2 →
    ∃ K : (Fin n → ℝ) → ℝ, Measurable K ∧ (∀ w, 0 ≤ K w) ∧ Integrable K (iidLaw linearLaw n) ∧
      (∫ w, K w ∂iidLaw linearLaw n) ≤ C * (4 * exp (-x)) ∧
      ∀ᵐ w ∂iidLaw linearLaw n, K w < 1 → ∀ t ∈ Icc (0:ℝ) 1,
        |preState ε (windowJumps a b (sampleTimes n w)) t| ≤ boundary ε 1 x := by
  obtain ⟨C,hC,h⟩ := iid_transfer uniformTime
  refine ⟨C,hC,fun x hx => ?_⟩
  intro n hn a b ε ha hb hab hhalf he he' hr
  let P := poissonSample uniformTime (n:ℝ≥0)
  have hmesh := window_mesh_laws (n:ℝ≥0) ha hb hab he he' (by simpa using hr)
  have hle : windowField a b ≤ (inferInstance : MeasurableSpace Batch) :=
    (windowRecord_measurable hmesh).comap_le
  have hprob : IsProbabilityMeasure (P.trim hle) := by
    constructor
    rw [trim_measurableSet_eq hle (@MeasurableSet.univ _ (windowField a b)), measure_univ]
  have ht := hmesh.trim hle (fun _ _ hj => windowJumps_mem hb hj) (windowField_cells a b)
  obtain ⟨K,hK,hK0,hi,hbnd,hall⟩ := @mesh_event Batch (windowField a b)
    (P.trim hle) hprob ε x (windowJumps a b) ht hx
  have hm := hK.mono hle le_rfl
  have hbnd' : (∫ w, K w ∂P) ≤ 4 * exp (-x) :=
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
    exact hbnd''.trans (mul_le_mul_of_nonneg_left hbnd' (zero_le_one.trans hC))


open SharpRisk

def radius (m x : ℝ) := 2 * (√(m+1) * √(2*x) + 2*x/3)

/-- One measurable exceptional set covers all real subintervals, including
endpoints chosen after observing the sample. -/
theorem local_modulus :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n →
    ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 → prim f q - prim f p ≤ 1/2 →
    ∀ x : ℝ, 1 ≤ x →
    ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) n).real E ≤ C * exp (-x) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, X ∉ E → ∀ l r, p ≤ l → l ≤ r → r ≤ q →
        |n * massErr f X l r| ≤ radius (n * (prim f q - prim f p)) x := by
  obtain ⟨C,hC,hmax⟩ := fixed_event
  refine ⟨4*C,by linarith, fun f g hD n hn2 p q hp hpq hq hP x hx => ?_⟩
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
  obtain ⟨K, m, p0, i, e, h⟩ := hmax x hx n hn a b ε ha hb hab hb2 hε hε1 hr
  have hrec := hD.recode_law n
  have hi : Integrable (K ∘ recode f) (iidLaw (densLaw f) n) := hrec.integrable_comp_of_integrable i
  have he : (∫ X, (K ∘ recode f) X ∂iidLaw (densLaw f) n) ≤ C * (4 * exp (-x)) := by
    refine le_of_eq_of_le ?_ e
    rw [← hrec.map_eq, integral_map hrec.measurable.aemeasurable m.aestronglyMeasurable]; rfl

  refine ⟨{X | 1 ≤ (K ∘ recode f) X}, measurableSet_le measurable_const
    (m.comp hrec.measurable), ?_, ?_⟩
  · have hnneg : 0 ≤ᵐ[iidLaw (densLaw f) n] K ∘ recode f :=
      Filter.Eventually.of_forall fun _ => p0 _
    have hbound := (mul_meas_ge_le_integral_of_nonneg hnneg hi 1).trans he
    rw [one_mul] at hbound
    exact hbound.trans_eq (by ring)
  filter_upwards [hrec.quasiMeasurePreserving.ae h, hD.reg n, hD.positive n,
    ae_ne_time hD n a] with X h1 hreg hpos hne
  intro hgood
  specialize h1 (lt_of_not_ge hgood)
  rw [recode_times hreg] at h1
  have key {y : ℝ} (hy : p ≤ y) (hyq : y ≤ q) :
      |winExcess f X a y| ≤ √(n*(prim f q - prim f p)+1) * √(2*x) + 2*x/3 := by
    have h2 := hD.mono hy
    have h3 := (hD.mono hyq).trans haq
    have h4 := h1 ((prim f y - a)/b) ⟨div_nonneg (by linarith) hb.le, by
      rw [div_le_one hb]; linarith⟩
    rw [window_state hreg.inj hε hb hr h3] at h4

    rw [abs_mul, abs_of_pos hε] at h4
    have hv := mul_le_mul_of_nonneg_left h4 hs.le
    rw [← mul_assoc, show √((n:ℝ)*b)*ε = 1 from mul_inv_cancel₀ hs.ne', one_mul] at hv
    refine hv.trans ?_
    unfold boundary
    rw [mul_one, mul_add, show √((n:ℝ)*b)*(2*ε*x/3) = 2*x/3 by unfold ε; field_simp]
    exact add_le_add (mul_le_mul_of_nonneg_right (sqrt_le_sqrt hbP) (by positivity)) le_rfl
  intro l r hl hlr hrq
  rw [winExcess_sub hD hn hpos hne hlr (hap.trans (hD.mono hl))]
  unfold radius
  exact (abs_sub _ _).trans ((add_le_add (key (hl.trans hlr) hrq)
    (key hl (hlr.trans hrq))).trans_eq (two_mul _).symm)

/-- Charge a rare event against the fourth moment on a possibly larger
window. In particular the event need not be independent of the counts. -/
theorem rare_window :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n →
    ∀ p q : ℝ, 0 ≤ p → p ≤ q → q ≤ 1 → prim f q - prim f p ≤ 1/2 →
    ∀ E : Set (Fin n → ℝ), MeasurableSet E → ∀ C x : ℝ,
    (iidLaw (densLaw f) n).real E ≤ C * exp (-x) →
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (iidLaw (densLaw f) n) ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤
        (M+C) * (n * (prim f q - prim f p)+1) * exp (-x/2) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, X ∈ E → ∀ l r, p ≤ l → l ≤ r → r ≤ q →
        (n * massErr f X l r)^2 ≤ R X := by
  obtain ⟨M,hM,h⟩ := window_pairs
  refine ⟨M,hM,fun f g hd n hn p q hp hpq hq hm E hE C x hprob => ?_⟩
  have := hd.prob
  obtain ⟨K,_,hk,hi,he,ha⟩ := h f g hd n hn p q hp hpq hq hm
  let a := (n:ℝ) * (prim f q - prim f p)+1
  have ha0 : 0 < a := by
    have := sub_nonneg.mpr (hd.mono hpq)
    unfold a
    positivity
  let t := a / exp (-x/2)
  have ht : 0 < t := by unfold t; positivity
  let Y := E.indicator (1 : (Fin n → ℝ) → ℝ)
  have hy : Integrable Y (iidLaw (densLaw f) n) := (integrable_const _).indicator hE
  refine ⟨fun X => K X / t + t * Y X, fun X =>
    add_nonneg (div_nonneg (hk X) ht.le)
      (mul_nonneg ht.le (indicator_nonneg (fun _ _ => zero_le_one) _)),
    (hi.div_const t).add (hy.const_mul t), ?_, ?_⟩
  · rw [integral_add (hi.div_const t) (hy.const_mul t), integral_div, integral_const_mul]
    unfold Y
    rw [integral_indicator_one hE]
    refine (add_le_add (div_le_div_of_nonneg_right he ht.le)
      (mul_le_mul_of_nonneg_left hprob ht.le)).trans ?_
    change M*a^2/t + t*(C*exp (-x)) ≤ (M+C)*a*exp (-x/2)
    rw [show exp (-x) = exp (-x/2)^2 by rw [sq, ← exp_add]; congr 1; ring]
    unfold t
    apply le_of_eq
    field_simp
  filter_upwards [ha] with X hX hbad l r hl hlr hr
  have hy1 : Y X = 1 := indicator_of_mem hbad _
  rw [hy1,mul_one,← sub_le_iff_le_add,le_div_iff₀ ht]
  have hu := hX l r hl hlr hr
  nlinarith [sq_nonneg ((n * massErr f X l r)^2 - t)]

def centered (Q : Measure ℝ) {n : ℕ} (X : Fin n → ℝ) (l r : ℝ) :=
  count (Ico l r) X - mean Q n (Ico l r)

theorem centered_eq {f g : ℝ → ℝ} (hd : Dens f g) {n : ℕ} (hn : 0 < n)
    (X : Fin n → ℝ) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    centered (densLaw f) X l r = n * massErr f X l r := by
  have he : (densLaw f).real (Ico l r) = prim f r - prim f l := by
    rw [measureReal_def, densLaw, withDensity_apply _ measurableSet_Ico,
      Measure.restrict_restrict measurableSet_Ico]
    have he' : (Ico l r ∩ Ioc 0 1 : Set ℝ) =ᵐ[volume] Ioc l r := by
      filter_upwards [Measure.ae_ne volume l, Measure.ae_ne volume r] with x hx hx'
      refine ⟨fun h => ⟨h.1.1.lt_of_ne hx.symm, h.1.2.le⟩, fun h => ?_⟩
      exact ⟨⟨h.1.le, h.2.lt_of_ne hx'⟩, hl.trans_lt h.1, h.2.trans hr⟩
    rw [Measure.restrict_congr_set he', ← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall hd.nonneg) hd.cont.aestronglyMeasurable,
      ← intervalIntegral.integral_of_le hlr, ← prim_sub hd.cont]
  rw [centered, mean, he, massErr, ← count_Ico, mul_sub _ (_ / _) _, mul_div_cancel₀ _ (by positivity)]

/-- A single deterministic core [a,b) with two endpoint windows. Either
the rounding hypothesis holds uniformly or one integrable charge covers
every squared centred count in the enclosing window. -/
theorem rounding_cell :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 2 ≤ n →
    ∀ p a b q : ℝ, 0 ≤ p → p ≤ a → a ≤ b → b ≤ q → q ≤ 1 →
    prim f q - prim f p ≤ 1/2 → ∀ x : ℝ, 1 ≤ x →
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (iidLaw (densLaw f) n) ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤
        B * (n * (prim f q - prim f p)+1) * exp (-x/2) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ l r, p ≤ l → l ≤ a → b ≤ r → r ≤ q →
        |centered (densLaw f) X l r - centered (densLaw f) X a b| ≤
          radius (n*(prim f a - prim f p)) x + radius (n*(prim f q - prim f b)) x ∨
        (centered (densLaw f) X l r)^2 ≤ R X := by
  obtain ⟨C,hC,h⟩ := local_modulus
  obtain ⟨M,hM,hm⟩ := rare_window
  refine ⟨M+2*C,by linarith,fun f g hd n hn p a b q hp hpa hab hbq hq hw x hx => ?_⟩
  have := hd.prob
  obtain ⟨E,me,pe,he⟩ := h f g hd n hn p a hp hpa (by linarith)
    (by linarith [hd.mono (hab.trans hbq)]) x hx
  obtain ⟨F,mf,pf,hf⟩ := h f g hd n hn b q (by linarith) hbq hq
    (by linarith [hd.mono (hpa.trans hab)]) x hx
  obtain ⟨R,hr,hi,hu,ha⟩ := hm f g hd n hn p q hp (by linarith) hq hw
    (E ∪ F) (me.union mf) (2*C) x
    ((measureReal_union_le _ _).trans ((add_le_add pe pf).trans_eq (by ring)))
  refine ⟨R,hr,hi,hu,?_⟩
  filter_upwards [he,hf,ha] with X hE hF hA l r hl hla hbr hrq
  have hlr := hla.trans (hab.trans hbr)
  rw [centered_eq hd (by omega) X (hp.trans hl) hlr (hrq.trans hq),
    centered_eq hd (by omega) X (hp.trans hpa) hab (hbq.trans hq)]
  by_cases hbad : X ∈ E ∪ F
  · exact Or.inr (hA hbad l r hl hlr hrq)
  left
  have h1 := hE (fun h => hbad (Or.inl h)) l a hl hla le_rfl
  have h2 := hF (fun h => hbad (Or.inr h)) b r le_rfl hbr hrq
  have hs : n * massErr f X l r - n * massErr f X a b =
      n * massErr f X l a + n * massErr f X b r := by
    unfold massErr
    rw [sampleMass_eq X hlr, sampleMass_eq X hab, sampleMass_eq X hla, sampleMass_eq X hbr]
    ring
  rw [hs]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

end OracleCount.Penalised.Extreme
