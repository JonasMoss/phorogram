module
public import HistogramAIC.LikelihoodResidual
public import HistogramAIC.LikelihoodBracket
import Count.WindowMoment
import Count.WindowKnot
import Mathlib.Tactic

/-! Uniform log likelihood residuals on a probability window.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate

variable {n : ℕ} {X : Sample n} {l t a b : ℝ}

private theorem boundary (reg : Regular X) (hl : 0 ≤ l) (hlt : l < t) (ht : t ≤ 1) :
    |opened X l t - (before (sampleTimes n X) (cdf t) -
      before (sampleTimes n X) (cdf l))| ≤ 1 := by
  have he : opened X l t - (before (sampleTimes n X) (cdf t) -
      before (sampleTimes n X) (cdf l)) = -∑ i, if X i = l then (1:ℝ) else 0 := by
    change opened X l t - ((∑ i, if cdf (X i) < cdf t then (1:ℝ) else 0) -
      (∑ i, if cdf (X i) < cdf l then (1:ℝ) else 0)) = _
    rw [opened, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := Ioo_subset_Icc_self (reg.inside i)
    simp only [strictMonoOn_cdf.lt_iff_lt hi ⟨hl.trans hlt.le,ht⟩,
        strictMonoOn_cdf.lt_iff_lt hi ⟨hl,hlt.le.trans ht⟩,mem_Ioo]
    split_ifs <;> grind
  rw [he, abs_neg]
  by_cases h : ∃ i, X i = l
  · obtain ⟨i,rfl⟩ := h
    simp [reg.inj.eq_iff]
  push Not at h
  simp [h]

theorem window_residual (q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (n : ℕ) (a b : ℝ), 0 ≤ a → 0 < b → a+b ≤ 1 →
      b ≤ 1/2 → 1 ≤ (n:ℝ)*b →
      ∃ D : Sample n → ℝ, Measurable D ∧ (∀ X, 0 ≤ D X) ∧ Integrable (fun X => D X ^ q) (iid n) ∧
        (∫ X, D X ^ q ∂iid n) ≤ M*√((n:ℝ)*b)^q ∧
        ∀ᵐ X ∂iid n, ∀ {l r : ℝ}, 0 ≤ l → r ≤ 1 → a < cdf l → cdf r ≤ a+b →
          Bin X l r → gain X l r - excess X l r ≤ D X*(r-l) - n*(r-l)^3/96 := by
  obtain ⟨M,hM,H⟩ := fixed_sample_all
  refine ⟨12^q*M q, by have := hM q; positivity, ?_⟩
  intro n a b ha hb hu hs hn
  have hp : 0 < (n:ℝ)*b := lt_of_lt_of_le zero_lt_one hn
  have hn' : 0 < n := by exact_mod_cast pos_of_mul_pos_left hp hb.le
  let s := √((n:ℝ)*b)
  have h1 : 1 ≤ s := Real.one_le_sqrt.mpr hn
  have h0 := zero_lt_one.trans_le h1
  obtain ⟨K,hk,hk1,mom,hw⟩ := H n hn' a b (1/s) ha hb hu hs (by positivity)
    (one_div_le_one_div_of_le zero_lt_one h1 |>.trans (by norm_num))
    (by unfold s; rw [div_pow,one_pow,sq_sqrt hp.le,one_div_one_div])
  have hk0 (X) := zero_le_one.trans (hk1 X)
  obtain ⟨hi,he⟩ := mom q
  change Integrable (fun X => K X ^ q) (iid n) at hi
  change (∫ X, K X ^ q ∂iid n) ≤ M q at he
  refine ⟨fun X => 12*s*K X, by fun_prop, fun X => by have := hk0 X; positivity, ?_, ?_, ?_⟩
  · simp only [mul_pow]
    exact hi.const_mul _
  · simp only [mul_pow,integral_const_mul]
    change _ ≤ _ * s^q
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (12:ℝ)^q*s^q)).trans_eq (by ring)
  filter_upwards [regular_ae n,hw] with X reg maxB
  intro l r hl hr hal har e
  have hiX : Function.Injective (sampleTimes n X).2 := by
    intro i j hij
    exact reg.inj (strictMonoOn_cdf.injOn (Ioo_subset_Icc_self (reg.inside i))
      (Ioo_subset_Icc_self (reg.inside j)) hij)
  let A := (∑ i, if (sampleTimes n X).2 i ≤ a then (1:ℝ) else 0) - (n:ℝ)*a
  have bd (u : ℝ) (h : u ∈ Ioc a (a+b)) :
      |before (sampleTimes n X) u - n*u - A| ≤ K X*s := by
    have ht : (u-a)/b ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr h.1.le) hb.le, (div_le_iff₀ hb).mpr (by linarith [h.2])⟩
    have hq := maxB _ ht
    erw [window_preState hiX hb hn h] at hq
    change |(before (sampleTimes n X) u - n*u - A)/s| ≤ K X at hq
    rw [abs_div,abs_of_pos h0] at hq
    exact (div_le_iff₀ h0).mp hq
  have hKs : 1 ≤ K X*s := one_le_mul_of_one_le_of_one_le (hk1 X) h1
  apply le_trans (residual_upper (D:=3*(K X*s)) hl hr e (by linarith) ?_)
  · exact le_of_eq (by ring)
  intro t ht
  have ht1 := ht.2.trans hr
  have hc := strictMonoOn_cdf.monotoneOn (show l ∈ Icc (0:ℝ) 1 from ⟨hl,e.lt.le.trans hr⟩)
    ⟨hl.trans ht.1.le,ht1⟩ ht.1.le
  have hc' := strictMonoOn_cdf.monotoneOn (show t ∈ Icc (0:ℝ) 1 from ⟨hl.trans ht.1.le,ht1⟩)
    ⟨hl.trans (e.lt.le),hr⟩ ht.2
  obtain ⟨h2,h3⟩ := abs_le.mp (bd _ ⟨hal,hc.trans (hc'.trans har)⟩)
  obtain ⟨h4,h5⟩ := abs_le.mp (bd _ ⟨hal.trans_le hc,hc'.trans har⟩)
  obtain ⟨h6,h7⟩ := abs_le.mp (boundary reg hl ht.1 ht1)
  unfold trend
  apply abs_le.mpr
  constructor <;> linarith

private def start {k : ℕ} (h : ℝ) (i : Fin k) := min (i.val*h) (1-2*h)

private theorem cover {k : ℕ} {h x y : ℝ} (hh : 0 < h) (hk : (k:ℝ)*h = 1)
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) (hd : y-x ≤ h) :
    ∃ i : Fin k, start h i < x ∧ y ≤ start h i + 2*h := by
  have hp := Nat.ceil_pos.mpr (div_pos hx hh)
  have hu : ⌈x/h⌉₊ ≤ k := Nat.ceil_le.mpr ((div_le_iff₀ hh).mpr (by rw [hk]; exact hxy.trans hy))
  let i : Fin k := ⟨⌈x/h⌉₊-1, by omega⟩
  have he : (i.val:ℝ)+1 = ⌈x/h⌉₊ := by exact_mod_cast (show i.val+1 = ⌈x/h⌉₊ by dsimp [i]; omega)
  have h1 := Nat.ceil_lt_add_one (div_pos hx hh).le
  have h2 := Nat.le_ceil (x/h)
  rw [← he] at h1 h2
  refine ⟨i,lt_of_le_of_lt (min_le_left _ _) ((lt_div_iff₀ hh).mp (by linarith)),?_⟩
  unfold start
  rcases min_choice (i.val*h) (1-2*h) with e|e <;> rw [e] <;>
    linarith [(div_le_iff₀ hh).mp h2]

private def ramp (a b x : ℝ) := min b (max 0 (cdf (max 0 x) - a))

private theorem ramp_mono (a b : ℝ) : Monotone (ramp a b) := by
  intro x y h
  unfold ramp cdf
  have hxy : max 0 x ≤ max 0 y := max_le_max le_rfl h
  gcongr

theorem mesh_residual (q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (n k : ℕ) (h : ℝ), 0 < h → (k:ℝ)*h = 1 →
      2*h ≤ 1/2 → 1 ≤ (n:ℝ)*(2*h) →
      ∃ U : Sample n → ℝ → ℝ, (∀ X, Monotone (U X)) ∧
        Integrable (fun X => (U X 1 - U X 0)^q) (iid n) ∧
        (∫ X, (U X 1 - U X 0)^q ∂iid n) ≤ M*√((n:ℝ)*(2*h))^q ∧
        ∀ᵐ X ∂iid n, ∀ {l r : ℝ}, obs X l → obs X r → Bin X l r → trend l r ≤ h →
          gain X l r - excess X l r ≤ U X r - U X l - n*(r-l)^3/96 := by
  obtain ⟨M,hM,H⟩ := window_residual q
  refine ⟨4^q*M,by positivity,?_⟩
  intro n k h hh hk hs hn
  have ha (i : Fin k) : 0 ≤ start h i := le_min (by positivity) (by linarith)
  have he (i : Fin k) : start h i + 2*h ≤ 1 := by
    linarith [show start h i ≤ 1-2*h from min_le_right _ _]
  choose D measD hd0 hi hd hw using fun i : Fin k =>
    H n (start h i) (2*h) (ha i) (by positivity) (he i) hs hn
  let V := fun (X : Sample n) (i : Fin k) (t : ℝ) => 2*D i X*ramp (start h i) (2*h) t
  have hm (X i) : Monotone (V X i) := (ramp_mono _ _).const_mul (by have := hd0 i X; positivity)
  refine ⟨fun X t => ∑ i, V X i t, fun X _ _ hxy =>
    Finset.sum_le_sum fun i _ => hm X i hxy, ?_⟩
  have eq (X : Sample n) : (∑ i, V X i 1) - (∑ i, V X i 0) = ∑ i, 4*h*D i X := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold V ramp cdf
    norm_num
    rw [max_eq_left (by linarith [ha i] : -start h i ≤ 0),min_eq_right (by positivity : 0 ≤ 2*h),
      max_eq_right (by linarith [he i] : 0 ≤ 1-start h i),min_eq_left (by linarith [he i])]
    ring
  simp only [eq]
  -- Jensen only uses the marginal window moments. Windows can overlap.
  have major (X : Sample n) :
      (∑ i, 4*h*D i X)^q ≤ ∑ i, h*4^q*(D i X)^q := by
    have hw : ∑ _i : Fin k, h = 1 := by simpa using hk
    have hj := (convexOn_pow (𝕜:=ℝ) q).map_sum_le (p:=fun i => 4*D i X)
      (fun _ _ => hh.le) hw (fun i _ => mul_nonneg (by norm_num) (hd0 i X))
    simp only [smul_eq_mul,mul_pow] at hj
    simpa only [mul_left_comm,mul_comm,mul_assoc] using hj
  have hI (i) (_ : i ∈ Finset.univ) := (hi i).const_mul (h*4^q)
  have hint := integrable_finsetSum _ hI
  have hpow : Integrable (fun X => (∑ i, 4*h*D i X)^q) (iid n) :=
    hint.mono_nonneg (by fun_prop) (ae_of_all _ fun X =>
      pow_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hd0 i X)) _)
      (ae_of_all _ major)
  refine ⟨hpow,(integral_mono hpow hint major).trans ?_,?_⟩
  · rw [integral_finsetSum _ hI]
    calc
      _ ≤ ∑ _i : Fin k, h*4^q*(M*√((n:ℝ)*(2*h))^q) := by
        apply Finset.sum_le_sum
        intro i _
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hd i) (by positivity)
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        linear_combination (4:ℝ)^q*M*√((n:ℝ)*(2*h))^q*hk
  filter_upwards [regular_ae n,ae_all_iff.mpr hw] with X reg hX
  intro l r hl hr e ht
  have h0 := (reg.mem hl).1
  have h1 := (reg.mem hr).2.le
  have hc := strictMonoOn_cdf.monotoneOn (Ioo_subset_Icc_self (reg.mem hl))
    (Ioo_subset_Icc_self (reg.mem hr)) e.lt.le
  obtain ⟨i,hil,hir⟩ := cover hh hk (by unfold cdf; positivity : 0 < cdf l) hc
    (by unfold cdf; nlinarith [(reg.mem hr).1]) ht
  refine (hX i h0.le h1 hil hir e).trans (sub_le_sub ?_ le_rfl)
  rw [← Finset.sum_sub_distrib]
  apply le_trans _ (Finset.single_le_sum (f:=fun j => V X j r - V X j l)
    (fun j _ => sub_nonneg.mpr (hm X j e.lt.le)) (Finset.mem_univ i))
  unfold V ramp
  rw [max_eq_right h0.le,max_eq_right (reg.mem hr).1.le,
    max_eq_right (sub_nonneg.mpr hil.le),max_eq_right (sub_nonneg.mpr (hil.le.trans hc)),
    min_eq_right (by linarith : cdf r - start h i ≤ 2*h),
    min_eq_right (by linarith : cdf l - start h i ≤ 2*h)]
  have hlr : r-l ≤ 2*(cdf r-cdf l) := by unfold cdf; nlinarith [e.lt]
  linarith [mul_le_mul_of_nonneg_left hlr (hd0 i X)]

/-- A single exceptional set works for all prices satisfying the two scalar tests. -/
theorem price_residual (q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (n k : ℕ) (h T : ℝ), 0 < h → (k:ℝ)*h = 1 →
      2*h ≤ 1/2 → 1 ≤ (n:ℝ)*(2*h) → 0 < T →
      ∃ E : Set (Sample n), MeasurableSet E ∧
        (iid n).real E ≤ M*√((n:ℝ)*(2*h))^q/T^q ∧
        ∀ X ∉ E, ∃ U : ℝ → ℝ, Monotone U ∧ U 1 - U 0 ≤ T ∧
          ∀ (p : ℕ) {a b ρ l r : ℝ}, 0 ≤ ρ → b ≤ n*ρ^2/96 →
            b*ρ ≤ a-((p:ℝ)+1)/2 → 0 ≤ a-((p:ℝ)+1)/2 →
            obs X l → obs X r → Bin X l r → trend l r ≤ h →
            gain X l r - excess X l r + b*(r-l) ≤ a-((p:ℝ)+1)/2 + (U r-U l) := by
  obtain ⟨M,hM,H⟩ := mesh_residual q
  refine ⟨M,hM,?_⟩
  intro n k h T hh hk hs hn hT
  obtain ⟨U,hm,hi,hb,hw⟩ := H n k h hh hk hs hn
  let A := {X : Sample n | T ≤ U X 1 - U X 0}
  have ht : (iid n).real A ≤ M*√((n:ℝ)*(2*h))^q/T^q := by
    rw [le_div_iff₀ (pow_pos hT q),mul_comm]
    have hsub : A ⊆ {X | T^q ≤ (U X 1 - U X 0)^q} :=
      fun _ hx => pow_le_pow_left₀ hT.le hx q
    refine (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (pow_pos hT q).le).trans ?_
    exact (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall
      (fun X => pow_nonneg (sub_nonneg.mpr (hm X zero_le_one)) q)) hi _).trans hb
  let B := {X : Sample n | ¬ (∀ {l r : ℝ}, obs X l → obs X r → Bin X l r → trend l r ≤ h →
          gain X l r - excess X l r ≤ U X r - U X l - n*(r-l)^3/96)}
  have hz : iid n B = 0 := hw
  refine ⟨toMeasurable (iid n) (A ∪ B),measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [Measure.real_def,measure_toMeasurable]
    have hle := measure_union_le (μ:=iid n) A B
    rw [hz,add_zero] at hle
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hle).trans ht
  intro X hX
  have hout := mt (subset_toMeasurable (iid n) (A ∪ B) (a:=X)) hX
  have hA : X ∉ A := fun hx => hout (Or.inl hx)
  have hB : X ∉ B := fun hx => hout (Or.inr hx)
  simp only [B,mem_ofPred_eq,not_not] at hB
  refine ⟨U X,hm X,(not_le.mp hA).le,?_⟩
  intro p a b ρ l r hρ hb' ha ha0 hl hr e hd
  have he := hB hl hr e hd
  have hw' := sub_nonneg.mpr e.lt.le
  rcases le_total (r-l) ρ with small|large
  · have hh' : b*(r-l) ≤ a-((p:ℝ)+1)/2 := by
      rcases le_total b 0 with hneg|hpos
      · exact (mul_nonpos_of_nonpos_of_nonneg hneg hw').trans ha0
      exact (mul_le_mul_of_nonneg_left small hpos).trans ha
    linarith [show 0 ≤ (n:ℝ)*(r-l)^3 by positivity]
  have hc : b ≤ n*(r-l)^2/96 := hb'.trans (by gcongr)
  linarith [mul_le_mul_of_nonneg_right hc hw']

/-- No bin with at most K points contains K+1 disjoint occupied intervals. -/
theorem cap_mass_event (n : ℕ) [NeZero n] :
    ∃ E : Set (Sample n), MeasurableSet E ∧ (iid n).real E ≤ 1/(n:ℝ)^3 ∧
      ∀ X ∉ E, ∀ (K : ℕ) {l r : ℝ}, 0 ≤ l → l ≤ r → r ≤ 1 → cap X K l r →
        trend l r ≤ 3/2*((K:ℝ)+1)*(Grid.radius n + 1/(n:ℝ)) := by
  obtain ⟨E,he,hp,dense⟩ := dense_event n
  refine ⟨E,he,hp,?_⟩
  intro X hx
  let d := Grid.radius n + 1/(n:ℝ)
  have hr0 : 0 ≤ Grid.radius n := by unfold Grid.radius H; positivity
  have hd : 1/(n:ℝ) ≤ d := le_add_of_nonneg_left hr0
  have hd0 : 0 ≤ d := le_trans (by positivity) hd
  have full (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x+d ≤ 1) : 1 ≤ binCount X x (x+d) := by
    apply Bin.count
    refine ⟨by linarith,?_⟩
    have h := dense X hx (4*d) (by change d ≤ _; linarith) x hx0 (by linarith)
    rwa [show 4*d/4 = d by ring] at h
  have width (K : ℕ) {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hc : cap X K l r) :
      r-l ≤ ((K:ℝ)+1)*d := by
    unfold cap at hc
    induction K generalizing l with
    | zero =>
      by_contra! h
      norm_num at h
      have hf := full l hl (by linarith)
      rw [count_add X (u:=l+d) (by linarith) (by linarith)] at hc
      omega
    | succ K ih =>
      by_cases h : l+d ≤ r
      · have hf := full l hl (h.trans hr)
        rw [count_add X (u:=l+d) (by linarith) h] at hc
        have hw := ih (l:=l+d) (by linarith) (by omega)
        push_cast
        linarith
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) K]
  intro K l r hl h hr hc
  unfold trend cdf
  nlinarith [width K hl hr hc]

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate
