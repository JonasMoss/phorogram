module

public import RegularSecond.LineGap.Split
public import RegularSecond.LineGap.Cum
public import RegularSecond.Select.Tail

/-! # Rare events on the sample -/

open MeasureTheory Set Filter Real ProbabilityTheory
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap

variable {f f' : ℝ → ℝ} {F : ℝ} {n : ℕ}

/-- The centred number of observations in A. -/
def cen (f : ℝ → ℝ) (A : Set ℝ) (X : Fin n → ℝ) : ℝ := by
  classical exact (∑ i, if X i ∈ A then (1:ℝ) else 0) - n * ∫ x in A, f x

theorem law1_prob (hf : WeakDensity f) : IsProbabilityMeasure (law1 f) := hf.isProbability

theorem law1_real (hf : WeakDensity f) {A : Set ℝ} (hA : MeasurableSet A) :
    (law1 f).real A = ∫ x in A, f x := hf.law_real hA

/-- Chebyshev for one set. -/
theorem cen_cheb (hf : WeakDensity f) {A : Set ℝ} (hA : MeasurableSet A) {t : ℝ} (ht : 0 < t) :
    sampleLaw f n {X | t ≤ |cen f A X|} ≤ ENNReal.ofReal (n * (∫ x in A, f x) / t ^ 2) := by
  classical
  have hμ := law1_prob hf
  have hs := hf.isProbability_sample n
  let g : ℝ → ℝ := A.indicator 1
  have hg : Measurable g := measurable_one.indicator hA
  have hg0 (x) : g x ^ 2 = g x := by by_cases h : x ∈ A <;> simp [g, h]
  have hL : MemLp g 2 (law1 f) :=
    .of_bound hg.aestronglyMeasurable 1 (.of_forall fun x => by by_cases h : x ∈ A <;> simp [g, h])
  have he (i : Fin n) := measurePreserving_eval (fun _ : Fin n => law1 f) i
  have hLi (i : Fin n) : MemLp (fun X : Fin n → ℝ => g (X i)) 2 (sampleLaw f n) :=
    hL.comp_measurePreserving (he i)
  have hX : (fun X : Fin n → ℝ => ∑ i, if X i ∈ A then (1:ℝ) else 0) =
      ∑ i, fun X : Fin n → ℝ => g (X i) := by
    funext X; simp [g, indicator_apply]
  have hXL : MemLp (fun X : Fin n → ℝ => ∑ i, if X i ∈ A then (1:ℝ) else 0) 2 (sampleLaw f n) := by
    rw [hX]; exact memLp_finsetSum' _ fun i _ => hLi i
  have hmean : ∫ x, g x ∂law1 f = ∫ x in A, f x := by
    rw [integral_indicator_one hA, law1_real hf hA]
  have hE : ∫ X, (∑ i, if X i ∈ A then (1:ℝ) else 0) ∂sampleLaw f n = n * ∫ x in A, f x := by
    have e (X : Fin n → ℝ) : (∑ i, if X i ∈ A then (1:ℝ) else 0) = ∑ i, g (X i) := by
      simp [g, indicator_apply]
    simp only [e]
    rw [integral_finsetSum _ fun i _ => (hLi i).integrable (by norm_num)]
    have (i : Fin n) : ∫ X, g (X i) ∂sampleLaw f n = ∫ x in A, f x := by
      rw [← hmean, ← (he i).map_eq, integral_map (he i).aemeasurable hg.aestronglyMeasurable]
      rfl
    rw [Finset.sum_congr rfl fun i _ => this i]; simp
  have hV : Var[fun X : Fin n → ℝ => ∑ i, if X i ∈ A then (1:ℝ) else 0; sampleLaw f n] ≤
      n * ∫ x in A, f x := by
    have h1 : sampleLaw f n = Measure.pi fun _ : Fin n => law1 f := rfl
    rw [hX, h1, variance_sum_pi fun _ => hL]
    calc _ ≤ ∑ i : Fin n, ∫ x in A, f x := Finset.sum_le_sum fun i _ => by
          rw [variance_eq_sub hL, ← hmean]
          have : ∫ x, (g ^ 2) x ∂law1 f = ∫ x, g x ∂law1 f := by
            congr 1; ext x; exact hg0 x
          rw [this]; nlinarith [sq_nonneg (∫ x, g x ∂law1 f)]
      _ = _ := by simp
  have h := meas_ge_le_variance_div_sq hXL ht
  rw [hE] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (by gcongr))

/-- Exponential moments of a centered count. The variance proxy keeps the
length of the interval, which is essential at shrinking grid distance. -/
private theorem cen_mgf (hf : WeakDensity f) {A : Set ℝ} (hA : MeasurableSet A)
    {t : ℝ} (ht : 2 * |t| ≤ 1) :
    Integrable (fun X : Fin n → ℝ => exp (t * cen f A X)) (sampleLaw f n) ∧
    mgf (cen (n := n) f A) (sampleLaw f n) t ≤ exp (n * t ^ 2 * ∫ x in A, f x) := by
  classical
  have := hf.isProbability_sample n
  have := law1_prob hf
  let g : ℝ → ℝ := A.indicator 1
  let p := ∫ x in A, f x
  have hg : Measurable g := measurable_one.indicator hA
  have hg1 (x : ℝ) : |g x| ≤ 1 := by by_cases hx : x ∈ A <;> simp [g, hx]
  have h0 : ∫ x, g x ∂law1 f = p := by
    rw [integral_indicator_one hA, law1_real hf hA]
  have h1 : ∫ x, g x ^ 2 ∂law1 f = p := by
    have ht (x : ℝ) : g x ^ 2 = g x := by by_cases hx : x ∈ A <;> simp [g,hx]
    simp_rw [ht,h0]
  have eq (X : Fin n → ℝ) : cen f A X = ∑ i, (g (X i) - p) := by
    rw [Finset.sum_sub_distrib]
    simp [cen,g,p,indicator_apply]
  constructor
  · simp_rw [eq]
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop))
      (exp (|t| * (n * (1 + |p|)))) (.of_forall fun X => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    refine exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
    simpa [mul_add] using (Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n))
      (fun i => |g (X i) - p|) (1 + |p|) fun i _ =>
        (abs_sub _ _).trans (add_le_add_left (hg1 (X i)) _))
  · have h2 := exp_moment_le (μ := law1 f) hg (θ := t) hg1 (by simpa using ht)
    rw [h0,h1] at h2
    rw [mgf]
    simp_rw [eq, Finset.mul_sum, exp_sum]
    have h3 := integral_fintype_prod_eq_pow (ι := Fin n) (μ := law1 f) (f := fun x => exp (t * (g x - p)))
    rw [Fintype.card_fin] at h3
    refine h3.trans_le ((pow_le_pow_left₀ (integral_nonneg fun _ => (exp_pos _).le) h2 n).trans ?_)
    rw [← exp_natCast_mul, ← mul_assoc]

theorem cen_tail (hf : WeakDensity f) {A : Set ℝ} (hA : MeasurableSet A)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : 2 * t ≤ 1) (u : ℝ) :
    sampleLaw f n {X | u ≤ |cen f A X|} ≤
      ENNReal.ofReal (2 * exp (n * t ^ 2 * (∫ x in A, f x) - t * u)) := by
  have := hf.isProbability_sample n
  obtain ⟨hi, hm⟩ := cen_mgf (n := n) hf hA (t := t) (by rwa [abs_of_nonneg ht0])
  obtain ⟨hi', hm'⟩ := cen_mgf (n := n) hf hA (t := -t) (by rwa [abs_neg,abs_of_nonneg ht0])
  have hu := (measure_ge_le_exp_mul_mgf (X := cen f A) u ht0 hi).trans
    (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
  have hl := (measure_le_le_exp_mul_mgf (X := cen f A) (-u) (neg_nonpos.mpr ht0) hi').trans
    (mul_le_mul_of_nonneg_left hm' (exp_pos _).le)
  rw [← exp_add] at hu
  rw [neg_sq, ← exp_add] at hl
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (measureReal_mono (s₂ := {X | u ≤ cen f A X} ∪ {X | cen f A X ≤ -u})
    (fun X hX => ?_)).trans ((measureReal_union_le _ _).trans ((add_le_add hu hl).trans ?_))
  · rcases le_abs.mp hX.out with h|h
    · exact .inl h
    · exact .inr (by simpa using neg_le_neg h)
  · rw [two_mul]; exact le_of_eq (by congr 2 <;> ring)

theorem cen_mono {A B : Set ℝ} (h : A ⊆ B) (X : Fin n → ℝ) : cen f A X ≤ cen f B X + n * ((∫ x in B, f x) - ∫ x in A, f x) := by
  classical
  have h1 : (∑ i, if X i ∈ A then (1:ℝ) else 0) ≤ ∑ i, if X i ∈ B then (1:ℝ) else 0 := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : X i ∈ A
    · rw [ite_eq_left hi, ite_eq_left (h hi)]
    · rw [ite_eq_right hi]; split_ifs <;> norm_num
  unfold cen
  have e : ((∑ i, if X i ∈ B then (1:ℝ) else 0) - n * ∫ x in B, f x) +
      n * ((∫ x in B, f x) - ∫ x in A, f x) =
      (∑ i, if X i ∈ B then (1:ℝ) else 0) - n * ∫ x in A, f x := by ring
  rw [e]
  exact sub_le_sub_right h1 _

/-- An increasing family of sets: all deviations at once, by a list of points. -/
theorem chain (hf : WeakDensity f) (hF0 : 0 < F) {A : ℝ → Set ℝ} (hA : ∀ s, MeasurableSet (A s))
    (hm : Monotone A) (h0 : A 0 = ∅) (hAF : ∀ s t, s ≤ t → (∫ x in A t, f x) - ∫ x in A s, f x ≤ F * (t - s))
    {H u : ℝ} (hH : 0 < H) (hu : 0 < u) {r : ℕ} (hr : 0 < r) (hru : n * (F * (H / r)) ≤ u / 2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : 2 * t ≤ 1) :
    sampleLaw f n {X | ∃ s ∈ Icc (0:ℝ) H, u < |cen f (A s) X|} ≤
      ENNReal.ofReal ((r + 1) * (2 * exp (n * t ^ 2 * (F * H) - t * (u / 2)))) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hz (s : ℝ) (hs : 0 ≤ s) (hsH : s ≤ H) : ∫ x in A s, f x ≤ F * H := by
    have h1 := hAF 0 s hs
    rw [h0, setIntegral_empty, sub_zero, sub_zero] at h1
    exact h1.trans (by gcongr)
  have hsub : {X : Fin n → ℝ | ∃ s ∈ Icc (0:ℝ) H, u < |cen f (A s) X|} ⊆
      ⋃ i ∈ Finset.range (r + 1), {X | u / 2 ≤ |cen f (A (i * (H / r))) X|} := by
    rintro X ⟨s, hs, hX⟩
    by_contra hc
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le, Finset.mem_range] at hc
    set i := ⌊s / (H / r)⌋₊
    have hd : 0 < H / r := by positivity
    have i1 : (i:ℝ) * (H / r) ≤ s := by
      rw [← le_div_iff₀ hd]; exact Nat.floor_le (div_nonneg hs.1 hd.le)
    have i2 : s < ((i + 1 : ℕ):ℝ) * (H / r) := by
      rw [← div_lt_iff₀ hd]; push_cast; exact Nat.lt_floor_add_one _
    have i3 : (i:ℝ) ≤ r := by
      have : (i:ℝ) * (H / r) ≤ r * (H / r) := by rw [mul_div_cancel₀ _ hr'.ne']; exact i1.trans hs.2
      exact le_of_mul_le_mul_right this hd
    have i3' : i ≤ r := by exact_mod_cast i3
    have a1 := abs_lt.1 (hc i (by omega))
    have low := cen_mono (f := f) (hm i1) X
    have low' : (n:ℝ) * ((∫ x in A s, f x) - ∫ x in A (i * (H / r)), f x) ≤ u / 2 := by
      refine le_trans ?_ hru
      gcongr
      refine (hAF _ _ i1).trans ?_
      gcongr
      push_cast at i2; linarith
    have hlow : -u ≤ cen f (A s) X := by linarith [a1.1]
    -- from above
    rcases Nat.lt_or_ge i r with h | h
    · have a2 := abs_lt.1 (hc (i + 1) (by omega))
      have up := cen_mono (f := f) (hm i2.le) X
      have up' : (n:ℝ) * ((∫ x in A ((i + 1 : ℕ) * (H / r)), f x) - ∫ x in A s, f x) ≤ u / 2 := by
        refine le_trans ?_ hru
        gcongr
        refine (hAF _ _ i2.le).trans ?_
        gcongr
        push_cast; linarith
      exact absurd hX (not_lt.2 (abs_le.2 ⟨hlow, by linarith [a2.2]⟩))
    · have e : i = r := le_antisymm i3' h
      have e2 : (i:ℝ) * (H / r) = H := by rw [e, mul_div_cancel₀ _ hr'.ne']
      have e3 : s = i * (H / r) := le_antisymm (hs.2.trans_eq e2.symm) i1
      rw [e3] at hX
      linarith [abs_lt.2 a1]
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have h2 : ∀ i ∈ Finset.range (r + 1), sampleLaw f n {X | u / 2 ≤ |cen f (A (i * (H / r))) X|} ≤
      ENNReal.ofReal (2 * exp (n * t ^ 2 * (F * H) - t * (u / 2))) := fun i hi => by
    refine (cen_tail hf (hA _) ht0 ht _).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    refine hz _ (by positivity) ?_
    have : (i:ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    calc _ ≤ (r:ℝ) * (H / r) := by gcongr
      _ = H := by field_simp
  refine (Finset.sum_le_card_nsmul _ _ _ h2).trans ?_
  rw [Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (show 0 ≤ (r:ℝ) + 1 by positivity)]
  gcongr
  rw [show ((r:ℝ) + 1) = ((r + 1 : ℕ) : ℝ) by push_cast; rfl, ENNReal.ofReal_natCast]

/-- The deviations next to the unit interval are at most u, except with small probability. -/
theorem ends_likely (hf : WeakDensity f) (hF : ∀ x, f x ≤ F) (hF0 : 0 < F) (j : ℤ) {H u : ℝ}
    (hH : 0 < H) (hu : 0 < u) {r : ℕ} (hr : 0 < r) (hru : n * (F * (H / r)) ≤ u / 2)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : 2 * t ≤ 1) :
    sampleLaw f n {Z | ¬ EndsGood f j H u Z} ≤
      2 * ENNReal.ofReal ((r + 1) * (2 * exp (n * t ^ 2 * (F * H) - t * (u / 2)))) := by
  classical
  have int_le (a b : ℝ) (h : a ≤ b) : ∫ x in Ioc a b, f x ≤ F * (b - a) := by
    have h12 := norm_setIntegral_le_of_norm_le_const (f := f) (μ := volume) (C := F)
      (s := Ioc a b) measure_Ioc_lt_top
      fun x _ => by rw [Real.norm_of_nonneg (hf.nonneg x)]; exact hF x
    rw [Real.volume_real_Ioc_of_le h] at h12
    exact (le_abs_self _).trans h12
  have key (A : ℝ → Set ℝ) (hA : ∀ s, MeasurableSet (A s)) (hm : Monotone A)
      (hd : ∀ s t, s ≤ t → ∃ a, A t \ A s ⊆ Ioc a (a + (t - s))) :
      ∀ s t, s ≤ t → (∫ x in A t, f x) - ∫ x in A s, f x ≤ F * (t - s) := by
    intro s t hst
    obtain ⟨a, ha⟩ := hd s t hst
    rw [← setIntegral_sdiff (hA s) hf.integrable.integrableOn (hm hst)]
    refine (setIntegral_mono_set hf.integrable.integrableOn (.of_forall hf.nonneg)
      (.of_forall ha)).trans ((int_le a (a + (t - s)) (by linarith)).trans (le_of_eq (by ring)))
  have m1 : Monotone fun s : ℝ => Ioc ((j:ℝ) - s) j := fun s t h =>
    Ioc_subset_Ioc_left (by linarith)
  have m2 : Monotone fun s : ℝ => Ioc ((j:ℝ) + 1) (j + 1 + s) := fun s t h =>
    Ioc_subset_Ioc_right (by linarith)
  have c1 := chain (n := n) hf hF0 (A := fun s : ℝ => Ioc ((j:ℝ) - s) j) (fun s => measurableSet_Ioc) m1
    (by simp) (key _ (fun s => measurableSet_Ioc) m1 fun s t h => ⟨j - t, fun x hx => by
      obtain ⟨⟨x1, x2⟩, x3⟩ := hx
      refine ⟨x1, ?_⟩
      by_contra h'
      exact x3 ⟨by linarith, x2⟩⟩) hH hu hr hru ht0 ht
  have c2 := chain (n := n) hf hF0 (A := fun s : ℝ => Ioc ((j:ℝ) + 1) (j + 1 + s))
    (fun s => measurableSet_Ioc) m2 (by simp)
    (key _ (fun s => measurableSet_Ioc) m2 fun s t h => ⟨j + 1 + s, fun x hx => by
      obtain ⟨⟨x1, x2⟩, x3⟩ := hx
      refine ⟨?_, by linarith⟩
      by_contra h'
      exact x3 ⟨x1, not_lt.1 h'⟩⟩) hH hu hr hru ht0 ht
  refine (measure_mono (t := {X | ∃ s ∈ Icc (0:ℝ) H, u < |cen f (Ioc ((j:ℝ) - s) j) X|} ∪
    {X | ∃ s ∈ Icc (0:ℝ) H, u < |cen f (Ioc ((j:ℝ) + 1) (j + 1 + s)) X|}) fun Z hZ => ?_).trans
      ((measure_union_le _ _).trans ((add_le_add c1 c2).trans (two_mul _).symm.le))
  by_contra hc
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hc
  refine hZ fun s hs => ⟨?_, ?_⟩
  · convert hc.1 s hs using 2; unfold cen; congr!
  · convert hc.2 s hs using 2; unfold cen; congr!

end OracleCount.RegularSecond.LineGap
