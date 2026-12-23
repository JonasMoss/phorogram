module

public import CountClt.Splits
public import CountClt.IntervalMeas
public import CountClt.WindowMoments
public import CountClt.NormalWindows
public import CountClt.Envelope
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Tactic

/-! # The problem on a part of the interval, in other units

Let n f(x) = n' s φ(t + s x) for x in [c,d]. Then the problem for the target f and the sample size n
on [c,d] is the problem for φ and n' on the image of [c,d] under x ↦ t + s x. This holds for the
counts of all windows in [c,d] (`Zoomed.winCounts_eq`) and for the law of the data in the Poisson
model (`Zoomed.law`). So the variance of the count of a window (`Zoomed.var`) and its covariance
with the sample size (`Zoomed.cov`) are the same. Two cases are used: n = n' (a density with
finitely many smooth pieces), and φ(t + s x) = f(x) with n' = n/s (a part with small slopes). -/

open MeasureTheory ProbabilityTheory Set Filter Complex WithLp
open scoped Topology NNReal ENNReal RealInnerProductSpace
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure

/-- The problem (f, n) on [c,d] is the problem (φ, n') on the image of [c,d] under x ↦ t + s x. -/
structure Zoomed (f φ : ℝ → ℝ) (n n' : ℕ) (t s c d : ℝ) : Prop where
  size : 0 < n
  size' : 0 < n'
  pos : 0 < s
  low : 0 ≤ c
  high : d ≤ 1
  low' : 0 ≤ t + s*c
  high' : t + s*d ≤ 1
  eq : ∀ x ∈ Icc c d, n * f x = n' * s * φ (t + s*x)

/-- All points of a configuration, moved by x ↦ t + s x. -/
def zoom (t s : ℝ) (w : Batch) : Batch := ⟨w.1, fun i => t + s * w.2 i⟩

variable {f φ : ℝ → ℝ} {n n' : ℕ} {t s c d a b l r : ℝ} {w : Batch}

/-- The count of a set for the moved points. -/
theorem countIn_zoom (t s : ℝ) (S : Set ℝ) (w : Batch) :
    countIn S (zoom t s w) = countIn {x | t + s*x ∈ S} w := rfl

theorem zoom_mono (hs : 0 < s) : StrictMono fun x : ℝ => t + s*x := fun x y h => by
  have := mul_lt_mul_of_pos_left h hs
  dsimp only; linarith

theorem zoom_Ico (hs : 0 < s) (t a b : ℝ) :
    {x | t + s*x ∈ Ico (t+s*a) (t+s*b)} = Ico a b := by
  ext x
  simp only [mem_ofPred_eq, mem_Ico, add_le_add_iff_left, add_lt_add_iff_left,
    mul_le_mul_iff_right₀ hs, mul_lt_mul_iff_right₀ hs]

theorem cnt_zoom (hs : 0 < s) (t : ℝ) (w : Batch) (l r : ℝ) :
    cnt (zoom t s w) (t+s*l) (t+s*r) = cnt w l r := by
  rw [cnt, countIn_zoom, zoom_Ico hs]; rfl

theorem zoom_meas (t s : ℝ) : Measurable (zoom t s) := by
  refine measurable_batch fun n => ?_
  have h : Measurable fun (X : Fin n → ℝ) i => t + s * X i := by fun_prop
  exact (measurable_draw n).comp h

/-! ### The counts of a window -/

/-- The cost of a bin. -/
theorem Zoomed.bin_cost (h : Zoomed f φ n n' t s c d) (hl : c ≤ l) (hlr : l < r) (hr : r ≤ d) :
    binCost f n w (l,r) = s*n'/n * binCost φ n' (zoom t s w) (t+s*l,t+s*r) := by
  have h1 : (n:ℝ) ≠ 0 := by exact_mod_cast h.size.ne'
  have h2 : (n':ℝ) ≠ 0 := by exact_mod_cast h.size'.ne'
  have h3 := h.pos.ne'
  have h4 := (sub_pos.mpr hlr).ne'
  simp only [binCost, cnt_zoom h.pos]
  have e : ∫ x in l..r, (f x - cnt w l r/(n*(r-l)))^2 = ∫ x in l..r, (s*n'/n)^2 *
      (fun y => (φ y - cnt w l r/(n'*((t+s*r)-(t+s*l))))^2) (t + s*x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hlr.le] at hx
    have h5 := h.eq x ⟨hl.trans hx.1, hx.2.trans hr⟩
    have h6 : f x = n'*s*φ (t+s*x)/n := by rw [← h5]; field_simp
    simp only [h6]
    rw [← mul_pow]
    congr 1
    rw [show (t+s*r)-(t+s*l) = s*(r-l) by ring]
    field_simp
  rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_mul
    (fun y => (φ y - cnt w l r/(n'*((t+s*r)-(t+s*l))))^2) h3, smul_eq_mul]
  generalize (∫ x in t+s*l..t+s*r, (φ x - cnt w l r/(n'*((t+s*r)-(t+s*l))))^2) = A
  field_simp

theorem zoom_aff (t s a b y : ℝ) : t + s*aff a b y = aff (t+s*a) (t+s*b) y := by
  unfold aff; ring

/-- A partition of [a,b) and its image have the same cost, up to a factor. -/
theorem Zoomed.cost (h : Zoomed f φ n n' t s c d) (ha : c ≤ a) (hab : a < b) (hb : b ≤ d)
    {C : Bins} (hC : FreePartition C) : winCost f n w (C.image (affBin a b)) =
      s*n'/n * winCost φ n' (zoom t s w) (C.image (affBin (t+s*a) (t+s*b))) := by
  have hab' := zoom_mono (t := t) h.pos hab
  rw [winCost, winCost, Finset.sum_image fun e _ d _ hed => affBin_inj hab hed,
    Finset.sum_image fun e _ d _ hed => affBin_inj hab' hed, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨h1, h2, h3⟩ := hC.proper e he
  have h4 := (aff_le hab).mpr h1
  have h5 := (aff_le hab).mpr h3
  rw [aff_zero] at h4
  rw [aff_one] at h5
  simp only [affBin]
  rw [h.bin_cost (ha.trans h4) ((aff_lt hab).mpr h2) (h5.trans hb), zoom_aff, zoom_aff]

theorem occ_zoom (hs : 0 < s) (hab : a < b) (C : Bins) :
    (occ (zoom t s w) (C.image (affBin (t+s*a) (t+s*b)))).card =
      (occ w (C.image (affBin a b))).card := by
  have hab' := zoom_mono (t := t) hs hab
  rw [occ, occ, Finset.filter_image, Finset.filter_image,
    Finset.card_image_of_injective _ (affBin_inj hab'),
    Finset.card_image_of_injective _ (affBin_inj hab)]
  congr 1
  refine Finset.filter_congr fun e _ => ?_
  simp only [affBin]
  rw [← zoom_aff, ← zoom_aff, cnt_zoom hs]

/-- **The counts of a window are the same.** This holds for all windows in [c,d] with the same
data. -/
theorem Zoomed.winCounts_eq (h : Zoomed f φ n n' t s c d) (ha : c ≤ a) (hab : a < b) (hb : b ≤ d)
    (w : Batch) :
    winCounts f n a b w = winCounts φ n' (t+s*a) (t+s*b) (zoom t s w) := by
  have hab' := zoom_mono (t := t) h.pos hab
  have hκ : 0 < s*n'/n := div_pos (mul_pos h.pos (by exact_mod_cast h.size'))
    (by exact_mod_cast h.size)
  have back {C : Bins} (hC : FreePartition C) := (partOn_aff hab).mpr (PartOn.free.mpr hC)
  have back' {C : Bins} (hC : FreePartition C) := (partOn_aff hab').mpr (PartOn.free.mpr hC)
  ext m
  constructor
  · intro hm e he
    obtain ⟨P, hP, h1, h2⟩ := hm (s*n'/n*e) (by positivity)
    obtain ⟨C, hC, rfl⟩ := exists_aff hab hP
    refine ⟨_, back' hC, fun Q hQ => ?_, (occ_zoom h.pos hab C).trans h2⟩
    obtain ⟨D, hD, rfl⟩ := exists_aff hab' hQ
    have h3 := h1 _ (back hD)
    rw [h.cost ha hab hb hC, h.cost ha hab hb hD, ← mul_add] at h3
    exact le_of_mul_le_mul_left h3 hκ
  · intro hm e he
    obtain ⟨P, hP, h1, h2⟩ := hm (e/(s*n'/n)) (by positivity)
    obtain ⟨C, hC, rfl⟩ := exists_aff hab' hP
    refine ⟨_, back hC, fun Q hQ => ?_, (occ_zoom h.pos hab C).symm.trans h2⟩
    obtain ⟨D, hD, rfl⟩ := exists_aff hab hQ
    rw [h.cost ha hab hb hC, h.cost ha hab hb hD]
    refine (mul_le_mul_of_nonneg_left (h1 _ (back' hD)) hκ.le).trans (le_of_eq ?_)
    rw [mul_add, mul_div_cancel₀ _ hκ.ne']

theorem Zoomed.win_eq (h : Zoomed f φ n n' t s c d) {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}
    (hw : IsWin win) (ha : c ≤ a) (hab : a < b) (hb : b ≤ d) :
    win f n a b = win φ n' (t+s*a) (t+s*b) ∘ zoom t s := by
  funext w
  rcases hw with rfl | rfl <;> simp only [Function.comp, winLo, winHi, h.winCounts_eq ha hab hb w]

/-! ### The law of the data -/

/-- Two families of counts have the same law if their characteristic functions agree. -/
theorem counts_law_of_char {Ω Ω' κ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : κ → Ω → ℕ} {Y : κ → Ω' → ℕ} (hX : ∀ j, Measurable (X j)) (hY : ∀ j, Measurable (Y j))
    (h : ∀ (J : Finset κ) (t : ↥J → ℝ), (∫ w, cexp (↑(∑ j : ↥J, (X j w:ℝ) * t j) * I) ∂P) =
      ∫ w, cexp (↑(∑ j : ↥J, (Y j w:ℝ) * t j) * I) ∂Q) :
    P.map (fun w j => X j w) = Q.map fun w j => Y j w := by
  have mX : Measurable fun w j => X j w := Measurable.of_eval hX
  have mY : Measurable fun w j => Y j w := Measurable.of_eval hY
  have hcast : Measurable (fun n : ℕ => (n:ℝ)) := measurable_of_countable _
  have key (J : Finset κ) : P.map (fun w (j : ↥J) => X j w) = Q.map fun w (j : ↥J) => Y j w := by
    let U (w : Ω) : EuclideanSpace ℝ ↥J := toLp 2 fun j => (X j w : ℝ)
    let W (w : Ω') : EuclideanSpace ℝ ↥J := toLp 2 fun j => (Y j w : ℝ)
    have hU : Measurable U := (MeasurableEquiv.toLp 2 (↥J → ℝ)).measurable.comp
      (Measurable.of_eval fun j => hcast.comp (hX j))
    have hW : Measurable W := (MeasurableEquiv.toLp 2 (↥J → ℝ)).measurable.comp
      (Measurable.of_eval fun j => hcast.comp (hY j))
    have h1 : P.map U = Q.map W := by
      have := (Measure.isProbabilityMeasure_map_iff (μ := P) hU.aemeasurable).mpr ‹_›
      have := (Measure.isProbabilityMeasure_map_iff (μ := Q) hW.aemeasurable).mpr ‹_›
      refine Measure.ext_of_charFun (funext fun t => ?_)
      rw [charFun_apply, charFun_apply, integral_map hU.aemeasurable (by fun_prop),
        integral_map hW.aemeasurable (by fun_prop)]
      simp only [PiLp.inner_apply, Real.inner_apply]
      exact h J t.ofLp
    let F (v : EuclideanSpace ℝ ↥J) (j : ↥J) : ℕ := ⌊v j⌋₊
    have hF : Measurable F := Measurable.of_eval fun j => ((measurable_pi_apply j).comp
      (MeasurableEquiv.toLp 2 (↥J → ℝ)).symm.measurable).nat_floor
    have h2 := congrArg (Measure.map F) h1
    rw [Measure.map_map hF hU, Measure.map_map hF hW] at h2
    simpa [Function.comp_def, F, U, W] using h2
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) mX.aemeasurable).mpr ‹_›
  refine IsProjectiveLimit.unique (P := fun J => P.map fun w (j : ↥J) => X j w) (fun J => ?_)
    fun J => ?_
  · rw [Measure.map_map (Finset.measurable_restrict J) mX]; rfl
  · rw [Measure.map_map (Finset.measurable_restrict J) mY]; exact (key J).symm

/-- The expected numbers of points agree. -/
theorem Zoomed.mass (h : Zoomed f φ n n' t s c d) (hl : c ≤ l) (hlr : l ≤ r) (hr : r ≤ d) :
    n * ∫ x in l..r, f x = n' * ∫ y in (t+s*l)..(t+s*r), φ y := by
  have h1 : ∫ x in l..r, n * f x = ∫ x in l..r, n' * s * φ (t + s*x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hlr] at hx
    exact h.eq x ⟨hl.trans hx.1, hx.2.trans hr⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_add_mul _ h.pos.ne', smul_eq_mul] at h1
  rw [h1]
  have := h.pos.ne'
  field_simp

/-- The intensities of the points agree on the image of [c,d). -/
theorem Zoomed.intensity (h : Zoomed f φ n n' t s c d) (hf : H1Density f) (hφ : H1Density φ) :
    (((n:ℝ≥0) • densLaw f).map fun x => t + s*x).restrict (Ico (t+s*c) (t+s*d)) =
      ((n':ℝ≥0) • densLaw φ).restrict (Ico (t+s*c) (t+s*d)) := by
  have := hf.prob
  have := hφ.prob
  have hz : Measurable fun x : ℝ => t + s*x := by fun_prop
  have := Measure.isFiniteMeasure_map ((n:ℝ≥0) • densLaw f) (fun x : ℝ => t + s*x)
  refine Measure.ext_of_Ico _ _ fun a b _ => ?_
  rw [Measure.restrict_apply measurableSet_Ico, Measure.restrict_apply measurableSet_Ico,
    Ico_inter_Ico, Measure.map_apply hz measurableSet_Ico]
  set a' := a ⊔ (t+s*c)
  set b' := b ⊓ (t+s*d)
  rcases le_or_gt b' a' with h1 | h1
  · simp [Ico_eq_empty_of_le h1]
  have hs := h.pos
  have e (y : ℝ) : t + s*((y-t)/s) = y := by field_simp; ring
  have ha : c ≤ (a'-t)/s := by
    rw [le_div_iff₀ hs]; have : t+s*c ≤ a' := le_max_right _ _; linarith
  have hb : (b'-t)/s ≤ d := by
    rw [div_le_iff₀ hs]; have : b' ≤ t+s*d := min_le_right _ _; linarith
  have hab : (a'-t)/s ≤ (b'-t)/s := by gcongr
  have h2 := h.mass ha hab hb
  rw [e, e] at h2
  have h3 : (fun x => t + s*x) ⁻¹' Ico a' b' = Ico ((a'-t)/s) ((b'-t)/s) := by
    have := zoom_Ico hs t ((a'-t)/s) ((b'-t)/s)
    rwa [e, e] at this
  rw [h3, smul_apply, smul_apply,
    ← ENNReal.toReal_eq_toReal_iff' 
      (by rw [ENNReal.smul_def, smul_eq_mul]; finiteness)
      (by rw [ENNReal.smul_def, smul_eq_mul]; finiteness)]
  simp only [ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul]
  change (n:ℝ)*(densLaw f).real _ = (n':ℝ)*(densLaw φ).real _
  rw [densLaw_mass hf (h.low.trans ha) hab (hb.trans h.high),
    densLaw_mass hφ (h.low'.trans (le_max_right _ _)) h1.le ((min_le_right _ _).trans h.high'), h2]

/-- **The law of the data.** Every statistic of the data in the image of [c,d) has the same law for
the moved data of the first model and for the second model. The statistic can be a row of counts. -/
theorem Zoomed.law (h : Zoomed f φ n n' t s c d) (hf : H1Density f) (hφ : H1Density φ)
    {α : Type*} [MeasurableSpace α] {Φ : Batch → α}
    (hΦ : Measurable[countField (Ico (t+s*c) (t+s*d))] Φ) :
    (poissonSample (densLaw f) n).map (Φ ∘ zoom t s) = (poissonSample (densLaw φ) n').map Φ := by
  have := hf.prob
  have := hφ.prob
  set A := Ico (t+s*c) (t+s*d)
  let κ := {S : Set ℝ // MeasurableSet S ∧ S ⊆ A}
  have hz : Measurable fun x : ℝ => t + s*x := by fun_prop
  have hX (S : κ) : Measurable fun w => countIn S.1 (zoom t s w) :=
    (measurable_countIn S.2.1).comp (zoom_meas t s)
  have hY (S : κ) : Measurable (countIn S.1) := measurable_countIn S.2.1
  have key : (poissonSample (densLaw f) n).map (fun w (S : κ) => countIn S.1 (zoom t s w)) =
      (poissonSample (densLaw φ) n').map fun w (S : κ) => countIn S.1 w := by
    refine counts_law_of_char hX hY fun J u => ?_
    let F := countTest (fun S : ↥J => S.1.1) u
    have hF : Measurable F := measurable_countTest (fun S : ↥J => S.1.2.1) u
    have h1 (v : Batch) : (∑ S : ↥J, (countIn S.1.1 v:ℝ) * u S) = ∑ k, F (v.2 k) :=
      countTest_sum (fun S : ↥J => S.1.1) u v
    simp only [h1]
    have h2 := poissonSample_char (densLaw f) n (hF.comp hz)
    have h3 := poissonSample_char (densLaw φ) n' hF
    refine h2.trans (Eq.trans ?_ h3.symm)
    congr 1
    have h0 : ∀ x, x ∉ A → phase F x = 0 := fun x hx => by
      have : F x = 0 := Finset.sum_eq_zero fun S _ =>
        indicator_of_notMem (fun h' => hx (S.1.2.2 h')) _
      simp [phase, this]
    have mF : Measurable (phase F) := by unfold phase; fun_prop
    have h4 := congrArg (fun m : Measure ℝ => ∫ x, phase F x ∂m) (h.intensity hf hφ)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero h0,
      setIntegral_eq_integral_of_forall_compl_eq_zero h0,
      integral_map hz.aemeasurable mF.aestronglyMeasurable, integral_smul_nnreal_measure,
      integral_smul_nnreal_measure] at h4
    simp only [NNReal.smul_def, NNReal.coe_natCast, Complex.real_smul] at h4
    exact h4
  ext E hE
  have m2 : Measurable Φ := hΦ.mono (countField_le _) le_rfl
  rw [Measure.map_apply (m2.comp (zoom_meas t s)) hE, Measure.map_apply m2 hE, preimage_comp]
  obtain ⟨D, hD, e⟩ := hΦ hE
  rw [← e]
  have h1 := congrArg (fun m => m D) key
  rwa [Measure.map_apply (Measurable.of_eval hX) hD, Measure.map_apply (Measurable.of_eval hY) hD]
    at h1

/-! ### Variance and covariance -/

variable {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-- The covariance with the sample size is the covariance with the number of observations in the
window. -/
theorem win_cov_cnt (hf : Continuous f) [IsProbabilityMeasure (densLaw f)] (hn : 0 < n)
    (hab : a < b) (hw : IsWin win) :
    cov[win f n a b, fun w => (w.1:ℝ); poissonSample (densLaw f) n] =
      cov[win f n a b, fun w => (cnt w a b:ℝ); poissonSample (densLaw f) n] := by
  set μ := densLaw f
  set P := poissonSample μ n
  set S := Ico a b
  have hS : MeasurableSet S := measurableSet_Ico
  have mW := four_two (hw.four (μ := μ) (n := n) hf hn hab)
  have mc {A : Set ℝ} (hA : MeasurableSet A) : MemLp (cen μ n A) 2 P := four_two
    ((memLp_four_iff (cen_meas hA).aestronglyMeasurable).mpr (cen_moments hA).1)
  have e1 : (fun w : Batch => (w.1:ℝ)) = fun w => (cen μ n S + cen μ n Sᶜ) w + n := by
    funext w
    have h1 := size_cen (μ := μ) (n := n) w
    have h2 := countIn_union (disjoint_compl_right (a := S)) w
    rw [union_compl_self] at h2
    have h3 := probReal_add_probReal_compl (μ := μ) hS
    simp only [Pi.add_apply, cen] at h1 ⊢
    rw [h2] at h1
    push_cast at h1
    rw [probReal_univ] at h1
    have h4 : n*μ.real S + n*μ.real Sᶜ = n := by rw [← mul_add, h3, mul_one]
    linarith
  have e2 : (fun w : Batch => (cnt w a b:ℝ)) = fun w => cen μ n S w + n*μ.real S := by
    funext w; rw [cen]; simp [cnt, S]
  have hind : IndepFun (win f n a b) (cen μ n Sᶜ) P := by
    refine (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (field_indep μ n disjoint_compl_right) (cen_field hS.compl).comap_le) ?_)
    exact (hw.measurable hf hn hab).comap_le
  rw [e1, e2, covariance_add_const_right (((mc hS).add (mc hS.compl)).integrable one_le_two),
    covariance_add_const_right ((mc hS).integrable one_le_two),
    covariance_add_right mW (mc hS) (mc hS.compl), hind.covariance_eq_zero mW (mc hS.compl),
    add_zero]

/-- The count of a window and the number of observations in it have the same law. -/
theorem Zoomed.pair_law (h : Zoomed f φ n n' t s c d) (hf : H1Density f) (hφ : H1Density φ)
    (hφc : Continuous φ) (hw : IsWin win) (ha : c ≤ a) (hab : a < b) (hb : b ≤ d) :
    (poissonSample (densLaw f) n).map (fun w => (win f n a b w, (cnt w a b:ℝ))) =
      (poissonSample (densLaw φ) n').map fun w =>
        (win φ n' (t+s*a) (t+s*b) w, (cnt w (t+s*a) (t+s*b):ℝ)) := by
  have hab' := zoom_mono (t := t) h.pos hab
  have hm := (zoom_mono (t := t) h.pos).monotone
  have hsub : Ico (t+s*a) (t+s*b) ⊆ Ico (t+s*c) (t+s*d) := Ico_subset_Ico (hm ha) (hm hb)
  have h1 := (hw.measurable hφc h.size' hab').mono (countField_mono hsub) le_rfl
  have h2 := countIn_field (A := Ico (t+s*c) (t+s*d)) measurableSet_Ico hsub
  rw [← h.law hf hφ (by
    let _ : MeasurableSpace Batch := countField (Ico (t+s*c) (t+s*d))
    exact h1.prodMk ((measurable_of_countable fun k : ℕ => (k:ℝ)).comp h2))]
  congr 1
  funext w
  simp only [Function.comp, cnt_zoom h.pos, h.win_eq hw ha hab hb]

/-- **The variance of the count of a window.** -/
theorem Zoomed.var (h : Zoomed f φ n n' t s c d) (hf : H1Density f) (hφ : H1Density φ)
    (hfc : Continuous f) (hφc : Continuous φ) (hw : IsWin win) (ha : c ≤ a) (hab : a < b)
    (hb : b ≤ d) : Var[win f n a b; poissonSample (densLaw f) n] =
      Var[win φ n' (t+s*a) (t+s*b); poissonSample (densLaw φ) n'] := by
  have hab' := zoom_mono (t := t) h.pos hab
  have h1 := (hw.measurable hfc h.size hab).mono (countField_le _) le_rfl
  have h2 := (hw.measurable hφc h.size' hab').mono (countField_le _) le_rfl
  have hc (l r : ℝ) : Measurable fun w : Batch => (cnt w l r : ℝ) :=
    (measurable_of_countable fun k : ℕ => (k:ℝ)).comp (measurable_countIn measurableSet_Ico)
  have h3 := congrArg (Measure.map Prod.fst) (h.pair_law hf hφ hφc hw ha hab hb)
  rw [Measure.map_map measurable_fst (h1.prodMk (hc a b)),
    Measure.map_map measurable_fst (h2.prodMk (hc _ _))] at h3
  rw [← variance_id_map h1.aemeasurable, ← variance_id_map h2.aemeasurable]
  exact congrArg (fun m => Var[id; m]) h3

/-- **The covariance of the count of a window with the sample size.** -/
theorem Zoomed.cov (h : Zoomed f φ n n' t s c d) (hf : H1Density f) (hφ : H1Density φ)
    (hfc : Continuous f) (hφc : Continuous φ) (hw : IsWin win) (ha : c ≤ a) (hab : a < b)
    (hb : b ≤ d) : cov[win f n a b, fun w => (w.1:ℝ); poissonSample (densLaw f) n] =
      cov[win φ n' (t+s*a) (t+s*b), fun w => (w.1:ℝ); poissonSample (densLaw φ) n'] := by
  have := hf.prob
  have := hφ.prob
  have hab' := zoom_mono (t := t) h.pos hab
  have h1 := (hw.measurable hfc h.size hab).mono (countField_le _) le_rfl
  have h2 := (hw.measurable hφc h.size' hab').mono (countField_le _) le_rfl
  have hc (l r : ℝ) : Measurable fun w : Batch => (cnt w l r : ℝ) :=
    (measurable_of_countable fun k : ℕ => (k:ℝ)).comp (measurable_countIn measurableSet_Ico)
  rw [win_cov_cnt hfc h.size hab hw, win_cov_cnt hφc h.size' hab' hw]
  have h3 := covariance_map_fun (μ := poissonSample (densLaw f) n) (X := Prod.fst (β := ℝ))
    (Y := Prod.snd (α := ℝ)) measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
    (h1.prodMk (hc a b)).aemeasurable
  have h4 := covariance_map_fun (μ := poissonSample (densLaw φ) n') (X := Prod.fst (β := ℝ))
    (Y := Prod.snd (α := ℝ)) measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
    (h2.prodMk (hc (t+s*a) (t+s*b))).aemeasurable
  rw [h.pair_law hf hφ hφc hw ha hab hb, h4] at h3
  exact h3.symm

end OracleCount.CLT
