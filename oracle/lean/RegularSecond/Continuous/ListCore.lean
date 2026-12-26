module

public import RegularSecond.Continuous.ListClip
public import RegularSecond.Continuous.ListBernstein
public import RegularSecond.Upper.Xi

/-! # The upper noise tail on a finite union of pieces -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators ENNReal NNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open Upper LineGap

variable {f v : ℝ → ℝ} {Ω : Set ℝ} {n : ℕ} {F h a s u t V B : ℝ}

def clipped (μ : Measure ℝ) (n : ℕ) (J : Finset ℤ) (C : ℤ → Set ℝ)
    (w : ℤ → ℝ) (B : ℝ) (b : Batch) :=
  ∑ j ∈ J, min (w j * ((countIn (C j) b:ℝ) - n*μ.real (C j))^2) B

theorem poisson_clip (μ : Measure ℝ) [IsProbabilityMeasure μ] {J : Finset ℤ}
    {C : ℤ → Set ℝ} {w : ℤ → ℝ} (hC : ∀ j, MeasurableSet (C j))
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (C i) (C j)) (hw : ∀ j, 0 ≤ w j)
    (hs : 0 < s) (ht : 0 < t) (hB : 0 ≤ B) (hb : 2*s*B ≤ t)
    (hv : 4*s*∑ j ∈ J, w j ^ 2 * (6*(n*μ.real (C j))^2 + 2*(n*μ.real (C j))) ≤ t^2) :
    (poissonSample μ (n:ℝ≥0)).real {b |
      (∑ j ∈ J, w j * (n*μ.real (C j))) + t ≤ clipped μ n J C w B b} ≤ exp (-s) := by
  set P := poissonSample μ (n:ℝ≥0)
  let l (j : ℤ) : ℝ≥0 := n * (μ (C j)).toNNReal
  have hl (j : ℤ) : (l j : ℝ) = n * μ.real (C j) := by simp [l, measureReal_def, ENNReal.toReal]
  let Y (j : J) (b : Batch) : ℝ := w j * ((countIn (C j) b : ℝ) - l j) ^ 2
  have hmeas (j : ℤ) := measurable_countIn (hC j)
  have hind : iIndepFun Y P := by
    have h1 : iIndepFun (fun j : J => countIn (C j)) P := countIn_independent μ _
      (fun j => hC j) fun i j hij => hd i i.2 j j.2 fun h => hij (Subtype.ext h)
    exact h1.comp (fun (j : J) (k : ℕ) => w j * ((k:ℝ) - l j) ^ 2) fun _ => measurable_of_countable _
  have hY (j : J) : Measurable (Y j) :=
    (measurable_of_countable fun k : ℕ => w j * ((k:ℝ) - l j) ^ 2).comp (hmeas j)
  have hlaw (j : ℤ) : MeasurePreserving (countIn (C j)) P (poissonMeasure (l j)) :=
    ⟨hmeas j, countIn_law μ _ (hC j)⟩
  have hL (j : J) : MemLp (Y j) 2 P :=
    ((poisson_dev (l j)).1.comp_measurePreserving (hlaw j)).const_mul (w j)
  have e1 (j : J) : P[Y j] = w j * l j := by
    have h2 : ∫ b, ((countIn (C j) b : ℝ) - l j) ^ 2 ∂P = l j := by
      have h3 := integral_map (μ := P) (hmeas j).aemeasurable
        (f := fun k : ℕ => ((k:ℝ) - l j) ^ 2) (measurable_of_countable _).aestronglyMeasurable
      rw [(hlaw j).map_eq, (poisson_centered (l j)).2.2.2] at h3
      exact h3.symm
    simp only [Y]
    rw [integral_const_mul, h2]
  have e2 (j : J) : P[fun b => Y j b ^ 2] ≤ w j ^ 2 * (6 * (l j:ℝ) ^ 2 + 2 * l j) := by
    have h2 : ∫ b, (((countIn (C j) b : ℝ) - l j) ^ 2) ^ 2 ∂P ≤ 6 * (l j:ℝ) ^ 2 + 2 * l j := by
      refine le_trans (le_of_eq ?_) (poisson_dev (l j)).2
      rw [← (hlaw j).map_eq,
        integral_map (hmeas j).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    simp only [Y, mul_pow]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have h := clip_tail (J := Finset.univ) hind hY
    (fun j b => mul_nonneg (hw j) (sq_nonneg _)) (fun j _ => hL j) hs ht hB hb
    ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => e2 j) (by positivity)).trans (by
      rw [Finset.univ_eq_attach, Finset.sum_attach J fun j =>
        w j ^ 2 * (6 * (l j:ℝ) ^ 2 + 2 * l j)]
      simpa only [hl] using hv))
  refine le_trans (le_of_eq ?_) h
  congr 1
  ext b
  simp only [mem_ofPred_eq,e1,clipped,Y,← hl]
  rw [Finset.univ_eq_attach, Finset.sum_attach J fun j => min (w j * ((countIn (C j) b:ℝ) - l j)^2) B,
    Finset.sum_attach J fun j => w j * (l j:ℝ)]

private theorem finite_cells (hh : 0 < h) (a : ℝ) (I : Finset ℤ) :
    ∃ J : Finset ℤ, ∀ x ∈ region I, bin h a x ∈ J := by
  obtain ⟨l,hl⟩ := I.bddBelow
  obtain ⟨r,hr⟩ := I.bddAbove
  refine ⟨Finset.Icc (bin h a l) (bin h a (r+1)),fun x hx => ?_⟩
  obtain ⟨i,hi,hix⟩ := mem_iUnion₂.mp hx
  have h1 : (l:ℝ) ≤ i := by exact_mod_cast hl (Finset.mem_coe.mpr hi)
  have h2 : (i:ℝ) ≤ r := by exact_mod_cast hr (Finset.mem_coe.mpr hi)
  have hm : Monotone (bin h a) := fun _ _ h =>
    sub_le_sub (Int.ceil_mono (div_le_div_of_nonneg_right (sub_le_sub h le_rfl) hh.le)) le_rfl
  exact Finset.mem_Icc.mpr ⟨hm (h1.trans hix.1.le),hm (hix.2.trans (by linarith))⟩

theorem region_tail (hf : WeakDensity f) (hF : ∀ x, f x ≤ F) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {n : ℕ} {s h t : ℝ} (I : Finset ℤ) (a : ℝ),
    0 < n → 0 < h → h ≤ 1 → 1 ≤ n*h*F → 1 ≤ s → 0 < t →
    32*s^3*F ≤ n*t →
    4*s*(6*n^2*h*(∑ i ∈ I, peak f i * pm f i) + 2*n*(∑ i ∈ I, pm f i)) ≤
      n^4*h^2*t^2 →
    (sampleLaw f n).real {X | ∑ i ∈ I, ∫ x in piece i, dens f h a X x ≤ -t} ≤
      K*n*exp (-s) := by
  classical
  have hp : IsProbabilityMeasure (dlaw f) := hf.isProbability
  obtain ⟨K,hK,hpK⟩ := iid_transfer (dlaw f)
  refine ⟨2*exp 1 + K,by linarith [exp_pos 1],?_⟩
  intro n s h t I a hn hh hh1 hB hs ht hclip hvar
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by positivity
  have := hf.isProbability_sample n
  let B := √(n*h*F)
  have hb := one_le_sqrt.mpr hB
  have hb2 : B^2 = n*h*F := sq_sqrt (zero_le_one.trans hB)
  let M := h * (4*s*B)^2
  let T := (n*h)^2*t
  have hM : 0 ≤ M := by unfold M; positivity
  have hT : 0 < T := by unfold T; positivity
  have hMT : 2*s*M ≤ T := by
    calc _ = n*h^2*(32*s^3*F) := by unfold M; rw [mul_pow,hb2]; ring
      _ ≤ n*h^2*(n*t) := by gcongr
      _ = _ := by unfold T; ring
  obtain ⟨J,hJ⟩ := finite_cells hh a I
  let C := cell h a
  let w := fun j => volume.real (C j ∩ region I)
  let μ := dlaw f
  have hw (j : ℤ) : 0 ≤ w j := measureReal_nonneg
  have hw1 (j : ℤ) : w j ≤ h := by
    refine (measureReal_mono (μ := volume) inter_subset_left (volume_cell_ne_top j)).trans_eq ?_
    rw [cell,Real.volume_real_Ioc_of_le (by linarith)]
    ring
  have hV : 4*s*∑ j ∈ J, w j^2 * (6*(n*μ.real (C j))^2 + 2*(n*μ.real (C j))) ≤ T^2 := by
    have hv := core_var_weak (a₀ := a) (I := I) (n := n) hf hh hh1 (le_refl 0) J
    simp only [core,add_zero,sub_zero] at hv
    refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 4*s)).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hvar (sq_nonneg h)).trans_eq (by unfold T; ring)
  have hpp := poisson_clip μ (measurableSet_cell h a)
    (fun i _ j _ hij => cell_disjoint hh hij) hw (by positivity) hT hM hMT hV
  let E := {b : Batch | (∑ j ∈ J, w j * (n*μ.real (C j))) + T ≤ clipped μ n J C w M b}
  have he : MeasurableSet E := by
    refine measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ => ?_)
    exact (measurable_of_countable fun k : ℕ => min (w j * ((k:ℝ)-n*μ.real (C j))^2) M).comp
      (measurable_countIn (measurableSet_cell h a j))
  have h1 := clip_grid hf hF hh hb hb2.ge hs J a
  have h2 := ((hpK n hn).1 E he).trans (mul_le_mul_of_nonneg_left hpp (by positivity))
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add h1 h2).trans ?_))
  · intro X hX
    by_cases bad : ∃ j ∈ J, 4*s*B ≤ |cen f (C j) X|
    · exact .inl bad
    right
    push Not at bad
    have hd (j : ℤ) : μ.real (C j) = mass f h a j :=
      dlaw_real_weak hf (measurableSet_cell h a j)
    have e (j : ℤ) : cen f (C j) X =
        (countIn (C j) (draw n X):ℝ) - n * μ.real (C j) := by
      rw [hd,cen,countIn,draw]
      push_cast
      rfl
    have eq : clipped μ n J C w M (draw n X) =
        ∑ j ∈ J, w j * ((countIn (C j) (draw n X):ℝ) - n * μ.real (C j)) ^ 2 := by
      refine Finset.sum_congr rfl fun j hj => min_eq_left ?_
      rw [← e,← sq_abs]
      exact mul_le_mul (hw1 j) (pow_le_pow_left₀ (abs_nonneg _) (bad j hj).le _)
        (sq_nonneg _) hh.le
    change (∑ j ∈ J, w j * (n*μ.real (C j))) + T ≤ clipped μ n J C w M (draw n X)
    rw [eq]
    change (∑ i ∈ I, ∫ x in piece i, dens f h a X x) ≤ -t at hX
    rw [← setIntegral_region (dens_integrable_weak hf hh X),setIntegral_dens hh hn,
      shortfall_eq hh X (measurableSet_region I) hJ,div_le_iff₀ (by positivity)] at hX
    simp only [short, mul_sub, Finset.sum_sub_distrib,count_eq hh] at hX
    simp only [w,hd,C]
    unfold T
    linarith
  · rw [add_mul,add_mul]
    exact add_le_add le_rfl (by gcongr; exact sqrt_le_iff.mpr ⟨hn0.le,by nlinarith⟩)


/-- Take a finite-piece estimate to the whole complement of M.
The intersections below allow the starting index to depend on the sample. -/
theorem pass_to_far (hf : WeakDensity f) (hh : 0 < h) (M : Finset ℤ) {z : ℝ≥0∞}
    (hz : ∀ I : Finset ℤ, Disjoint I M →
      sampleLaw f n {X | ∑ i ∈ I, ∫ x in piece i, dens f h a X x ≤ -t} ≤ z) :
    sampleLaw f n {X | 1/(n*h) - noise f h a X <
      (∑ i ∈ M, ∫ x in piece i, dens f h a X x) - t} ≤ z := by
  classical
  let W (X : Fin n → ℝ) (i : ℤ) := ∫ x in piece i, dens f h a X x
  let A (I : Finset ℤ) := {X | ∑ i ∈ I \ M, W X i ≤ -t}
  let B (J : Finset ℤ) := ⋂ I ≥ J, A I
  have hm : Monotone B := fun _ _ h _ hx => mem_iInter₂.mpr
    fun I hi => mem_iInter₂.mp hx I (h.trans hi)
  refine le_trans (measure_mono (t := ⋃ J, B J) ?_) ?_
  · intro X hX
    have he := hasSum_pieces (dens_integrable_weak (a := a) hf hh X)
    rw [integral_dens_weak hf hh X] at he
    obtain ⟨J,hJ⟩ := eventually_atTop.mp
      ((he.eventually (gt_mem_nhds hX)).and (eventually_ge_atTop M))
    refine mem_iUnion.mpr ⟨J,mem_iInter₂.mpr fun I hi => ?_⟩
    have h1 : (∑ i ∈ I, W X i) < (∑ i ∈ M, W X i) - t := (hJ I hi).1
    have h2 := Finset.sum_sdiff (f := W X) (hJ I hi).2
    change ∑ i ∈ I \ M, W X i ≤ -t
    linarith
  · rw [hm.measure_iUnion]
    exact iSup_le fun J => le_trans (measure_mono
      (show B J ⊆ A J from fun _ hx => mem_iInter₂.mp hx J le_rfl))
      (hz _ Finset.sdiff_disjoint)

end OracleCount.RegularSecond.Continuous
