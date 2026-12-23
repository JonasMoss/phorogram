module

public import SharpCount.UnitIdentity
public import SharpCount.UnitPassage

/-! Lemma 5, steps 2 to 4. A sign test at a scale finer than the jumps is close to the sign test
against any coarse rounding of the curve, for all curves of energy one at once. A strong rounding
of u is also a rounding of u + h for small h. So the curves u + h share their coarse tests. -/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount

variable {ε C y θ h c : ℝ} {j d k m : ℕ} {u v : ℝ → ℝ}

theorem energy_add (hu : HasEnergyOn u 0 1 1) (h : ℝ) : HasEnergyOn (fun t => u t + h) 0 1 1 :=
  ⟨hu.nonneg, fun hd => by simpa using hu.bound hd⟩

theorem leaf_add (h : ℝ) : Leaf (fun t => u t + h) j d k ↔ Leaf u j d k := by
  have (d k : ℕ) : Fails (fun t => u t + h) j d k ↔ Fails u j d k := by
    simp [Fails, FailsTest]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩
  · exact ⟨h1, h2, by rwa [this] at h3, by simpa only [this] using h4⟩
  · exact ⟨h1, h2, by rwa [this], by simpa only [this] using h4⟩

/-- A strong rounding of u serves all translates by at most a quarter of the scale. -/
theorem rounded_add (hv : Rounded u j v) (hs : ∀ x ∈ Icc (0:ℝ) 1, |u x - v x| ≤ 3*width j/4)
    (hh : |h| ≤ width j / 4) : Rounded (fun t => u t + h) j v := by
  refine ⟨fun hl => hv.code ((leaf_add h).mp hl), fun hl => hv.last ((leaf_add h).mp hl), ?_,
    hv.variation⟩
  intro x hx
  rw [show u x + h - v x = (u x - v x) + h by ring]
  exact (abs_add_le _ _).trans (by linarith [hs x hx])

/-- `weighted_shift` before its coarse step: any rounding at the coarse scale is allowed. -/
theorem rounded_shift (l : ℕ) {B δ : ℝ} (hC : 1 ≤ C) (hy : 1 ≤ y) (hB : 1 ≤ B) (hδ : 0 < δ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (J : ℕ) (b ε : ℝ) (s : Finset ℝ) (z χ : ℝ → ℝ),
      m < J+l → ε ≤ 1 → ε ≤ C * width (J+l) → |b| ≤ C * width (J+l) → Weight χ →
      (∀ t ∈ s, t ∈ Ico (0:ℝ) 1) → z 0 = 0 → Measurable z →
      WeightedEvent χ z s (terminalSign (J+l) b) C ε y → timePeak z J ≤ B →
      ∀ u, HasEnergyOn u 0 1 1 → ∀ v, Rounded u (J+l) v → ∀ v₀, Rounded u m v₀ →
      |realization ε s (fun t => χ t * if b < z t - v t then 1 else 0) -
       realization ε s (fun t => χ t * if 0 < z t - v₀ t then 1 else 0)| < δ := by
  have hC0 := zero_le_one.trans hC
  have hB0 := zero_le_one.trans hB
  have hk : 0 ≤ incrementConstant C (roundingCost l) := by
    unfold incrementConstant cellConstant roundingCost; positivity
  have hδ2 := half_pos hδ
  obtain ⟨m₀,hm₀⟩ := uniform_chain_tail
    (show 0 ≤ incrementConstant C (roundingCost l) * y^2 * B^(5/6:ℝ) by positivity) hδ2
  refine ⟨m₀, ?_⟩
  intro m hmm J b ε s z χ hmn he1 he hb hχ hτ hz hmz h hq u hu v hv v₀ hv₀
  obtain ⟨w,hw⟩ := rounded_chain hu
  let r (j : ℕ) := if j = J+l then v else if j = m then v₀ else w j
  have ha (j : ℕ) (_ : j ≤ J+l) : Rounded u j (r j) := by
    unfold r
    split
    · subst j; exact hv
    · split
      · subst j; exact hv₀
      · exact hw j
  have hg := terminalSign_admissible hC hb
  obtain ⟨hQ,_,ht⟩ := timePeak_bounds z J
  have hi (p : ℕ) (hₘ : p ≤ J+l) :
      IntervalIntegrable (evaluated (terminalSign (J+l) b) r z p) volume 0 1 :=
    (ha p hₘ).rule_integrable hu (hg.meas p hₘ) (hg.band p hₘ).1 hmz
  have hh (N : ℕ) (hN : m₀ ≤ N) (hN' : N ≤ J+l) := hm₀ N hN
    (fun j => weightedValue ε χ s (terminalSign (J+l) b) r z (min j (J+l))) (by
      intro j hj
      have hj1 : j+1 ≤ J+l := Nat.succ_le_of_lt (lt_of_lt_of_le hj hN')
      simp only [min_eq_left hj1, min_eq_left (Nat.le_of_succ_le hj1)]
      have hε := he.trans (mul_le_mul_of_nonneg_left (width_anti.antitone hj1) hC0)
      refine (h.increment hχ hC hy (roundingCost_ge l) hQ hτ he1 hz hε hu
        (ha _ hj1) (ha _ (Nat.le_of_succ_le hj1)) (hg.band _ hj1)
        (hg.band _ (Nat.le_of_succ_le hj1))
        (timeTube_extra hQ hj1 (ht u hu)) (hi _ hj1) (hi _ (Nat.le_of_succ_le hj1))).trans ?_
      have hq0 := zero_le_one.trans hQ
      gcongr)
  have h1 := hh (J+l) (hmm.le.trans hmn.le) le_rfl
  have h2 := hh m hmm hmn.le
  simp only [min_self, min_eq_left hmn.le] at h1 h2
  have hf : weightedValue ε χ s (terminalSign (J+l) b) r z (J+l) =
      realization ε s (fun t => χ t * if b < z t - v t then 1 else 0) := by
    simp [weightedValue, evaluated, terminalSign, r]
  have hf' : weightedValue ε χ s (terminalSign (J+l) b) r z m =
      realization ε s (fun t => χ t * if 0 < z t - v₀ t then 1 else 0) := by
    simp [weightedValue, evaluated, terminalSign, r, hmn.ne]
  rw [← hf, ← hf']
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith

/-- A grid level l beyond the jump size at which roundings are finer than θε/4. -/
theorem fine_scale {θ : ℝ} (ht : 0 < θ) :
    ∃ l : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ J : ℕ, C * width (J+l) = width J ∧
      ∀ ε : ℝ, width J ≤ 2*ε → width (J+l) ≤ θ*ε/4 := by
  obtain ⟨l,hl⟩ : ∃ l : ℕ, width l < θ/8 :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).eventually_lt_const (show 0 < θ/8 by positivity)).exists
  refine ⟨l, 1 / width l, (le_div_iff₀ (width_pos _)).mpr ?_, fun J => ?_⟩
  · rw [one_mul]
    exact (width_anti.antitone (Nat.zero_le l)).trans_eq (by simp [width])
  rw [show width (J+l) = width J * width l by rw [width,width,width,pow_add]]
  constructor
  · have := width_pos l
    field_simp
  · intro ε he
    linarith only [mul_le_mul_of_nonneg_left hl.le (width_pos J).le,
      mul_le_mul_of_nonneg_right he ht.le]

theorem exp_small (A : ℝ) {ν : ℝ} (hν : 0 < ν) : ∃ y : ℝ, 1 ≤ y ∧ A * exp (-y) ≤ ν := by
  have h : Tendsto (fun y : ℝ => A * exp (-y)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero).const_mul A
  obtain ⟨y, h1, h2⟩ := ((eventually_ge_atTop (1:ℝ)).and (h.eventually (Iio_mem_nhds hν))).exists
  exact ⟨y, h1, le_of_lt h2⟩

/-- The reversed set of times. -/
theorem ind_reflect (D : Set ℝ) :
    ind ((fun t : ℝ => 1 - t) ⁻¹' D) = fun t => ind D (1-t) := by
  funext t; simp only [ind, indicator, mem_preimage, Pi.one_apply]

theorem volume_reflect {D : Set ℝ} (hD : MeasurableSet D) :
    volume.real ((fun t : ℝ => 1 - t) ⁻¹' D ∩ Ico 0 1) = volume.real (D ∩ Ico 0 1) := by
  have h1 : (fun t : ℝ => 1 - t) ⁻¹' D ∩ Ico 0 1 = (fun t : ℝ => 1 - t) ⁻¹' (D ∩ Ioc 0 1) := by
    ext t; simp only [mem_inter_iff, mem_preimage, mem_Ico, mem_Ioc]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨a, by linarith, by linarith⟩
    · rintro ⟨a, b, c⟩; exact ⟨a, by linarith, by linarith⟩
  rw [h1, measureReal_def, (Measure.measurePreserving_sub_left volume (1:ℝ)).measure_preimage
    (hD.inter measurableSet_Ioc).nullMeasurableSet, measureReal_def]
  congr 1
  exact measure_congr (Filter.EventuallyEqSet.inter (Filter.EventuallyEqSet.refl _ D)
    Ico_ae_eq_Ioc.symm)

end OracleCount.SharpCount
