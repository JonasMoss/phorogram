module

public import RegularSecond.Aggregate.PhaseAttainment

/-! # Expected cost of restricting the eight-phase comparator to the menu -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Aggregate.Phases.Excess
open LineSpline

variable {f f' : ℝ → ℝ}

private theorem variance_cost {n j M d R : ℝ} (hn : 0 < n) (hj : 0 < j)
    (hm : 0 < M) (hd : 0 < d) (hr : 0 ≤ R) (hu : j ≤ 2*M) (hj' : j ≤ n) :
    (1 / (n ^ 2 * (1/j))) ^ 2 * (4 * n ^ 2 * (1/j * R) + 8 * n) / (d * (M/n)) ≤
      ((8*R+16)/d)/n := by
  calc _ = (4*j*R + 8*j*(j/n))/(d*M*n) := by field_simp
       _ ≤ (4*(2*M)*R + 8*(2*M)*1)/(d*M*n) := by gcongr; rwa [div_le_one hn]
       _ = _ := by field_simp; ring

/-- A measurable upper bound for the loss of a menu competitor relative to
the unrestricted infimum. No measurable choice of competitor is needed. -/
theorem comparator (hf : LineH1 univ f f') :
    ∃ K > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∃ Z : (Fin n → ℝ) → ℝ,
      Integrable Z (sampleLaw f n) ∧ (∫ X, Z X ∂sampleLaw f n) ≤ K/n ∧
      (∀ X, 0 ≤ Z X) ∧ ∀ X, ∃ j ∈ menu n, ∃ q : Fin 8,
        loss f (1/j) (edge j q) X - bestLoss eightGrids f X ≤ Z X := by
  obtain ⟨ρ,hρ,B,hB,hfar⟩ :=
    hf.far_margin domain (𝒢 := freeGrids) (Or.inl ⟨rfl,rfl⟩) (by norm_num : (0:ℝ) < 1/2)
  have ha : 0 < slopeEnergy (LineSpline.pr f') := by
    rw [LineSpline.pr_energy]; exact hf.slope_pos domain
  let d := ρ/4
  have hd : 0 < d := by unfold d; positivity
  let R := ∫ x, f x ^ 2
  have hR : 0 ≤ R := integral_nonneg fun _ => sq_nonneg _
  refine ⟨(8*R+16)/d + (3/2+ρ)*B,by positivity,?_⟩
  filter_upwards [hfar, LineGap.ref_bias domain hf hd,hf.scale_facts domain (1/d),
    near_menu ha,ceil_facts ha,Noise.menu_facts] with n hfar hb ⟨hn,hM,hdM,_,_⟩ hnear hceil hmenu
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set M := lineCount f' n
  have hm : 0 < M := by linarith
  let j := ⌈M⌉₊
  have hj := Nat.ceil_pos.mpr hm
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hjm : j ∈ menu n := by
    have := hnear _ hceil.1
    rwa [pr_count] at this
  have hjn : (j:ℝ) ≤ n := by exact_mod_cast (hmenu.2 j hjm).2
  have hMj : M ≤ j := Nat.le_ceil M
  have hu : (j:ℝ) < M + 1 := Nat.ceil_lt_add_one hm.le
  have hprob := (hf.weak domain).isProbability_sample n
  let H : ℝ := 1 / j
  have hh : 0 < H := by unfold H; positivity
  let T := (3/2+ρ)*(M/n)
  have ht : 0 < T := by unfold T; positivity
  let u := d*(M/n)
  have hU : 0 < u := by unfold u; positivity
  have hr : risk f n H 0 + u ≤ T := by
    have ht' : 1 ≤ M*d := (div_le_iff₀ hd).mp hdM
    have hc : 1 / (n * H) ≤ (1+d) * (M/n) := by
      rw [show 1 / (n * H) = (j:ℝ) / n by unfold H; field_simp,
        ← mul_div_assoc,div_le_div_iff_of_pos_right hn']
      linarith
    change bias f H 0 ≤ _ at hb
    unfold T u d at *
    linarith only [hb,hc,risk_le_weak (a := 0) (hf.weak domain) hh hn,
      show 0 ≤ ρ * (M/n) by positivity]
  let F := {X : Fin n → ℝ | ∃ G ∈ freeGrids, 1/2*M < |1/G.1-M| ∧ loss f G.1 G.2 X < T}
  let E := toMeasurable (sampleLaw f n) F
  have hE : MeasurableSet E := measurableSet_toMeasurable _ _
  let V := fun X : Fin n → ℝ => (loss f H 0 X - risk f n H 0)^2
  let Z := fun X => V X / u + E.indicator (fun _ => T) X
  obtain ⟨hi,hv⟩ := LineFormula.loss_var (a := 0) (hf.weak domain) hh hn
  have hi' : Integrable V (sampleLaw f n) := hi
  have hiE := (integrable_const (μ := sampleLaw f n) T).indicator hE
  have hz (X : Fin n → ℝ) : 0 ≤ Z X := add_nonneg (div_nonneg (sq_nonneg _) hU.le)
    (indicator_nonneg (fun _ _ => ht.le) _)
  refine ⟨Z,(hi'.div_const u).add hiE,?_,hz,?_⟩
  · unfold Z
    rw [integral_add (hi'.div_const u) hiE,integral_div,integral_indicator hE,setIntegral_const,
      smul_eq_mul,add_div]
    refine add_le_add ((div_le_div_of_nonneg_right hv hU.le).trans
      (variance_cost hn' hj' hm hd hR (by linarith) hjn)) ?_
    have hmeas : (sampleLaw f n).real E ≤ B/n := by
      rw [Measure.real,show sampleLaw f n E = sampleLaw f n F from measure_toMeasurable _]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hfar
    have hT : T ≤ 3/2+ρ := mul_le_of_le_one_right (by positivity)
      ((div_le_one hn').mpr (hMj.trans hjn))
    rw [mul_comm (3/2+ρ),mul_div_right_comm]
    exact mul_le_mul hmeas hT ht.le (by positivity)
  intro X
  have href : loss f H 0 X ≤ T + V X / u := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hU]
    unfold V
    nlinarith only [mul_le_mul_of_nonneg_right hr hU.le,
      sq_nonneg (loss f H 0 X - risk f n H 0 - u/2),sq_nonneg u]
  by_cases h : X ∈ E ∨ T ≤ bestLoss eightGrids f X
  · refine ⟨j,hjm,0,?_⟩
    rw [show edge j 0 = 0 by simp [edge]]
    change loss f H 0 X - _ ≤ _
    unfold Z
    rcases h with he|he
    · rw [indicator_of_mem he]
      linarith only [href,bestLoss_nonneg eightGrids f X]
    · linarith only [href,he,show 0 ≤ E.indicator (fun _ => T) X from
        indicator_nonneg (fun _ _ => ht.le) _]
  push Not at h
  obtain ⟨m,hmem,p,he⟩ := attain_near (f := f) X (half_pos (sub_pos.mpr h.2)) (by
    intro m hm p hl
    have hclose : |(m:ℝ)-M| ≤ M/2 := by
      by_contra! hout
      apply h.1
      apply subset_toMeasurable (sampleLaw f n) F
      refine ⟨(1/m,edge m p),?_,?_,?_⟩
      · change 0 < 1/(m:ℝ); positivity
      · simp only [one_div_one_div]; linarith only [hout]
      · exact hl.trans_lt (by linarith only [h.2])
    have hw := hnear m (by rw [CloseTo,pr_count]; exact hclose)
    exact Finset.mem_product.mpr ⟨Noise.mem_menuF.mpr ⟨hmenu.2 m hw,hw⟩,Finset.mem_univ _⟩)
  exact ⟨m,hmem,p,by rw [he,sub_self]; exact hz X⟩

end OracleCount.RegularSecond.Aggregate.Phases.Excess
