module
public import ManyFits.Main
public import GeneralPilot.Spline
import Mathlib.Tactic

/-! The number of different variants, and the final theorem. -/
open MeasureTheory Set Filter Topology
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.ManyFits
open GeneralPilot SharpRisk
variable {f : ℝ → ℝ} {p G q s L K : ℕ → ℕ} {B : ∀ n : ℕ, (Fin n → ℝ) → Bins}

/-- With probability tending to one there are at least p different variants. -/
theorem many_different (h : H1Density f)
    (hl : ∀ᶠ n in atTop, Layout (G n) (q n) (s n) (L n) (K n))
    (hs : ∀ n, s n = 4*(Nat.clog 2 (p n)+1)) (hK : ∀ n, K n = G n/L n)
    (hL : Tendsto (fun n : ℕ => (L n:ℝ)/G n) atTop (𝓝 0))
    (hw : ∀ᶠ n : ℕ in atTop, 2*((q n:ℝ)/G n) ≤ 1/(n:ℝ)^(1/3:ℝ) ∧
      1/(n:ℝ)^(1/3:ℝ)/2 ≤ 2*((q n:ℝ)/G n))
    (hB : ∀ n X, PartitionOn (OnGrid (G n)) (B n X)) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real {X | p n ≤
      ((choices (G n) (q n) (s n) (L n) (K n) (B n X)).image (fit X)).card}) atTop (𝓝 1) := by
  have hD := h.dens
  obtain ⟨S,hS⟩ : ∃ S, ∀ x, ext f x ≤ S := by
    obtain ⟨S,hS⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hD.cont.continuousOn (s := Icc (0:ℝ) 1))
    refine ⟨S,fun x => ?_⟩
    have hm : max 0 (min x 1) ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
    have := (le_abs_self _).trans (hS _ hm)
    rw [ext_eq hm] at this
    exact this
  have hS0 : 0 ≤ S := (hD.nonneg 0).trans (hS 0)
  obtain ⟨c,hc,hgood⟩ := good_window h hl hK hL
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have hδ : Tendsto (fun n : ℕ => 1-2*(1/√(c/2)*(1/(n:ℝ)^(1/3:ℝ)))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := by
      simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp ht
    simpa using ((h1.const_mul (1/√(c/2))).const_mul 2).const_sub 1
  have hprob (n : ℕ) : IsProbabilityMeasure (sampleLaw f n) := by
    have := hD.prob
    rw [h.law_ext] at this
    unfold sampleLaw iidLaw; infer_instance
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hδ tendsto_const_nhds ?_
    (Eventually.of_forall fun n => measureReal_le_one)
  filter_upwards [hl,hgood,hw,eventually_gt_atTop 0,ht.eventually_ge_atTop (2*S+1)]
    with n hn ⟨i,hi,hf⟩ ⟨w1,w2⟩ hn0 hnS
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  set t := (n:ℝ)^(1/3:ℝ)
  have ht0 : 0 < t := by simp only [t]; positivity
  have e2 : (n:ℝ) = t^3 := by
    simp only [t]; rw [← Real.rpow_natCast,← Real.rpow_mul hn'.le]; norm_num
  have hSw : S*(2*((q n:ℝ)/G n)) ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left w1 hS0).trans ?_
    rw [mul_one_div,div_le_iff₀ ht0]; linarith
  have hu := untied_prob hn hD hc hS hn0 hi hf hSw
  rw [h.law_ext] at hu
  have hd : 1/√(n*(c*(2*((q n:ℝ)/G n)))) ≤ 1/√(c/2)*(1/t) := by
    have h1 : c/2*t^2 ≤ n*(c*(2*((q n:ℝ)/G n))) := by
      have := mul_le_mul_of_nonneg_left w2 (by positivity : 0 ≤ (n:ℝ)*c)
      have e : (n:ℝ)*c*(1/t/2) = c/2*t^2 := by rw [e2]; field_simp
      linarith
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq ht0.le] at h2
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by positivity) h2
  set bad := {X : Fin n → ℝ | (s n:ℝ)/2 ≤
    ((Finset.range (s n)).filter fun j => Tied X (G n) (q n) (L n) (i,j)).card}
  set E := {X : Fin n → ℝ | p n ≤
    ((choices (G n) (q n) (s n) (L n) (K n) (B n X)).image (fit X)).card}
  have hcov : (univ : Set (Fin n → ℝ)) ⊆ E ∪ bad := by
    intro X _
    by_cases hX : X ∈ bad
    · exact Or.inr hX
    left
    have hX : (((Finset.range (s n)).filter fun j => Tied X (G n) (q n) (L n) (i,j)).card:ℝ) <
        (s n:ℝ)/2 := not_le.mp hX
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range (s n))
      (fun j => Tied X (G n) (q n) (L n) (i,j))
    rw [Finset.card_range] at h1
    have h2 : Nat.clog 2 (p n) ≤
        ((Finset.range (s n)).filter fun j => ¬Tied X (G n) (q n) (L n) (i,j)).card := by
      have h3 : 2*((Finset.range (s n)).filter fun j => Tied X (G n) (q n) (L n) (i,j)).card < s n := by
        have : (2*(((Finset.range (s n)).filter fun j => Tied X (G n) (q n) (L n) (i,j)).card:ℝ)) <
          s n := by linarith
        exact_mod_cast this
      have := hs n
      omega
    have h3 : ((Finset.range (s n)).filter fun j => ¬Tied X (G n) (q n) (L n) (i,j)).card ≤
        ((Finset.range (K n) ×ˢ Finset.range (s n)).filter
          fun v => ¬Tied X (G n) (q n) (L n) v).card := by
      refine Finset.card_le_card_of_injOn (fun j => (i,j)) (fun j hj => ?_) fun a _ b _ hab =>
        (Prod.ext_iff.mp hab).2
      obtain ⟨g1,g2⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi,g1⟩,g2⟩)
    have h4 := family_card hn hD (hB n X) X
    change p n ≤ _
    refine (Nat.le_pow_clog one_lt_two _).trans ((Nat.pow_le_pow_right two_pos (h2.trans h3)).trans
      (h4.trans (Finset.card_le_card (Finset.image_subset_image ?_))))
    unfold choices
    rw [if_pos hn]
    exact Finset.subset_insert _ _
  have h1 : (1:ℝ) ≤ (sampleLaw f n).real E+(sampleLaw f n).real bad := by
    have := (measureReal_mono (μ := sampleLaw f n) hcov (measure_ne_top _ _)).trans
      (measureReal_union_le E bad)
    rwa [probReal_univ] at this
  change (sampleLaw f n).real bad ≤ _ at hu
  linarith

/-- **Many different fits are sharp.** Let G be the number of cells of a deterministic grid, of
larger order than n^(1/3) and smaller order than n^(2/3), and let log p = o(n^(1/3)). One rule gives
a finite family A of partitions with edges on the grid. For every density in H¹[0,1] the mean of the
largest loss in the family has the limit of the oracle risk. With probability tending to one the
family has at least p histograms that differ in L²[0,1]. -/
theorem many_sharp_fits
    (hp : Tendsto (fun n : ℕ => Real.log (p n)/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) (hG0 : ∀ n, 0 < G n)
    (hG1 : Tendsto (fun n : ℕ => (G n:ℝ)/(n:ℝ)^(1/3:ℝ)) atTop atTop)
    (hG2 : Tendsto (fun n : ℕ => (G n:ℝ)/(n:ℝ)^(2/3:ℝ)) atTop (𝓝 0)) :
    ∃ A : ∀ n : ℕ, (Fin n → ℝ) → Finset Bins,
      (∀ n X, (A n X).Nonempty ∧ ∀ C ∈ A n X, PartitionOn (OnGrid (G n)) C) ∧
      ∀ f : ℝ → ℝ, H1Density f →
        (∀ᶠ n in atTop, Integrable (fun X => worst f X (A n X)) (sampleLaw f n)) ∧
        Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)*∫ X, worst f X (A n X) ∂sampleLaw f n) atTop
          (𝓝 (sharpC*∫ x in (0:ℝ)..1, (f x*|deriv f x|)^(2/3:ℝ))) ∧
        Tendsto (fun n : ℕ => (sampleLaw f n).real
          {X | p n ≤ ((A n X).image (fit X)).card}) atTop (𝓝 1) := by
  obtain ⟨r,-,hr,-,-,hmin,-,-⟩ := data_driven_histogram
  have hl2 (n) : L2Pilot (cvSpline n (r n)) := l2Pilot_hatSum fun _ => cvSpline_coef (hr n) _
  choose B hB hR using fun n => exists_grid_rule (hl2 n) (hG0 n)
  have hgrid := fun n X => (hB n X).1
  obtain ⟨q,s,L,K,hl,hs,hK,hKs,hL,hw⟩ := scales hp hG1 hG2
  refine ⟨fun n X => choices (G n) (q n) (s n) (L n) (K n) (B n X),fun n X =>
    ⟨Finset.insert_nonempty _ _,fun C hC =>
      choices_grid density_h1.dens (hgrid n X) hC⟩,fun f h => ?_⟩
  have hc : ContinuousOn f (Icc 0 1) := by
    have := h.ac.continuousOn; rwa [uIcc_of_le zero_le_one] at this
  obtain ⟨hi,hV⟩ := grid_pilot_sharp h (cvSpline_risk h hr hmin) hG0 hG1 hB
    fun n => (hR n).measurable_comp (measurable_histLoss_fixed hc)
  obtain ⟨-,w1,w2⟩ := worst_risk h hl hG2 hKs (hw.mono fun _ h => h.1) hgrid hR hi hV
  exact ⟨w1,w2,many_different h hl hs hK hL hw hgrid⟩

end OracleCount.ManyFits
