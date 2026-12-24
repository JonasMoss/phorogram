module

public import Information.Rate
public import Information.Free

@[expose] public section

/-! # The information threshold for empirical histograms on [0,1]

The two rates charge either mutual information of a description of the
partition, or log cardinality of a predetermined menu. Heights are empirical.
See theorem_one for the profiles and budget_iff for arbitrary budget sequences. -/
open Filter MeasureTheory Set
open scoped Topology
namespace OracleCount.Information
open SharpRisk GeneralPilot
noncomputable section
variable {f : ℝ → ℝ} {r s : ℝ}

theorem budget_iff (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) (b : ℕ → ℝ) :
    (Beats (fits f) b (baseline f) ↔ PositiveRate b) ∧
    (Beats (menuBound f) b (baseline f) ↔ PositiveRate b) := by
  have h : Beats (menuBound f) b (baseline f) → Beats (fits f) b (baseline f) := by
    rintro ⟨ε,he,h⟩
    exact ⟨ε,he,h.mono fun _ hn => fits_of_menu hf hn⟩
  exact ⟨⟨necessary hf,h ∘ sufficient hf hne⟩,⟨necessary hf ∘ h,sufficient hf hne⟩⟩

theorem menu_subset (hf : H1Density f) :
    attainable (menuBound f) r ⊆ attainable (fits f) r :=
  fun _ h ε he => (h ε he).mono fun _ hn => fits_of_menu hf hn

theorem unrestricted_floor (hf : H1Density f) :
    ∀ R ∈ attainable (fits f) r, sharpC * J f ≤ R := by
  intro R h
  by_contra! hlt
  let ε := (sharpC * J f - R)/3
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨n,hn,Y,m,ρ,hρ,bins,hx,_,hb,_,hi,_,hu⟩ :=
    ((free_lower hf he).and (h ε he)).exists
  have hl : sharpC * J f - ε ≤ R+ε := (hn ρ bins hx hb hi).trans hu
  unfold ε at hl
  linarith

theorem lower_set (hf : H1Density f) : BddBelow (attainable (fits f) r) :=
  ⟨_,unrestricted_floor hf⟩

theorem menu_lower_set (hf : H1Density f) : BddBelow (attainable (menuBound f) r) :=
  (lower_set hf).mono (menu_subset hf)

theorem sandwich (hf : H1Density f) (hr : 0 ≤ r) :
    sharpC * J f ≤ D f r ∧ D f r ≤ Dmenu f r ∧ Dmenu f r ≤ baseline f := by
  have hm := baseline_mem hf hr
  exact ⟨le_csInf ⟨_,menu_subset hf hm⟩ (unrestricted_floor hf),
    csInf_le_csInf (lower_set hf) ⟨_,hm⟩ (menu_subset hf),
    csInf_le (menu_lower_set hf) hm⟩

theorem profiles_antitone (hf : H1Density f) :
    AntitoneOn (D f) (Ici 0) ∧ AntitoneOn (Dmenu f) (Ici 0) := by
  constructor
  · intro a ha b _ hab
    refine csInf_le_csInf (lower_set hf) ⟨_,menu_subset hf (baseline_mem hf ha)⟩ ?_
    intro R h ε he
    exact (h ε he).mono fun n hn => fits_mono hn (mul_le_mul_of_nonneg_left
      (by linarith : a+ε ≤ b+ε) (by unfold widthScale; positivity)) le_rfl
  · intro a ha b _ hab
    refine csInf_le_csInf (menu_lower_set hf) ⟨_,baseline_mem hf ha⟩ ?_
    intro R h ε he
    exact (h ε he).mono fun n hn => menu_mono hn (mul_le_mul_of_nonneg_left
      (by linarith : a+ε ≤ b+ε) (by unfold widthScale; positivity)) le_rfl

theorem zero_profiles (hf : H1Density f) :
    D f 0 = baseline f ∧ Dmenu f 0 = baseline f ∧
    Tendsto (D f) (𝓝[≥] 0) (𝓝 (baseline f)) ∧ Tendsto (Dmenu f) (𝓝[≥] 0) (𝓝 (baseline f)) := by
  have low (a : ℝ) (ha : a < baseline f) :
      ∃ δ > 0, ∀ r, 0 ≤ r → r < δ → a < D f r := by
    obtain ⟨δ,hδ,h⟩ := near_zero hf (half_pos (sub_pos.mpr ha))
    refine ⟨δ,hδ,fun r hr hl => ?_⟩
    exact lt_of_lt_of_le (by linarith : a < baseline f - (baseline f-a)/2)
      (le_csInf ⟨_,menu_subset hf (baseline_mem hf hr)⟩ (h r hl))
  obtain ⟨_,h1,h2⟩ := sandwich hf (le_refl 0)
  have h3 : baseline f ≤ D f 0 := by
    by_contra! h
    obtain ⟨δ,hd,hδ⟩ := low _ h
    exact lt_irrefl _ (hδ 0 le_rfl hd)
  have h4 : Tendsto (D f) (𝓝[≥] 0) (𝓝 (baseline f)) := by
    refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
    · obtain ⟨δ,hδ,h⟩ := low _ ha
      filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds hδ)] with r hr hd
      exact h r hr hd
    · filter_upwards [eventually_mem_nhdsWithin] with r hr
      exact ((sandwich hf hr).2.1.trans (sandwich hf hr).2.2).trans_lt ha
  exact ⟨le_antisymm (h1.trans h2) h3,le_antisymm h2 (h3.trans h1),h4,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' h4 tendsto_const_nhds
      (eventually_mem_nhdsWithin.mono fun _ hr => (sandwich hf hr).2.1)
      (eventually_mem_nhdsWithin.mono fun _ hr => (sandwich hf hr).2.2)⟩

theorem large_profiles (hf : H1Density f) :
    Tendsto (D f) atTop (𝓝 (sharpC * J f)) ∧ Tendsto (Dmenu f) atTop (𝓝 (sharpC * J f)) := by
  have hm : Tendsto (Dmenu f) atTop (𝓝 (sharpC * J f)) := by
    refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
    · filter_upwards [eventually_ge_atTop 0] with r hr
      exact ha.trans_le ((sandwich hf hr).1.trans (sandwich hf hr).2.1)
    obtain ⟨l,hl,hl'⟩ := ((eventually_gt_atTop 0).and
      ((critical_tendsto hf).eventually_lt_const ha)).exists
    obtain ⟨G,hG,hb,hlim⟩ := critical_budget_exact hf hl
    filter_upwards [eventually_ge_atTop (l*Real.log 2)] with r hr
    refine lt_of_le_of_lt (csInf_le (menu_lower_set hf) ?_) hl'
    intro ε he
    filter_upwards [hb,hlim.eventually_lt_const (lt_add_of_pos_right _ he),
      eventually_gt_atTop 0] with n hn hu hn0
    exact menu_mono (grid_menuBound hf hn0 (hG n) hn) (mul_le_mul_of_nonneg_left
      (hr.trans (le_add_of_nonneg_right he.le)) (by positivity)) hu.le
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
    ((eventually_ge_atTop 0).mono fun _ hr => (sandwich hf hr).1)
    ((eventually_ge_atTop 0).mono fun _ hr => (sandwich hf hr).2.1),hm⟩

/-- Theorem 1. The profiles need not coincide at positive finite rates. -/
theorem theorem_one (hf : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    D f 0 = baseline f ∧ Dmenu f 0 = baseline f ∧
    (∀ r > 0, sharpC * J f ≤ D f r ∧ D f r ≤ Dmenu f r ∧ Dmenu f r < baseline f) ∧
    AntitoneOn (D f) (Ici 0) ∧ AntitoneOn (Dmenu f) (Ici 0) ∧
    Tendsto (D f) (𝓝[≥] 0) (𝓝 (baseline f)) ∧ Tendsto (Dmenu f) (𝓝[≥] 0) (𝓝 (baseline f)) ∧
    Tendsto (D f) atTop (𝓝 (sharpC * J f)) ∧ Tendsto (Dmenu f) atTop (𝓝 (sharpC * J f)) := by
  obtain ⟨h1,h2,h3,h4⟩ := zero_profiles hf
  exact ⟨h1,h2,fun r hr => by
    obtain ⟨L,hL,h⟩ := positive_mem hf hne hr
    exact ⟨(sandwich hf hr.le).1,(sandwich hf hr.le).2.1,
      lt_of_le_of_lt (csInf_le (menu_lower_set hf) h) hL⟩,
    (profiles_antitone hf).1,(profiles_antitone hf).2,h3,h4,large_profiles hf⟩

end
end OracleCount.Information
