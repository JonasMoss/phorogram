module

public import Information.Rate

@[expose] public section

/-! A single sequence of vanishing slacks realizes the asymptotic rate and risk. -/
open Filter Set
open scoped Topology
namespace OracleCount.Information

/-- Simultaneous diagonalization in rate and risk. At each sample size add a
strictly positive vanishing correction to the infimum of the feasible slacks.
No finite-sample optimizer is needed. -/
theorem attainable_iff_diagonal {P : Plan} {R r : ℝ}
    (hmono : ∀ {n : ℕ} {b b' L L' : ℝ}, P n b L → b ≤ b' → L ≤ L' → P n b' L') :
    R ∈ attainable P r ↔ ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, P n (widthScale n*(r+u n)) (R+u n) := by
  have mono (n : ℕ) {s t : ℝ} (hst : s ≤ t) (h : P n (widthScale n*(r+s)) (R+s)) :
      P n (widthScale n*(r+t)) (R+t) :=
    hmono h (mul_le_mul_of_nonneg_left (by linarith) (by unfold widthScale; positivity))
      (by linarith)
  constructor
  · intro h
    let F (n : ℕ) := {s : ℝ | 0 < s ∧ P n (widthScale n*(r+s)) (R+s)}
    have low (n) : ∀ s ∈ F n, 0 ≤ s := fun _ hs => hs.1.le
    have hne : ∀ᶠ n in atTop, (F n).Nonempty := by
      filter_upwards [h 1 one_pos] with n hn
      exact ⟨1,one_pos,hn⟩
    have lim : Tendsto (fun n => sInf (F n)) atTop (𝓝 0) := by
      apply tendsto_order.mpr
      constructor
      · intro a ha
        filter_upwards [hne] with n hn
        exact ha.trans_le (le_csInf hn (low n))
      · intro a ha
        filter_upwards [h (a/2) (half_pos ha)] with n hn
        exact lt_of_le_of_lt (csInf_le (show BddBelow (F n) from ⟨0,low n⟩)
          (show a/2 ∈ F n from ⟨half_pos ha,hn⟩)) (half_lt_self ha)
    refine ⟨fun n => sInf (F n) + 1/((n:ℝ)+1), ?_, ?_⟩
    · simpa only [add_zero] using lim.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [hne] with n hn
    obtain ⟨s,hs,hlt⟩ := exists_lt_of_csInf_lt hn
      (lt_add_of_pos_right (sInf (F n)) (show 0 < 1/((n:ℝ)+1) by positivity))
    exact mono n hlt.le hs.2
  · rintro ⟨u,hu,h⟩ ε hε
    filter_upwards [h,hu.eventually (gt_mem_nhds hε)] with n hn hu'
    exact mono n (le_of_lt hu') hn

theorem attainable_fits_iff {f : ℝ → ℝ} {R r : ℝ} :
    R ∈ attainable (fits f) r ↔ ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, fits f n (widthScale n*(r+u n)) (R+u n) :=
  attainable_iff_diagonal fits_mono

theorem attainable_menu_iff {f : ℝ → ℝ} {R r : ℝ} :
    R ∈ attainable (menuBound f) r ↔ ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, menuBound f n (widthScale n*(r+u n)) (R+u n) :=
  attainable_iff_diagonal menu_mono

end OracleCount.Information
