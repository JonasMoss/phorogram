module

public import GridMiddle.Multiplicity

/-! One event for all grid resolutions and all tied exact fits.
The multiplicity cost is bounded for every fixed positive ratio G/n². -/
open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle

def multiplicity (β D : ℝ) : ℕ := 2*⌈12*√(3/D)/(2*β)⌉₊+1

set_option maxHeartbeats 1500000 in
theorem uniform_crossing_bound :
    ∃ c β C : ℝ, 0 < c ∧ 0 < β ∧ 0 < C ∧ WithHighProbability (fun n X =>
      ∀ D : ℝ, 0 < D → C ≤ D*n → ∀ G : ℕ, D*(n:ℝ)^2 ≤ G → ∀ B, GridMinimizer X G B →
        c*(n:ℝ)^(2/3:ℝ) ≤ (occupied X B:ℝ)*multiplicity β D) := by
  obtain ⟨η,β,hη,hβ,hcore⟩ := core_law
  obtain ⟨A,hA,hlaw⟩ := block_law
  let L := 100*(A+131)
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨d,ρ,γ,a⟩ := buffer_params hη (show 1 ≤ A+131 by linarith) (le_refl L)
  have hd := a.hd
  have hρ := a.fine
  have hγ := a.tube
  obtain ⟨α,hα,hf⟩ := block_frequency hA hL hd (hlaw L d γ η β hL hd hγ (hcore d hd a.hd1))
  refine ⟨α*β*√d,β,max (12/β) (4/ρ),by positivity,hβ,by positivity,hf.transfer ?_⟩
  have htend : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually_ge_atTop (1/(γ/2)),htend.eventually_ge_atTop (1/d),
    htend.eventually_ge_atTop 1,eventually_ge_atTop 1] with n hj hd' ht1 hn
  rintro X hx hi ⟨s,hcard,hdis,hblock⟩ D hD hDn G hg B fit
  let T := (n:ℝ)^(1/3:ℝ)
  have ht : 0 < T := by unfold T; positivity
  have hn0 : (0:ℝ) < n := by positivity
  have hG : (0:ℝ) < G := lt_of_lt_of_le (by positivity) hg
  have hg0 : 0 < G := by exact_mod_cast hG
  have cube : (n:ℝ) = T^3 := (cube_scale n).2.1
  have hTn : T ≤ (n:ℝ) := by rw [cube]; exact le_self_pow₀ ht1 (by decide)
  obtain ⟨hb,hr⟩ := max_le_iff.mp hDn
  have fine : 2*T/(G:ℝ) ≤ ρ/2 := by
    have h : 4/ρ*T ≤ G := calc
      _ ≤ D*n*(n:ℝ) := mul_le_mul hr hTn ht.le (by positivity)
      _ = D*(n:ℝ)^2 := by ring
      _ ≤ _ := hg
    rw [div_mul_eq_mul_div,div_le_iff₀ hρ] at h
    rw [div_le_div_iff₀ hG (by norm_num : (0:ℝ)<2)]
    linarith
  have intensity : 1 ≤ (n:ℝ)*(d/T) := by
    rw [cube,show T^3*(d/T) = T^2*d by field_simp]
    exact (div_le_iff₀ hd).mp (hd'.trans (le_self_pow₀ ht1 (by decide)))
  have hj' : 1/T ≤ γ/2 :=
    (div_le_iff₀ ht).mpr (by rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hj)
  have good (p) (hp : p ∈ s) : GoodBlock X T (A+131) L d γ η β p :=
    (hblock p hp).1.good a ht cube hj' hA hi hx (hblock p hp).2
  choose! S hs hS using fun p hp => fit.block_crossings_of_fine (fun _ => id) a hg0 ht cube
    fine (by simpa using pow_nonneg hd.le 3) intensity hx hi (good p hp)
  have dis : (s : Set ℝ).PairwiseDisjoint S := by
    intro i hi' j hj'' hij
    exact Finset.disjoint_left.mpr fun _ hxi hxj =>
      Set.disjoint_left.mp (hdis hi' hj'' hij) (hS i hi' _ hxi).1 (hS j hj'' _ hxj).1
  have size : 2*(3/D) ≤ (12*√(3/D))^2/72 := by
    rw [mul_pow,sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  have small : 4*((3/D)/n^2) ≤ β/n := by
    rw [div_le_iff₀ hβ] at hb
    field_simp
    linarith
  have mesh : 3/(G:ℝ) ≤ (3/D)/n^2 := by
    field_simp; linarith
  have cnt := crossings_per_bin fit hn hg0 hβ (by positivity) (by positivity) size small mesh
    (s.biUnion S) (by
      intro x hmem
      obtain ⟨i,his,hxi⟩ := Finset.mem_biUnion.mp hmem
      exact (hS i his x hxi).2)
  rw [Finset.card_biUnion dis] at cnt
  calc
    _ = α*T * (β*T*√d) := by rw [← (cube_scale n).2.2]; unfold T; ring
    _ ≤ (s.card:ℝ)*(β*T*√d) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _i ∈ s, β*T*√d := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, ((S i).card:ℝ) := Finset.sum_le_sum hs
    _ ≤ _ := by unfold multiplicity; exact_mod_cast cnt


/-- The constant is chosen before the failure probability. The event is
simultaneous over all eligible grids and all choices among tied fits. -/
theorem occupied_quadratic {D : ℝ} (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ WithHighProbability (fun n X =>
      ∀ G : ℕ, D*(n:ℝ)^2 ≤ G → ∀ B, GridMinimizer X G B →
        c*(n:ℝ)^(2/3:ℝ) ≤ occupied X B) := by
  obtain ⟨c,β,C,hc,_,_,hp⟩ := uniform_crossing_bound
  have hM : (0:ℝ) < multiplicity β D := by unfold multiplicity; positivity
  refine ⟨c/multiplicity β D,by positivity,hp.transfer ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (C/D)]
    with n hn X _ _ h G hg B fit
  rw [div_mul_eq_mul_div,div_le_iff₀ hM]
  exact h D hD (by rw [mul_comm]; exact (div_le_iff₀ hD).mp hn) G hg B fit

theorem grid_order_quadratic {D : ℝ} (hD : 0 < D) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, D*(n:ℝ)^2 ≤ G →
        c*(n:ℝ)^(2/3:ℝ) ≤ (∫ X, gridMinCount G X ∂iidLaw linearLaw n) ∧
        (∫ X, gridMinCount G X ∂iidLaw linearLaw n) ≤
          (∫ X, gridMaxCount G X ∂iidLaw linearLaw n) ∧
        (∫ X, gridMaxCount G X ∂iidLaw linearLaw n) ≤ C*(n:ℝ)^(2/3:ℝ) := by
  obtain ⟨c,hc,h⟩ := occupied_quadratic hD
  obtain ⟨C,hC,hupper⟩ := expected_gridSup_upper
  refine ⟨c/2,C,by positivity,hC,?_⟩
  filter_upwards [h (1/2) (by norm_num),eventually_gt_atTop 0] with n hn hn0
  obtain ⟨E,hm,hp,hE⟩ := hn
  rw [measureReal_compl hm,probReal_univ] at hp
  intro G hg
  refine ⟨?_,integral_mono (gridMinCount_integrable n G) (gridMaxCount_integrable n G)
    (gridMinCount_le_gridMaxCount G),
    (integral_mono (gridMaxCount_integrable n G) (hupper n).1 (gridMaxCount_le_gridSup G)).trans
      (hupper n).2⟩
  have hG : (0:ℝ) < G := lt_of_lt_of_le (by positivity) hg
  let b := c*(n:ℝ)^(2/3:ℝ)
  have hb : 0 ≤ b := by unfold b; positivity
  have hle (X : Fin n → ℝ) : E.indicator (fun _ => b) X ≤ gridMinCount G X := by
    by_cases hx : X ∈ E
    · rw [indicator_of_mem hx]
      obtain ⟨B,_,hB,_,he,_⟩ := gridCounts_attained X (by exact_mod_cast hG)
      exact (hE X hx G hg B hB).trans_eq he.symm
    · rw [indicator_of_notMem hx]
      exact gridMinCount_nonneg G X
  refine le_trans ?_ (integral_mono ((integrable_const b).indicator hm)
    (gridMinCount_integrable n G) hle)
  rw [integral_indicator_const _ hm, smul_eq_mul]
  exact le_trans (by unfold b; exact le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (by linarith : 1/2 ≤ (iidLaw linearLaw n).real E) hb)

end OracleCount.GridMiddle
