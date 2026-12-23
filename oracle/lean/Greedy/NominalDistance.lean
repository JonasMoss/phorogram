import Greedy.NominalLimit
import Greedy.NominalReal
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Average squared distance to the nominal cuts

The support is parameterized by z in [0,1]. Distances are in units of
1/B, the shortest admissible nominal cell width. The auxiliary grid has
G sites and need not be related to any nominal grid by divisibility.
-/

namespace GreedyNominal
open GreedyStarts Filter Topology
noncomputable section

/-- Each nonexceptional site is within 2/D of some nominal midpoint. -/
theorem distance_bound {D G B : ℕ} {js : List ℕ} {d : ℝ → ℝ}
    (hD : 2 ≤ D) (hg : 0 < G)
    (hjs : ∀ j ∈ js, 0 < j ∧ j ≤ B)
    (hd : ∀ z ∈ Set.Icc (0:ℝ) 1, 0 ≤ d z ∧ d z ≤ 1 ∧
      ∀ j ∈ js, ∀ i < bandCount B j, d z ≤ |(B:ℝ)*z - ((i:ℝ)+1/2) * ((B:ℝ)/bandCount B j)|) :
    (∑ x ∈ Finset.range G, d ((x:ℝ)/G)^2) / (G:ℝ) ≤
      ((farSites D G (js.map (bandCount B))).length : ℝ) / (G:ℝ) + (2/(D:ℝ))^2 := by
  let far := farSites D G (js.map (bandCount B))
  have hgr : (0:ℝ) < G := by exact_mod_cast hg
  have hdr : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hsum : (∑ x ∈ Finset.range G, d ((x:ℝ)/G)^2) ≤
      (far.length:ℝ) + G * (2/(D:ℝ))^2 := by
    calc
      _ ≤ ∑ x ∈ Finset.range G, ((if x ∈ far then (1:ℝ) else 0) + (2/(D:ℝ))^2) := by
        apply Finset.sum_le_sum
        intro x hx
        have hxg := Finset.mem_range.mp hx
        have hxz : (x:ℝ)/G ∈ Set.Icc (0:ℝ) 1 :=
          ⟨by positivity, (div_le_one hgr).mpr (by exact_mod_cast hxg.le)⟩
        obtain ⟨h0,h1,hle⟩ := hd _ hxz
        by_cases h : x ∈ far
        · rw [ite_eq_left h]
          exact (pow_le_one₀ h0 h1).trans (le_add_of_nonneg_right (by positivity))
        rw [ite_eq_right h,zero_add]
        obtain ⟨j,hj,i,hi,hnear⟩ := witness_of_site hg hD hjs hxg h
        obtain ⟨hj0,hjB⟩ := hjs j hj
        have hb : (0:ℝ) < B := by exact_mod_cast (hj0.trans_le hjB)
        have hm : 0 < bandCount B j := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
        have hm' : (0:ℝ) < bandCount B j := by exact_mod_cast hm
        have hwidth : (B:ℝ)/bandCount B j ≤ 2 := by
          apply (div_le_iff₀ hm').mpr
          exact_mod_cast (bandCount_spec hj0 hjB).2.le
        have hsite := nearMidpoint_scaled hb hg hD hm hnear
        rw [mul_comm (x:ℝ), mul_div_assoc] at hsite
        exact pow_le_pow_left₀ h0 (((hle j hj i hi).trans hsite.le).trans
          (div_le_div_of_nonneg_right hwidth hdr.le)) _
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        have hsub : (Finset.range G).filter (fun i => i ∈ far) ⊆ far.toFinset :=
          fun _ hi => List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
        exact add_le_add (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans
          far.toFinset_card_le)) le_rfl
  apply (div_le_div_of_nonneg_right hsum hgr.le).trans_eq
  rw [add_div, mul_div_cancel_left₀ _ hgr.ne']

theorem distance_limit {G B : ℕ → ℕ} {js : ℕ → List ℕ} {d : ℕ → ℝ → ℝ}
    (hg : ∀ᶠ n in atTop, 0 < G n)
    (hb : ∀ᶠ n in atTop, B n ≤ G n)
    (hjs : ∀ᶠ n in atTop, ∀ j ∈ js n, 0 < j ∧ j ≤ B n)
    (hk : Tendsto (fun n => ((js n).map oddPart).eraseDups.length) atTop atTop)
    (hd : ∀ᶠ n in atTop, ∀ z ∈ Set.Icc (0:ℝ) 1, 0 ≤ d n z ∧ d n z ≤ 1 ∧
      ∀ j ∈ js n, ∀ i < bandCount (B n) j,
        d n z ≤ |(B n:ℝ)*z - ((i:ℝ)+1/2) * ((B n:ℝ)/bandCount (B n) j)|) :
    Tendsto (fun n => (∑ x ∈ Finset.range (G n), d n ((x:ℝ)/G n)^2) / (G n:ℝ))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨D,hD⟩ := exists_nat_gt (max 2 (2/(ε/2)))
  obtain ⟨hD2,hDε⟩ := max_lt_iff.mp hD
  have hD0 : (0:ℝ) < D := by linarith only [hD2]
  have hD' : 2 ≤ D := by exact_mod_cast hD2.le
  have hfrac : 2/(D:ℝ) < ε/2 := (div_lt_iff₀ hD0).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ (half_pos hε)).mp hDε)
  have hsq : (2/(D:ℝ))^2 < ε/2 := by
    rw [sq]
    exact (mul_le_of_le_one_right (by positivity)
      ((div_le_one hD0).mpr hD2.le)).trans_lt hfrac
  filter_upwards [hg,hjs,hd,(coverage_limit hD' hg hb hjs hk).eventually
    (gt_mem_nhds (half_pos hε))] with n hgn hjn hdn hfar
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))]
  exact (distance_bound hD' hgn hjn hdn).trans_lt
    ((add_lt_add hfar hsq).trans_eq (add_halves ε))

#print axioms GreedyNominal.distance_limit

/-- Distance to the actual set of nominal midpoints in the chosen band,
in units of 1/B. As for infDist, the empty set gives zero by convention. -/
def midpointDistance (B : ℕ) (js : List ℕ) (z : ℝ) : ℝ :=
  Metric.infDist ((B:ℝ)*z) {y | ∃ j ∈ js, ∃ i < bandCount B j,
    y = ((i:ℝ)+1/2) * ((B:ℝ)/bandCount B j)}

theorem continuous_midpointDistance (B : ℕ) (js : List ℕ) :
    Continuous (midpointDistance B js) := by
  unfold midpointDistance
  exact (Metric.continuous_infDist_pt _).comp (continuous_const.mul continuous_id)

private theorem nearest_cell {B m : ℕ} {z : ℝ} (hmB : B < 2*m) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    ∃ i < m, |(B:ℝ)*z - ((i:ℝ)+1/2) * ((B:ℝ)/m)| ≤ 1 := by
  have hm : 0 < m := by omega
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hwidth : (B:ℝ)/m ≤ 2 := (div_le_iff₀ hmr).mpr (by exact_mod_cast hmB.le)
  have hcell : ∃ i < m, (i:ℝ) ≤ m*z ∧ m*z ≤ (i:ℝ)+1 := by
    rcases lt_or_eq_of_le hz.2 with h|h
    · have hx := mul_nonneg hmr.le hz.1
      exact ⟨⌊(m:ℝ)*z⌋₊, (Nat.floor_lt hx).mpr (mul_lt_of_lt_one_right hmr h),
        Nat.floor_le hx, (Nat.lt_floor_add_one _).le⟩
    · refine ⟨m-1,by omega,?_⟩
      rw [h,mul_one,Nat.cast_sub hm,Nat.cast_one]
      constructor <;> linarith
  obtain ⟨i,hi,hl,hu⟩ := hcell
  refine ⟨i,hi,?_⟩
  have he : (B:ℝ)*z - ((i:ℝ)+1/2) * ((B:ℝ)/m) =
      ((m:ℝ)*z - ((i:ℝ)+1/2)) * ((B:ℝ)/m) := by
    field_simp
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (B:ℝ)/m)]
  have hhalf : |(m:ℝ)*z - ((i:ℝ)+1/2)| ≤ 1/2 := by
    rw [abs_le]
    constructor <;> linarith only [hl,hu]
  exact (mul_le_mul hhalf hwidth (by positivity) (by norm_num)).trans (by norm_num)

theorem midpointDistance_spec {B : ℕ} {js : List ℕ} (hjs : ∀ j ∈ js, 0 < j ∧ j ≤ B)
    (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ midpointDistance B js z ∧ midpointDistance B js z ≤ 1 ∧
      ∀ j ∈ js, ∀ i < bandCount B j, midpointDistance B js z ≤
        |(B:ℝ)*z - ((i:ℝ)+1/2) * ((B:ℝ)/bandCount B j)| := by
  have hle : ∀ j ∈ js, ∀ i < bandCount B j, midpointDistance B js z ≤
      |(B:ℝ)*z - ((i:ℝ)+1/2) * ((B:ℝ)/bandCount B j)| := by
    intro j hj i hi
    rw [← Real.dist_eq]
    exact Metric.infDist_le_dist_of_mem ⟨j,hj,i,hi,rfl⟩
  refine ⟨Metric.infDist_nonneg,?_,hle⟩
  cases js with
  | nil => simp [midpointDistance]
  | cons j js =>
    have hj : j ∈ j :: js := List.mem_cons_self
    obtain ⟨i,hi,hclose⟩ := nearest_cell (bandCount_spec (hjs j hj).1 (hjs j hj).2).2 hz
    exact (hle j hj i hi).trans hclose

theorem midpointDistance_limit {G B : ℕ → ℕ} {js : ℕ → List ℕ}
    (hg : ∀ᶠ n in atTop, 0 < G n)
    (hb : ∀ᶠ n in atTop, B n ≤ G n)
    (hjs : ∀ᶠ n in atTop, ∀ j ∈ js n, 0 < j ∧ j ≤ B n)
    (hk : Tendsto (fun n => ((js n).map oddPart).eraseDups.length) atTop atTop) :
    Tendsto (fun n => (∑ x ∈ Finset.range (G n),
        midpointDistance (B n) (js n) ((x:ℝ)/G n)^2) / (G n:ℝ))
      atTop (𝓝 0) :=
  distance_limit (d := fun n => midpointDistance (B n) (js n)) hg hb hjs hk
    (hjs.mono fun _ h => midpointDistance_spec h)

#print axioms GreedyNominal.midpointDistance_limit

end
end GreedyNominal
