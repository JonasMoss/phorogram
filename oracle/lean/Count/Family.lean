module

public import Count.Realize

/-! All physical tubes on one observed configuration. The family contains
every coarser scale for each curve. No measurable selection is required. -/

open MeasureTheory Set OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount

/-- A curve meeting the radius-two tube, a complete approximation chain
and a dyadic radius at least as large as the jump size. -/
structure TubeIndex (ε : ℝ) (τ : Finset ℝ) where
  u : ℝ → ℝ
  v : ℕ → ℝ → ℝ
  j : ℕ
  energy : HasEnergyOn u 0 1 1
  rounded : ∀ m, Rounded u m (v m)
  scale : ε ≤ width j
  hit : ∃ t ∈ Icc (0:ℝ) 1, |preState ε τ t - u t| ≤ 2

variable {ε y : ℝ} {τ : Finset ℝ}

def TubeIndex.coarser (i : TubeIndex ε τ) (m : ℕ) (hm : m ≤ i.j) : TubeIndex ε τ :=
  {i with j := m, scale := i.scale.trans (width_anti.antitone hm)}

/-- The same finite jump set gives a common budget for the entire family,
including all curves chosen after observing the jumps. -/
theorem physical_family (he : 0 < ε) (hτ : ∀ t ∈ τ, t ∈ Ico (0:ℝ) 1) :
    ∃ P : TubeIndex ε τ → Tube.Path ε,
      (∀ i, (P i).total = (τ.card:ℝ)*ε^2 + 1) ∧
      (∀ i, (P i).ratio * width i.j = tubeMass ε τ i.u (width i.j)) ∧
      ∀ i, Nonempty (Presentation τ P i) := by
  choose P ha hs hf hv ht hc hm using fun i : TubeIndex ε τ =>
    realize_scale he i.scale hτ i.energy (i.rounded i.j)
  refine ⟨P,ht,hm,fun i => ⟨⟨i.u,i.v,i.j,i.energy,fun j _ => i.rounded j,
    ha i,i.hit,hs i,hf i,hv i,(hc i).symm,?_⟩⟩⟩
  intro j hj
  refine ⟨i.coarser j hj, ?_⟩
  exact (time_le_tubeMass ε τ i.u (width j)).trans_eq (hm (i.coarser j hj)).symm

/-- Universal coefficient for the joint tube mass at arbitrary radii.
The leading factor two comes from rounding the radius upwards. -/
def tubeFactor : ℝ := 2 * (2 * (Tube.chainFactor*tubeConstant))^6

theorem tubeFactor_ge : 1 ≤ tubeFactor := by
  apply one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 2)
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le Tube.chainFactor_ge_one tubeConstant_ge))

/-- From the single catalogue event to every joint tube, with a constant
independent of the jump size, jump count, curve and radius. -/
theorem SelectionEvent.tube_mass (h : SelectionEvent (preState ε τ) τ (smoothRules ε) 5 ε y)
    (he : 0 < ε) (he' : ε ≤ 1) (hy : 1 ≤ y) (hτ : ∀ t ∈ τ, t ∈ Ico (0:ℝ) 1) :
    ∀ u, HasEnergyOn u 0 1 1 → ∀ a ∈ Icc ε 1, tubeMass ε τ u a ≤ tubeFactor * y^12 * a := by
  classical
  obtain ⟨P,ht,hm,hp⟩ := physical_family he hτ
  have hc := h.chainControl he he' hy hτ (fun i => Classical.choice (hp i))
    (by positivity : 0 ≤ (τ.card:ℝ)*ε^2 + 1) (fun i => (ht i).le)
  obtain ⟨H,M,level,hH,htot,hM,hb,hi⟩ := hc
  have bound := Tube.uniform_tube_bound P he hH htot M level hM tubeConstant_ge hy hb hi
  intro u hu a ha
  have ha' := he.trans_le ha.1
  by_cases hit : ∃ t ∈ Icc (0:ℝ) 1, |preState ε τ t - u t| ≤ 2
  · obtain ⟨j,hj,hj'⟩ := covering_radius ha' ha.2
    obtain ⟨v,hv⟩ := rounded_chain hu
    let i : TubeIndex ε τ := ⟨u,v,j,hu,hv,ha.1.trans hj,hit⟩
    calc
      _ ≤ tubeMass ε τ u (width j) := tubeMass_mono hj
      _ = (P i).ratio * width j := (hm i).symm
      _ ≤ (2*(Tube.chainFactor*tubeConstant))^6 * y^12 * (2*a) :=
        mul_le_mul (bound i) hj' (width_pos j).le (by positivity)
      _ = _ := by unfold tubeFactor; ring
  · rw [tubeMass_eq_zero hτ (ha.2.trans (by norm_num)) hit]
    have := zero_le_one.trans tubeFactor_ge
    positivity

end OracleCount
