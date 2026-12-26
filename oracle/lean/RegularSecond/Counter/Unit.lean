module
public import RegularSecond.Counter.Stages
public import RegularSecond.Counter.RegularFractional
public import RegularSecond.Values.Main
public import RegularSecond.Noise.Main

/-! # Sharpness of the exponent 3/2 on the unit interval -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open Values
variable {g h : ℝ → ℝ} {N m n : ℕ}

/-- A single slope satisfies every subcritical fractional Sobolev condition
and even the endpoint translation bound with one extra logarithm. -/
def AlmostHalf (v : ℝ → ℝ) : Prop :=
  (∀ σ : ℝ, 0 < σ → σ < 1/2 → Fractional v σ) ∧
  (∀ β : ℝ, 0 < β → β < 1/2 → ∃ C > (0:ℝ), ∀ x y, |v x - v y| ≤ C * |x-y| ^ β) ∧
  ∀ t ∈ Ioc (0:ℝ) 1, ∫ x in (0:ℝ)..(1-t), (v (x+t) - v x)^2 ≤
      160^2 * t * (log (1/t) + 4)^2

theorem almost {M : ℕ → ℕ} (h16 : ∀ i, 16 ≤ M i) (hN : ∀ i, 16 * M i ≤ M (i+1)) :
    AlmostHalf (series M) :=
  ⟨fun _ => series_fractional h16 hN, fun _ => series_holder h16 hN, series_modulus_sq h16 hN⟩

theorem gain_zero (H : Adm h) (S : Swings h Low) :
    MapClusterPt 0 atTop fun n => unitGain (dens h) n / unitScale (dens h) h n := by
  rw [mapClusterPt_iff_frequently]
  intro s hs
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hs
  have hf := H.unitH1
  have h1 := Metric.tendsto_nhds.mp (Formula.gain_tendsto hf) ε hε
  refine ((often_low H S).and_eventually (h1.and (Formula.value_facts hf one_pos))).mono
    fun n ⟨h0, he, _, _, h2, _⟩ => hsub ?_
  rw [le_antisymm h0 h2, sub_zero] at he
  exact he

/-- A zero subsequential gain rules out (S) for this slope. -/
theorem not_unitDensity {f v : ℝ → ℝ}
    (hz : MapClusterPt 0 atTop fun n => unitGain f n / unitScale f v n) :
    ¬ UnitDensity f v := by
  intro hf
  obtain ⟨u,hu,h⟩ := hz.tendsto_subseq
  exact zero_ne_one (tendsto_nhds_unique h ((hindsight_unit f v hf).2.comp hu.tendsto_atTop))

/-- No Sobolev exponent strictly below 3/2 guarantees the constant one. -/
theorem sharp_unit :
    ∃ f v : ℝ → ℝ, UnitH1 f v ∧ (∀ x ∈ Icc (0:ℝ) 1, 1/2 ≤ f x) ∧ AlmostHalf v ∧
      ¬ UnitDensity f v ∧ MapClusterPt 0 atTop fun n => unitGain f n / unitScale f v n := by
  obtain ⟨M, h16, hN, H, S⟩ := construct (P := fun _ _ _ _ => True)
    (fun _ _ _ _ => .of_forall fun _ _ _ _ => trivial)
  suffices hs : Swings (series M) Low from
    ⟨_, _, H.unitH1, H.half_le, almost h16 hN, not_unitDensity (gain_zero H hs), gain_zero H hs⟩
  intro ε hε
  obtain ⟨N,n,h1,h2,h3,δ,h4,h5,h6,_⟩ := S ε hε
  exact ⟨N,n,h1,h2,h3,δ,h4,h5,h6⟩

end OracleCount.RegularSecond.Counter
