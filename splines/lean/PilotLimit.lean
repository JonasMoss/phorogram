import Schedule
import OracleCost

/-! The single-pilot asymptotic MISE. The sample sizes may vary independently. -/
namespace Phorograms.Pilot
open MeasureTheory ProbabilityTheory Histogram Filter Topology
noncomputable section

lemma grid_fine {l : ℕ → ℕ} (hl : Tendsto l atTop atTop) :
    Tendsto (fun i => 1/(pilotCells (l i):ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => (l i : ℝ)^((1:ℝ)/5)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).comp (tendsto_natCast_atTop_atTop.comp hl)
  have hf : Tendsto (fun i => pilotCells (l i)) atTop atTop :=
    tendsto_nat_floor_atTop.comp ht
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hf)

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {f g d : ℝ → ℝ}

/-- L counts pilot observations, N counts the fresh final sample.
G encodes the grid and A, tiles certify the rule in histogram-pilot.md.
We integrate the exact conditional risk over the pilot sample. -/
theorem scaled_limit
    (H : Density f g) (H2 : Second g d)
    (L N : ℕ → ℕ) (r : ℕ → ℝ)
    (hL : Tendsto L atTop atTop) (h32 : ∀ i, 32 ≤ L i) (hN : ∀ i, L i ≤ N i)
    (hr : ∀ i, 0 < r i) (hn : ∀ i, (r i)^3 = N i)
    (X : ∀ i, Fin (L i) → Ω → ℝ) (Y : ∀ i, Fin (N i) → Ξ → ℝ)
    (S : ∀ i, Sample μ (X i) f) (T : ∀ i, Sample ν (Y i) f)
    (G : ℕ → Ω → Grid)
    (A : ∀ i ω, Refinement (G i ω) (r i) (1/pilotCells (L i)) (floorSize (L i)))
    (tiles : ∀ i ω, Aligned (X i) ω (pilotCells (L i)) (A i ω))
    (hi : ∀ i, Integrable (fun ω => (r i)^2 * ν[(G i ω).error (Y i) f]) μ) :
    Tendsto (fun i => ∫ ω, (r i)^2 * ν[(G i ω).error (Y i) f] ∂μ)
      atTop (𝓝 (oracle f g)) := by
  have hp (i : ℕ) : 0 < N i := lt_of_lt_of_le (by have := h32 i; omega) (hN i)
  have hδ (i : ℕ) := (schedule_bounds (h32 i)).2.1
  have hk (i : ℕ) : (0:ℝ) < pilotCells (L i) := by
    have := (schedule_bounds (h32 i)).1
    exact_mod_cast (by omega : 0 < pilotCells (L i))
  have mesh (i : ℕ) (ω : Ω) (j : ℕ) (hj : j < (G i ω).m) :
      (G i ω).width j ≤ 1/(pilotCells (L i) : ℝ) := by
    rw [(A i ω).width j hj]
    have hw : (0:ℝ) < 1/pilotCells (L i) := one_div_pos.mpr (hk i)
    have hs := (rounding (F := (A i ω).F j) (D := (A i ω).D j)
      (hr i) hw (hδ i)).1
    exact div_le_self hw.le (by exact_mod_cast hs)
  have rt : Tendsto r atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop.comp hL).eventually
      (eventually_ge_atTop (b^3 : ℝ))] with i h
    by_contra! hh
    have hx := pow_lt_pow_left₀ hh (hr i).le (by decide : (3:ℕ) ≠ 0)
    rw [hn i] at hx
    exact (not_lt.mpr (le_trans h (by exact_mod_cast hN i : (L i:ℝ) ≤ N i))) hx
  have rounding0 := rounding_vanishes (R := r) hL (Eventually.of_forall fun i =>
    ⟨hr i, by rw [hn i]; exact_mod_cast hN i⟩)
  apply tendsto_order.2
  constructor
  · intro b hb
    let ε := (oracle f g - b)/2
    have he : 0 < ε := by unfold ε; linarith
    obtain ⟨ρ,hρ,low⟩ := small_mesh_lower (ν := ν) H H2 he
    have corr : Tendsto (fun i => (∫ x in (0:ℝ)..1, f x ^ 2)/r i) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop rt
    filter_upwards [(grid_fine hL).eventually (gt_mem_nhds hρ),
      corr.eventually (gt_mem_nhds he)] with i hmesh herr
    have loc (ω : Ω) := low (G i ω) (fun j hj => (mesh i ω j hj).trans hmesh.le)
      (r i) (hr i) (hn i) (hp i) (T i)
    have hx := integral_mono (integrable_const _) (hi i) loc
    rw [integral_const, probReal_univ, one_smul] at hx
    exact lt_of_lt_of_le (by unfold ε at *; linarith) hx
  · intro b hb
    let ε := (b-oracle f g)/2
    have he : 0 < ε := by unfold ε; linarith
    obtain ⟨ρ,m,M,hρ,hm,des⟩ := near_design H H2 he
    let E := ∫ x in (0:ℝ)..1, g x ^ 2
    let B := 4*E+1
    let C := 16+64*(∫ x in (0:ℝ)..1, d x ^ 2)
    have hup := upper_limit (E := E) (M := M) (B := B) (C := C) hδ (floor_vanishes hL)
      (tendsto_const_nhds (x := oracle f g + ε)) rounding0
    have hlt : oracle f g + ε < b := by unfold ε; linarith
    filter_upwards [(grid_fine hL).eventually (gt_mem_nhds hρ),
      (floor_vanishes hL).eventually (gt_mem_nhds hm), hup.eventually (gt_mem_nhds hlt)]
      with i hmesh hsmall hbound
    choose u hu hc using fun ω => des (G i ω) (fun j hj => (mesh i ω j hj).trans hmesh.le)
    apply lt_of_le_of_lt _ hbound
    exact scheduled_risk (h32 i) (hp i) H H2 (S i) (T i) (hr i) (hn i)
      (G i) (A i) (tiles i) u (fun ω j hj =>
        ⟨hsmall.le.trans (hu ω j hj).1, (hu ω j hj).2⟩) hc (hi i)

/-- The pilot sees a finite table of bin memberships. This also handles
observations exactly on a boundary using the right-closed convention. -/
def table {L : ℕ} (X : Fin L → Ω → ℝ) (ω : Ω) (i : Fin L) (j : Fin (pilotCells L)) : Bool :=
  if X i ω ∈ Set.Ioc (knot (pilotCells L) j) (knot (pilotCells L) (j.val+1)) then true else false

theorem table_integrable {L : ℕ} (X : Fin L → Ω → ℝ) (S : Sample μ X f)
    (b : (Fin L → Fin (pilotCells L) → Bool) → ℝ) :
    Integrable (fun ω => b (table X ω)) μ := by
  have hm : Measurable (table X) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact Measurable.ite ((S.measurable i) measurableSet_Ioc)
      measurable_const measurable_const
  have hb : Measurable b := measurable_of_countable b
  obtain ⟨C,hC⟩ := (Set.finite_range b).isBounded.exists_norm_le
  exact Integrable.of_bound (hb.comp hm).aestronglyMeasurable C
    (Eventually.of_forall fun ω => hC _ ⟨table X ω,rfl⟩)

/-- Switching from the size of the final sample to the total size. -/
lemma total_scale {L N : ℕ → ℕ} {r risk : ℕ → ℝ} {c : ℝ}
    (hr : ∀ i, 0 < r i) (hn : ∀ i, (r i)^3 = N i)
    (frac : Tendsto (fun i => (L i:ℝ) / N i) atTop (𝓝 0))
    (hlim : Tendsto (fun i => (r i)^2*risk i) atTop (𝓝 c)) :
    Tendsto (fun i => ((L i:ℝ) + N i)^((2:ℝ)/3) * risk i) atTop (𝓝 c) := by
  have hrat : Tendsto (fun i => ((L i:ℝ)/N i + 1)^((2:ℝ)/3)) atTop (𝓝 1) := by
    simpa using (frac.add_const 1).rpow_const (p := (2:ℝ)/3) (by norm_num)
  have hh := hrat.mul hlim
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards with i
  have hri := hr i
  have np : 0 < (N i : ℝ) := (hn i) ▸ (by positivity : 0 < r i ^ 3)
  have hp : (N i : ℝ)^((2:ℝ)/3) = r i ^ 2 := by
    rw [← hn i, ← Real.rpow_natCast_mul hri.le]
    norm_num
  rw [← mul_assoc, ← hp, ← Real.mul_rpow (by positivity) np.le, add_mul,
    div_mul_cancel₀ _ np.ne', one_mul]

/-- Single-pilot oracle constant in total-sample units. The grid builder
is arbitrary subject to the two explicit subdivision certificates. -/
theorem single_pilot
    (H : Density f g) (H2 : Second g d)
    (L N : ℕ → ℕ) (r : ℕ → ℝ)
    (hL : Tendsto L atTop atTop) (h32 : ∀ i, 32 ≤ L i) (hN : ∀ i, L i ≤ N i)
    (hr : ∀ i, 0 < r i) (hn : ∀ i, (r i)^3 = N i)
    (frac : Tendsto (fun i => (L i:ℝ) / N i) atTop (𝓝 0))
    (X : ∀ i, Fin (L i) → Ω → ℝ) (Y : ∀ i, Fin (N i) → Ξ → ℝ)
    (S : ∀ i, Sample μ (X i) f) (T : ∀ i, Sample ν (Y i) f)
    (build : ∀ i, (Fin (L i) → Fin (pilotCells (L i)) → Bool) → Grid)
    (A : ∀ i ω, Refinement (build i (table (X i) ω)) (r i) (1/pilotCells (L i)) (floorSize (L i)))
    (tiles : ∀ i ω, Aligned (X i) ω (pilotCells (L i)) (A i ω)) :
    Tendsto (fun i => ((L i:ℝ)+N i)^((2:ℝ)/3) *
      ∫ ω, ν[(build i (table (X i) ω)).error (Y i) f] ∂μ) atTop (𝓝 (oracle f g)) := by
  apply total_scale hr hn frac
  have ht := scaled_limit H H2 L N r hL h32 hN hr hn X Y S T
    (fun i ω => build i (table (X i) ω)) A tiles
    (fun i => table_integrable (X i) (S i) (fun z => (r i)^2 * ν[(build i z).error (Y i) f]))
  simp_rw [integral_const_mul] at ht
  exact ht

end
end Phorograms.Pilot

