module
public import Penalised.FastScanTransfer
public import Penalised.FastScanUniform
import Mathlib.Tactic

/-! One simultaneous event for the cumulative coupling, mesh exchange,
raw Wiener path and the two scans. Only marginal Wiener laws are used to
bound its probability of failure. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanGood
open MeasureTheory ProbabilityTheory Set Filter Real
open ScanHungarian ScanTransfer ScanUniform ScanMeshSwap ScanBlocks
open OracleCount.Penalised.Local hiding cap

variable {m : ℕ} {h τ C c L x : ℝ} {G : ScanClock.Weight} {μ : Measure (Input m)}

structure Good (hp : 0 < h) (τ C L x : ℝ) (u : Input m) : Prop where
  count : envelope u ≤ C*log m+x
  mesh : paths u ∈ controlled hp (ScanMeshSwap.count τ h) (√72*√(h*log L))
  start : (paths u).1 0 = 0
  bound : ∀ t ∈ Icc 0 τ, |(paths u).1 t| ≤ √(48*log L)*√τ
  raw : ∀ s t, 0 ≤ s → t ≤ τ → width L ≤ t-s →
    |((paths u).1 t-(paths u).1 s)/√(t-s)| ≤ cap L
  fresh : ∀ s t, 0 ≤ s → t ≤ τ → width L ≤ t-s →
    |((pair hp τ u).2 t-(pair hp τ u).2 s)/√(t-s)| ≤ cap L

def fail (hp : 0 < h) (m : ℕ) (τ C L x : ℝ) : Set (Input m) :=
  {u | C*log m + x < envelope u ∨
    paths u ∉ controlled hp (ScanMeshSwap.count τ h) (√72*√(h*log L))} ∪
  {u | (paths u).1 0 ≠ 0} ∪
  (Prod.fst ∘ paths) ⁻¹' high τ (√(48*log L)) ∪
  (Prod.fst ∘ paths) ⁻¹' bad 0 τ L ∪
  (Prod.snd ∘ pair hp τ) ⁻¹' bad 0 τ L

theorem success {u : Input m} {hp : 0 < h} (hs : u ∉ fail hp m τ C L x) :
    Good hp τ C L x u := by
  simp only [fail,mem_union,mem_ofPred_eq,mem_preimage,Function.comp_apply,
    not_or,not_not,not_lt] at hs
  obtain ⟨⟨⟨⟨⟨he,hm⟩,hz⟩,hh⟩,hr⟩,hf⟩ := hs
  refine ⟨he,hm,hz,fun t ht => le_of_not_gt (fun h => hh ⟨t,ht,h⟩),?_,?_⟩
  · exact fun _ _ h₁ h₂ hd => cap_outside hr h₁ (by rwa [zero_add]) hd
  exact fun _ _ h₁ h₂ hd => cap_outside hf h₁ (by rwa [zero_add]) hd

theorem fail_meas (hp : 0 < h) (m : ℕ) (τ C L x : ℝ) :
    MeasurableSet (fail hp m τ C L x) := by
  have hp' : Measurable (paths (n := m)) := measurable_fst.fst.prodMk measurable_snd
  have hq : Measurable (pair (m := m) hp τ) :=
    (ScanExchange.exchange_law _).measurable.comp hp'
  have hz : MeasurableSet {u : Input m | (paths u).1 0 ≠ 0} :=
    ((ContinuousMap.measurable_eval 0).comp hp'.fst) (measurableSet_singleton 0).compl
  have he : MeasurableSet {u : Input m | C*log m+x < envelope u} :=
    measurableSet_lt measurable_const measurable_fst.snd.snd
  exact ((((he.union (hp' (controlled_meas hp _ _).compl)).union hz).union
    (hp'.fst (high_meas ..))).union (hp'.fst (bad_meas ..))).union (hq.snd (bad_meas ..))

theorem success_iff {u : Input m} {hp : 0 < h} :
    Good hp τ C L x u ↔ u ∉ fail hp m τ C L x := by
  refine ⟨fun hs => ?_,success⟩
  have no_scan {W : Path} (h : ∀ s t, 0 ≤ s → t ≤ τ → width L ≤ t-s →
      |(W t-W s)/√(t-s)| ≤ cap L) : W ∉ bad 0 τ L := by
    rintro ⟨s,d,h₁,h₂,h₃,h₄⟩
    have hd : 0 < d := (exp_pos _).trans_le h₂
    have ht := h s (s+d) h₁ (by rwa [zero_add] at h₃) (by rwa [add_sub_cancel_left])
    rw [add_sub_cancel_left,abs_div,abs_of_pos (sqrt_pos.mpr hd),
      div_le_iff₀ (sqrt_pos.mpr hd)] at ht
    exact (not_lt.mpr ht) h₄
  simp only [fail,mem_union,mem_ofPred_eq,mem_preimage,Function.comp_apply,
    not_or,not_not,not_lt]
  exact ⟨⟨⟨⟨⟨hs.count,hs.mesh⟩,hs.start⟩,fun ⟨s,ht,hx⟩ => not_lt.mpr (hs.bound s ht) hx⟩,
    no_scan hs.raw⟩,no_scan hs.fresh⟩

theorem good_meas (hp : 0 < h) (m : ℕ) (τ C L x : ℝ) :
    MeasurableSet {u : Input m | Good hp τ C L x u} := by
  simp only [success_iff]
  exact (fail_meas ..).compl

def budget (τ C c L x : ℝ) := C*exp (-c*x) + (10*τ+12)/L^6

theorem start_null (hm : Experiment G τ C c μ) :
    μ.real {u | (paths u).1 0 ≠ 0} = 0 := by
  have hf : MeasurePreserving (Prod.fst ∘ paths) μ wiener :=
    measurePreserving_fst.comp hm.raw
  have hz : ∀ᵐ W : Path ∂wiener, W 0 = 0 :=
    wiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have h : μ {u | (paths u).1 0 ≠ 0} = 0 := ae_iff.mp (hf.quasiMeasurePreserving.ae hz)
  rw [Measure.real,h,ENNReal.toReal_zero]

theorem estimate (hm : Experiment G τ C c μ) (hL : 1 ≤ L)
    (ht : 0 < τ) (hh : h = 1/L^3) (hp : 0 < h) (hx : 0 ≤ x)
    (hs : wiener.real (bad 0 τ L) ≤ τ / L^6) :
    μ.real (fail hp m τ C L x) ≤ budget τ C c L x := by
  have := hm.prob
  have hf : MeasurePreserving (Prod.fst ∘ paths) μ wiener :=
    measurePreserving_fst.comp hm.raw
  have hg : MeasurePreserving (Prod.snd ∘ pair hp τ) μ wiener :=
    measurePreserving_snd.comp (pair_law hm hp)
  have hc := ScanTransfer.failure hm hL ht hh hp hx
  have hh' := (hf.measureReal_preimage (high_meas τ (√(48*log L))).nullMeasurableSet).trans_le
    (supremum ht hL)
  have hr := (hf.measureReal_preimage (bad_meas 0 τ L).nullMeasurableSet).trans_le hs
  have hq := (hg.measureReal_preimage (bad_meas 0 τ L).nullMeasurableSet).trans_le hs
  have union {E F : Set (Input m)} {a b : ℝ} (ha : μ.real E ≤ a) (hb : μ.real F ≤ b) :
      μ.real (E ∪ F) ≤ a+b :=
    (measureReal_union_le _ _).trans (add_le_add ha hb)
  exact (union (union (union (union hc (start_null hm).le) hh') hr) hq).trans_eq
    (by unfold budget; ring)

/-- The same lower threshold for L works for every tile length,
count, experiment and nonnegative coupling tail parameter. -/
theorem failure :
    ∀ᶠ L : ℝ in atTop, ∀ {m : ℕ} {τ C c x h : ℝ} {G : ScanClock.Weight}
      {μ : Measure (Input m)}, Experiment G τ C c μ → 0 < τ → h = 1/L^3 →
      ∀ hp : 0 < h, 0 ≤ x → μ.real (fail hp m τ C L x) ≤ budget τ C c L x := by
  filter_upwards [eventual_scan,eventually_ge_atTop (1:ℝ)]
    with L hscan hL m τ C c x h G μ hm ht hh hp hx
  exact estimate hm hL ht hh hp hx (hscan 0 τ le_rfl ht)

theorem budget_log (τ C : ℝ) (hc : 0 < c) (hL : 0 < L) :
    budget τ C c L (6*log L/c) = (C+10*τ+12)/L^6 := by
  have he : -c*(6*log L/c) = -log (L^6) := by
    rw [log_pow]
    push_cast
    field_simp
  rw [budget,he,exp_neg,exp_log (by positivity)]
  ring

theorem failure_poly :
    ∀ᶠ L : ℝ in atTop, ∀ {m : ℕ} {τ C c h : ℝ} {G : ScanClock.Weight}
      {μ : Measure (Input m)}, Experiment G τ C c μ → 0 < τ → 0 < c → h = 1/L^3 →
      ∀ hp : 0 < h, μ.real (fail hp m τ C L (6*log L/c)) ≤ (C+10*τ+12)/L^6 := by
  filter_upwards [failure,eventually_ge_atTop (1:ℝ)] with L hs hL m τ C c h G μ hm ht hc hh hp
  rw [← budget_log τ C hc (zero_lt_one.trans_le hL)]
  exact hs hm ht hh hp (div_nonneg (mul_nonneg (by norm_num) (log_nonneg hL)) hc.le)

end OracleCount.Penalised.Extreme.Fast.ScanGood
