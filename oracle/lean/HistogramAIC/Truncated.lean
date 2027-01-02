module
public import HistogramAIC.Mean
public import HistogramAIC.Peak
import Mathlib.Tactic

/-! The tilted maxima minus a threshold, cut at zero, converge in mean to their Brownian limit. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.Linear
open Penalised Penalised.Local Information GeneralPilot HaarRisk
variable {n : ℕ}

/-- The part of a above c. -/
def above (a c : ℝ) : ℝ := max (a - c) 0

theorem above_nonneg (a c : ℝ) : 0 ≤ above a c := le_max_right _ _
theorem above_ge (a c : ℝ) : a - c ≤ above a c := le_max_left _ _
theorem above_le {a a' r c : ℝ} (h : a ≤ a' + r) (hr : 0 ≤ r) : above a c ≤ above a' c + r :=
  max_le (by linarith [above_ge a' c]) (by linarith [above_nonneg a' c])
theorem above_abs (a c : ℝ) : |above a c| ≤ |a| + |c| := by
  rw [abs_of_nonneg (above_nonneg _ _)]
  exact max_le ((le_abs_self _).trans (abs_sub _ _)) (by positivity)
theorem above_int {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Integrable f μ) (c : ℝ) : Integrable (fun x => above (f x) c) μ :=
  (hf.sub (integrable_const c)).pos_part

def aboveMean (n : ℕ) (q c : ℝ) : ℝ := ∫ X, above (best n q X) c ∂samples n
def aboveWindow (m b c : ℝ) : ℝ := ∫ p, above (factor b * window (m/factor b^2) p) c ∂law
def abovePeak (r c : ℝ) : ℝ := ∫ p, above (r * peak p) c ∂law

theorem aboveWindow_limit {b c : ℕ → ℝ} {b₀ c₀ : ℝ} (hb₀ : 0 < b₀) (hb : Tendsto b atTop (𝓝 b₀))
    (hc : Tendsto c atTop (𝓝 c₀)) :
    Tendsto (fun n => aboveWindow (widthScale n) (b n) (c n)) atTop (𝓝 (abovePeak (factor b₀) c₀)) := by
  have hs : 0 < factor b₀ := Real.rpow_pos_of_pos hb₀ _
  have ht : Tendsto (fun n => factor (b n)) atTop (𝓝 (factor b₀)) := hb.rpow_const (Or.inl hb₀.ne')
  have ha := scale_top.atTop_mul_pos (inv_pos.mpr (pow_pos hs 2)) ((ht.pow 2).inv₀ (by positivity))
  simp only [← div_eq_mul_inv] at ha
  refine tendsto_integral_filter_of_dominated_convergence
    (fun p => (|factor b₀|+1) * bound p + (|c₀|+1)) ?_ ?_
    ((bound_int.const_mul _).add (integrable_const _)) ?_
  · exact Eventually.of_forall fun n =>
      (above_int ((window_int _).const_mul _) _).aestronglyMeasurable
  · filter_upwards [ht.abs.eventually_le_const (lt_add_one _),hc.abs.eventually_le_const (lt_add_one _)]
      with n h1 h2
    filter_upwards [window_dom (widthScale n/factor (b n)^2)] with p hp
    rw [Real.norm_eq_abs] at hp ⊢
    refine (above_abs _ _).trans (add_le_add ?_ h2)
    rw [abs_mul]
    exact mul_le_mul h1 hp (abs_nonneg _) (by positivity)
  · filter_upwards [W_bound] with p hp
    exact ((ht.mul ((window_limit hp).comp ha)).sub hc).max tendsto_const_nhds

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Fin n → ℝ} {Y : Ω → ℝ → ℝ} {D Z : Ω → ℝ} {r : ℝ}

theorem above_gaussian (h : CountComparison μ density n r X Y D Z)
    (hm : 1 ≤ widthScale n) {b : ℝ} (hb : 0 < b) (c : ℝ) :
    (∫ ω, above (topG (widthScale n) b (field (widthScale n) (Y ω))) c ∂μ) =
      aboveWindow (widthScale n) b c := by
  let m := widthScale n
  have hp := noise_law h hm (show 0 < factor b from Real.rpow_pos_of_pos hb _)
  have hq : MeasurePreserving (localField m (factor b)) law (law.map (localField m (factor b))) :=
    ⟨local_meas _ _,rfl⟩
  have hg : AEStronglyMeasurable (fun v => above (topG m b v) c) (law.map (localField m (factor b))) :=
    (((topG_meas m b).sub_const c).max measurable_const).aestronglyMeasurable
  have h1 := mp_int hp hg
  rw [← mp_int hq hg] at h1
  refine h1.trans ?_
  simp_rw [topG_local hb]
  rfl

theorem aboveMean_bounds [NeZero n] (h : CountComparison μ density n r X Y D Z)
    (hm : 1 ≤ widthScale n) {q e : ℝ} (hq : |q| ≤ 1/2)
    (he : 0 < e) (he' : e < 1/2) (hr : r ≤ e^2) (hw : 1/widthScale n ≤ e^2) (c : ℝ) :
    let m := widthScale n
    aboveWindow m (1+q+e) c - (6*e + 200/m) ≤ aboveMean n q c ∧
    aboveMean n q c ≤ aboveWindow m (1+q-e) c + (6*e + 200/m) := by
  let m := widthScale n
  let V := fun ω => field m (Y ω)
  let R := fun ω => remainder e (X ω) (D ω) (Z ω)
  have hR (ω) : 0 ≤ R ω := by
    have : 0 < widthScale n := by linarith
    unfold R remainder; positivity
  obtain ⟨ir,hr'⟩ := remainder_mean h he hr hw
  have p1 : 0 < 1+q+e := by linarith [(abs_le.mp hq).1]
  have p2 : 0 < 1+q-e := by linarith [(abs_le.mp hq).1]
  obtain ⟨il,-,al⟩ := gaussian_value h hm p1
  obtain ⟨iu,-,au⟩ := gaussian_value h hm p2
  have hs : MeasurePreserving X μ (samples n) := h.sample
  have ib : Integrable (fun ω => best n q (X ω)) μ :=
    (hs.integrable_comp (best_int n q).aestronglyMeasurable).mpr (best_int n q)
  have h1 : (∫ ω, above (best n q (X ω)) c ∂μ) ≤ ∫ ω, above (topG m (1+q-e) (V ω)) c + R ω ∂μ := by
    apply integral_mono_ae (above_int ib c) ((above_int iu c).add ir)
    filter_upwards [h.diff,au] with ω hω hw'
    exact above_le (ciSup_le fun t => (sandwich hq he hω t).2.trans (add_le_add_left (hw' t) _)) (hR ω)
  have h2 : (∫ ω, above (topG m (1+q+e) (V ω)) c ∂μ) ≤ ∫ ω, above (best n q (X ω)) c + R ω ∂μ := by
    apply integral_mono_ae (above_int il c) ((above_int ib c).add ir)
    filter_upwards [h.diff] with ω hω
    exact above_le (ciSup_le fun t => sub_le_iff_le_add.mp
      ((sandwich hq he hω t).1.trans (profit_le q (X ω) t))) (hR ω)
  rw [integral_add (above_int iu c) ir,above_gaussian h hm p2] at h1
  rw [integral_add (above_int ib c) ir,above_gaussian h hm p1] at h2
  have h3 : (∫ ω, above (best n q (X ω)) c ∂μ) = aboveMean n q c :=
    mp_int hs (above_int (best_int n q) c).aestronglyMeasurable
  rw [h3] at h1 h2
  dsimp only
  constructor <;> linarith

theorem aboveMean_limit {q : ℝ} (hq : |q| ≤ 1/2) {c : ℕ → ℝ} {c₀ : ℝ} (hc : Tendsto c atTop (𝓝 c₀)) :
    Tendsto (fun n => aboveMean n q (c n)) atTop (𝓝 (abovePeak (factor (1+q)) c₀)) := by
  obtain ⟨C,k,hC,hk',hk⟩ := exists_uniformKMT
  let e := fun n => √(|kmtRate C k n| + 1/widthScale n)
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (((kmtRate_tendsto C k).abs.add (scale_top.const_div_atTop 1)).sqrt)
  have ht : Tendsto (fun n => 6*e n + 200/widthScale n) atTop (𝓝 0) := by
    simpa using (he.const_mul 6).add (scale_top.const_div_atTop 200)
  have hp : 0 < 1+q := by linarith [(abs_le.mp hq).1]
  have h1 := (aboveWindow_limit hp (by simpa using (tendsto_const_nhds (x := 1+q)).add he) hc).sub ht
  have h2 := (aboveWindow_limit hp (by simpa using (tendsto_const_nhds (x := 1+q)).sub he) hc).add ht
  rw [sub_zero] at h1
  rw [add_zero] at h2
  have hl : ∀ᶠ n in atTop,
      aboveWindow (widthScale n) (1+q+e n) (c n) - (6*e n + 200/widthScale n) ≤ aboveMean n q (c n) ∧
      aboveMean n q (c n) ≤ aboveWindow (widthScale n) (1+q-e n) (c n) + (6*e n + 200/widthScale n) := by
    filter_upwards [eventually_gt_atTop 0,scale_top.eventually (eventually_ge_atTop 1),
      he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn hm he'
    have := NeZero.mk hn.ne'
    obtain ⟨Ω,_,μ,_,X,Y,D,Z,h⟩ := hk.compare hC hk' density_h1 hn
    have hm' : 0 < widthScale n := by linarith
    have heq : e n ^ 2 = |kmtRate C k n| + 1/widthScale n := Real.sq_sqrt (by positivity)
    exact aboveMean_bounds h hm hq (show 0 < e n by unfold e; positivity) he'
      (by rw [heq]; exact (le_abs_self _).trans (le_add_of_nonneg_right (by positivity)))
      (by rw [heq]; exact le_add_of_nonneg_left (abs_nonneg _)) (c n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 (hl.mono fun _ h => h.1)
    (hl.mono fun _ h => h.2)

end OracleCount.HistogramAIC.Linear
