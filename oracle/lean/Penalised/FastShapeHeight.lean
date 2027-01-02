module
public import Penalised.FastPrefix
public import Penalised.FastScanSampleRate
public import H1Counts.Public
import Mathlib.Tactic

/-! Global height control at any fixed polynomial confidence. The prefix
budget is applied to a singleton, so no independence or restriction to
deterministic endpoints is required. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeHeight

open MeasureTheory Real Filter Set Topology ScanSampleRate

variable {n k : ℕ} {f g : ℝ → ℝ} {b B w K u v : ℝ} {X : Fin n → ℝ}

def price (k : ℕ) : ℝ := 2 * ((k+1 : ℕ) : ℝ)
def factor (b B : ℝ) (k : ℕ) := longPrice b B (price k) + 1
def coeff (b B : ℝ) (k : ℕ) := √(factor b B k * B)
def rate (n : ℕ) (w K : ℝ) := K * √(log n / (n*w))

def exceptional (f : ℝ → ℝ) (n : ℕ) (w b B : ℝ) (k : ℕ) :=
  let Q := densLaw f
  toMeasurable (law Q n) {X | ¬ PrefixBudget Q X w (longPrice b B (price k * log n)) 1}

theorem exceptional_meas (f : ℝ → ℝ) (n : ℕ) (w b B : ℝ) (k : ℕ) :
    MeasurableSet (exceptional f n w b B k) :=
  measurableSet_toMeasurable ..

theorem slopes (hf : Continuous f) (hmin : ∀ x ∈ Icc (0:ℝ) 1, b ≤ f x)
    (hmax : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ B) : Slopes f b B := by
  intro u v hu huv hv
  rcases huv.eq_or_lt with rfl|h
  · simp
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (prim f) f h
    (prim_cont hf).continuousOn fun x _ => prim_deriv hf x
  have hz' := Icc_subset_Icc hu hv (Ioo_subset_Icc_self hz)
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp he]
  exact ⟨mul_le_mul_of_nonneg_right (hmin z hz') (sub_nonneg.mpr huv),
    mul_le_mul_of_nonneg_right (hmax z hz') (sub_nonneg.mpr huv)⟩

theorem price_ge (k : ℕ) : 1 ≤ price k := by
  unfold price
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem coeff_pos (hb : 0 < b) (hB : 0 < B) (k : ℕ) : 0 < coeff b B k := by
  unfold coeff factor longPrice
  have := zero_lt_one.trans_le (price_ge k)
  positivity

/-- The exceptional set works for every interval on the continuum and
has probability at most C / nᵏ. -/
theorem tail (hb : 0 < b) (hB : 0 < B) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ {f g : ℝ → ℝ} {n : ℕ} {w : ℝ},
    Dens f g → Slopes f b B → 2 ≤ n → 1 ≤ log n → 0 < w → 1 ≤ n*w →
    price k * log n ≤ n*b*w/2 →
    (iidLaw (densLaw f) n).real (exceptional f n w b B k) ≤ C / n^k := by
  obtain ⟨C,hC,h⟩ := prefix_tail
  have hc := zero_lt_one.trans_le hC
  refine ⟨192*C*(4*B/b+1),by positivity,?_⟩
  intro f g n w hf hs hn hl hw hm hv
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have he : exp (-(price k * log n) / 2) / w ≤ 1 / (n:ℝ)^k := by
    rw [show -(price k * log n) / 2 = -(((k+1 : ℕ):ℝ)*log n) by unfold price; ring,
      exp_neg,exp_natCast_mul,exp_log hn',pow_succ,inv_eq_one_div]
    field_simp
    exact hm
  have hi := h hf hn hs hb hB hw (one_le_mul_of_one_le_of_one_le (price_ge k) hl)
    hv one_pos (pow_pos hn' k) he
  unfold exceptional
  dsimp only
  rw [measureReal_def,iidLaw,law,measure_toMeasurable]
  exact hi


theorem prefix_sq (hg : X ∉ exceptional f n w b B k) (hu : 0 ≤ u)
    (hv : v ≤ 1) (hw : w ≤ v-u) (hl : 1 ≤ log n)
    {t : ℝ} (ht : t ∈ Icc u v) :
    centered (densLaw f) X u t ^ 2 ≤
      factor b B k * log n * mean (densLaw f) n (Ico u v) := by
  have hh : PrefixBudget (densLaw f) X w (longPrice b B (price k * log n)) 1 :=
    by_contra fun hx => hg (subset_toMeasurable _ _ hx)
  obtain ⟨Y,_,hy,h⟩ := hh {(u,v)} (by simpa using And.intro hu (And.intro hv hw)) (by simp)
  rw [Finset.sum_singleton] at hy
  refine (h (u,v) (by simp) t ht).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
  unfold factor longPrice
  linarith only [hy,hl]

theorem height (hf : Dens f g) (hs : Slopes f b B)
    (hb : 0 < b) (hB : 0 < B) (hn : 2 ≤ n) (hl : 1 ≤ log n) (hw : 0 < w)
    (hg : X ∉ exceptional f n w b B k)
    (hu : 0 ≤ u) (hv : v ≤ 1) (huv : w ≤ v-u) :
    |sampleHeight X u v - (prim f v-prim f u)/(v-u)| ≤ rate n (v-u) (coeff b B k) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog := zero_lt_one.trans_le hl
  have hlen := hw.trans_le huv
  have he := (sub_pos.mp hlen).le
  have ht := zero_lt_one.trans_le (price_ge k)
  have hp : 0 < factor b B k := by unfold factor longPrice; positivity
  have hc := prefix_sq hg hu hv huv hl (right_mem_Icc.mpr he)
  rw [centered_eq hf (by omega) X hu he hv,mass_eq hf hn hu he hv] at hc
  have bound : (n * massErr f X u v)^2 ≤ factor b B k * log n * (n * (B*(v-u))) :=
    hc.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hs _ _ hu he hv).2 hn'.le) (by positivity))
  rw [sampleHeight,← sub_div]
  change |massErr f X u v / (v-u)| ≤ _
  apply le_of_sq_le_sq _ (by unfold rate coeff; positivity)
  rw [sq_abs,div_pow,rate,coeff,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < ((n:ℝ)*(v-u))^2 by positivity)
  calc
    _ = (n * massErr f X u v)^2 := by field_simp
    _ ≤ _ := bound.trans_eq (by field_simp)


theorem score_sq (hf : Dens f g) (hs : Slopes f b B)
    (hb : 0 < b) (hn : 2 ≤ n) (hl : 1 ≤ log n) (hw : 0 < w)
    (hg : X ∉ exceptional f n w b B k)
    (hu : 0 ≤ u) (hv : v ≤ 1) (huv : w ≤ v-u) :
    score (densLaw f) (Ico u v) X ^ 2 ≤ factor b B k * log n := by
  have hlen := hw.trans_le huv
  have he := (sub_pos.mp hlen).le
  have hp : 0 < mean (densLaw f) n (Ico u v) := by
    rw [mass_eq hf hn hu he hv]
    exact mul_pos (by exact_mod_cast (by omega : 0 < n))
      ((mul_pos hb hlen).trans_le (hs _ _ hu he hv).1)
  rw [score,div_pow,sq_sqrt hp.le,div_le_iff₀ hp]
  exact prefix_sq hg hu hv huv hl (right_mem_Icc.mpr he)

theorem rate_anti (hk : 0 ≤ K) (hw : 0 < w) (hu : w ≤ u) (n : ℕ) :
    rate n u K ≤ rate n w K := by
  rcases n with _|n
  · simp [rate]
  have := log_natCast_nonneg n
  unfold rate
  gcongr

/-- Uniform control at the prescribed width together with sharper control
at each interval's actual width. -/
def Heights (f : ℝ → ℝ) (X : Fin n → ℝ) (w b B K : ℝ) :=
  ∀ u v : ℝ, 0 ≤ u → v ≤ 1 → w ≤ v-u →
    |sampleHeight X u v - (prim f v - prim f u)/(v-u)| ≤ rate n (v-u) K ∧
    |sampleHeight X u v - (prim f v - prim f u)/(v-u)| ≤ rate n w K ∧
    sampleHeight X u v ∈ Icc (b/2) (2*B)

theorem heights (hf : Dens f g) (hs : Slopes f b B)
    (hb : 0 < b) (hB : 0 < B) (hn : 2 ≤ n) (hl : 1 ≤ log n) (hw : 0 < w)
    (hr : rate n w (coeff b B k) ≤ b/2)
    (hg : X ∉ exceptional f n w b B k) :
    Heights f X w b B (coeff b B k) := by
  intro u v hu hv huv
  have h₁ := height hf hs hb hB hn hl hw hg hu hv huv
  have h₂ := h₁.trans (rate_anti (coeff_pos hb hB k).le hw huv n)
  have hw' := hw.trans_le huv
  obtain ⟨ha,hz⟩ := hs u v hu (sub_pos.mp hw').le hv
  have hlo := (le_div_iff₀ hw').mpr ha
  have hhi := (div_le_iff₀ hw').mpr hz
  obtain ⟨hd,he⟩ := abs_le.mp (h₂.trans hr)
  exact ⟨h₁,h₂,by constructor <;> linarith⟩

section Regime
variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {L h W : ι → ℝ}

theorem rate_log_limit (r : Regime l N L h W) (K : ℝ) :
    Tendsto (fun i => rate (N i) (W i) K * log (N i)) l (𝓝 0) := by
  have ht := r.dense.inv_tendsto_atTop.sqrt.const_mul K
  rw [sqrt_zero,mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [r.log_top.eventually (eventually_gt_atTop 0),r.pos_w,r.pos_n] with i hi hw hn
  simp only [Pi.inv_apply,inv_div,rate]
  rw [show (log (N i))^3 / ((N i : ℝ)*W i) =
    (log (N i) / ((N i : ℝ)*W i)) * (log (N i))^2 by ring,
    sqrt_mul (by positivity), sqrt_sq hi.le,mul_assoc]

theorem rate_limit (r : Regime l N L h W) (K : ℝ) :
    Tendsto (fun i => rate (N i) (W i) K) l (𝓝 0) := by
  refine ((rate_log_limit r K).div_atTop r.log_top).congr' ?_
  filter_upwards [r.log_top.eventually (eventually_gt_atTop 0)]
    with i hi using mul_div_cancel_right₀ _ hi.ne'

theorem rate_level_limit (r : Regime l N L h W) (hk : 0 ≤ K) :
    Tendsto (fun i => rate (N i) (W i) K * L i) l (𝓝 0) := by
  have ht := (rate_log_limit r K).mul_const (4/3)
  rw [zero_mul] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [r.level.eventually (eventually_gt_atTop 0)] with i hi
    unfold rate
    positivity
  filter_upwards [r.level_le] with i hi
  exact (mul_le_mul_of_nonneg_left hi (show 0 ≤ rate (N i) (W i) K by unfold rate; positivity)).trans_eq
    (by ring)


theorem eventually_size (r : Regime l N L h W) (hb : 0 < b) (k : ℕ) :
    ∀ᶠ i in l, 1 ≤ N i * W i ∧ price k * log (N i) ≤ N i * b * W i / 2 := by
  have hp := zero_lt_one.trans_le (price_ge k)
  filter_upwards [r.log_top.eventually (eventually_ge_atTop 1),
    r.dense.eventually (eventually_ge_atTop (2 * price k / b + 1))] with i hlog hi
  have ht := zero_lt_one.trans_le hlog
  have hu := (le_div_iff₀ (pow_pos ht 3)).mp hi
  have hv := mul_le_mul_of_nonneg_left
    (show log (N i) ≤ log (N i)^3 by
      simpa only [pow_one] using pow_le_pow_right₀ hlog (by decide : 1 ≤ 3))
    (show 0 ≤ 2 * price k/b+1 by positivity)
  have hd := hv.trans hu
  have hx : 0 ≤ 2 * price k / b * log (N i) := by positivity
  constructor
  · linarith only [hd,hx,hlog]
  have he := mul_le_mul_of_nonneg_left hd hb.le
  field_simp at he
  linarith [mul_pos hb ht]

/-- At each sufficiently large sample size the same constants and threshold
work for every density with the stated lower and upper CDF slopes. -/
theorem eventual_dens (r : Regime l N L h W) (hb : 0 < b) (hB : 0 < B) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ i in l, ∀ {f g : ℝ → ℝ}, Dens f g → Slopes f b B →
      let E := exceptional f (N i) (W i) b B k
      (iidLaw (densLaw f) (N i)).real E ≤ C / (N i:ℝ)^k ∧
      ∀ X ∉ E, Heights f X (W i) b B (coeff b B k) := by
  obtain ⟨C,hC,ht⟩ := tail hb hB k
  refine ⟨C,hC,?_⟩
  filter_upwards [r.size.eventually (eventually_ge_atTop 2),
    r.log_top.eventually (eventually_ge_atTop 1),r.pos_w,eventually_size r hb k,
    (rate_limit r (coeff b B k)).eventually (gt_mem_nhds (by positivity : 0 < b/2))]
    with i hn hl hw hm hr f g hf hs
  exact ⟨ht hf hs hn hl hw hm.1 hm.2, fun _ => heights hf hs hb hB hn hl hw hr.le⟩

/-- Simultaneous height event for every H¹ density bounded between b and B.
The bound holds pointwise off a measurable set, including data-dependent
endpoints. Use k = 6 for the sixth-order failure budget. -/
theorem uniform (r : Regime l N L h W) (hb : 0 < b) (hB : 0 < B) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ i in l, ∀ {f : ℝ → ℝ}, H1Density f →
      (∀ x ∈ Icc (0:ℝ) 1, b ≤ f x) → (∀ x ∈ Icc (0:ℝ) 1, f x ≤ B) →
      let E := exceptional (ext f) (N i) (W i) b B k
      MeasurableSet E ∧ (iidLaw (densLaw f) (N i)).real E ≤ C / (N i:ℝ)^k ∧
      ∀ X ∉ E, Heights (ext f) X (W i) b B (coeff b B k) := by
  obtain ⟨C,hC,h⟩ := eventual_dens r hb hB k
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with i hi f hf hmin hmax
  have hs := slopes hf.dens.cont
    (fun x hx => (hmin x hx).trans_eq (ext_eq hx).symm)
    (fun x hx => (ext_eq hx).trans_le (hmax x hx))
  have hh := hi hf.dens hs
  rw [hf.law_ext] at hh
  exact ⟨exceptional_meas ..,hh⟩

end Regime
end OracleCount.Penalised.Extreme.Fast.ShapeHeight
