module

public import Rigid.HardRow
import CountClt.PiecesLower
import Mathlib.Tactic

/-!
# Cuts around a critical point: from the outer zone to the inner zones

Around a critical point z take the zones of radius r_j = ϑ₀/2^j. In the zone j there is a cut on
each side at a distance between 3r_j/8 and r_j/2. It is a knot of the minimizers on [0,1], since
these have the cuts of zone j-1 around it (`chain`). `hi_moments` bounds the number of bins in a
zone.
-/

open MeasureTheory ProbabilityTheory Set Filter OracleCount OracleCount.CLT
  OracleCount.GeneralPilot OracleCount.AlmostSure
open scoped Topology
noncomputable section
@[expose] public section
namespace Rigid

variable {f φ : ℝ → ℝ} {n N : ℕ} {w : Batch} {t s c d p q z α : ℝ}

/-- There is a cut on both sides of z in the zone of radius r. -/
def ZoneCuts (f : ℝ → ℝ) (n : ℕ) (z r : ℝ) (w : Batch) : Prop :=
  (∃ τ, LocalCut f n w (z-r) (z+r) (z-r/2) (z-3/8*r) τ) ∧
    ∃ τ, LocalCut f n w (z-r) (z+r) (z+3/8*r) (z+r/2) τ

/-- From the outer zone to the inner zones. -/
theorem chain (hf : Continuous f) (hn : 0 < n) {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    (h2 : ∀ j, r (j+1) = r j/2) (h0 : r 0 < z) (h1 : r 0 < 1 - z) {J : ℕ}
    (hc : ∀ j ≤ J, ZoneCuts f n z (r j) w) {u₀ v₀ : ℝ} (hu : u₀ ∈ Icc (z - r 0) (z - r 0/2))
    (hv : v₀ ∈ Icc (z + r 0/2) (z + r 0)) (hu' : AllHave f n 0 1 w u₀) (hv' : AllHave f n 0 1 w v₀)
    {j : ℕ} (hj : j ≤ J) :
    ∃ u v, LocalCut f n w (z - r j) (z + r j) (z - r j/2) (z - 3/8*r j) u ∧
      LocalCut f n w (z - r j) (z + r j) (z + 3/8*r j) (z + r j/2) v ∧
      AllHave f n 0 1 w u ∧ AllHave f n 0 1 w v := by
  have key (i : ℕ) (hi : i ≤ J) (hle : r i ≤ r 0) (u v : ℝ) (h3 : z - r i ≤ u) (h4 : u ≤ z - r i/2)
      (h5 : z + r i/2 ≤ v) (h6 : v ≤ z + r i) (h7 : AllHave f n 0 1 w u)
      (h8 : AllHave f n 0 1 w v) :
      ∃ u v, LocalCut f n w (z - r i) (z + r i) (z - r i/2) (z - 3/8*r i) u ∧
        LocalCut f n w (z - r i) (z + r i) (z + 3/8*r i) (z + r i/2) v ∧
        AllHave f n 0 1 w u ∧ AllHave f n 0 1 w v := by
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hc i hi
    have := hr i
    exact ⟨a, b, ha, hb, ha.shared hf hn (by linarith) (by linarith) h3 h4 (by linarith) h6 h7 h8,
      hb.shared hf hn (by linarith) (by linarith) h3 (by linarith) h5 h6 h7 h8⟩
  induction j with
  | zero => exact key 0 hj le_rfl u₀ v₀ hu.1 hu.2 hv.1 hv.2 hu' hv'
  | succ j ih =>
    obtain ⟨u, v, h3, h4, h5, h6⟩ := ih (by omega)
    have e := h2 j
    have := hr j
    have hle : ∀ i, r i ≤ r 0 := fun i => by
      induction i with
      | zero => exact le_rfl
      | succ i ih => linarith [h2 i, hr i]
    exact key (j+1) hj (hle _) u v (by linarith [h3.1.1]) (by linarith [h3.1.2])
      (by linarith [h4.1.1]) (by linarith [h4.1.2]) h5 h6

/-! ### Moments -/

theorem moments_law {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {Q : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ} {A : ℕ → ℝ} (hX : Measurable X) (h0 : ∀ w, 0 ≤ X w)
    (h : P.map X = Q.map Y) (hY : Moments Q Y A) : Moments P X A := by
  have h1 (k : ℕ) := (IdentDistrib.mk hX.aemeasurable hY.meas.aemeasurable h).comp
    (measurable_id.pow_const k)
  exact ⟨hX, h0, fun k => ((h1 k).integrable_iff).mpr (hY.int k),
    fun k => ((h1 k).integral_eq).trans_le (hY.le k)⟩

theorem moments_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {A : ℕ → ℝ}
    (hX : Measurable X) (h0 : ∀ w, 0 ≤ X w) (h : ∀ᵐ w ∂P, X w ≤ Y w) (hY : Moments P Y A) :
    Moments P X A := by
  have h1 (k : ℕ) : ∀ᵐ w ∂P, X w ^ k ≤ Y w ^ k := h.mono fun w hw => pow_le_pow_left₀ (h0 w) hw k
  have h2 (k : ℕ) : Integrable (fun w => X w ^ k) P :=
    (hY.int k).mono' (hX.pow_const k).aestronglyMeasurable
      ((h1 k).mono fun w hw => by rwa [Real.norm_of_nonneg (pow_nonneg (h0 w) k)])
  exact ⟨hX, h0, h2, fun k => (integral_mono_ae (h2 k) (hY.int k) (h1 k)).trans (hY.le k)⟩

theorem hi_meas (hf : Continuous f) (hn : 0 < n) (hpq : p < q) : Measurable (winHi f n p q) :=
  (IsWin.measurable (.inr rfl) hf hn hpq).mono (countField_le _) le_rfl

/-- The count of a part with the density φ in other units. -/
theorem hi_moments {lo hi S T : ℝ} (h : Zoomed f φ n N t s c d) (hf : Continuous f)
    (hf' : H1Density f) (hB : Bounds φ lo hi S) (hφ : Continuous φ) (hφ' : H1Density φ)
    (hT : T = (N:ℝ)^(1/3:ℝ)) (hT1 : 1 ≤ T) (hT2 : 1 ≤ lo*T^2) (hcd : c < d) (hl : 1 ≤ T*(s*(d-c))) :
    Moments (poissonSample (densLaw f) n) (winHi f n c d)
      fun q => (T^2*(s*(d-c)))^q * envCell lo hi S 1 q := by
  have hm : t + s*c < t + s*d := zoom_mono (t := t) h.pos hcd
  have hN : (N:ℝ) = T^3 := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]; norm_num
  have e : t + s*d - (t + s*c) = s*(d-c) := by ring
  have hl' : 1/T ≤ t + s*d - (t + s*c) := by
    rw [e, div_le_iff₀ (by linarith)]; linarith
  obtain ⟨Y, hY, hw⟩ := envelope_at hB hφ hφ' one_pos hT1 hN (by rwa [mul_one]) h.low' h.high' hl'
  have h1 : Moments (poissonSample (densLaw φ) N) (winHi φ N (t+s*c) (t+s*d))
      fun q => (T^2*(s*(d-c)))^q * envCell lo hi S 1 q := by
    rw [e, div_one] at hY
    refine moments_le (hi_meas hφ h.size' hm) (fun w => Nat.cast_nonneg _) ?_ hY
    filter_upwards [hw] with w hw
    exact hw _ _ le_rfl le_rfl hl' _ (win_mem hφ h.size' hm w).2
  refine moments_law (hi_meas hf h.size hcd) (fun w => Nat.cast_nonneg _) ?_ h1
  have h2 := congrArg (Measure.map Prod.fst)
    (h.pair_law hf' hφ' hφ (win := winHi) (.inr rfl) le_rfl hcd le_rfl)
  have hc (l r : ℝ) : Measurable fun w : Batch => (cnt w l r : ℝ) :=
    (measurable_of_countable fun k : ℕ => (k:ℝ)).comp (measurable_countIn measurableSet_Ico)
  rwa [Measure.map_map measurable_fst ((hi_meas hf h.size hcd).prodMk (hc _ _)),
    Measure.map_map measurable_fst ((hi_meas hφ h.size' hm).prodMk (hc _ _))] at h2

/-! ### Numbers -/

/-- A stretched exponential beats all powers. -/
theorem exp_small (A : ℝ) {c k e : ℝ} (hc : 0 < c) (hk : 0 < k) (he : 0 < e) (q : ℕ) :
    ∀ᶠ n : ℕ in atTop, A*(n*Real.exp (-(c*√(k*(n:ℝ)^e)))) ≤ ((n:ℝ)^q)⁻¹ := by
  have hd : 0 < c*√k/(q+2) := by positivity
  have h1 := log_pow_le 1 (s := e/2) (by positivity) hd
  filter_upwards [h1, eventually_ge_atTop (max 1 ⌈A⌉₊)] with n h1 hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hn0 : (0:ℝ) < n := by linarith
  have hA : A ≤ n := (Nat.le_ceil A).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have e1 : √(k*(n:ℝ)^e) = √k*(n:ℝ)^(e/2) := by
    rw [Real.sqrt_mul hk.le, Real.sqrt_eq_rpow ((n:ℝ)^e), ← Real.rpow_mul hn0.le]
    congr 2; ring
  rw [pow_one, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
  have h2 : Real.exp (-(c*√(k*(n:ℝ)^e))) ≤ ((n:ℝ)^(q+2))⁻¹ := by
    rw [e1, Real.exp_neg]
    refine inv_anti₀ (by positivity) ?_
    rw [← Real.exp_log (by positivity : 0 < (n:ℝ)^(q+2)), Real.log_pow]
    refine Real.exp_le_exp.mpr ?_
    push_cast
    calc _ = Real.log n*(q+2) := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  calc _ ≤ (n:ℝ)*(n*((n:ℝ)^(q+2))⁻¹) := by gcongr
    _ = _ := by rw [pow_add]; field_simp

end Rigid
