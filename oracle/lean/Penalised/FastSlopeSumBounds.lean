module
public import Penalised.FastSlopeSumGrid
import Mathlib.Tactic

/-! Coarse deterministic envelopes on the finitely many slope pieces. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeSumBounds
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ShapeReplace ScanSampleRate MarkedPieces PressureIntegral SlopeBlockKmt SlopeSumAverage SlopeSumGrid SlopeBlockRate
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {D S B C : Bins} {e : Bin}
  {α γ p v a b w t L h l A M x y r δ ε : ℝ}
  {N : ℕ → ℕ} {V H U : ℕ → ℝ}

abbrev poolCurve := PressureTuple.F WienerPool.pool

def tileWidth (h L : ℝ) := h*L^4

def tiltDensity (f : ℝ → ℝ) (α γ L p v x : ℝ) :=
  (ext f x)^α / PressureIntegral.radius f x * PressureTilt.inc poolCurve L p (v * ratio f α γ x)

structure Bounds (f : ℝ → ℝ) (α γ h L : ℝ) (e : Bin) : Prop where
  level : 4 ≤ L
  positive : 0 < h
  length : 3*tileWidth h L ≤ e.2-e.1
  compact : ∀ x : ℝ, |x| ≤ 1 → |poolCurve x| ≤ L
  height : ∀ x ∈ Ioo e.1 e.2, 0 < ext f x ∧ (ext f x)^α ≤ L
  tilt : ∀ x ∈ Icc e.1 e.2, |ratio f α γ x| ≤ L/2
  scale : ∀ x ∈ Ioo e.1 e.2, 0 < PressureIntegral.radius f x ∧ 1 ≤ PressureIntegral.radius f x * L ∧ PressureIntegral.radius f x ≤ L

theorem small (reg : Regime atTop N V H U) (k : ℕ) :
    Tendsto (fun i => H i * (V i)^k) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (height_rate reg k)
  · filter_upwards [reg.pos,cap_big reg] with i hh hi
    exact mul_nonneg hh.le (pow_nonneg (zero_le_one.trans hi.1) _)
  filter_upwards [reg.pos,cap_big reg] with i hh hi
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hi.1) hi.2.1 _) hh.le

theorem bounded (reg : Regime atTop N V H U)
    (P : Conditions f D S l A) (ha : 0 ≤ α) (hg : 0 ≤ γ) :
    ∀ᶠ i in atTop, ∀ e ∈ S, Bounds f α γ (H i) (V i) e := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (PressureTuple.cont WienerPool.pool).continuousOn
  apply (eventually_all_finset S).mpr
  intro e he
  obtain ⟨F,s,J,_,_,hs,_,_,_,Q⟩ := P.slope _ he
  obtain ⟨hl,ht,hu⟩ := P.partition.proper e (P.subset he)
  have hJ := (hs.trans_le (Q.steep _ (left_mem_Icc.mpr ht.le))).trans_le
    (Q.slope _ (left_mem_Icc.mpr ht.le))
  have h₀ : 0 < SlopeBlockSlope.lower l J :=
    SlopeBlockSlope.radius_pos P.pos (abs_pos.mpr hJ.ne')
  filter_upwards [reg.level.eventually (eventually_ge_atTop 4),reg.pos,
    ((small reg 4).const_mul 3).eventually (gt_mem_nhds (by simpa only [mul_zero] using sub_pos.mpr ht : 3*0 < e.2-e.1)),
    reg.level.eventually (eventually_ge_atTop M),reg.level.eventually (eventually_ge_atTop (A^α)),
    reg.level.eventually (eventually_ge_atTop (2*(A^γ/l^α))),
    (reg.level.const_mul_atTop h₀).eventually (eventually_ge_atTop 1),
    reg.level.eventually (eventually_ge_atTop (SlopeBlockSlope.upper A s))]
    with i hL hh hlen hm ha' hk hlo hhi
  refine ⟨hL,hh,hlen.le,fun x hx => ?_,?_,?_,?_⟩
  · simpa only [Real.norm_eq_abs] using (hM x (abs_le.mp hx)).trans hm
  · intro x hx
    have hx' := Ioo_subset_Icc_self hx
    have hu' := P.pos.trans_le (Q.lower x hx')
    exact ⟨hu',(rpow_le_rpow hu'.le (Q.upper _ hx') ha).trans ha'⟩
  · intro x hx
    obtain ⟨h₁,h₂⟩ := ratio_bound P ha hg (Icc_subset_Icc hl hu hx)
    rw [abs_of_nonneg h₁]
    linarith
  intro x hx
  have hx' := Ioo_subset_Icc_self hx
  obtain ⟨h₁,h₂⟩ := SlopeBlockSlope.bounds P.pos ⟨Q.lower x hx',Q.upper x hx'⟩ hs
    ⟨Q.steep x hx',Q.slope x hx'⟩
  unfold PressureIntegral.radius
  rw [(Q.deriv x hx).deriv]
  exact ⟨h₀.trans_le h₁,hlo.trans (mul_le_mul_of_nonneg_right h₁ (by linarith)),h₂.trans hhi⟩

end OracleCount.Penalised.Extreme.Fast.SlopeSumBounds
