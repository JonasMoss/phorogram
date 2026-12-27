module
public import Penalised.FastStationaryPolynomial
import Mathlib.Tactic

/-! Common cells with a polylogarithmic trim on the polynomial exterior. See oracle/notes/critical-optimum.md, Growing local bin lengths. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.StationaryShared
open Real Set Filter Topology Asymptotics Polynomial StationaryTransition StationaryExterior
open ScanBlocks StationaryRates StationaryPolynomial
open scoped Classical

variable {P : Polynomial ℝ} {L x y r o C : ℕ → ℝ} {s c : ℝ}

/-- The polynomial quotient absorbs a fixed power of the log even at the
smallest permitted exclusion radius. -/
theorem exterior (hd : P.derivative ≠ 0) (hl : Tendsto L atTop atTop)
    (x : ℕ → ℝ) (b₀ : ℝ) :
    ∀ᶠ i in atTop, ∀ y ∈ Icc (0:ℝ) 1, outside P (q (L i) (x i)) y →
      b₀ * ((log (L i))^16/L i)^3 < P.derivative.eval y ^ 2 := by
  refine isCompact_Icc.induction_on
    (p := fun s => ∀ᶠ i in atTop, ∀ y ∈ s, outside P (q (L i) (x i)) y →
      b₀ * ((log (L i))^16/L i)^3 < P.derivative.eval y ^ 2) ?_ ?_ ?_ ?_
  · simp
  · exact fun _ _ h ht => ht.mono fun _ hi y hy => hi y (h hy)
  · intro s t hs ht
    filter_upwards [hs,ht] with i h₁ h₂ y hy
    exact hy.elim (h₁ y) (h₂ y)
  intro z hx
  let k := P.derivative.rootMultiplicity z
  obtain ⟨Q,hQ,hne⟩ := P.derivative.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hd z
  have hn : Q.eval z ≠ 0 := fun h => hne (dvd_iff_isRoot.mpr h)
  let c := Q.eval z ^ 2 / 2
  have hc : 0 < c := half_pos (sq_pos_of_ne_zero hn)
  have hc' : c < Q.eval z ^ 2 := half_lt_self (sq_pos_of_ne_zero hn)
  have hf : Continuous (fun y => Q.eval y ^ 2) := Q.continuous.pow 2
  refine ⟨{y | c < Q.eval y ^ 2},mem_nhdsWithin_of_mem_nhds
    ((hf.tendsto z) (lt_mem_nhds hc')),?_⟩
  have ha : 0 < (↑(2*k+1:ℕ) : ℝ)⁻¹ := by positivity
  have ht : Tendsto (fun i => log (L i)^16 * root k (1/L i)) atTop (𝓝 0) := by
    have h : Tendsto (fun i => log (L i)^16 / (L i)^((↑(2*k+1:ℕ) : ℝ)⁻¹))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def,Real.rpow_natCast] using
        (isLittleO_log_rpow_rpow_atTop ((16:ℕ):ℝ) ha).tendsto_div_nhds_zero.comp hl
    refine h.congr' ?_
    filter_upwards [hl.eventually (eventually_gt_atTop 0)] with i hi
    rw [root,one_div,Real.inv_rpow hi.le,div_eq_mul_inv]
  have ht' := (ht.pow 3).const_mul b₀
  rw [zero_pow (by decide), mul_zero] at ht'
  filter_upwards [hl.eventually (eventually_gt_atTop 0),ht'.eventually (gt_mem_nhds hc)]
    with i hi hlt y hy h
  have hq : 0 < 1/L i := by positivity
  have hb : (b₀*(log (L i)^16)^3)*root k (1/L i)^3 < Q.eval y^2 := by
    rw [mul_assoc,← mul_pow]
    exact hlt.trans hy
  rw [show log (L i)^16/L i = log (L i)^16*(1/L i) by ring, mul_pow, ← mul_assoc]
  refine StationaryExterior.local_bound (k:=k) hq hQ hb ?_
  by_cases hz : P.derivative.IsRoot z
  · have hh := h z (Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((mem_roots hd).mpr hz),hx⟩)
    have hu : 1/L i ≤ q (L i) (x i) := le_add_of_nonneg_left (exp_pos _).le
    have hr : root k (1/L i) ≤ root k (q (L i) (x i)) := Real.rpow_le_rpow hq.le hu ha.le
    exact Or.inr ((pow_le_pow_left₀ (by unfold root; positivity) hr 3).trans hh)
  exact Or.inl (rootMultiplicity_eq_zero hz)

theorem polylog (hd : P.derivative ≠ 0) (hl : Tendsto L atTop atTop)
    (he : ∀ᶠ i in atTop, eligible P (L i) (x i) (y i) (r i)) :
    Tendsto (fun i => r i * (log (L i)^16/L i)) atTop (𝓝 0) := by
  let u := fun i => log (L i)^16/L i
  have hp : ∀ᶠ i in atTop, 0 ≤ u i := by
    filter_upwards [hl.eventually (eventually_gt_atTop 0)] with i hi
    unfold u
    positivity
  have hn : ∀ᶠ i in atTop, 0 ≤ r i * u i := by
    filter_upwards [hp,he] with i hi hi'
    exact mul_nonneg (zero_le_one.trans hi'.2.2.1) hi
  obtain ⟨z,_,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) P.continuous.abs.continuousOn
  let K := 6 * (1+|P.eval z|)
  have hk : 0 < K := by unfold K; positivity
  refine StationaryCore.power_zero (j:=3) (by decide) hn (tendsto_order.2 ⟨?_,?_⟩)
  · intro a ha
    filter_upwards [hn] with i hi
    exact ha.trans_le (pow_nonneg hi 3)
  intro b hb
  filter_upwards [he,StationaryShared.exterior hd hl x (K/b)] with i hi hi'
  obtain ⟨hy,ho,hr,heq⟩ := hi
  have hmax' : P.eval (y i) ≤ |P.eval z| := (le_abs_self _).trans (hmax hy)
  have h₁ := mul_lt_mul_of_pos_right (hi' _ hy ho)
    (pow_pos (zero_lt_one.trans_le hr) 3)
  rw [heq, mul_assoc, ← mul_pow] at h₁
  have h₂ : (K/b) * (u i * r i)^3 < K := h₁.trans (by unfold K; linarith)
  rw [mul_comm (u i)] at h₂
  exact lt_of_mul_lt_mul_left
    (h₂.trans_eq (div_mul_cancel₀ K hb.ne').symm) (div_nonneg hk.le hb.le)

/-- For every fixed test shift use one choice of cell and border that
depends only on the level and nominal radius. -/
theorem shared (u : ℝ) (hd : P.derivative ≠ 0) (hl : Tendsto L atTop atTop)
    (hx : Tendsto x atTop atTop) (hs : ∀ᶠ i in atTop, x i ≤ 2*log (L i)+s)
    (he : ∀ᶠ i in atTop, eligible P (L i) (x i) (y i) (r i))
    (ho : ∀ᶠ i in atTop, 0 ≤ o i) (hc : 0 < c)
    (hC : Tendsto (fun i => C i*√(r i)) atTop (𝓝 c)) :
    Tendsto (fun i => speed (L i) (r i) * duration (lev (L i) (r i)) (log (L i)^4))
      atTop (𝓝 0) ∧
    Tendsto (fun i => StationaryGrowing.placed (L i) (r i) (x i) (o i) (C i)
      (log (L i)^4) u / (r i * rare (x i))) atTop (𝓝 (16*cStar/c^2 * rare u)) := by
  obtain ⟨hr,_,hz⟩ := StationaryPolynomial.rates hd hl hx he
  obtain ⟨_,ha,hδ⟩ := ratios hl hr
  have hlog := tendsto_log_atTop.comp hl
  have hv : Tendsto (fun i => log (L i)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hlog
  have ht : Tendsto (fun i => speed (L i) (r i) * duration (lev (L i) (r i)) (log (L i)^4))
      atTop (𝓝 0) := by
    have h := ((polylog hd hl he).mul (hδ.div_const 3).rexp).div ha one_ne_zero
    rw [zero_mul,zero_div] at h
    refine h.congr' ?_
    filter_upwards [hr,hl.eventually (eventually_gt_atTop 0),hv.eventually (eventually_ge_atTop 1)]
      with i hi hp hv'
    have hp' := hp.trans_le (lev_ge _ hi.1)
    simp only [Pi.div_apply]
    rw [speed,duration,max_eq_right hv']
    field_simp
    <;> ring
  refine ⟨ht,StationaryGrowing.shared u hl hr hz hv ?_ ht ho hc hC⟩
  filter_upwards [hr,hs,hl.eventually (eventually_gt_atTop 0),
    hlog.eventually (eventually_ge_atTop 2),hlog.eventually (eventually_ge_atTop (s+u))]
    with i hi h hp h₂ h₃
  have hw : 2 * log (L i) ≤ log (L i)^4 := by
    have hb : 2 ≤ log (L i)^3 :=
      (by norm_num : (2:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ zero_le_two h₂ 3)
    rw [show log (L i)^4 = log (L i)^3 * log (L i) by ring]
    exact mul_le_mul_of_nonneg_right hb (zero_le_two.trans h₂)
  have hj := delta_nn hp hi.1
  unfold delta at hj
  unfold offset StationaryClock.adjust
  have ha' := lev_ge (L i) hi.1
  change 2 ≤ log (L i) at h₂
  change s+u ≤ log (L i) at h₃
  linarith only [h,hj,ha',h₂,h₃,hw]

end OracleCount.Penalised.Extreme.Fast.StationaryShared
