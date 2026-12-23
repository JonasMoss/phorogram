module

public import GridGeneral.Basic
public import GridGeneral.Family

/-! # The cost of bins of cells of width D

* `width_tendsto`, `mass_tendsto`: if n D³ → δ³ > 0, then D → 0 and n D → ∞.
* `bias_pt`: the scaled bias of a bin near a point of differentiability.
* `cellCost_eq`: the cost of a bin is a deterministic part plus a function of the counts.

The width D need not come from a division of [0,1]. This prepares Lemma A2(a) of the note. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n m : ℕ} {x a δ : ℝ} {D : ℕ → ℝ}

/-! ### Scales -/

/-- The width tends to zero. -/
theorem width_tendsto (hD0 : ∀ᶠ n in atTop, 0 < D n)
    (h : Tendsto (fun n : ℕ => (n:ℝ) * D n ^ 3) atTop (𝓝 (δ^3))) : Tendsto D atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => D n ^ 3) atTop (𝓝 0) := by
    have h2 := h.mul tendsto_one_div_atTop_nhds_zero_nat
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  refine tendsto_order.2 ⟨fun y hy => hD0.mono fun n hn => hy.trans hn, fun y hy => ?_⟩
  filter_upwards [h1.eventually_lt_const (pow_pos hy 3)] with n hn
  exact lt_of_pow_lt_pow_left₀ 3 hy.le hn

/-- The expected number of observations in a cell tends to infinity. -/
theorem mass_tendsto (hδ : 0 < δ) (hD0 : ∀ᶠ n in atTop, 0 < D n)
    (h : Tendsto (fun n : ℕ => (n:ℝ) * D n ^ 3) atTop (𝓝 (δ^3))) :
    Tendsto (fun n : ℕ => (n:ℝ) * D n) atTop atTop := by
  have h1 : Tendsto (fun n => (D n)⁻¹) atTop atTop :=
    (tendsto_nhdsWithin_iff.2 ⟨width_tendsto hD0 h, hD0⟩ :
      Tendsto D atTop (𝓝[>] 0)).inv_tendsto_nhdsGT_zero
  refine (Tendsto.pos_mul_atTop (pow_pos hδ 3) h
    ((tendsto_pow_atTop two_ne_zero).comp h1)).congr' ?_
  filter_upwards [hD0] with n hn
  simp only [Function.comp]; field_simp

/-! ### Mesh points -/

theorem pt_sub (z D : ℝ) (i j : ℕ) : pt z D j - pt z D i = ((j:ℝ) - i) * D := by unfold pt; ring

theorem pt_mono (z : ℝ) {D : ℝ} (hD : 0 ≤ D) : Monotone (pt z D) := fun i j h => by
  have h1 : (0:ℝ) ≤ (j:ℝ) - i := sub_nonneg.2 (by exact_mod_cast h)
  linarith [pt_sub z D i j, mul_nonneg h1 hD]

theorem pt_strict (z : ℝ) {D : ℝ} (hD : 0 < D) {i j : ℕ} (h : i < j) : pt z D i < pt z D j := by
  have h1 : (0:ℝ) < (j:ℝ) - i := sub_pos.2 (by exact_mod_cast h)
  linarith [pt_sub z D i j, mul_pos h1 hD]

theorem pt_zero (z D : ℝ) : pt z D 0 = z := by simp [pt]

/-- Consecutive cells form a family of disjoint cells. -/
theorem cells_pt {z D : ℝ} (hD : 0 < D) (hz : 0 ≤ z) (h1 : pt z D m ≤ 1) :
    Cells (fun l : Fin m => pt z D l) D := by
  refine ⟨hD, fun l => ?_, fun l => ?_, fun l l' h => ?_⟩
  · exact hz.trans ((pt_zero z D).symm.trans_le (pt_mono z hD.le (Nat.zero_le _)))
  · rw [← pt_succ]; exact (pt_mono z hD.le l.isLt).trans h1
  · simp only [← pt_succ]
    rcases Nat.lt_or_gt_of_ne (fun h2 => h (Fin.ext h2)) with h2 | h2
    · exact Or.inl (pt_mono z hD.le h2)
    · exact Or.inr (pt_mono z hD.le h2)

/-! ### Bias near a point -/

/-- The scaled bias of a bin of j - i cells within distance K D of x. -/
theorem bias_pt (hf : Continuous f) (hd : HasDerivAt f a x) {z : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hD0 : ∀ᶠ n in atTop, 0 < D n) (h : Tendsto (fun n : ℕ => (n:ℝ) * D n ^ 3) atTop (𝓝 (δ^3)))
    {i j : ℕ} (hij : i < j)
    (hz : ∀ᶠ n in atTop, ∀ y ∈ Icc (pt (z n) (D n) i) (pt (z n) (D n) j), |y - x| ≤ K * D n) :
    Tendsto (fun n : ℕ => (n:ℝ) * bias f (pt (z n) (D n) i) (pt (z n) (D n) j)) atTop
      (𝓝 (a^2 * (((j:ℝ)-i) * δ)^3 / 12)) := by
  set k : ℝ := (j:ℝ) - i with hk
  have hk0 : 0 < k := sub_pos.2 (by exact_mod_cast hij)
  have hmain : Tendsto (fun n : ℕ => a^2 * k^3 / 12 * ((n:ℝ) * D n ^ 3)) atTop
      (𝓝 (a^2 * (k * δ)^3 / 12)) := by
    have := h.const_mul (a^2 * k^3 / 12)
    rwa [show a^2 * k^3 / 12 * δ^3 = a^2 * (k * δ)^3 / 12 by ring] at this
  set A : ℝ := k * (4*|a| * k*K + 4*K^2) with hA
  have hA0 : 0 ≤ A := by positivity
  have hdiff : Tendsto (fun n : ℕ => (n:ℝ) * bias f (pt (z n) (D n) i) (pt (z n) (D n) j) -
      a^2 * k^3 / 12 * ((n:ℝ) * D n ^ 3)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    -- the relative error ϑ of the tangent
    obtain ⟨ϑ, h0, h1, h2⟩ : ∃ ϑ : ℝ, 0 < ϑ ∧ ϑ ≤ 1 ∧ (|δ^3| + 1) * A * ϑ < ε := by
      have hp : Tendsto (fun ϑ : ℝ => (|δ^3| + 1) * A * ϑ) (𝓝[>] 0) (𝓝 0) :=
        (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      obtain ⟨ϑ, h3, h4⟩ := ((hp.eventually_lt_const hε).and (Ioc_mem_nhdsGT one_pos)).exists
      exact ⟨ϑ, h4.1, h4.2, h3⟩
    obtain ⟨d, hd0, hd1⟩ := Metric.eventually_nhds_iff.mp
      (hasDerivAt_iff_isLittleO.mp hd |>.def h0)
    have hKD : Tendsto (fun n => K * D n) atTop (𝓝 0) := by
      simpa using (width_tendsto hD0 h).const_mul K
    filter_upwards [hD0, hz, hKD.eventually_lt_const hd0, h.eventually_lt_const
      (show δ^3 < |δ^3| + 1 by linarith [le_abs_self (δ^3)])] with n b1 b2 b3 b4
    have hnear : ∀ y ∈ Icc (pt (z n) (D n) i) (pt (z n) (D n) j),
        |f y - ((f x - a*x) + a*y)| ≤ ϑ * (K * D n) := by
      intro y hy
      have c1 := b2 y hy
      have c2 := hd1 (y := y) (c1.trans_lt b3)
      simp only [Real.norm_eq_abs, smul_eq_mul] at c2
      rw [show f y - ((f x - a*x) + a*y) = f y - f x - (y - x)*a by ring]
      exact c2.trans (mul_le_mul_of_nonneg_left c1 h0.le)
    have h5 := bias_near hf (pt_strict (z n) b1 hij) hnear
    rw [pt_sub, ← hk] at h5
    have h6 : k * D n * (2*|a| * (k * D n)*(2*(ϑ*(K * D n))) + (2*(ϑ*(K * D n)))^2) ≤
        D n ^ 3 * (A * ϑ) := by
      have : ϑ^2 ≤ ϑ := by nlinarith
      calc _ = D n ^ 3 * (k * (4*|a| * k*K*ϑ + 4*K^2*ϑ^2)) := by ring
        _ ≤ D n ^ 3 * (k * (4*|a| * k*K*ϑ + 4*K^2*ϑ)) := by gcongr
        _ = _ := by rw [hA]; ring
    rw [Real.dist_eq, sub_zero, show a^2 * k^3 / 12 * ((n:ℝ) * D n ^ 3) =
      n * (a^2 * (k * D n)^3 / 12) by ring, ← mul_sub, abs_mul, Nat.abs_cast]
    calc _ ≤ (n:ℝ) * (D n ^ 3 * (A * ϑ)) := by gcongr; exact h5.trans h6
      _ = (n * D n ^ 3) * (A * ϑ) := by ring
      _ ≤ (|δ^3| + 1) * (A * ϑ) := by gcongr
      _ < ε := by rwa [← mul_assoc]
  have := hdiff.add hmain
  rw [zero_add] at this
  exact this.congr fun n => by ring

/-! ### The cost as a function of the counts -/

/-- The normalized counts of the cells i, …, j-1 add up. -/
theorem vecExt_sum (f : ℝ → ℝ) (X : Fin n → ℝ) (z : ℝ) {D : ℝ} (hD : 0 ≤ D) {i j : ℕ} (h : i < j)
    (hj : j ≤ m) : ∑ l ∈ Finset.Ico i j, vecExt (famVec f (fun l : Fin m => pt z D l) D X) l =
      (√(n*D))⁻¹ * (n * massErr f X (pt z D i) (pt z D j)) := by
  rw [← massErr_sum f X (pt_mono z hD) h, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have : l < m := (Finset.mem_Ico.mp hl).2.trans_le hj
  simp [vecExt, this, famVec, pt_succ]

/-- The variance part of the cost in terms of the normalized counts. -/
theorem famVec_sq (f : ℝ → ℝ) (X : Fin n → ℝ) (hn : 0 < n) (z : ℝ) {D : ℝ} (hD : 0 < D) {i j : ℕ}
    (h : i < j) (hj : j ≤ m) :
    (∑ l ∈ Finset.Ico i j, vecExt (famVec f (fun l : Fin m => pt z D l) D X) l)^2 / ((j:ℝ) - i) =
      n * (massErr f X (pt z D i) (pt z D j) ^ 2 / (pt z D j - pt z D i)) := by
  have h1 : (0:ℝ) < (j:ℝ) - i := sub_pos.2 (Nat.cast_lt.2 h)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [vecExt_sum f X z hD.le h hj, pt_sub, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  field_simp

/-- The cost minus the limiting functional of the counts does not depend on the sample. -/
theorem cellCost_eq (hf : Continuous f) (X : Fin n → ℝ) (hn : 0 < n) (z : ℝ) {D : ℝ} (hD : 0 < D)
    (a δ : ℝ) {i j : ℕ} (h : i < j) (hj : j ≤ m) :
    cellCost f X z D i j - vecCost a δ (famVec f (fun l : Fin m => pt z D l) D X) i j =
      n * bias f (pt z D i) (pt z D j) - a^2 * (((j:ℝ) - i) * δ)^3 / 12 := by
  rw [cellCost, binLossOf_bias hf X (pt_strict z hD h), vecCost, famVec_sq f X hn z hD h hj]
  ring

theorem cellCost_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) (z : ℝ) {D : ℝ} (hD : 0 ≤ D) {i j : ℕ}
    (h : i ≤ j) : 0 ≤ cellCost f X z D i j :=
  mul_nonneg (Nat.cast_nonneg n) (SharpRisk.binLossOf_nonneg (pt_mono z hD h))

theorem cellCost_measurable (hf : Continuous f) (n : ℕ) (z : ℝ) {D : ℝ} (hD : 0 < D) {i j : ℕ}
    (h : i < j) : Measurable fun X : Fin n → ℝ => cellCost f X z D i j := by
  simp only [cellCost, binLossOf_bias hf _ (pt_strict z hD h)]
  exact ((((measurable_massErr_left f n _ _).pow_const 2).div_const _).const_add _).const_mul _

theorem cellOpt_measurable (hf : Continuous f) (n : ℕ) (z : ℝ) {D : ℝ} (hD : 0 < D) (m : ℕ) :
    Measurable fun X : Fin n → ℝ => opt (cellCost f X z D) m :=
  measurable_opt_of fun _ _ h _ => cellCost_measurable hf n z hD h

theorem cellOpt_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) (z : ℝ) {D : ℝ} (hD : 0 ≤ D) (m : ℕ) :
    0 ≤ opt (cellCost f X z D) m := opt_nonneg (fun _ _ h => cellCost_nonneg f X z hD h.le) m

/-- One bin on the block. -/
theorem cellOpt_le (f : ℝ → ℝ) (X : Fin n → ℝ) (z D : ℝ) (hm : 0 < m) :
    opt (cellCost f X z D) m ≤ n * binLossOf f X z (pt z D m) := by
  have h := opt_le_one (cellCost f X z D) hm
  rwa [cellCost, pt_zero] at h

theorem cellOpt_integrable (hD : Dens f g) (hn : 0 < n) {z D : ℝ} (hD0 : 0 < D) (hz : 0 ≤ z)
    (hm : 0 < m) (h1 : pt z D m ≤ 1) :
    Integrable (fun X => opt (cellCost f X z D) m) (iidLaw (densLaw f) n) := by
  have hlt : z < pt z D m := by simpa only [pt_zero] using pt_strict z hD0 hm
  refine ((integrable_binLossOf hD hn hz hlt h1).const_mul (n:ℝ)).mono'
    (cellOpt_measurable hD.cont n z hD0 m).aestronglyMeasurable (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (cellOpt_nonneg f X z hD0.le m)]
  exact cellOpt_le f X z D hm

end OracleCount.GridGeneral
