module
public import RegularSecond.AIC.LogGlobal
public import RegularSecond.AIC.Payment

/-! # Uniform expected likelihood risk and optimism
See oracle/notes/regular-ranking.md sections 13.2 and 15.4. -/
open MeasureTheory Real Finset Filter
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n : ℕ} {c : ℝ}

theorem linear_mean (hf : UnitH1 f f') (hm : 0 < m) (hn : 0 < n) :
    (∫ X, linear f m X ∂sampleLaw f n) = base f m := by
  let a := fun j => log (m*pr f m j)
  have i (j) (_ : j ∈ range m) : Integrable (fun X => masses (data m X) j * a j)
      (sampleLaw f n) := statistic hf (fun u => u j * a j)
  have e (j) (hj : j ∈ range m) :
      (∫ X, masses (data m X) j * a j ∂sampleLaw f n) = pr f m j * a j := by
    have t (X : Fin n → ℝ) : masses (data m X) j = cells m X j / n := by
      simp [masses,data,cells,mem_range.mp hj]
    simp_rw [t]
    rw [integral_mul_const,integral_div,cells_mean hf hm]
    field_simp
  unfold linear base empirical
  rw [integral_neg,integral_finsetSum _ i,sum_congr rfl e]

/-- A single integrable error bound, valid even at a data-dependent menu count. -/
theorem envelope (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) :
    ∀ᶠ n : ℕ in atTop, ∃ D : (Fin n → ℝ) → ℝ, Integrable D (sampleLaw f n) ∧
      (∫ X, D X ∂sampleLaw f n) ≤ 10*(n:ℝ)^(-(7/8):ℝ) ∧
      ∀ᵐ X ∂sampleLaw f n, ∀ m ∈ menu n,
        |test f m X - base f m - quadratic f m X| ≤ D X ∧
        ∀ b : Bool, |linear f m X - train b m X - quadratic f m X| ≤ D X := by
  filter_upwards [all_close hf hc hb,rel_small,menu_pos,menu_le,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1/c)] with n h s a l hn z
  have C : 1/(n:ℝ) ≤ c := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hc).mp z
  have := hf.isProbability_sample n
  let E := {X : Fin n → ℝ | ∃ k ∈ menu n, ¬close f k X}
  obtain ⟨Y,i,p,e,t⟩ := cover_event (sampleLaw f n) E
    (by positivity : 0 ≤ 3*(n:ℝ)^3)
  let r := (n:ℝ)^(-(7/8):ℝ)
  have rp : 0 ≤ r := by unfold r; positivity
  refine ⟨fun X => 4*r + Y X,(integrable_const _).add i,?_,?_⟩
  · rw [integral_add (integrable_const _) i,integral_const,probReal_univ,one_smul,t]
    have a : (1:ℝ) ≤ n := by exact_mod_cast hn
    have b : 2/(n:ℝ)^18 * (3*(n:ℝ)^3) ≤ 6*r := by
      rw [show 2/(n:ℝ)^18 * (3*(n:ℝ)^3) = 6*((n:ℝ)^15)⁻¹ by field_simp; norm_num]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [← rpow_natCast,← rpow_neg (by positivity)]
      exact rpow_le_rpow_of_exponent_le a (by norm_num)
    change 4*r + _ ≤ 10*r
    unfold E
    linarith only [b,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 3*(n:ℝ)^3)]

  · filter_upwards [hf.ae_mem n] with X hx
    intro m hm
    by_cases w : close f m X
    · obtain ⟨u,v⟩ := local_scores hf hc hb (a m hm) hn s hx w
      change |test f m X - base f m - quadratic f m X| ≤ 2*r at u
      exact ⟨u.trans (by linarith [p X]),fun b => (v b).trans (le_add_of_nonneg_right (p X))⟩
    rw [e X ⟨m,hm,w⟩]
    obtain ⟨u,v⟩ := global_scores hf hb (a m hm) (l m hm) C hx
    exact ⟨u.trans (le_add_of_nonneg_left (by positivity)),fun b =>
      (v b).trans (le_add_of_nonneg_left (by positivity))⟩

theorem calibration (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) :
    ∀ᶠ n : ℕ in atTop, ∀ m ∈ menu n,
      |(∫ X, test f m X ∂sampleLaw f n) - base f m - (m-1:ℝ)/(2*n)| ≤
        10*(n:ℝ)^(-(7/8):ℝ) ∧
      ∀ b : Bool, |(∫ X, test f m X - train b m X ∂sampleLaw f n) - (m-1:ℝ)/n| ≤
        20*(n:ℝ)^(-(7/8):ℝ) := by
  filter_upwards [envelope hf hc hb,menu_pos,menu_le] with n h a l m hm
  obtain ⟨D,i,d,w⟩ := h
  have pay {R : (Fin n → ℝ) → ℝ} (hi : Integrable R (sampleLaw f n))
      (hr : ∀ᵐ X ∂sampleLaw f n, |R X| ≤ D X) :
      |∫ X, R X ∂sampleLaw f n| ≤ 10*(n:ℝ)^(-(7/8):ℝ) := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hi.norm i (hr.mono fun _ e => by simpa only [Real.norm_eq_abs] using e)).trans d)
  have M := a m hm
  have hn := M.trans_le (l m hm)
  have := hf.isProbability_sample n
  have hp (j) (hj : j ∈ range m) := lt_of_lt_of_le (by positivity : 0 < c/m)
    (pr_lower hf hb M hj)
  have Q := quadratic_mean hf M hn hp
  have iq : Integrable (quadratic f m) (sampleLaw f n) :=
    statistic hf (fun u => ∑ j ∈ range m, pearson (pr f m j) (u j))
  have it : Integrable (test f m) (sampleLaw f n) :=
    statistic hf (fun u => -empirical m (pr f m) (evaluated n m u))
  have ib : Integrable (fun _ : Fin n → ℝ => base f m) (sampleLaw f n) := integrable_const _
  have A := pay ((it.sub ib).sub iq) (w.mono fun _ g => (g m hm).1)
  simp only [Pi.sub_apply] at A
  erw [integral_sub (it.sub ib) iq,integral_sub it ib,integral_const,
    probReal_univ,one_smul,Q] at A
  refine ⟨A,fun b => ?_⟩
  have il : Integrable (linear f m) (sampleLaw f n) :=
    statistic hf (fun u => -empirical m u (pr f m))
  have ir : Integrable (train b m) (sampleLaw f n) :=
    statistic hf (fun u => -empirical m u (if b then evaluated n m u else u))
  have B := pay ((il.sub ir).sub iq) (w.mono fun _ g => (g m hm).2 b)
  simp only [Pi.sub_apply] at B
  erw [integral_sub (il.sub ir) iq,integral_sub il ir,linear_mean hf M hn,Q] at B
  rw [integral_sub it ir]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp A).1,(abs_le.mp A).2,
    (abs_le.mp B).1,(abs_le.mp B).2,
    show (m-1:ℝ)/n = 2*((m-1:ℝ)/(2*n)) by ring]

end OracleCount.RegularSecond.AIC.LogScore
