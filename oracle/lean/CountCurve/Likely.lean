import CountCurve.Riemann
import CountCurve.Sweep
import Penalised.SumConcentration

/-! # The sums over the blocks are close to the limiting curve, with high probability -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace OracleCount.CountCurve
open Penalised Penalised.Local GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {c p q : ℝ} {w : ℕ → ℝ} {J : ℕ}

theorem node_ok {w : ℝ} (hw : 0 < w) (hJ : 0 < J) (h : w*J ≤ 1) :
    (∀ i : Fin (blocks w J), 0 ≤ node w J i) ∧ (∀ i : Fin (blocks w J), node w J i + w*J ≤ 1) ∧
    (∀ i j : Fin (blocks w J), i < j → node w J i + w*J ≤ node w J j) ∧
    w*(blocks w J*J) ≤ 1 := by
  have hd : 0 < w*J := by positivity
  obtain ⟨h1, -⟩ := strip_len hw hJ h
  refine ⟨fun i => by unfold node; positivity, fun i => ?_, fun i j hij => ?_, ?_⟩
  · rw [← node_succ]
    have := node_le (J := J) hw (Nat.succ_le_of_lt i.2)
    linarith
  · rw [← node_succ]; exact node_le hw (Nat.succ_le_of_lt hij)
  · unfold node at h1; linarith

private theorem value_window {Ω : Type} {J : ℕ} (P : Ω → Path) (θ p q : ℝ) :
    Measurable[MeasurableSpace.comap (fun ω (t : Icc (0:ℝ) J) => P ω t.val) inferInstance]
      (fun ω => value θ p q J (P ω)) := by
  let R := fun ω (t : Icc (0:ℝ) J) => P ω t.val
  let m := MeasurableSpace.comap R inferInstance
  have hm : Measurable[m] R := measurable_iff_comap_le.mpr le_rfl
  let c := fun t : ℝ => max 0 (min t (J:ℝ))
  have hc (t : ℝ) : c t ∈ Icc (0:ℝ) J :=
    ⟨le_max_left _ _,max_le (by positivity) (min_le_right _ _)⟩
  let Q : Ω → Path := fun ω => ⟨fun t => P ω (c t), by unfold c; fun_prop⟩
  have hQ : Measurable[m] Q := ContinuousMap.measurable_iff_eval.mpr fun t =>
    (measurable_pi_apply (⟨c t,hc t⟩ : Icc (0:ℝ) J)).comp hm
  have he : (fun ω => value θ p q J (P ω)) = value θ p q J ∘ Q := by
    funext ω
    apply value_eqOn
    intro t ht
    simp [Q,c,min_eq_left ht.2,max_eq_right ht.1]
  rw [he]
  exact (value_measurable θ p q J).comp hQ

/-- Mean square error of a weighted sum of least costs, with a price for each block. -/
theorem sum_error_sq (J : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {k : ℕ} {P : Fin k → Ω → Path}, (∀ i, HasLaw (P i) wiener μ) →
    iIndepFun (fun i ω (t : Icc (0:ℝ) J) => P i ω t.val) μ →
    ∀ (F θ p : Fin k → ℝ) (w q : ℝ), |q| ≤ 1/2 →
    Integrable (fun ω => (w * ∑ i, F i * value (θ i) (p i) q J (P i ω) -
      w * ∑ i, F i * mean (θ i) (p i) q J)^2) μ ∧
    ∫ ω, (w * ∑ i, F i * value (θ i) (p i) q J (P i ω) -
      w * ∑ i, F i * mean (θ i) (p i) q J)^2 ∂μ ≤ w^2*K*(∑ i, F i ^2 * (1+θ i ^2)) := by
  obtain ⟨K,hK,hv⟩ := value_var J
  refine ⟨K,hK,?_⟩
  intro Ω m μ _ k P hl hi F θ p w q hq
  let X := fun i ω => value (θ i) (p i) q J (P i ω)
  let Y := fun i ω => F i * X i ω
  have hid : HasLaw id wiener wiener := ⟨aemeasurable_id,Measure.map_id⟩
  have he (i) : IdentDistrib (X i) (value (θ i) (p i) q J) μ wiener :=
    ((hl i).identDistrib hid).comp (value_measurable _ _ _ _)
  have hx (i) : MemLp (X i) 2 μ := (he i).memLp_iff.mpr (hv (θ i) (p i) q hq).1
  have hy (i) : MemLp (Y i) 2 μ := (hx i).const_mul (F i)
  have hXi : iIndepFun X μ := by
    refine (iIndepFun_iff _ _ _).mpr ?_
    intro s A hA
    apply (iIndepFun_iff _ _ _).mp hi s
    intro i hi'
    exact (measurable_iff_comap_le.mp (value_window (J := J) (P i) (θ i) (p i) q)) _ (hA i hi')
  have hind : iIndepFun Y μ := hXi.comp (fun i x => F i * x) (by intro i; fun_prop)
  have hS : MemLp (fun ω => w * ∑ i, Y i ω) 2 μ :=
    (memLp_finsetSum Finset.univ (fun i _ => hy i)).const_mul w
  have hm : (∫ ω, w * ∑ i, Y i ω ∂μ) = w * ∑ i, F i * mean (θ i) (p i) q J := by
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hy i).integrable (by norm_num))]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (∫ ω, F i * X i ω ∂μ) = _
    rw [integral_const_mul,(he i).integral_eq]
    rfl
  refine ⟨(hS.sub (memLp_const _)).integrable_sq, ?_⟩
  change ∫ ω, (w * ∑ i, Y i ω - _)^2 ∂μ ≤ _
  rw [← hm, ← variance_eq_integral hS.aemeasurable]
  have e : (fun ω => w * ∑ i, Y i ω) = fun ω => w * (∑ i, Y i) ω := by
    ext ω; rw [Finset.sum_apply]
  rw [e, variance_const_mul, IndepFun.variance_sum (fun i _ => hy i)
    (fun _ _ _ _ h => hind.indepFun h), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg w)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change Var[fun ω => F i * X i ω; μ] ≤ _
  rw [variance_const_mul, (he i).variance_eq, mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (hv (θ i) (p i) q hq).2 (sq_nonneg _)

/-- The sum over the blocks of the least costs at price p. -/
def blockValue {k : ℕ} {Ω : Type} (f : ℝ → ℝ) (n : ℕ) (x : Fin k → ℝ) (w p q : ℝ) (J : ℕ)
    (P : Fin k → Ω → Path) (ω : Ω) : ℝ :=
  w * ∑ i, f (x i) * value (blockSlope f n (x i) w J) (p / f (x i)) q J (P i ω)

theorem value_likely (h : FactorFour.Density f) (hc : 0 < c) (hq : |q| ≤ 1/2) (hJ : 0 < J)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) (p : ℝ) {ε η : ℝ} (hε : 0 < ε)
    (hη : 0 < η) : ∀ᶠ n in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {P : Fin (blocks (w n) J) → Ω → Path},
      (∀ i, HasLaw (P i) wiener μ) →
      iIndepFun (fun i ω (t : Icc (0:ℝ) J) => P i ω t.val) μ →
      μ.real {ω | ε < |blockValue f n (fun i => node (w n) J i) (w n) p q J P ω -
        curveAt (sl f c) (ext f) p q J|} ≤ η := by
  obtain ⟨A, hA, hvar⟩ := sum_error_sq J
  obtain ⟨B, hB, hs⟩ := slope_sum_bound h.h1 hc hJ hw
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  let r := min (1/(J:ℝ)) (η*(ε/2)^2/(A*B))
  have hr0 : 0 < r := by positivity
  filter_upwards [hs, width_window hc hr0 hw, riemann h hc hq hJ hw p (half_pos hε)]
    with n hn hn' hr
  intro Ω _ μ _ P hP hi
  obtain ⟨-, hpos, hsm, -⟩ := hn'
  obtain ⟨h2, h3⟩ := le_min_iff.mp hsm
  rw [le_div_iff₀ hJ'] at h2
  obtain ⟨n1, n2, n3, -⟩ := node_ok hpos hJ h2
  obtain ⟨i1, i2⟩ := hvar hP hi (fun i => f (node (w n) J i))
    (fun i => blockSlope f n (node (w n) J i) (w n) J) (fun i => p/f (node (w n) J i)) (w n) q hq
  have h4 := hn _ (fun i : Fin (blocks (w n) J) => node (w n) J i) n1 n2 n3
  have hm := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) i1 ((ε/2)^2)).trans i2
  refine le_of_mul_le_mul_left (a := (ε/2)^2) ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)).trans (hm.trans ?_)
  · intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    rw [← sq_abs (_ - _)]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    unfold blockValue at hω
    unfold blockSum at hr
    have := abs_sub_le (w n * ∑ i : Fin (blocks (w n) J), f (node (w n) J i) *
      value (blockSlope f n (node (w n) J i) (w n) J) (p / f (node (w n) J i)) q J (P i ω))
      (w n * ∑ i : Fin (blocks (w n) J), f (node (w n) J i) *
      mean (blockSlope f n (node (w n) J i) (w n) J) (p / f (node (w n) J i)) q J)
      (curveAt (sl f c) (ext f) p q J)
    linarith
  · rw [le_div_iff₀ (by positivity)] at h3
    calc _ = A * (w n * (∑ i : Fin (blocks (w n) J), f (node (w n) J i)^2 *
          (1+(blockSlope f n (node (w n) J i) (w n) J)^2))) * w n := by ring
      _ ≤ A * B * w n := by gcongr
      _ ≤ _ := by linarith

/-- Blocks of bins of length one. -/
theorem ones_likely (h : FactorFour.Density f) (hc : 0 < c)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) : ∃ C : ℝ, 0 < C ∧
    ∀ (J : ℕ), 0 < J → ∀ t : ℝ, 0 < t → ∀ᶠ n in atTop,
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {P : Fin (blocks (w n) J) → Ω → Path}, (∀ i, HasLaw (P i) wiener μ) →
      μ.real {ω | t < |spend (fun i : Fin (blocks (w n) J) =>
          blockSlope f n (node (w n) J i) (w n) J) (fun i => f (node (w n) J i))
          (fun i => P i ω) (w n) (fun _ => ones J) - flat (sl f c) (ext f) 0|} ≤ C/(√J*t) := by
  obtain ⟨m, M, Θ, hm, hM, hΘ, hbd⟩ := slopes_bounded h hc hw
  obtain ⟨K, hK, hg⟩ := grid_mean_all
  let D := M*√(K*(1+Θ^2))
  have hD : 0 < D := by positivity
  refine ⟨2*D, by positivity, fun J hJ t ht => ?_⟩
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have h0 : |(0:ℝ)| ≤ 1/2 := by norm_num
  have hG : Continuous fun x : ℝ × ℝ => unit x.1 0 := by
    have h1 : Continuous fun x : ℝ × ℝ => ((x.1, 0) : ℝ × ℝ) := by fun_prop
    have h2 := (mean_cont h0 1).comp h1
    simp only [Function.comp_def] at h2
    exact h2
  filter_upwards [hbd, width_window hc (show 0 < 1/(J:ℝ) by positivity) hw,
    riemann_sum h hc hJ hw hG 0 (half_pos ht)] with n hn hn' hr
  intro Ω _ μ _ P hP
  obtain ⟨-, hpos, h2, -⟩ := hn'
  rw [le_div_iff₀ hJ'] at h2
  obtain ⟨n1, n2, n3, n4⟩ := node_ok hpos hJ h2
  let F := fun i : Fin (blocks (w n) J) => f (node (w n) J i)
  let θ := fun i : Fin (blocks (w n) J) => blockSlope f n (node (w n) J i) (w n) J
  let S := fun (i : Fin (blocks (w n) J)) (W : Path) => |total (cost W (θ i) 0 0) (ones J) - J*unit (θ i) 0|
  have hS : ∀ i, Integrable (S i) wiener ∧ ∫ W, S i W ∂wiener ≤ √(K*(1+Θ^2))*√J := fun i => by
    have := hg (θ i) 0 h0 J 0 le_rfl
    simp only [add_zero] at this
    simp only [S, ones_total]
    refine ⟨this.1, this.2.trans ?_⟩
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h5 : θ i^2 ≤ Θ^2 := by
      rw [← sq_abs (θ i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hn J _ hJ (n1 i) (n2 i)).2.2 2
    gcongr
  have hSi : ∀ i, Integrable (fun ω => S i (P i ω)) μ ∧ ∫ ω, S i (P i ω) ∂μ ≤ √(K*(1+Θ^2))*√J := by
    intro i
    have e := (hP i).map_eq
    have i1 := (hS i).1
    rw [← e] at i1
    refine ⟨i1.comp_aemeasurable (hP i).aemeasurable, ?_⟩
    rw [← integral_map (hP i).aemeasurable i1.aestronglyMeasurable, e]
    exact (hS i).2
  let Y := fun ω => w n * ∑ i, F i * S i (P i ω)
  have hYi : Integrable Y μ :=
    (integrable_finsetSum _ fun i _ => (hSi i).1.const_mul (F i)).const_mul _
  have hF0 : ∀ i, 0 ≤ F i := fun i => hm.le.trans (hn J _ hJ (n1 i) (n2 i)).1
  have hY0 : ∀ ω, 0 ≤ Y ω := fun ω => mul_nonneg hpos.le
    (Finset.sum_nonneg fun i _ => mul_nonneg (hF0 i) (abs_nonneg _))
  have hYe : ∫ ω, Y ω ∂μ ≤ D/√J := by
    simp only [Y]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hSi i).1.const_mul (F i)]
    simp only [integral_const_mul]
    have h6 : ∑ i, F i * ∫ ω, S i (P i ω) ∂μ ≤ (blocks (w n) J)*(D*√J) := by
      refine (Finset.sum_le_sum fun i _ => mul_le_mul (hn J _ hJ (n1 i) (n2 i)).2.1 (hSi i).2
        (integral_nonneg fun _ => abs_nonneg _) hM.le).trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, D]; ring
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ w n * ((blocks (w n) J)*(D*√J)) * √J := by gcongr
      _ = w n*(blocks (w n) J*(√J*√J))*D := by ring
      _ = w n*(blocks (w n) J*J)*D := by rw [Real.mul_self_sqrt hJ'.le]
      _ ≤ 1*D := by gcongr
      _ = D := one_mul D
  have hmk := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hY0) hYi (t/2)).trans hYe
  have hsub : μ.real {ω | t < |spend θ F (fun i => P i ω) (w n) (fun _ => ones J) -
      flat (sl f c) (ext f) 0|} ≤ μ.real {ω | t/2 ≤ Y ω} := by
    refine measureReal_mono ?_
    intro ω hω
    simp only [mem_ofPred_eq] at hω ⊢
    have h7 : |spend θ F (fun i => P i ω) (w n) (fun _ => ones J) -
        w n * ∑ i, F i * (J * unit (θ i) 0)| ≤ Y ω := by
      simp only [spend, Y]
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos hpos]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => ?_)) hpos.le
      rw [← mul_sub, abs_mul, abs_of_nonneg (hF0 i)]
    have h8 := abs_sub_le (spend θ F (fun i => P i ω) (w n) (fun _ => ones J))
      (w n * ∑ i, F i * (J * unit (θ i) 0)) (flat (sl f c) (ext f) 0)
    change |w n * ∑ i, F i * (J * unit (θ i) 0) - flat (sl f c) (ext f) 0| ≤ t/2 at hr
    linarith
  refine hsub.trans ?_
  rw [le_div_iff₀ (by positivity)] at hmk ⊢
  linarith

end OracleCount.CountCurve
