module
public import HaarRisk.HighLower
public import HaarRisk.RoundRisk
public import HaarRisk.SparseCode
import Mathlib.Tactic

/-! Sparse descriptions attain the bin-budget bound up to a smaller-order error.
The envelope is measurable even though we choose a comparator for each sample. -/
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot Information SharpRisk AlmostSure Budget GridGeneral
variable {f : ℝ → ℝ}

private def inflate (a b t x : ℝ) := (1+b*t)*((1+a*t)*(x+t)+a*t)+b*t

private theorem sparse_bound (hf : H1Density f) {n : ℕ} (hn : 0 < n)
    {a b l : ℝ} (ha : 0 < a) (hb : 0 < b) (hl : 1 ≤ l) (hlog : 1 ≤ Real.log l)
    (hm : 1 ≤ widthScale n)
    (hc : ∀ B : Bins, FreePartition B → ∃ Q : Bins, FreePartition Q ∧ Q.card ≤ B.card ∧
      (∀ e ∈ Q, 1/l^6 ≤ widthScale n*(e.2-e.1)) ∧ ∀ X : Fin n → ℝ,
      widthScale n^2*lossOf f X Q ≤ (1+a*(1/l^6))*(widthScale n^2*lossOf f X B) + a*(1/l^6))
    (hr : let G := ⌈widthScale n*l^40⌉₊
          let grid := (Finset.range (G+1)).image (fun i : ℕ => (i:ℝ)/G)
          ∃ Y : (Fin n → ℝ) → ℝ, Integrable Y (sampleLaw f n) ∧
            (∫ X, Y X ∂sampleLaw f n) ≤ b/l^6 ∧
            ∀ B : Bins, FreePartition B → (B.card:ℝ) ≤ l*widthScale n →
            (∀ e∈B, 1/l^6 ≤ widthScale n*(e.2-e.1)) →
            ∃ Q : Bins, FreePartition Q ∧ Q.card ≤ B.card ∧
            (∀ e∈Q, e.1 ∈ grid ∧ e.2 ∈ grid) ∧ ∀ X,
              widthScale n^2*lossOf f X Q ≤ (1+b/l^6)*(widthScale n^2*lossOf f X B)+Y X) :
    menuBound f n (widthScale n*(44*l*Real.log l))
      (inflate a b (1/l^6) (widthScale n^2 *
        ∫ X, budgetLoss f X ⌊l*widthScale n⌋₊ ∂sampleLaw f n)) := by
  have := sampleLaw_prob hf n
  let m := widthScale n
  let G := ⌈m*l^40⌉₊
  let K := ⌊l*m⌋₊
  let t := 1/l^6
  have hl0 : 0 < l := by linarith
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have ht0 : 0 < t := by unfold t; positivity
  have hk : 1 ≤ l*m := one_le_mul_of_one_le_of_one_le hl hm
  have hK : 0 < K := Nat.floor_pos.mpr hk
  have := budget_nonempty hK
  obtain ⟨Y,hY,hEY,hr⟩ := hr
  obtain ⟨D,_,hD⟩ := budgetLoss_bdd hf
  have hi : Integrable (fun X : Fin n → ℝ => budgetLoss f X K) (sampleLaw f n) := by
    refine Integrable.of_bound (measurable_budgetLoss hf hn K).aestronglyMeasurable D
      (ae_of_all _ fun X => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (budgetLoss_nonneg _ _ _)]
    exact hD n hn X K
  let V := fun X : Fin n → ℝ => (1+b/l^6)*((1+a*t)*(m^2*budgetLoss f X K+t)+a*t)
  have hv := ((((hi.const_mul (m^2)).add (integrable_const t)).const_mul (1+a*t)).add
    (integrable_const (a*t))).const_mul (1+b/l^6)
  refine ⟨sparseGrid G (l*m),fun B hB => (mem_gridPartitions.mp (Finset.mem_filter.mp hB).1).free,
    sparse_log hm hl hlog,fun X => V X + Y X,hv.add hY,?_,?_⟩
  · intro X
    obtain ⟨⟨B,hB,hBK⟩,h₁⟩ := exists_lt_of_ciInf_lt
      (show budgetLoss f X K < budgetLoss f X K + t/m^2 from lt_add_of_pos_right _ (by positivity))
    change histLoss f X B < _ at h₁
    rw [high_hist_eq hf hB] at h₁
    obtain ⟨P,hP,hPB,hW,h₂⟩ := hc B hB
    have hPK : (P.card:ℝ) ≤ l*m :=
      (Nat.cast_le.mpr (hPB.trans hBK)).trans (Nat.floor_le (by positivity))
    obtain ⟨Q,hQ,hQP,hgrid,h₃⟩ := hr P hP hPK hW
    refine ⟨Q,Finset.mem_filter.mpr ⟨mem_gridPartitions.mpr
      ⟨hQ.proper,?_,hQ.sep,hQ.covers⟩,(Nat.cast_le.mpr hQP).trans hPK⟩,?_⟩
    · have point (x : ℝ) (hx : x ∈ (Finset.range (G+1)).image (fun i : ℕ => (i:ℝ)/G)) :
          OnGrid G x := by
        obtain ⟨i,hi,hix⟩ := Finset.mem_image.mp hx
        exact ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),hix.symm⟩
      exact fun e he => ⟨point _ (hgrid e he).1,point _ (hgrid e he).2⟩
    · refine (h₃ X).trans ?_
      change _ ≤ (1+b/l^6)*((1+a*t)*(m^2*budgetLoss f X K+t)+a*t) + Y X
      apply add_le_add_left _ _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (h₂ X).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
      change m^2 * lossOf f X B ≤ m^2*budgetLoss f X K+t
      refine (mul_le_mul_of_nonneg_left h₁.le (sq_nonneg m)).trans_eq ?_
      field_simp
  · unfold V
    erw [integral_add hv hY,integral_const_mul,integral_add
      (((hi.const_mul (m^2)).add (integrable_const t)).const_mul (1+a*t)) (integrable_const _),
      integral_const_mul,integral_add (hi.const_mul (m^2)) (integrable_const _),integral_const_mul]
    simp only [integral_const,probReal_univ,one_smul]
    unfold inflate
    rw [show b*(1/l^6) = b/l^6 by ring]
    exact add_le_add le_rfl hEY

private theorem inflate_bound (a b B K q : ℝ) (hq : 0 < q) :
    ∀ᶠ l : ℝ in atTop, inflate a b (1/l^6) (B+K*q/l^5) < B+(K+1)*q/l^5 := by
  let F := fun z : ℝ => K*q + z*(1+a+a*(B+K*q*z^5+z^6)+
    b*((1+a*z^6)*(B+K*q*z^5+z^6)+a*z^6)+b)
  have ht : Tendsto (fun l : ℝ => F l⁻¹) atTop (𝓝 (F 0)) :=
    (show Continuous F by unfold F; fun_prop).continuousAt.tendsto.comp
      tendsto_inv_atTop_zero
  filter_upwards [ht.eventually (gt_mem_nhds (show F 0 < (K+1)*q by simp [F]; linarith)),
    eventually_gt_atTop 0] with l h hl
  have he : inflate a b (1/l^6) (B+K*q/l^5) = B+F l⁻¹/l^5 := by
    unfold inflate F
    ring
  rw [he]
  exact add_lt_add_right (div_lt_div_of_pos_right h (by positivity)) _

/-- A menu using at most l m bins and 44 l log l nats per m.
The constant in the risk bound is independent of the density. -/
theorem sparse_budget_upper :
    ∃ K : ℝ, 0 < K ∧ ∀ f : ℝ → ℝ, H1Density f →
      (∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) → budgetQ f ≠ ⊤ →
      ∀ᶠ l : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
        menuBound f n (widthScale n*(44*l*Real.log l))
          (sharpC*J f + K*(budgetQ f).toReal^6/l^5) := by
  obtain ⟨_,K,_,hK⟩ := budget_order
  refine ⟨|K|+1,by positivity,fun f hf hne hQ => ?_⟩
  obtain ⟨a,ha,hc⟩ := coarsen hf
  obtain ⟨b,hb,hr⟩ := round_risk hf
  have hq := ENNReal.toReal_pos (budgetQ_ne_zero hf hne) hQ
  filter_upwards [hr,eventually_ge_atTop 2,Real.tendsto_log_atTop.eventually_ge_atTop 1,
    inflate_bound a b (sharpC*J f) |K| ((budgetQ f).toReal^6) (by positivity)]
    with l hr' hl hlog hlim
  have hl0 : 0 < l := by linarith
  have ht : 1/l^6 ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hl 6])
  have hg : budgetG f l ≤ sharpC*J f + |K| *(budgetQ f).toReal^6/l^5 := by
    have hg' : budgetG f l - sharpC*J f ≤ K*(budgetQ f).toReal^6/l^5 :=
      (hK f hf hne hQ).2 l hl0
    exact sub_le_iff_le_add'.mp (hg'.trans (by gcongr; exact le_abs_self _))
  have hlt : inflate a b (1/l^6) (budgetG f l) <
      sharpC*J f + (|K|+1)*(budgetQ f).toReal^6/l^5 := by
    apply lt_of_le_of_lt _ hlim
    unfold inflate
    gcongr
  have hmean : Tendsto (fun n : ℕ => widthScale n^2 *
      ∫ X, budgetLoss f X ⌊l*widthScale n⌋₊ ∂sampleLaw f n) atTop (𝓝 (budgetG f l)) := by
    have he (n : ℕ) : widthScale n^2 = (n:ℝ)^(2/3:ℝ) := by
      unfold widthScale
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      norm_num
    simp_rw [he]
    exact (budget_tendsto hf hl0).1
  have hcont : Continuous (inflate a b (1/l^6)) := by unfold inflate; fun_prop
  filter_upwards [hr',eventually_gt_atTop 0,scale_top.eventually_ge_atTop 1,
    (hcont.continuousAt.tendsto.comp hmean).eventually (gt_mem_nhds hlt)] with n hR hn hm hh
  exact menu_mono (sparse_bound hf hn ha hb (by linarith) hlog hm
    (hc n hn _ (by positivity) ht) hR) le_rfl hh.le

end OracleCount.HaarRisk
