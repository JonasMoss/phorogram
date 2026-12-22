module

public import Count.Process

open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N K L : Ω → ℕ} {C : ℝ}


/-! Conditioning on a total count costs at most the largest atom of the
complement count, before division by the probability of the conditioning event. -/

private lemma sum_by_count {W : ℕ → Ω → ℝ} (hk : Measurable K)
    (hw : ∀ j, Integrable (W j) P) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), ∫ w in {w | K w = j}, W j w ∂P) =
      ∫ w, if K w ≤ n then W (K w) w else 0 ∂P := by
  have hm (j : ℕ) : MeasurableSet {w | K w = j} := measurableSet_eq_fun hk measurable_const
  simp_rw [← integral_indicator (hm _)]
  rw [← integral_finsetSum _ (fun j _ => (hw j).indicator (hm j))]
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  have e (j : ℕ) : {w | K w = j}.indicator (W j) w = if K w = j then W j w else 0 := by
    by_cases h : K w = j <;> simp [h]
  simp only [e, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

private lemma local_transfer_aux {X : Ω → ℝ}
    (hm : Measurable N) (hk : Measurable K) (hl : Measurable L)
    (hs : ∀ᵐ w ∂P, N w = K w + L w)
    (hiX : Integrable X P) (hx0 : ∀ w, 0 ≤ X w)
    (hb : ∀ k, P.real {w | L w = k} ≤ C)
    (hi : ∀ j k, (∫ w in {w | K w = j} ∩ {w | L w = k}, X w ∂P) =
      (∫ w in {w | K w = j}, X w ∂P) * P.real {w | L w = k}) (n : ℕ) :
    (∫ w in {w | N w = n}, X w ∂P) ≤ C * ∫ w, X w ∂P := by
  let W (j : ℕ) := {w | L w = n-j}.indicator X
  have hL (j : ℕ) : MeasurableSet {w | L w = n-j} := measurableSet_eq_fun hl measurable_const
  have hW (j : ℕ) : Integrable (W j) P := hiX.indicator (hL j)
  calc
    _ = ∑ j ∈ Finset.range (n+1), ∫ w in {w | K w = j}, W j w ∂P := by
      rw [sum_by_count hk hW, ← integral_indicator (measurableSet_eq_fun hm measurable_const)]
      apply integral_congr_ae
      filter_upwards [hs] with w h
      simp only [W, Set.indicator, mem_ofPred_eq]
      split_ifs <;> first | rfl | omega
    _ ≤ ∑ j ∈ Finset.range (n+1), C * ∫ w in {w | K w = j}, X w ∂P := by
      refine Finset.sum_le_sum fun j _ => ?_
      unfold W
      rw [setIntegral_indicator (hL j), hi, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hb _) (integral_nonneg hx0)
    _ ≤ _ := by
      rw [← Finset.mul_sum, sum_by_count (W := fun _ => X) hk (fun _ => hiX)]
      apply mul_le_mul_of_nonneg_left _ (measureReal_nonneg.trans (hb 0))
      have hM : MeasurableSet {w | K w ≤ n} := hk (t := Set.Iic n) (Set.to_countable _).measurableSet
      have hle : {w | K w ≤ n}.indicator X ≤ X := by
        intro w
        simp only [Set.indicator, mem_ofPred_eq]
        split <;> [exact le_rfl; exact hx0 w]
      have e : (fun w => if K w ≤ n then X w else 0) = {w | K w ≤ n}.indicator X := by
        funext w
        by_cases h : K w ≤ n <;> simp [h]
      rw [e]
      exact integral_mono (hiX.indicator hM) hiX hle

/-- Transfer a local event to the event that the total equals n. Only
factorization on the joint count atoms is required. -/
theorem local_transfer [IsProbabilityMeasure P] {E : Set Ω}
    (hm : Measurable N) (hk : Measurable K) (hl : Measurable L)
    (hs : ∀ᵐ w ∂P, N w = K w + L w)
    (he : MeasurableSet E)
    (hb : ∀ k, P.real {w | L w = k} ≤ C)
    (hi : ∀ j k, P.real ((E ∩ {w | K w = j}) ∩ {w | L w = k}) =
      P.real (E ∩ {w | K w = j}) * P.real {w | L w = k}) (n : ℕ) :
    P.real (E ∩ {w | N w = n}) ≤ C * P.real E := by
  have h (s : Set Ω) : (∫ w in s, E.indicator (fun _ => (1 : ℝ)) w ∂P) =
      P.real (E ∩ s) := by
    rw [setIntegral_indicator he, inter_comm, setIntegral_const]
    simp
  have h0 : ∀ w, 0 ≤ E.indicator (fun _ => (1 : ℝ)) w := by
    intro w
    simp only [Set.indicator]
    split <;> simp
  have ha := local_transfer_aux hm hk hl hs ((integrable_const (1:ℝ)).indicator he) h0 hb
    (fun j k => by rw [h, h, ← inter_assoc, hi]) n
  rwa [h, integral_indicator_const _ he, smul_eq_mul, mul_one] at ha

/-- Transfer the expectation of a nonnegative integrable statistic when the
statistic and its window count are jointly independent of the complement. -/
theorem local_integral_transfer {X : Ω → ℝ}
    (hm : Measurable N) (hk : Measurable K) (hl : Measurable L)
    (hs : ∀ᵐ w ∂P, N w = K w + L w)
    (hx : Measurable X) (hiX : Integrable X P) (hx0 : ∀ w, 0 ≤ X w)
    (hb : ∀ k, P.real {w | L w = k} ≤ C)
    (hi : IndepFun (fun w => (X w, K w)) L P) (n : ℕ) :
    (∫ w in {w | N w = n}, X w ∂P) ≤ C * ∫ w, X w ∂P := by
  refine local_transfer_aux hm hk hl hs hiX hx0 hb (fun j k => ?_) n
  have hj : MeasurableSet {w | K w = j} := measurableSet_eq_fun hk measurable_const
  have hk' : MeasurableSet {w | L w = k} := measurableSet_eq_fun hl measurable_const
  let T := {w | K w = j}.indicator X
  let U := {w | L w = k}.indicator (fun _ => (1:ℝ))
  have hT : Measurable T := hx.indicator hj
  have hU : Measurable U := measurable_const.indicator hk'
  have hTU : IndepFun T U P := by
    let g := {v : ℝ × ℕ | v.2 = j}.indicator (fun v => v.1)
    let f := {l : ℕ | l = k}.indicator (fun _ => (1:ℝ))
    have hg : Measurable g :=
      measurable_fst.indicator (measurableSet_eq_fun measurable_snd measurable_const)
    exact hi.comp hg (measurable_of_countable f)
  have he := hTU.integral_fun_mul_eq_mul_integral
    hT.aestronglyMeasurable hU.aestronglyMeasurable
  have eq : (fun w => T w * U w) = ({w | K w = j} ∩ {w | L w = k}).indicator X := by
    funext w
    simp only [T, U, Set.indicator, mem_inter_iff, mem_ofPred_eq]
    by_cases hp : K w = j <;> by_cases hq : L w = k <;> simp [hp, hq]
  rw [eq, integral_indicator (hj.inter hk')] at he
  unfold T U at he
  rwa [integral_indicator hj, integral_indicator_const _ hk', smul_eq_mul, mul_one] at he

end OracleCount
