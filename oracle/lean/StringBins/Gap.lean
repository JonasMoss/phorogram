module

public import BrownianRange.Charge
import Mathlib.Tactic

/-! # The gap in the zeros of the residual around a fixed point

Let (u,v) contain t in its closure and no zero of the residual R. We bound the mean of the largest
(v-u)³. On a grid of width δ around t this cube is at most a sum of indicators of the events that R
has no zero between t-iδ and t+jδ, with weights that are second differences of the cube. -/

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.StringBins
open BrownianRange Penalised.Local

variable {b δ s t T u v y : ℝ}

/-- R has no zero on the open interval (s,t). -/
def Free (R : ℝ → ℝ) (s t : ℝ) : Prop := ∀ y ∈ Ioo s t, R y ≠ 0

theorem free_closed (hb : 0 < b) (hs : 0 < s) (hst : s < t) (ht : t < T) :
    wiener {W : Path | ∀ y ∈ Icc s t, resid b T W y ≠ 0} ≤
      ENNReal.ofReal (2/π*arcsin (exp (-(2*b*(t-s))))) := by
  have hsub : {W : Path | ∀ y ∈ Icc s t, resid b T W y ≠ 0} ⊆
      {W : Path | ∀ u ∈ Icc s t, 0 < 1 * resid b T W u} ∪
      {W : Path | ∀ u ∈ Icc s t, 0 < (-1) * resid b T W u} := by
    intro W hne
    have hc := resid_cont W hb.ne' T
    by_cases h : ∀ u ∈ Icc s t, 0 < resid b T W u
    · left; intro u hu; rw [one_mul]; exact h u hu
    · right
      push Not at h
      obtain ⟨v, hv, hv0⟩ := h
      intro u hu
      by_contra h'
      have h2 : 0 ≤ resid b T W u := by linarith
      obtain ⟨x, hx, hx0⟩ := isPreconnected_Icc.intermediate_value hv hu hc.continuousOn ⟨hv0, h2⟩
      exact hne x hx hx0
  have hle {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) := one_sign (T := T) hb hσ hs hst ht
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add (hle (Or.inl rfl)) (hle (Or.inr rfl))).trans (le_of_eq ?_)))
  have : 0 ≤ arcsin (exp (-(2*b*(t-s)))) := arcsin_nonneg.2 (exp_pos _).le
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

theorem free_prob (hb : 0 < b) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    wiener {W : Path | Free (resid b T W) s t} ≤
      ENNReal.ofReal (2/π*arcsin (exp (-(2*b*(t-s))))) := by
  rcases hst.eq_or_lt with rfl | hlt
  · refine prob_le_one.trans (le_of_eq ?_)
    rw [sub_self, mul_zero, neg_zero, exp_zero, arcsin_one, div_mul_div_comm, mul_comm 2 π,
      div_self (by positivity), ENNReal.ofReal_one]
  have hlim : Tendsto (fun η => ENNReal.ofReal (2/π*arcsin (exp (-(2*b*(t-η-(s+η)))))))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (2/π*arcsin (exp (-(2*b*(t-s))))))) := by
    have hc : Continuous fun η : ℝ => ENNReal.ofReal (2/π*arcsin (exp (-(2*b*(t-η-(s+η)))))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < (t-s)/2 by linarith)] with η hη
  have hsub : {W : Path | Free (resid b T W) s t} ⊆
      {W : Path | ∀ y ∈ Icc (s+η) (t-η), resid b T W y ≠ 0} := fun W hW y hy =>
    hW y ⟨by linarith [hy.1, hη.1], by linarith [hy.2, hη.1]⟩
  exact (measure_mono hsub).trans (free_closed (T := T) hb (by linarith [hη.1])
    (by linarith [hη.2]) (by linarith [hη.1]))

/-! ### Weights -/

/-- Second differences of (i+j+2)³. -/
def wt : ℕ → ℕ → ℝ
  | 0, 0 => 8
  | i+1, 0 => 3*((i:ℝ)+1)^2 + 9*((i:ℝ)+1) + 7
  | 0, j+1 => 3*((j:ℝ)+1)^2 + 9*((j:ℝ)+1) + 7
  | i+1, j+1 => 6*(((i:ℝ)+1) + ((j:ℝ)+1) + 1)

theorem wt_nonneg (i j : ℕ) : 0 ≤ wt i j := by
  rcases i with _ | i <;> rcases j with _ | j <;> simp only [wt] <;> positivity

theorem wt_sum (i j : ℕ) :
    ∑ a ∈ Finset.range (i+1), ∑ c ∈ Finset.range (j+1), wt a c = ((i:ℝ)+j+2)^3 := by
  have h0 : ∑ c ∈ Finset.range (j+1), wt 0 c = ((j:ℝ)+2)^3 := by
    induction j with
    | zero => norm_num [wt]
    | succ j ih => rw [Finset.sum_range_succ, ih]; simp only [wt]; push_cast; ring
  have h1 (a : ℕ) : ∑ c ∈ Finset.range (j+1), wt (a+1) c =
      ((a:ℝ)+j+3)^3 - ((a:ℝ)+j+2)^3 := by
    clear h0
    induction j with
    | zero => simp only [zero_add, Finset.range_one, Finset.sum_singleton, wt]; push_cast; ring
    | succ j ih => rw [Finset.sum_range_succ, ih]; simp only [wt]; push_cast; ring
  induction i with
  | zero => simpa using h0
  | succ i ih => rw [Finset.sum_range_succ, ih, h1]; push_cast; ring

theorem geo_sq (hy : 0 < y) (M : ℕ) :
    ∑ m ∈ Finset.range M, ((m:ℝ)+1)^2*exp (-y)^(m+1) ≤ 2*(1+y)^2/y^3 := by
  have hr0 := exp_pos (-y)
  have hr1 : exp (-y) < 1 := exp_lt_one_iff.2 (by linarith)
  have hr2 : exp (-y) ≤ 1/(1+y) := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [add_one_le_exp y])
  have hn : ‖exp (-y)‖ < 1 := by rwa [Real.norm_of_nonneg hr0.le]
  have h1 := (summable_choose_mul_geometric_of_norm_lt_one 2 hn).sum_le_tsum (Finset.range M)
    fun _ _ => by positivity
  rw [tsum_choose_mul_geometric_of_norm_lt_one 2 hn] at h1
  have h2 : ∑ m ∈ Finset.range M, ((m:ℝ)+1)^2*exp (-y)^(m+1) ≤
      2*exp (-y) * ∑ m ∈ Finset.range M, ((m+2).choose 2:ℝ)*exp (-y)^m := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have : ((m+2).choose 2:ℝ) = ((m:ℝ)+2)*((m:ℝ)+1)/2 := by
      rw [Nat.cast_choose_two]; push_cast; ring
    rw [this, pow_succ (exp (-y))]
    have : 0 ≤ ((m:ℝ)+1)*(exp (-y)^m*exp (-y)) := by positivity
    linarith
  refine h2.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_)
  have h3 : y/(1+y) ≤ 1 - exp (-y) := by
    have : y/(1+y) = 1 - 1/(1+y) := by field_simp; ring
    linarith
  have h4 : 0 < y/(1+y) := by positivity
  calc 2*exp (-y)*(1/(1-exp (-y))^(2+1)) ≤ 2*(1/(1+y))*(1/(y/(1+y))^(2+1)) := by gcongr
    _ = _ := by rw [div_pow]; field_simp; ring

/-- The sum of the weights against a geometric sequence. -/
theorem wt_geo (hy : 0 < y) (M : ℕ) :
    ∑ i ∈ Finset.range (M+1), ∑ j ∈ Finset.range (M+1), wt i j * exp (-y)^(i+j) ≤
      8 + 12*(1+y)^2/y^3 + 24/y^2 + 14/y + 12/y^3 := by
  set r := exp (-y)
  set A := ∑ m ∈ Finset.range M, r^(m+1)
  set D := ∑ m ∈ Finset.range M, ((m:ℝ)+1)*r^(m+1)
  set C := ∑ m ∈ Finset.range M, ((m:ℝ)+1)^2*r^(m+1)
  have hA : A ≤ 1/y := geo_one hy M
  have hD : D ≤ 1/y^2 := geo_two hy M
  have hC : C ≤ 2*(1+y)^2/y^3 := geo_sq hy M
  have hr : 0 < r := exp_pos _
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => by positivity
  have h0 : ∑ j ∈ Finset.range M, wt 0 (j+1) * r^(j+1) = 3*C + 9*D + 7*A := by
    simp only [C, D, A, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [wt]; ring
  have h0' : ∑ j ∈ Finset.range M, wt (j+1) 0 * r^(j+1) = 3*C + 9*D + 7*A := by
    simp only [C, D, A, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [wt]; ring
  have h1 : ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, wt (i+1) (j+1) * r^(i+1+(j+1)) =
      6*(D*A + A*D + A*A) := by
    simp only [D, A, Finset.sum_mul_sum]
    simp only [← Finset.sum_add_distrib]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [wt]; ring
  have e : ∑ i ∈ Finset.range (M+1), ∑ j ∈ Finset.range (M+1), wt i j * r^(i+j) =
      8 + 2*(3*C + 9*D + 7*A) + 6*(D*A + A*D + A*A) := by
    rw [Finset.sum_range_succ']
    simp only [Finset.sum_range_succ', Finset.sum_add_distrib]
    simp only [add_zero, zero_add, h0, h0', h1, pow_zero, mul_one]
    simp only [wt]; ring
  rw [e]
  have h2 : D*A ≤ 1/y^2*(1/y) := mul_le_mul hD hA hA0 (by positivity)
  have h3 : A*A ≤ 1/y*(1/y) := mul_le_mul hA hA hA0 (by positivity)
  have e2 : 8 + 2*(3*(2*(1+y)^2/y^3) + 9*(1/y^2) + 7*(1/y)) + 6*(1/y^2*(1/y) + 1/y^2*(1/y) + 1/y*(1/y))
      = 8 + 12*(1+y)^2/y^3 + 24/y^2 + 14/y + 12/y^3 := by field_simp; ring
  rw [← e2, mul_comm A D]
  linarith

/-! ### The mean -/

/-- The bound for the mean cube, on a grid of width δ, with N terms of a series for the arcsine. -/
def gapSum (b δ : ℝ) (N : ℕ) (a : ℕ → ℝ) : ℝ :=
  2/π * ∑ k ∈ Finset.range N, a k * (8*δ^3 + 12*(1+2*b*(2*k+1)*δ)^2/(2*b*(2*k+1))^3 +
    24*δ/(2*b*(2*k+1))^2 + 14*δ^2/(2*b*(2*k+1)) + 12/(2*b*(2*k+1))^3)

theorem gap_mean (hb : 0 < b) (hδ : 0 < δ) (ht : 0 ≤ t) (htT : t ≤ T) {N : ℕ} {a : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k)
    (harc : ∀ x, 0 ≤ x → x ≤ 1 → arcsin x ≤ ∑ k ∈ Finset.range N, a k * x^(2*k+1)) :
    ∃ ψ : Path → ℝ, Integrable ψ wiener ∧ (∀ W, 0 ≤ ψ W) ∧ ∫ W, ψ W ∂wiener ≤ gapSum b δ N a ∧
      ∀ (W : Path) (u v : ℝ), 0 ≤ u → u ≤ t → t ≤ v → v ≤ T → Free (resid b T W) u v →
        (v-u)^3 ≤ ψ W := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_gt (T/δ)
  rw [div_lt_iff₀ hδ] at hM
  let E (i j : ℕ) : Set Path :=
    {W | i*δ ≤ t ∧ j*δ ≤ T-t ∧ Free (resid b T W) (t-i*δ) (t+j*δ)}
  let F (i j : ℕ) : Path → ℝ := (toMeasurable wiener (E i j)).indicator fun _ => wt i j
  have hF0 (i j : ℕ) (W : Path) : 0 ≤ F i j W := indicator_nonneg (fun _ _ => wt_nonneg i j) W
  have hFi (i j : ℕ) : Integrable (F i j) wiener :=
    (integrable_const _).indicator (measurableSet_toMeasurable _ _)
  have hP (i j : ℕ) : wiener.real (toMeasurable wiener (E i j)) ≤
      2/π * ∑ k ∈ Finset.range N, a k * exp (-(2*b*(2*k+1)*δ))^(i+j) := by
    have hsum : 0 ≤ 2/π * ∑ k ∈ Finset.range N, a k * exp (-(2*b*(2*k+1)*δ))^(i+j) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => mul_nonneg (ha k) (by positivity))
    rw [measureReal_def, measure_toMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal hsum ?_
    by_cases h : i*δ ≤ t ∧ j*δ ≤ T-t
    swap
    · rw [show E i j = ∅ from eq_empty_of_forall_notMem fun W hW => h ⟨hW.1, hW.2.1⟩]; simp
    have hi : 0 ≤ (i:ℝ)*δ := by positivity
    have hj : 0 ≤ (j:ℝ)*δ := by positivity
    have hsub : E i j ⊆ {W : Path | Free (resid b T W) (t-i*δ) (t+j*δ)} := fun W hW => hW.2.2
    refine (measure_mono hsub).trans ((free_prob (T := T) hb (s := t-i*δ)
      (t := t+j*δ) (by linarith [h.1]) (by linarith) (by linarith [h.2])).trans ?_)
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (harc _ (exp_pos _).le (exp_le_one_iff.2 ?_)).trans (le_of_eq ?_)
    · have : 0 ≤ 2*b*(t+j*δ-(t-i*δ)) := by
        have : 0 ≤ t+j*δ-(t-i*δ) := by linarith
        positivity
      linarith
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← exp_natCast_mul, ← exp_natCast_mul]; congr 2; push_cast; ring
  refine ⟨fun W => δ^3 * ∑ i ∈ Finset.range (M+1), ∑ j ∈ Finset.range (M+1), F i j W, ?_, ?_, ?_, ?_⟩
  · exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hFi i j).const_mul _
  · exact fun W => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hF0 i j W)
  · rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hFi i j]
    simp only [integral_finsetSum _ fun j _ => hFi _ j]
    have h1 (i j : ℕ) : ∫ W, F i j W ∂wiener ≤
        2/π * ∑ k ∈ Finset.range N, a k * (wt i j * exp (-(2*b*(2*k+1)*δ))^(i+j)) := by
      simp only [F]
      rw [integral_indicator (measurableSet_toMeasurable _ _), setIntegral_const, smul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (hP i j) (wt_nonneg i j)).trans (le_of_eq ?_)
      rw [mul_assoc, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun k _ => by ring
    calc _ ≤ δ^3 * ∑ i ∈ Finset.range (M+1), ∑ j ∈ Finset.range (M+1),
          2/π * ∑ k ∈ Finset.range N, a k * (wt i j * exp (-(2*b*(2*k+1)*δ))^(i+j)) := by
          gcongr with i _ j _; exact h1 i j
      _ = 2/π * ∑ k ∈ Finset.range N, a k * (δ^3 * ∑ i ∈ Finset.range (M+1),
          ∑ j ∈ Finset.range (M+1), wt i j * exp (-(2*b*(2*k+1)*δ))^(i+j)) := by
          have h2 (i : ℕ) : ∑ j ∈ Finset.range (M+1), 2/π * ∑ k ∈ Finset.range N,
              a k * (wt i j * exp (-(2*b*(2*k+1)*δ))^(i+j)) = 2/π * ∑ k ∈ Finset.range N,
              a k * ∑ j ∈ Finset.range (M+1), wt i j * exp (-(2*b*(2*k+1)*δ))^(i+j) := by
            rw [← Finset.mul_sum, Finset.sum_comm]; simp only [← Finset.mul_sum]
          simp only [h2]
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [← Finset.mul_sum]
          rw [mul_left_comm, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ _ := by
          unfold gapSum
          gcongr with k _
          · exact ha k
          have hc : 0 < 2*b*(2*k+1) := by positivity
          refine (mul_le_mul_of_nonneg_left (wt_geo (mul_pos hc hδ) M) (by positivity)).trans
            (le_of_eq ?_)
          field_simp
  · intro W u v hu hut htv hvT hfree
    set i := ⌊(t-u)/δ⌋₊
    set j := ⌊(v-t)/δ⌋₊
    have i1 := Nat.floor_le (div_nonneg (sub_nonneg.2 hut) hδ.le)
    have j1 := Nat.floor_le (div_nonneg (sub_nonneg.2 htv) hδ.le)
    have i2 := Nat.lt_floor_add_one ((t-u)/δ)
    have j2 := Nat.lt_floor_add_one ((v-t)/δ)
    rw [le_div_iff₀ hδ] at i1 j1
    rw [div_lt_iff₀ hδ] at i2 j2
    have hiM : i ≤ M := by
      have : (i:ℝ)*δ < M*δ := by linarith
      exact_mod_cast (lt_of_mul_lt_mul_right this hδ.le).le
    have hjM : j ≤ M := by
      have : (j:ℝ)*δ < M*δ := by linarith
      exact_mod_cast (lt_of_mul_lt_mul_right this hδ.le).le
    have hmem {a c : ℕ} (h1 : a ≤ i) (h2 : c ≤ j) : W ∈ E a c := by
      have h1' : (a:ℝ)*δ ≤ i*δ := by gcongr
      have h2' : (c:ℝ)*δ ≤ j*δ := by gcongr
      exact ⟨by linarith, by linarith, fun y hy => hfree y ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    calc (v-u)^3 ≤ (δ*((i:ℝ)+j+2))^3 := by
          gcongr
          · linarith
          · linarith
      _ = δ^3 * ∑ a ∈ Finset.range (i+1), ∑ c ∈ Finset.range (j+1), wt a c := by
          rw [wt_sum, mul_pow]
      _ = δ^3 * ∑ a ∈ Finset.range (i+1), ∑ c ∈ Finset.range (j+1), F a c W := by
          congr 1
          refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc => ?_
          rw [Finset.mem_range] at ha hc
          have hW := subset_toMeasurable wiener _
            (hmem (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hc))
          simp only [F]
          rw [indicator_of_mem hW]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (a := δ^3) ?_ (pow_nonneg hδ.le 3)
          calc _ ≤ ∑ a ∈ Finset.range (i+1), ∑ c ∈ Finset.range (M+1), F a c W :=
                Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.range_mono (by omega)) fun c _ _ => hF0 a c W
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                  fun a _ _ => Finset.sum_nonneg fun c _ => hF0 a c W

end OracleCount.StringBins
