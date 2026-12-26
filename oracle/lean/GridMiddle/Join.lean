module

public import GridMiddle.Main
public import GridMiddle.Quadratic

/-! Explicit residual loss up to the quadratic grid. The probability
constant is uniform in the deterministic grid but may depend on δ. -/
open MeasureTheory Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridMiddle
open GridFine

/-- This measures the loss of the lower estimate, not a predicted
correction to the count law. -/
def penalty (n G : ℕ) : ℝ :=
  if Room n G then 1 else ((n:ℝ)^2/G)^(3/10:ℝ)

theorem penalty_bounds {n G : ℕ} (hn : 1 ≤ log n) (hg : 0 < G) (up : G ≤ n^2) :
    1 ≤ penalty n G ∧ penalty n G ≤ (log n)^(63/10:ℝ) := by
  have hG : (0:ℝ)<G := by positivity
  have hr : (1:ℝ) ≤ (n:ℝ)^2/G := (one_le_div hG).mpr (by exact_mod_cast up)
  unfold penalty
  split
  · exact ⟨le_rfl,one_le_rpow hn (by norm_num)⟩
  next h =>
    have h1 := lt_of_not_ge (fun h' => h ⟨up,h'⟩)
    have h2 : (n:ℝ)^2/G ≤ (log n)^21 := (div_le_iff₀ hG).mpr h1.le
    refine ⟨one_le_rpow hr (by norm_num),?_⟩
    calc _ ≤ ((log n)^21)^(3/10:ℝ) := by gcongr
         _ = _ := by rw [← rpow_natCast_mul (by positivity)]; norm_num

private theorem mult_bound {β D : ℝ} (hb : 0 < β) (hd : 0 < D) (hu : D ≤ 1) :
    (multiplicity β D:ℝ) ≤ (12*√3/β+3)*√(1/D) := by
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 12*√(3/D)/(2*β))
  have hs : √(3/D) = √3 * √(1/D) := by
    rw [← sqrt_mul (by norm_num),mul_one_div]
  have h1 := one_le_sqrt.mpr ((one_le_div hd).mpr hu)
  rw [hs] at h
  unfold multiplicity
  push_cast
  rw [hs,add_mul,div_mul_eq_mul_div]
  have he : 12*√3*√(1/D)/β = 2*(12*(√3*√(1/D))/(2*β)) := by ring
  linarith

private theorem ratio_identity {n G : ℕ} (hn : 0 < n) (hg : 0 < G)
    (out : ¬ Room n G) :
    gridOrder n G * √(1/((G:ℝ)/n^2)) = (n:ℝ)^(2/3:ℝ) * penalty n G := by
  unfold gridOrder penalty
  rw [ite_eq_right out]
  apply Real.log_injOn_pos (by exact Set.mem_Ioi.mpr (by positivity))
    (by exact Set.mem_Ioi.mpr (by positivity))
  simp (disch := positivity) only [log_mul,log_sqrt,log_div,log_one,log_pow,log_rpow,Nat.cast_ofNat]
  ring

theorem grid_min_lower_join {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, n^3 ≤ G^4 → G ≤ n^2 →
      (iidLaw linearLaw n).real {X | gridMinCount G X < c*gridOrder n G / penalty n G} ≤ δ := by
  obtain ⟨c,hc,h⟩ := grid_min_lower_log hδ
  obtain ⟨a,β,C,ha,hb,hC,hp⟩ := uniform_crossing_bound
  let M := 12*√3/β+3
  have hm : 0 < M := by unfold M; positivity
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/21)).bound
    (by positivity : 0 < 1/C^(1/21:ℝ))
  refine ⟨min c (a/M),by positivity,?_⟩
  filter_upwards [h,hp δ hδ,ht.eventually_ge_atTop 1,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually hs] with n low high hn hn0 hs' G lo up
  have hg : 0 < G := Nat.pos_of_ne_zero (by
    intro h
    rw [h] at lo
    exact (by positivity : 0 < n^3).not_ge (by simpa using lo))
  by_cases room : Room n G
  · refine le_trans (measureReal_mono ?_) (low G lo room)
    intro X hx
    simp only [Set.mem_ofPred_eq,penalty,ite_eq_left room,div_one] at hx
    exact hx.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) gridOrder_nonneg)
  have out := lt_of_not_ge (fun h' => room ⟨up,h'⟩)
  have hN : C*(log n)^21 ≤ n := by
    simp only [norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ log n),
      abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) _)] at hs'
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hs'
    have hu := pow_le_pow_left₀ (by positivity) hs' 21
    rw [mul_pow,← rpow_mul_natCast hC.le,← rpow_mul_natCast (by positivity)] at hu
    norm_num at hu
    rwa [mul_comm]
  let D := (G:ℝ)/n^2
  have hd : 0 < D := by unfold D; positivity
  have hu : D ≤ 1 := (div_le_one (by positivity : (0:ℝ)<(n:ℝ)^2)).mpr (by exact_mod_cast up)
  have eq : D*n^2 = (G:ℝ) := div_mul_cancel₀ _ (by positivity)
  have hsize : C ≤ D*n := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(log n)^21)
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<n)
    calc C*(log n)^21*n ≤ (n:ℝ)*n := by gcongr
         _ = (n:ℝ)^2 := by ring
         _ ≤ (log n)^21*G := out.le
         _ = _ := by rw [← eq]; ring
  obtain ⟨E,_,hprob,hev⟩ := high
  refine le_trans (measureReal_mono ?_) hprob
  intro X hx he
  obtain ⟨B,_,fit,_,heq,_⟩ := gridCounts_attained X hg
  have hocc := hev X he D hd hsize G eq.le B fit
  have hm' : (multiplicity β D:ℝ) ≤ M*√(1/D) := mult_bound hb hd hu
  have hpen := (penalty_bounds hn hg up).1
  have ident : gridOrder n G * √(1/D) = (n:ℝ)^(2/3:ℝ)*penalty n G :=
    ratio_identity hn0 hg room
  apply (show gridMinCount G X < _ from hx).not_ge
  rw [heq]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_right _ _) gridOrder_nonneg) (by linarith)) ?_
  have hm2 := hocc.trans (mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg _))
  have hpos : 0 < penalty n G := by linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < M*√(1/D))
  calc _ = a*(gridOrder n G*√(1/D))/penalty n G := by field_simp
       _ = a*(n:ℝ)^(2/3:ℝ) := by rw [ident]; field_simp
       _ ≤ _ := hm2

/-- A single inequality valid up to and including the quadratic scale. -/
theorem grid_order_join :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, n^3 ≤ G^4 → G ≤ n^2 →
      c*gridOrder n G / penalty n G ≤ (∫ X, gridMinCount G X ∂iidLaw linearLaw n) ∧
      (∫ X, gridMinCount G X ∂iidLaw linearLaw n) ≤ C*gridOrder n G := by
  obtain ⟨c,hc,low⟩ := grid_min_lower_join (δ := 1/2) (by norm_num)
  obtain ⟨C,hC,N,upper⟩ := grid_min_upper_fine
  refine ⟨c/2,C,by positivity,hC,?_⟩
  filter_upwards [low,eventually_ge_atTop N] with n h hn G lo up
  constructor
  · rw [div_mul_eq_mul_div,div_right_comm]
    apply mean_of_half _ (h G lo up)
    have hp : 0 ≤ penalty n G := by unfold penalty; split <;> positivity
    exact div_nonneg (mul_nonneg hc.le gridOrder_nonneg) hp
  · refine upper n G hn ?_ (by exact_mod_cast up)
    apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
    rw [← rpow_mul_natCast (by positivity)]
    norm_num
    exact_mod_cast lo

/-- Even for a varying grid arbitrarily close to the second transition
the loss is smaller than any fixed positive power of n. -/
theorem penalty_subpower {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, 0 < G → G ≤ n^2 → penalty n G ≤ (n:ℝ)^ε := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs := (isLittleO_log_rpow_atTop (by positivity : 0 < ε/(63/10))).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [ht.eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually hs,
    eventually_gt_atTop 0] with n hn h hn0 G hg up
  simp only [norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ log n),
    abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) _),one_mul] at h
  refine (penalty_bounds hn hg up).2.trans ?_
  calc _ ≤ ((n:ℝ)^(ε/(63/10)))^(63/10:ℝ) := by gcongr
       _ = _ := by rw [← rpow_mul (by positivity),div_mul_cancel₀ _ (by norm_num)]

theorem grid_order_subpower {ε : ℝ} (he : 0 < ε) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, n^3 ≤ G^4 → G ≤ n^2 →
      c*gridOrder n G / (n:ℝ)^ε ≤ (∫ X, gridMinCount G X ∂iidLaw linearLaw n) ∧
      (∫ X, gridMinCount G X ∂iidLaw linearLaw n) ≤ C*gridOrder n G := by
  obtain ⟨c,C,hc,hC,h⟩ := grid_order_join
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [h,penalty_subpower he,ht.eventually_ge_atTop 1,eventually_gt_atTop 0]
    with n ord hpen hn hn0 G lo up
  have hg : 0 < G := Nat.pos_of_ne_zero (by
    intro h
    rw [h] at lo
    exact (by positivity : 0 < n^3).not_ge (by simpa using lo))
  have hp := zero_lt_one.trans_le (penalty_bounds hn hg up).1
  obtain ⟨l,u⟩ := ord G lo up
  exact ⟨(div_le_div_of_nonneg_left (mul_nonneg hc.le gridOrder_nonneg) hp (hpen G hg up)).trans l,u⟩

end OracleCount.GridMiddle
