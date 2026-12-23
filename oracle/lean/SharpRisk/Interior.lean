module

public import SharpRisk.Squares

/-! # One interior step of the block comparison

A block is cut into T units of k cells. `Setting` collects the hypotheses of Lemma 7 of the note in
coordinates: z is the left end of the block, D the cell width and U the unit. The main result is
the bound (2.4) for the cell mesh step that replaces two knots of an arbitrary partition. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot

/-- Squared error of a histogram on an interval. -/
def sqErr (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (B : Bins) (l r : ℝ) : ℝ :=
  ∫ x in l..r, (histogram X B x - f x)^2

/-- Energy on an interval. -/
def en (g : ℝ → ℝ) (l r : ℝ) : ℝ := ∫ x in l..r, g x ^ 2

/-- Mesh point i. -/
def pt (z D : ℝ) (i : ℕ) : ℝ := z + i*D

/-- Scaled loss of one bin between two mesh points. -/
def cellCost (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (z D : ℝ) (i j : ℕ) : ℝ :=
  n * binLossOf f X (pt z D i) (pt z D j)

theorem pt_succ (z D : ℝ) (i : ℕ) : pt z D (i+1) = pt z D i + D := by
  unfold pt; push_cast; ring

section basics
variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {a b c d : ℝ}

theorem sqErr_nonneg (h : a ≤ b) : 0 ≤ sqErr f X B a b :=
  intervalIntegral.integral_nonneg_of_forall h fun _ => sq_nonneg _

theorem en_nonneg (h : a ≤ b) : 0 ≤ en g a b :=
  intervalIntegral.integral_nonneg_of_forall h fun _ => sq_nonneg _

theorem sqErr_add (hf : Continuous f) (hB : FreePartition B) (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hc : c ≤ 1) : sqErr f X B a b + sqErr f X B b c = sqErr f X B a c :=
  intervalIntegral.integral_add_adjacent_intervals (hist_err_int hf X hB ha hab (hbc.trans hc))
    (hist_err_int hf X hB (ha.trans hab) hbc hc)

theorem en_add (hD : Dens f g) (a b c : ℝ) : en g a b + en g b c = en g a c :=
  intervalIntegral.integral_add_adjacent_intervals (hD.sq a b) (hD.sq b c)

theorem sqErr_mono (hf : Continuous f) (hB : FreePartition B) (ha : 0 ≤ a) (hac : a ≤ c)
    (hcd : c ≤ d) (hdb : d ≤ b) (hb : b ≤ 1) : sqErr f X B c d ≤ sqErr f X B a b :=
  intervalIntegral.integral_mono_interval hac hcd hdb
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (hist_err_int hf X hB ha (hac.trans (hcd.trans hdb)) hb)

theorem en_mono (hD : Dens f g) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    en g c d ≤ en g a b :=
  intervalIntegral.integral_mono_interval hac hcd hdb
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hD.sq _ _)

/-- Without a knot inside, the bias is at most the squared error. -/
theorem bias_le_sqErr (hf : Continuous f) (hB : FreePartition B) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (h : ∀ x ∈ Ioo a b, ¬ IsKnot B x) : bias f a b ≤ sqErr f X B a b := by
  obtain ⟨c, hc⟩ := const_of_no_knot X hB ha hb h
  refine (bias_le hf hab c).trans_eq ?_
  rw [sqErr, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico fun x hx => by simp only [hc x hx]

theorem massErr_join (hab : a ≤ b) (hbc : b ≤ c) :
    massErr f X a b + massErr f X b c = massErr f X a c := by
  simp only [massErr, sampleMass_eq X hab, sampleMass_eq X hbc, sampleMass_eq X (hab.trans hbc)]
  ring

end basics

/-- Rounding of the two ends of a charge. The lengths are v before and v' after rounding. -/
theorem charge_round {A a b n U v v' ω ε : ℝ} (hn : 0 < n) (hv : 0 < v) (hε : 0 < ε)
    (hε1 : ε ≤ 1/3) (hv' : (1-ε)*v ≤ v') (ha : a^2 ≤ ω*(n*U)) (hb : b^2 ≤ ω*(n*U)) :
    (A + a - b)^2/(n*v') ≤ (1+3*ε)*(A^2/(n*v)) + 8*ω/ε*(U/v) := by
  have h0 : 0 < 1-ε := by linarith
  have hL : 0 ≤ ω*(n*U) := (sq_nonneg a).trans ha
  have h1 : (a-b)^2 ≤ 4*(ω*(n*U)) := by nlinarith [sq_nonneg (a+b)]
  have h2 : (A + a - b)^2 ≤ (1+ε)*A^2 + (1+1/ε)*(a-b)^2 := by
    have : 0 ≤ (1/ε)*(ε*A - (a-b))^2 := by positivity
    have h3 : (1/ε)*(ε*A - (a-b))^2 = ε*A^2 - 2*A*(a-b) + 1/ε*(a-b)^2 := by
      field_simp; ring
    nlinarith
  have h4 : (1+1/ε)*4 ≤ (1-ε)*(8/ε) := by
    rw [show (1+1/ε)*4 = (4*ε+4)/ε by field_simp,
      show (1-ε)*(8/ε) = (8-8*ε)/ε by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) hε.le
  have h5 : 1+ε ≤ (1-ε)*(1+3*ε) := by nlinarith
  have h6 : (A + a - b)^2 ≤ (1-ε)*((1+3*ε)*A^2 + 8/ε*(ω*(n*U))) := by
    have e1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1+1/ε)
    have e2 := mul_le_mul_of_nonneg_right h4 hL
    have e3 := mul_le_mul_of_nonneg_right h5 (sq_nonneg A)
    linarith
  calc (A + a - b)^2/(n*v') ≤ (A + a - b)^2/(n*((1-ε)*v)) := by
        gcongr
    _ ≤ ((1-ε)*((1+3*ε)*A^2 + 8/ε*(ω*(n*U))))/(n*((1-ε)*v)) := by gcongr
    _ = _ := by field_simp

/-- The hypotheses of the block comparison. -/
structure Setting (f g : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (B : Bins) (T k : ℕ)
    (z D U ε η ω R : ℝ) : Prop where
  dens : Dens f g
  n_pos : 0 < n
  obs : ∀ i, 0 ≤ X i
  part : FreePartition B
  k_pos : 0 < k
  five : 5 ≤ T
  D_pos : 0 < D
  unit : U = k*D
  left : 0 ≤ z
  right : z + T*U ≤ 1
  ε_pos : 0 < ε
  ε_le : ε ≤ 1/3
  η_le : η ≤ 1
  fine : 1 ≤ ε*η*k
  cell : ∀ i < T*k, ∀ y ∈ Icc (pt z D i) (pt z D (i+1)),
    (n * massErr f X (pt z D i) y)^2 ≤ ω*(n*U)
  base : ∀ i j, j ≤ T*k → (i = 0 ∨ i = k ∨ j = T*k-k ∨ j = T*k) → i+k ≤ j →
    n * massErr f X (pt z D i) (pt z D j)^2 / (((j:ℝ)-i)*D) ≤ R/4

namespace Setting
variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T k i j : ℕ}
  {z D U ε η ω R s t : ℝ}

section
variable (S : Setting f g X B T k z D U ε η ω R)
include S

theorem np : (0:ℝ) < n := by exact_mod_cast S.n_pos

theorem kp : (0:ℝ) < k := by exact_mod_cast S.k_pos

theorem U_pos : 0 < U := by rw [S.unit]; exact mul_pos S.kp S.D_pos

theorem η_pos : 0 < η := by
  by_contra! h
  have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos S.ε_pos.le h) S.kp.le
  linarith [S.fine]

/-- The cells are fine. -/
theorem D_le : D ≤ ε*(η*U) := by
  have := mul_le_mul_of_nonneg_right S.fine S.D_pos.le
  rw [S.unit]; linarith

theorem ηU_pos : 0 < η*U := mul_pos S.η_pos S.U_pos

theorem ηU_le : η*U ≤ U := mul_le_of_le_one_left S.U_pos.le S.η_le

theorem D_le_third : D ≤ η*U/3 := by
  linarith [S.D_le, mul_le_mul_of_nonneg_right S.ε_le S.ηU_pos.le]

theorem Tk_le : k*5 ≤ T*k := by rw [mul_comm]; exact Nat.mul_le_mul_right _ S.five

theorem pt_end : pt z D (T*k) = z + T*U := by rw [pt, S.unit]; push_cast; ring

theorem pt_unit : pt z D k = z + U := by rw [pt, S.unit]

theorem pt_last : pt z D (T*k-k) = z + T*U - U := by
  have : k ≤ T*k := by have := S.Tk_le; omega
  rw [pt, Nat.cast_sub this, S.unit]; push_cast; ring

theorem pt_lt (h : i < j) : pt z D i < pt z D j := by
  have : (i:ℝ) < j := by exact_mod_cast h
  have := mul_lt_mul_of_pos_right this S.D_pos
  unfold pt; linarith

theorem pt_le (h : i ≤ j) : pt z D i ≤ pt z D j := by
  rcases h.eq_or_lt with rfl | h
  · rfl
  · exact (S.pt_lt h).le

theorem lt_of_pt (h : pt z D i < pt z D j) : i < j := by
  by_contra! hc
  exact (S.pt_le hc).not_gt h

theorem le_pt (i : ℕ) : z ≤ pt z D i := by
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) S.D_pos.le
  unfold pt; linarith

theorem pt_nonneg (i : ℕ) : 0 ≤ pt z D i := S.left.trans (S.le_pt i)

theorem pt_le_end (h : i ≤ T*k) : pt z D i ≤ z + T*U := (S.pt_le h).trans_eq S.pt_end

/-- Rounding down to the mesh. -/
theorem exists_cell (h1 : z ≤ s) (h2 : s < z + T*U) :
    ∃ i < T*k, s ∈ Ico (pt z D i) (pt z D (i+1)) := by
  have h0 : 0 ≤ (s-z)/D := div_nonneg (by linarith) S.D_pos.le
  have e1 := (le_div_iff₀ S.D_pos).mp (Nat.floor_le h0)
  have e2 := (div_lt_iff₀ S.D_pos).mp (Nat.lt_floor_add_one ((s-z)/D))
  have h3 : pt z D ⌊(s-z)/D⌋₊ ≤ s := by unfold pt; linarith
  exact ⟨_, S.lt_of_pt (h3.trans_lt (h2.trans_eq S.pt_end.symm)), h3, by
    unfold pt; push_cast; linarith⟩

theorem ω_nonneg : 0 ≤ ω := by
  have h := S.cell 0 (by have := S.Tk_le; have := S.k_pos; omega) _ ⟨le_rfl, S.pt_le (by omega)⟩
  exact nonneg_of_mul_nonneg_left ((sq_nonneg _).trans h) (mul_pos S.np S.U_pos)

theorem R_nonneg : 0 ≤ R := by
  have h := S.base 0 k (by have := S.Tk_le; omega) (Or.inl rfl) (by omega)
  have h1 : 0 ≤ (((k:ℕ):ℝ)-(0:ℕ))*D := by
    have := S.kp; have := S.D_pos; push_cast; rw [sub_zero]; positivity
  linarith [div_nonneg (mul_nonneg S.np.le (sq_nonneg (massErr f X (pt z D 0) (pt z D k)))) h1]

/-- Bias and charge of a mesh step. -/
theorem cost_eq (h : i < j) : cellCost f X z D i j =
    n*bias f (pt z D i) (pt z D j) +
      n*massErr f X (pt z D i) (pt z D j)^2/(((j:ℝ)-i)*D) := by
  rw [cellCost, binLossOf_bias S.dens.cont X (S.pt_lt h), mul_add, mul_div_assoc,
    show pt z D j - pt z D i = ((j:ℝ)-i)*D by unfold pt; ring]

/-- A step of at least one unit from or to a base point. -/
theorem cost_base (hj : j ≤ T*k) (hb : i = 0 ∨ i = k ∨ j = T*k-k ∨ j = T*k) (h : i+k ≤ j) :
    cellCost f X z D i j ≤ n*bias f (pt z D i) (pt z D j) + R/4 := by
  rw [S.cost_eq (by have := S.k_pos; omega)]
  linarith [S.base i j hj hb h]

end

/-- **Interior step**, (2.4) in the note. The knots s and t are rounded down to the mesh, and there
is no other knot at distance ηU or more from s before t. -/
theorem interior (S : Setting f g X B T k z D U ε η ω R) (hs : IsKnot B s) (ht : IsKnot B t)
    (hst : s + η*U ≤ t) (hno : ∀ x ∈ Ioo (s+η*U) t, ¬ IsKnot B x) (hi : i < T*k) (hj : j < T*k)
    (hsi : s ∈ Ico (pt z D i) (pt z D (i+1))) (htj : t ∈ Ico (pt z D j) (pt z D (j+1))) :
    i < j ∧ cellCost f X z D i j ≤ (1+3*ε)*(n*sqErr f X B s t) + 8*ω/(ε*η^2)*((t-s)/U) +
      2*η*n*U*(T*U)*en g (pt z D i) (pt z D j) := by
  have hf := S.dens.cont
  have hU := S.U_pos
  have hDp := S.D_pos
  have hηU := S.ηU_pos
  have hη := S.η_pos
  have hε := S.ε_pos
  have hD := S.D_le
  have hD3 := S.D_le_third
  have hn := S.np
  have hsi2 := hsi.2
  have htj2 := htj.2
  rw [pt_succ] at hsi2 htj2
  have hij : i < j := S.lt_of_pt (by linarith [hsi.1])
  refine ⟨hij, ?_⟩
  have hst' : s < t := by linarith
  have ms := hs.mem S.part
  have mt := ht.mem S.part
  -- bias
  have hsj : s ≤ pt z D j := by linarith
  let p := min (s+η*U) (pt z D j)
  have hsp : s ≤ p := le_min (by linarith) hsj
  have hpj : p ≤ pt z D j := min_le_right _ _
  have hnop : ∀ x ∈ Ioo p (pt z D j), ¬ IsKnot B x := fun x hx => by
    refine hno x ⟨?_, hx.2.trans_le htj.1⟩
    rcases min_lt_iff.mp hx.1 with h | h
    · exact h
    · exact absurd hx.2 h.not_gt
  obtain ⟨c, hc⟩ := const_of_no_knot X S.part (ms.1.trans hsp) (htj.1.trans mt.2) hnop
  have h1 := split_square hf hst' hsp hpj htj.1 (hist_int X S.part ms.1 hst'.le mt.2)
    (hist_sq_int X S.part ms.1 hst'.le mt.2) hc
  rw [knot_integral S.dens S.n_pos S.obs S.part hst'.le hs ht] at h1
  change _ ≤ sqErr f X B s t at h1
  have h2 := bias_trim S.dens (ρ := 2*(η*U)) (hsi.1.trans hsp) hpj
    (by linarith [min_le_left (s+η*U) (pt z D j)])
  change _ ≤ _ + _*en g (pt z D i) (pt z D j) at h2
  have hG : 0 ≤ en g (pt z D i) (pt z D j) := en_nonneg (S.pt_le hij.le)
  have h3 : pt z D j - pt z D i ≤ T*U := by linarith [S.le_pt i, S.pt_le_end hj.le]
  have h4 : bias f (pt z D i) (pt z D j) ≤ bias f p (pt z D j) +
      2*(η*U)*(T*U)*en g (pt z D i) (pt z D j) := h2.trans (by gcongr)
  -- charge
  have a1 := S.cell i hi s ⟨hsi.1, hsi.2.le⟩
  have a2 := S.cell j hj t ⟨htj.1, htj.2.le⟩
  have a3 : (n:ℝ)*massErr f X (pt z D i) (pt z D j) = n*massErr f X s t +
      n*massErr f X (pt z D i) s - n*massErr f X (pt z D j) t := by
    rw [← mul_add, ← mul_sub]
    have e1 := massErr_join (f := f) (X := X) hsi.1 hst'.le
    have e2 := massErr_join (f := f) (X := X) (S.pt_le hij.le) htj.1
    congr 1; linarith
  have hv : 0 < t-s := by linarith
  have a4 : (1-ε)*(t-s) ≤ ((j:ℝ)-i)*D := by
    have : ((j:ℝ)-i)*D = pt z D j - pt z D i := by unfold pt; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left (by linarith : η*U ≤ t-s) hε.le
    linarith [hsi.1]
  have a5 := charge_round (A := n*massErr f X s t) hn hv hε S.ε_le a4 a1 a2
  rw [← a3] at a5
  have a6 (x y : ℝ) : (n*x)^2/(n*y) = n*x^2/y := by
    rw [mul_pow, pow_two (n:ℝ), mul_assoc, mul_div_mul_left _ _ hn.ne']
  rw [a6, a6] at a5
  have a7 : 8*ω/ε*(U/(t-s)) ≤ 8*ω/(ε*η^2)*((t-s)/U) := by
    have hω := S.ω_nonneg
    have : U/(t-s) ≤ (t-s)/U/η^2 := by
      rw [div_div, div_le_div_iff₀ hv (by positivity)]
      calc U*(U*η^2) = (η*U)*(η*U) := by ring
        _ ≤ (t-s)*(t-s) := by gcongr <;> linarith
    calc _ ≤ 8*ω/ε*((t-s)/U/η^2) := by gcongr
      _ = _ := by field_simp
  -- together
  rw [S.cost_eq hij]
  have hb := bias_nonneg (f := f) hpj
  have b1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith : 0 ≤ 1+3*ε) hn.le)
  have b2 : (n:ℝ)*bias f p (pt z D j) ≤ (1+3*ε)*n*bias f p (pt z D j) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hb
  have b3 := mul_le_mul_of_nonneg_left h4 hn.le
  have b4 : (1+3*ε)*(n*massErr f X s t^2/(t-s)) = (1+3*ε)*n*(massErr f X s t^2/(t-s)) := by ring
  rw [b4] at a5
  linarith

end Setting
end OracleCount.SharpRisk
