import LocalMinimax.Cells
import LocalMinimax.Power

/-! # Affinities of the alternatives in one block

F is a positive Lipschitz density, continued to the line by constants. The alternative θ is F ∘ move,
divided by its integral. Two alternatives that differ in block i only have an affinity whose n-th power is
close to `limA`, if n (√F(a+l) - √F(a))² l is close to 8/5 (`pair_near`). -/

open Set MeasureTheory
noncomputable section
namespace OracleCount.LocalMinimax

variable {ι : Type*} [Fintype ι] {δ lo hi lam h x : ℝ} {F : ℝ → ℝ} {B : Blocks ι} {θ θ' : ι → Fin 5} {i : ι}

/-- A density on [0,1], extended to a positive, bounded Lipschitz function on the line. -/
structure Base (F : ℝ → ℝ) (lo hi lam : ℝ) : Prop where
  cont : Continuous F
  pos : 0 < lo
  mem : ∀ x, F x ∈ Icc lo hi
  lam0 : 0 ≤ lam
  lip : ∀ x y, |F x - F y| ≤ lam * |x - y|
  mass : ∫ x in (0:ℝ)..1, F x = 1

/-- The integral of F ∘ move. -/
def total (F : ℝ → ℝ) (B : Blocks ι) (δ : ℝ) (θ : ι → Fin 5) : ℝ :=
  ∫ x in (0:ℝ)..1, F (move B δ θ x)

/-- The alternative θ. -/
def alt (F : ℝ → ℝ) (B : Blocks ι) (δ : ℝ) (θ : ι → Fin 5) (x : ℝ) : ℝ :=
  F (move B δ θ x) / total F B δ θ

theorem move_cont (B : Blocks ι) (h0 : 0 < δ) (θ : ι → Fin 5) : Continuous (move B δ θ) := by
  obtain ⟨L, hL, h⟩ := move_lip B h0 θ
  refine (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y => ?_).continuous
  exact h x y

theorem Base.comp (H : Base F lo hi lam) (h0 : 0 < δ) (θ : ι → Fin 5) :
    Continuous fun x => F (move B δ θ x) := H.cont.comp (move_cont B h0 θ)

theorem Base.mass_near (H : Base F lo hi lam) (h0 : 0 < δ) (h1 : δ < 1) (hh : 0 ≤ h)
    (hB : ∀ i, B.l i ≤ h) (θ : ι → Fin 5) : |total F B δ θ - 1| ≤ lam * h := by
  have e : total F B δ θ - 1 = total F B δ θ - ∫ x in (0:ℝ)..1, F x := by rw [H.mass]
  rw [e, total, ← intervalIntegral.integral_sub ((H.comp h0 θ).intervalIntegrable _ _)
    (H.cont.intervalIntegrable _ _)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun x => F (move B δ θ x) - F x) (C := lam*h) fun x _ =>
      (H.lip _ _).trans (mul_le_mul_of_nonneg_left (move_near h0 h1 hh hB x) H.lam0)
  simpa using this

omit [Fintype ι] in
/-- A function that vanishes outside a block has its integral there. -/
theorem integral_block (B : Blocks ι) (i : ι) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h : ∀ x, x ∉ Ioo (B.a i) (B.a i + B.l i) → φ x = 0) :
    ∫ x in (0:ℝ)..1, φ x = ∫ x in (B.a i)..(B.a i + B.l i), φ x := by
  have hi (p q : ℝ) : IntervalIntegrable φ volume p q := hφ.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (B.a i)) (hi _ 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (B.a i) (B.a i + B.l i)) (hi _ 1)]
  have e1 : ∫ x in (0:ℝ)..(B.a i), φ x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => ?_]
    · simp
    · rw [uIcc_of_le (B.lo i)] at hx
      exact h x fun h2 => absurd hx.2 (not_le.mpr h2.1)
  have e2 : ∫ x in (B.a i + B.l i)..1, φ x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => ?_]
    · simp
    · rw [uIcc_of_le (B.hi i)] at hx
      exact h x fun h2 => absurd hx.1 (not_le.mpr h2.2)
  rw [e1, e2]; ring

/-- Outside block i the map does not depend on the choice in block i. -/
theorem move_congr (h0 : 0 < δ) (h1 : δ < 1) (hθ : ∀ j, j ≠ i → θ j = θ' j)
    (hx : x ∉ Ioo (B.a i) (B.a i + B.l i)) : move B δ θ x = move B δ θ' x := by
  unfold move
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj; rw [shift_out h0 h1 (B.unit_out hx), shift_out h0 h1 (B.unit_out hx)]
  · rw [hθ j hj]

/-- The oscillation of a monotone function is its rise. -/
theorem osc_le {H : ℝ → ℝ} {p q y z : ℝ} (hH : MonotoneOn H (Icc p q) ∨ AntitoneOn H (Icc p q))
    (hy : y ∈ Icc p q) (hz : z ∈ Icc p q) : |H y - H z| ≤ |H q - H p| := by
  have hp : p ∈ Icc p q := ⟨le_rfl, hy.1.trans hy.2⟩
  have hq : q ∈ Icc p q := ⟨hy.1.trans hy.2, le_rfl⟩
  rcases hH with hH | hH
  · refine (abs_le.mpr ⟨?_, ?_⟩).trans (le_abs_self _) <;>
      linarith [hH hp hy hy.1, hH hp hz hz.1, hH hy hq hy.2, hH hz hq hz.2]
  · refine (abs_le.mpr ⟨?_, ?_⟩).trans (neg_le_abs _) <;>
      linarith [hH hp hy hy.1, hH hp hz hz.1, hH hy hq hy.2, hH hz hq hz.2]

variable (F B i) in
/-- The rise of F over block i. -/
def rise : ℝ := F (B.a i + B.l i) - F (B.a i)

variable (F B i) in
/-- The rise of √F over block i. -/
def rootRise : ℝ := √(F (B.a i + B.l i)) - √(F (B.a i))

/-- In the core of the cell c the alternative has one of two values. -/
theorem move_core (h0 : 0 < δ) (h1 : δ < 1) (c : Fin 4)
    (hx : x ∈ Icc (edge δ (B.a i) (B.l i) c + B.l i*δ) (edge δ (B.a i) (B.l i) (c+1))) :
    x ∈ Icc (B.a i) (B.a i + B.l i) ∧
      move B δ θ x = if tgt c (θ i) = 1 then B.a i + B.l i else B.a i := by
  have hl := B.pos i
  have hs1 : start δ (c+1) ≤ 1 := by
    have : ((c:ℕ):ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ c.2
    unfold start; push_cast; nlinarith
  have hs0 := start_nonneg h1 c
  unfold edge at hx
  have hx' : x ∈ Icc (B.a i) (B.a i + B.l i) :=
    ⟨by nlinarith [hx.1, mul_nonneg hl.le hs0], by nlinarith [hx.2]⟩
  refine ⟨hx', ?_⟩
  rw [move_in h0 h1 hx', ramp_core h0 h1 c (by rw [le_div_iff₀ hl]; linarith [hx.1])
    (by rw [div_le_iff₀ hl]; linarith [hx.2])]
  unfold tgt; split_ifs <;> simp_all

theorem Base.mass_pair (H : Base F lo hi lam) (h0 : 0 < δ) (h1 : δ < 1)
    (hθ : ∀ j, j ≠ i → θ j = θ' j)
    (hF : MonotoneOn F (Icc (B.a i) (B.a i + B.l i)) ∨ AntitoneOn F (Icc (B.a i) (B.a i + B.l i))) :
    |total F B δ θ - total F B δ θ'| ≤ |rise F B i| * B.l i := by
  have hc : Continuous fun x => F (move B δ θ x) - F (move B δ θ' x) :=
    (H.comp (B := B) h0 θ).sub (H.comp (B := B) h0 θ')
  rw [total, total, ← intervalIntegral.integral_sub ((H.comp h0 θ).intervalIntegrable _ _)
    ((H.comp h0 θ').intervalIntegrable _ _), integral_block B i hc fun x hx => by
      rw [move_congr h0 h1 hθ hx, sub_self]]
  have hl := B.pos i
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := B.a i) (b := B.a i + B.l i)
    (f := fun x => F (move B δ θ x) - F (move B δ θ' x)) (C := |rise F B i|) fun x hx => by
      rw [uIoc_of_le (by linarith)] at hx
      exact osc_le hF (move_block h0 h1 (Ioc_subset_Icc_self hx))
        (move_block h0 h1 (Ioc_subset_Icc_self hx))
  rwa [add_sub_cancel_left, abs_of_pos hl] at this

/-- The squared distance of the roots of two alternatives before scaling. -/
theorem Base.root_dist (H : Base F lo hi lam) (h0 : 0 < δ) (h1 : δ ≤ 1/10)
    (hθ : ∀ j, j ≠ i → θ j = θ' j)
    (hF : MonotoneOn F (Icc (B.a i) (B.a i + B.l i)) ∨ AntitoneOn F (Icc (B.a i) (B.a i + B.l i))) :
    |(∫ x in (0:ℝ)..1, (√(F (move B δ θ x)) - √(F (move B δ θ' x)))^2) -
      rootRise F B i ^ 2 * B.l i * (((((θ i:ℕ):ℤ) - (θ' i:ℕ)).natAbs : ℝ)/4)| ≤
        10*δ*(rootRise F B i ^ 2 * B.l i) := by
  have h1' : δ < 1 := by linarith
  have hc : Continuous fun x => (√(F (move B δ θ x)) - √(F (move B δ θ' x)))^2 :=
    ((H.comp h0 θ).sqrt.sub (H.comp h0 θ').sqrt).pow 2
  have hR : MonotoneOn (fun x => √(F x)) (Icc (B.a i) (B.a i + B.l i)) ∨
      AntitoneOn (fun x => √(F x)) (Icc (B.a i) (B.a i + B.l i)) :=
    hF.imp (fun h x hx y hy hxy => Real.sqrt_le_sqrt (h hx hy hxy))
      fun h x hx y hy hxy => Real.sqrt_le_sqrt (h hx hy hxy)
  rw [integral_block B i hc fun x hx => by rw [move_congr h0 h1' hθ hx]; ring, ← tgt_diff]
  refine cell_near (B.pos i) h0 h1 (sq_nonneg _) hc (fun x hx => ⟨sq_nonneg _, ?_⟩)
    (e := fun c => (tgt c (θ i) - tgt c (θ' i))^2) (fun c => ?_) fun c x hx => ?_
  · exact sq_le_sq.mpr (osc_le (H := fun x => √(F x)) hR (move_block h0 h1' hx) (move_block h0 h1' hx))
  · unfold tgt; split_ifs <;> norm_num
  · rw [(move_core h0 h1' c hx).2, (move_core h0 h1' c hx).2]
    unfold rootRise tgt
    split_ifs <;> simp_all <;> ring

theorem Base.affinity_eq (H : Base F lo hi lam) (h0 : 0 < δ) (θ θ' : ι → Fin 5) :
    affinity (alt F B δ θ) (alt F B δ θ') = ((total F B δ θ + total F B δ θ')/2 -
      (∫ x in (0:ℝ)..1, (√(F (move B δ θ x)) - √(F (move B δ θ' x)))^2)/2) /
        √(total F B δ θ * total F B δ θ') := by
  have p (x : ℝ) : 0 ≤ F x := H.pos.le.trans (H.mem x).1
  have hm (θ : ι → Fin 5) : 0 ≤ total F B δ θ :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ => p _
  have c1 := H.comp (B := B) h0 θ
  have c2 := H.comp (B := B) h0 θ'
  have c3 : Continuous fun x => F (move B δ θ x) + F (move B δ θ' x) := c1.add c2
  have c4 : Continuous fun x => 2 * (√(F (move B δ θ x)) * √(F (move B δ θ' x))) :=
    continuous_const.mul (c1.sqrt.mul c2.sqrt)
  have e1 : ∫ x in (0:ℝ)..1, (√(F (move B δ θ x)) - √(F (move B δ θ' x)))^2 =
      total F B δ θ + total F B δ θ' - 2 * ∫ x in (0:ℝ)..1, √(F (move B δ θ x)) * √(F (move B δ θ' x)) := by
    rw [total, total, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      ← intervalIntegral.integral_sub (c3.intervalIntegrable _ _) (c4.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    beta_reduce
    nlinarith [Real.sq_sqrt (p (move B δ θ x)), Real.sq_sqrt (p (move B δ θ' x))]
  have e2 : affinity (alt F B δ θ) (alt F B δ θ') =
      (∫ x in (0:ℝ)..1, √(F (move B δ θ x)) * √(F (move B δ θ' x))) /
        √(total F B δ θ * total F B δ θ') := by
    rw [affinity, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun x _ => ?_
    beta_reduce
    rw [alt, alt, Real.sqrt_div (p _), Real.sqrt_div (p _), Real.sqrt_mul (hm θ)]
    ring
  rw [e2, e1]; congr 1; ring

theorem Base.pair_near (H : Base F lo hi lam) (h0 : 0 < δ) {η : ℝ} (hη : η ≤ 1/1000) (hδ : δ ≤ η)
    (hh : 0 ≤ h) (hB : ∀ i, B.l i ≤ h) (hlam : lam*h ≤ η) {n : ℕ} (hn : 1 ≤ η*n)
    (hθ : ∀ j, j ≠ i → θ j = θ' j)
    (hF : MonotoneOn F (Icc (B.a i) (B.a i + B.l i)) ∨ AntitoneOn F (Icc (B.a i) (B.a i + B.l i)))
    (hV : n * (rise F B i * B.l i)^2 ≤ η) (hR : |n * (rootRise F B i ^ 2 * B.l i) - 8/5| ≤ η) :
    |affinity (alt F B δ θ) (alt F B δ θ') ^ n - limA (θ i) (θ' i)| ≤ 1500 * η := by
  have h1' : δ < 1 := by linarith
  have hη0 : 0 ≤ η := h0.le.trans hδ
  have hlim : limA (θ i) (θ' i) = Real.exp (-((((θ i:ℕ):ℤ) - (θ' i:ℕ)).natAbs/5 : ℝ)) := by
    rw [limA, ← Real.exp_natCast_mul]; congr 1; ring
  have hN : ((((θ i:ℕ):ℤ) - (θ' i:ℕ)).natAbs : ℝ) ≤ 4 := by
    have a1 := (θ i).2
    have a2 := (θ' i).2
    have : (((θ i:ℕ):ℤ) - (θ' i:ℕ)).natAbs ≤ 4 := by omega
    exact_mod_cast this
  have hN0 : (0:ℝ) ≤ (((θ i:ℕ):ℤ) - (θ' i:ℕ)).natAbs := Nat.cast_nonneg _
  rw [hlim, H.affinity_eq h0]
  set N : ℝ := ((((θ i:ℕ):ℤ) - (θ' i:ℕ)).natAbs : ℝ) with hNdef
  have hX := H.root_dist (B := B) h0 (by linarith) hθ hF
  set X := ∫ x in (0:ℝ)..1, (√(F (move B δ θ x)) - √(F (move B δ θ' x)))^2 with hXdef
  rw [← hNdef] at hX
  set R := rootRise F B i ^ 2 * B.l i with hRdef
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hdist : |n * (X/2) - N/5| ≤ 10*η := by
    obtain ⟨r1, r2⟩ := abs_le.mp hR
    obtain ⟨x1, x2⟩ := abs_le.mp hX
    have y1 := mul_le_mul_of_nonneg_left x1 hn0
    have y2 := mul_le_mul_of_nonneg_left x2 hn0
    have hR0 : 0 ≤ n*R := mul_nonneg hn0 (mul_nonneg (sq_nonneg _) (B.pos i).le)
    have z1 : δ*(n*R) ≤ η*(8/5+1/100) := mul_le_mul hδ (by linarith) hR0 hη0
    have z2 : |n*R*N - 8/5*N| ≤ 4*η := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hN0]
      nlinarith [abs_nonneg (n*R - 8/5)]
    obtain ⟨w1, w2⟩ := abs_le.mp z2
    rw [abs_le]; constructor <;> nlinarith
  have hm := H.mass_near (B := B) h0 h1' hh hB
  have hp := H.mass_pair (B := B) h0 h1' hθ hF
  have hg : n*(total F B δ θ - total F B δ θ')^2 ≤ 10*η := by
    have : (total F B δ θ - total F B δ θ')^2 ≤ (rise F B i * B.l i)^2 := by
      refine sq_le_sq.mpr (hp.trans_eq ?_)
      rw [abs_mul, abs_of_pos (B.pos i)]
    nlinarith [mul_le_mul_of_nonneg_left this hn0]
  have := aff_near (n := n) (X := X) (D := N/5) (η := 10*η) (by linarith) (by linarith) (by positivity)
    (by linarith) ((hm θ).trans (by linarith)) ((hm θ').trans (by linarith)) hg (by linarith) hdist
  linarith

end OracleCount.LocalMinimax
