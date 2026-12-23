module

public import GridH1.Chain
public import GridH1.Level
public import GridH1.Merge
public import GridH1.Push

/-! # One continuation step of a chain, for a general density

Given two consecutive points of a chain, `step_total` bounds the sum of all continuations that
satisfy the merging condition, weighted by 16^(-level) and by the bound for the probability of the
new count. The scales of the level are κ₁ = c lam/(G² n), κ₂ = c n lam/G², with lam ≤ inf f. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {lam : ℝ} {n G : ℕ}

/-- F at the grid points. -/
def gridTime (f : ℝ → ℝ) (G a : ℕ) : ℝ := prim f ((a:ℝ)/G)

theorem gridTime_mono (h : Dens f g) (G : ℕ) : Monotone (gridTime f G) :=
  fun _ _ hab => h.mono (grid_le G hab)

theorem gridTime_mem (h : Dens f g) (hG : 0 < G) {a : ℕ} (ha : a ≤ G) :
    gridTime f G a ∈ Icc (0:ℝ) 1 := by
  have h1 := gridTime_mono h G (Nat.zero_le a)
  have h2 := gridTime_mono h G ha
  have hG' : (G:ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  simp only [gridTime, Nat.cast_zero, zero_div, prim_zero, div_self hG', h.prim_one] at h1 h2 ⊢
  exact ⟨h1, h2⟩

/-- No count in a bin has probability above C/√(n lam length). -/
theorem grid_atom : ∃ C : ℝ, 1 ≤ C ∧ ∀ {f g : ℝ → ℝ} {lam : ℝ}, PosDens f g lam →
    ∀ n G a b : ℕ, 0 < n → 0 < G → a < b → b ≤ G → ∀ k : ℕ,
    (poissonSample uniformTime n) {w | countIn (Ico (gridTime f G a) (gridTime f G b)) w = k} ≤
      ENNReal.ofReal (C/(√(n*lam)*√(gridLen G a b))) := by
  obtain ⟨C, hC, h⟩ := poisson_atom_sup
  refine ⟨C, hC, fun {f g lam} hf n G a b hn hG hab hb k => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hlam := hf.pos
  have hL : 0 < gridLen G a b := div_pos (sub_pos.mpr (by exact_mod_cast hab)) hG'
  have hd : lam*gridLen G a b ≤ gridTime f G b - gridTime f G a := by
    have := hf.mass_ge (grid_le G hab.le)
    rwa [← sub_div] at this
  set d := gridTime f G b - gridTime f G a
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have e : {w | countIn (Ico (gridTime f G a) (gridTime f G b)) w = k} =
      countIn (Ico (gridTime f G a) (gridTime f G b)) ⁻¹' {k} := rfl
  have hm : uniformTime (Ico (gridTime f G a) (gridTime f G b)) = ENNReal.ofReal d := by
    unfold uniformTime
    rw [measure_congr Ico_ae_eq_Ioc, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc (gridTime_mem hf.toDens hG (hab.le.trans hb)).1
        (gridTime_mem hf.toDens hG hb).2), Real.volume_Ioc]
  rw [e, ← Measure.map_apply (measurable_countIn measurableSet_Ico) (measurableSet_singleton k),
    countIn_law uniformTime n measurableSet_Ico, hm]
  set r : ℝ≥0 := (n:ℝ≥0)*(ENNReal.ofReal d).toNNReal
  have hr : (r:ℝ) = n*d := by
    unfold r
    rw [NNReal.coe_mul, NNReal.coe_natCast]
    congr 1
    exact Real.coe_toNNReal _ hd0.le
  have hr0 : 0 < r := by rw [← NNReal.coe_pos, hr]; positivity
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  refine (h r hr0 k).trans ?_
  rw [← sqrt_mul (by positivity), hr]
  refine div_le_div_of_nonneg_left (by linarith) (by positivity) (sqrt_le_sqrt ?_)
  rw [mul_assoc]; gcongr

/-- The number of admissible counts for the next bin. -/
theorem count_next (hf : Dens f g) (hG : 0 < G) (n M : ℕ) {P Q : ℕ × ℕ} {c : ℕ} (hPQ : P.1 < Q.1)
    (hc : Q.1 < c) :
    (((Finset.range M).filter fun t => Mergeable f n G P Q (c,t)).card:ℝ) ≤
      2*n*(gridLen G Q.1 c*√(gridLen G P.1 c * gridE g G P.1 c)) + 1 := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hq : (0:ℝ) < (Q.1:ℝ)-P.1 := sub_pos.mpr (by exact_mod_cast hPQ)
  have hd : (0:ℝ) < (c:ℝ)-Q.1 := sub_pos.mpr (by exact_mod_cast hc)
  have hs : (0:ℝ) < (c:ℝ)-P.1 := by linarith
  set D := chordDev f ((P.1:ℝ)/G) ((Q.1:ℝ)/G) ((c:ℝ)/G) with hDdef
  set W := 2*(n*((c:ℝ)-P.1))*D with hW
  have hD : |D| ≤ ((Q.1:ℝ)-P.1)/G*(gridLen G Q.1 c)/(gridLen G P.1 c) *
      √(gridLen G P.1 c * gridE g G P.1 c) := by
    have h := chordDev_le hf (div_lt_div_of_pos_right (Nat.cast_lt (α := ℝ).mpr hPQ) hG')
      (div_lt_div_of_pos_right (Nat.cast_lt (α := ℝ).mpr hc) hG')
    simp only [← sub_div] at h
    exact h
  let x := (Q.2:ℝ) + (((Q.2:ℝ)-P.2)*((c:ℝ)-Q.1) + min 0 W)/((Q.1:ℝ)-P.1)
  have hcard := card_nat_between M x (|W|/((Q.1:ℝ)-P.1)) (by positivity)
  refine le_trans ?_ (hcard.trans (add_le_add ?_ le_rfl))
  · refine Nat.cast_le.mpr (Finset.card_le_card fun t ht => ?_)
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    change 0 ≤ _*(W-_) at h1
    dsimp only at h1
    set r := ((t:ℝ)-Q.2)*((Q.1:ℝ)-P.1) - ((Q.2:ℝ)-P.2)*((c:ℝ)-Q.1) with hr
    have h2 : min 0 W ≤ r ∧ r ≤ min 0 W + |W| := by
      rcases le_total 0 W with h | h
      · rw [min_eq_left h, abs_of_nonneg h]
        constructor <;> by_contra! h' <;> nlinarith
      · rw [min_eq_right h, abs_of_nonpos h]
        constructor <;> by_contra! h' <;> nlinarith
    refine Finset.mem_filter.mpr ⟨ht, ?_, ?_⟩
    · unfold x
      rw [← le_sub_iff_add_le', div_le_iff₀ hq]; linarith [h2.1]
    · unfold x
      rw [add_assoc, ← add_div, ← sub_le_iff_le_add', le_div_iff₀ hq]; linarith [h2.2]
  · rw [div_le_iff₀ hq, hW, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hD (by positivity)).trans (le_of_eq ?_)
    unfold gridLen
    field_simp

/-- **One continuation step.** For any f with inf f ≥ lam the weights of the next bins add up to at
most 8 C √c. -/
theorem step_total (hf : PosDens f g lam) (hn : 0 < n) (hG : 0 < G) {C c : ℝ} (hC : 0 ≤ C)
    (hc : 0 < c) (P Q : ℕ × ℕ) (hPQ : P.1 < Q.1) :
    ∑ R ∈ (Finset.range (G+1) ×ˢ Finset.range (n+1)).filter
        (fun R => Q.1 < R.1 ∧ Mergeable f n G P Q R),
      (1/16:ℝ)^(level g (c*lam/(G^2*n)) (c*n*lam/G^2) G P.1 R.1) *
        (C/(√(n*lam)*√(gridLen G Q.1 R.1))) ≤ 8*C*√c := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hlam := hf.pos
  have hs : 0 < √(n*lam) := by positivity
  set lv := level g (c*lam/(G^2*n)) (c*n*lam/G^2) G P.1
  rw [Finset.sum_filter, Finset.sum_product]
  have hsub : ∑ x ∈ Finset.range (G+1), ∑ t ∈ Finset.range (n+1),
      (if Q.1 < x ∧ Mergeable f n G P Q (x,t) then
        (1/16:ℝ)^(lv x) * (C/(√(n*lam)*√(gridLen G Q.1 x))) else 0) ≤
      ∑ x ∈ Finset.Ioc Q.1 G, C/√(n*lam)*((1/16:ℝ)^(lv x) * (1/√(gridLen G Q.1 x) +
        2*n*(√(gridLen G Q.1 x)*√(gridLen G P.1 x * gridE g G P.1 x)))) := by
    have e : Finset.Ioc Q.1 G = (Finset.range (G+1)).filter (Q.1 < ·) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_range]; omega
    rw [e, Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    split
    swap
    · next h => simp [h]
    next h =>
    simp only [h, true_and]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hL : 0 < gridLen G Q.1 x := div_pos (sub_pos.mpr (by exact_mod_cast h)) hG'
    refine (mul_le_mul_of_nonneg_right (count_next hf.toDens hG n (n+1) hPQ h)
      (by positivity)).trans (le_of_eq ?_)
    have hy : 0 < √(gridLen G Q.1 x) := by positivity
    have e2 : gridLen G Q.1 x = √(gridLen G Q.1 x)*√(gridLen G Q.1 x) :=
      (mul_self_sqrt hL.le).symm
    set y := √(gridLen G Q.1 x)
    rw [e2]
    field_simp
    ring
  refine hsub.trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (level_total hG (by positivity) (by positivity) hf.sq
    (by positivity : (0:ℝ) ≤ 2*n) hPQ.le G) (by positivity)).trans (le_of_eq ?_)
  have e1 : √(c*n*lam/G^2) = √c*√(n*lam)/G := by
    rw [sqrt_div (by positivity), sqrt_sq hG'.le, mul_assoc, sqrt_mul hc.le]
  have e2 : √(c*lam/(G^2*n)) = √c*√(n*lam)/(G*n) := by
    rw [show c*lam/(G^2*n) = c*(n*lam)/(G*n)^2 by field_simp, sqrt_div (by positivity),
      sqrt_sq (by positivity), sqrt_mul hc.le]
  rw [e1, e2]
  field_simp
  ring

end OracleCount.GridH1
