module
public import RegularSecond.Spline.Pair

/-! # Moment bounds for grids on a polynomial-size list

The fourth moment suffices for the integer menu. Here the number of
grid points grows faster. We bound any fixed even moment by adding one
observation at a time, both for sums and for degenerate pair sums. -/

open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open Spline

/-- A bound on the coefficient of the quadratic remainder. -/
def coeff (p : ℕ) : ℝ := (2:ℝ)^p

private theorem expansion {p : ℕ} {x y M : ℝ} (hp : 2 ≤ p)
    (hx : |x| ≤ M) (hy : |y| ≤ M) :
    (x+y)^p ≤ x^p + p*x^(p-1)*y + coeff p * (M^(p-2) * y^2) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hx
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_comm 2 q]
  have h : ∑ k ∈ Finset.range (q+2+1), ((q+2).choose k:ℝ) = coeff (q+2) := by
    simpa [coeff] using (add_pow (1:ℝ) 1 (q+2)).symm.trans
      (show ((1:ℝ)+1)^(q+2) = 2^(q+2) by norm_num)
  have he : ∑ k ∈ Finset.range (q+1), ((q+2).choose (k+1+1):ℝ) ≤ coeff (q+2) := by
    rw [← h,Finset.sum_range_succ' _ (q+2),Finset.sum_range_succ' _ (q+1)]
    linarith [Nat.cast_nonneg (α := ℝ) ((q+2).choose (0+1)),Nat.cast_nonneg (α := ℝ) ((q+2).choose 0)]
  rw [add_comm x y,add_pow,Finset.sum_range_succ',Finset.sum_range_succ']
  simp only [zero_add,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,mul_one,
    Nat.choose_one_right,Nat.cast_add,Nat.cast_ofNat,pow_one]
  rw [show q + 2 - 2 = q by omega]
  have hu := mul_le_mul_of_nonneg_right he (show 0 ≤ M^q*y^2 by positivity)
  rw [Finset.sum_mul] at hu
  suffices h' : ∑ k ∈ Finset.range (q+1), y^(k+1+1)*x^(q+2-(k+1+1))*
      ((q+2).choose (k+1+1):ℝ) ≤ coeff (q+2) * (M^q*y^2) by linarith
  refine le_trans (Finset.sum_le_sum fun k hk => ?_) hu
  have hk' := Finset.mem_range.mp hk
  rw [show k+1+1 = k+2 by omega,pow_add]
  calc _ ≤ |y^k * y^2 * x^(q+2-(k+2)) * ((q+2).choose (k+2):ℝ)| := le_abs_self _
       _ = ((q+2).choose (k+2):ℝ) * (|y|^k * |x|^(q+2-(k+2)) * y^2) := by
         rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow,sq_abs,Nat.abs_cast]; ring
       _ ≤ ((q+2).choose (k+2):ℝ) * (M^k * M^(q+2-(k+2)) * y^2) := by gcongr
       _ = _ := by rw [← pow_add,show k + (q+2-(k+2)) = q by omega]

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω] {P : Measure α} [IsProbabilityMeasure P]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {n p : ℕ}

theorem pow_int {g : Ω → ℝ} (hg : Measurable g) {b : ℝ} (hb : ∀ x, |g x| ≤ b) (k : ℕ) :
    Integrable (fun x => g x ^ k) μ :=
  bdd_int (b := b^k) (hg.pow_const _) fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb x) k

theorem step {A : Ω → ℝ} {D R : α × Ω → ℝ} {a d : ℝ}
    (hA : Measurable A) (hD : Measurable D)
    (ha : ∀ ω, |A ω| ≤ a) (hd : ∀ r, |D r| ≤ d) (h0 : ∀ ω, ∫ x, D (x, ω) ∂P = 0)
    (hr : Integrable R (P.prod μ))
    (he : ∀ r, (A r.2 + D r)^p ≤ A r.2 ^ p + p * (A r.2^(p-1)*D r) + coeff p * R r) :
    ∫ r, (A r.2 + D r) ^ p ∂(P.prod μ) ≤ ∫ ω, A ω ^ p ∂μ + coeff p * ∫ r, R r ∂(P.prod μ) := by
  have hA' : Measurable fun r : α × Ω => A r.2 := hA.comp measurable_snd
  have i1 : Integrable (fun r : α × Ω => A r.2 ^ p) (P.prod μ) :=
    pow_int hA' (fun r => ha r.2) _
  have i2 : Integrable (fun r : α × Ω => A r.2 ^ (p-1) * D r) (P.prod μ) :=
    bdd_int (b := a ^ (p-1) * d) (by fun_prop) fun r => by
      rw [abs_mul,abs_pow]
      have h := pow_le_pow_left₀ (abs_nonneg _) (ha r.2) (p-1)
      exact mul_le_mul h (hd r) (abs_nonneg _) ((by positivity : 0 ≤ |A r.2|^(p-1)).trans h)
  have e : ∫ r : α × Ω, A r.2 ^ (p-1) * D r ∂(P.prod μ) = 0 := by
    rw [integral_prod_symm _ i2]
    simp only [integral_const_mul,h0,mul_zero,integral_zero]
  have i3 : Integrable (fun r => (A r.2 + D r)^p) (P.prod μ) :=
    pow_int (hA'.add hD) (fun r => (abs_add_le _ _).trans (add_le_add (ha r.2) (hd r))) p
  refine (integral_mono i3 ((i1.add (i2.const_mul p)).add (hr.const_mul (coeff p))) he).trans_eq ?_
  rw [integral_add' (i1.add (i2.const_mul p)) (hr.const_mul _),integral_add' i1 (i2.const_mul _),
    integral_const_mul,integral_const_mul,e,integral_fun_snd fun ω => A ω^p]
  simp

private theorem expansion_mul {x y b : ℝ} (hp : 2 ≤ p) (he : Even p)
    (hb : 0 < b) (hy : |y| ≤ b) :
    (x+y)^p ≤ x^p + p*(x^(p-1)*y) + coeff p * ((x^p+b^p)/b^2 * y^2) := by
  let M := max |x| b
  have hm : b ≤ M := le_max_right _ _
  have hm0 := hb.trans_le hm
  refine (expansion hp (le_max_left |x| b) (hy.trans hm)).trans ?_
  rw [mul_assoc (p:ℝ)]
  have hc : 0 < coeff p := by unfold coeff; positivity
  have hl : M^(p-2) ≤ (x^p+b^p)/b^2 := by
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ M^(p-2) * M^2 := by gcongr
         _ = M^p := by rw [← pow_add,Nat.sub_add_cancel hp]
         _ ≤ _ := by
           rw [← he.pow_abs x]
           rcases le_total |x| b with h|h
           · rw [show M = b from max_eq_right h]
             exact le_add_of_nonneg_left (by positivity)
           · rw [show M = |x| from max_eq_left h]
             exact le_add_of_nonneg_right (by positivity)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hl (sq_nonneg _)) hc.le)

private theorem expansion_pair {x y T : ℝ} (hp : 2 ≤ p) (he : Even p)
    (hT : 1 ≤ T) :
    (x+y)^p ≤ x^p + p*(x^(p-1)*y) + coeff p * ((x^p+T^p*y^p)/T^2) := by
  have ht := zero_lt_one.trans_le hT
  have hc : 0 < coeff p := by unfold coeff; positivity
  by_cases hy : y = 0
  · subst y
    have := he.pow_nonneg x
    simpa [zero_pow (by omega : p ≠ 0)] using
      (show 0 ≤ coeff p * (x^p/T^2) by positivity)
  refine (expansion_mul hp he (b := T*|y|) (by positivity)
    (le_mul_of_one_le_left (abs_nonneg _) hT)).trans_eq ?_
  rw [mul_pow T,mul_pow T,he.pow_abs,sq_abs]
  field_simp

/-- The scale B can be any upper bound on both the envelope and
the standard deviation times a moment-dependent constant. -/
theorem sum_moment {φ : α → ℝ} {N : ℕ} {B : ℝ} (hp : 2 ≤ p) (he : Even p)
    (hφ : Measurable φ) (hB : 0 < B) (hb : ∀ x, |φ x| ≤ B)
    (h0 : ∫ x, φ x ∂P = 0) (hN : 0 < N)
    (hV : 2 * coeff p * N * (∫ x, φ x ^ 2 ∂P) ≤ B^2) (hn : n ≤ N) :
    ∫ X : Fin n → α, (∑ i, φ (X i))^p ∂(Measure.pi fun _ => P) ≤ B^p := by
  have hn0 : (0:ℝ) < N := by positivity
  have hc : 0 < coeff p := by unfold coeff; positivity
  suffices h : ∫ X : Fin n → α, (∑ i, φ (X i))^p ∂(Measure.pi fun _ => P) ≤
      (n:ℝ) * (B^p/N) by
    exact h.trans (by rw [← mul_div_assoc,div_le_iff₀ hn0,mul_comm (B^p)]; gcongr)
  induction n with
  | zero => simp [zero_pow (by omega : p ≠ 0)]
  | succ n ih =>
    set μ : Measure (Fin n → α) := Measure.pi fun _ => P
    let A (Y : Fin n → α) := ∑ i, φ (Y i)
    let D (r : α × (Fin n → α)) := φ r.1
    let R (r : α × (Fin n → α)) := (A r.2 ^ p+B^p)/B^2 * D r^2
    have hA : Measurable A := Finset.measurable_fun_sum _ fun i _ => hφ.comp (measurable_pi_apply i)
    have ha : ∀ Y, |A Y| ≤ n * B := sum_abs_le hb
    have iA : Integrable (fun Y => A Y ^ p) μ := pow_int hA ha _
    have hD : Measurable D := hφ.comp measurable_fst
    have hd : ∀ r, |D r| ≤ B := fun r => hb r.1
    have iR : Integrable R (P.prod μ) := by
      exact (pow_int (μ := P) hφ hb 2).mul_prod
        ((iA.add (integrable_const (B^p))).div_const (B^2)) |>.congr
        (.of_forall fun r => mul_comm _ _)
    have hj := ih (by omega)
    have hj' : ∫ Y, A Y ^ p ∂μ ≤ B^p := by
      refine hj.trans ?_
      rw [← mul_div_assoc,div_le_iff₀ hn0,mul_comm (B^p)]
      gcongr; omega
    have rbd : coeff p * (∫ r, R r ∂(P.prod μ)) ≤ B^p/N := by
      rw [integral_prod _ iR]
      simp only [R,D,integral_mul_const,integral_div,integral_add iA (integrable_const _),
        integral_const,probReal_univ,one_smul,integral_const_mul]
      have v : 0 ≤ ∫ x, φ x ^ 2 ∂P := integral_nonneg fun x => sq_nonneg _
      calc _ ≤ coeff p * (((B^p+B^p)/B^2) * (∫ x, φ x ^ 2 ∂P)) := by gcongr
           _ = (2 * coeff p * N * (∫ x, φ x ^ 2 ∂P)) * (B^p/N/B^2) := by field_simp; ring
           _ ≤ B^2 * (B^p/N/B^2) := by gcongr
           _ = _ := by field_simp
    rw [int_succ]
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Nat.cast_succ]
    simp_rw [add_comm (φ _)]
    refine (step (μ := μ) hA hD ha hd (fun _ => h0) iR
      (fun r => expansion_mul (x := A r.2) hp he hB (hd r))).trans ?_
    change ∫ Y, A Y ^ p ∂μ ≤ _ at hj
    linarith

/-- A canonical pair sum with independent-sum scale B for each
symmetrized row has scale TB, where T is of order √N. -/
theorem pair_moment {κ : α → α → ℝ} (hκ : Measurable (Function.uncurry κ))
    {b B T : ℝ} {N : ℕ} (hp : 2 ≤ p) (he : Even p)
    (hb : ∀ x y, |κ x y| ≤ b) (h1 : ∀ y, ∫ x, κ x y ∂P = 0)
    (h2 : ∀ x, ∫ y, κ x y ∂P = 0) (hN : 0 < N) (hT : 1 ≤ T)
    (hT' : 2 * coeff p * N ≤ T^2) (hB : 0 < B) (hb' : 2*b ≤ B)
    (hV : ∀ x, 2 * coeff p * N * (∫ y, (κ x y + κ y x)^2 ∂P) ≤ B^2) :
    ∫ X : Fin N → α, pairSum κ X ^ p ∂(Measure.pi fun _ => P) ≤ (T*B)^p := by
  have hn0 : (0:ℝ) < N := by positivity
  have ht := zero_lt_one.trans_le hT
  have hc : 0 < coeff p := by unfold coeff; positivity
  have hms (x : α) : Measurable fun y => κ x y + κ y x :=
    (hκ.comp measurable_prodMk_left).add (hκ.comp measurable_prodMk_right)
  have hiL (y : α) : Integrable (fun x => κ x y) P :=
    bdd_int (hκ.comp measurable_prodMk_right) fun x => hb x y
  have hiR (x : α) : Integrable (fun y => κ x y) P :=
    bdd_int (hκ.comp measurable_prodMk_left) fun y => hb x y
  have hs0 (x : α) : ∫ y, (κ x y + κ y x) ∂P = 0 := by
    rw [integral_add (hiR x) (hiL x), h1, h2, add_zero]
  have hpm (n : ℕ) : Measurable fun Y : Fin n → α => pairSum κ Y := by
    unfold pairSum
    refine Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ => ?_
    split_ifs
    · exact measurable_const
    · have h3 : Measurable fun Y : Fin n → α => (Y i, Y j) := by fun_prop
      exact hκ.comp h3
  have key (n : ℕ) (hn : n ≤ N) :
      ∫ X : Fin n → α, pairSum κ X ^ p ∂(Measure.pi fun _ => P) ≤
        n*((T*B)^p/N) := by
    induction n with
    | zero => simp [pairSum,zero_pow (by omega : p ≠ 0)]
    | succ n ih =>
      have ih := ih (by omega)
      set μ : Measure (Fin n → α) := Measure.pi fun _ => P
      set D : α × (Fin n → α) → ℝ := fun p => ∑ i, (κ p.1 (p.2 i) + κ (p.2 i) p.1) with hD
      have hDm : Measurable D := by
        refine Finset.measurable_fun_sum _ fun i _ => ?_
        have h3 : Measurable fun p : α × (Fin n → α) => p.2 i := by fun_prop
        exact (hκ.comp (measurable_fst.prodMk h3)).add (hκ.comp (h3.prodMk measurable_fst))
      have hbs (x y : α) : |κ x y + κ y x| ≤ 2 * b :=
        (abs_add_le _ _).trans (by linarith [hb x y, hb y x])
      have hDb (p : α × (Fin n → α)) : |D p| ≤ n * (2 * b) := sum_abs_le (hbs p.1) p.2

      have hD0 (Y : Fin n → α) : ∫ x, D (x, Y) ∂P = 0 := by
        simp only [D]
        have h4 (y : α) : Integrable (fun x => κ x y + κ y x) P := (hiL y).add (hiR y)
        rw [integral_finsetSum _ fun i _ => h4 (Y i)]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [integral_add (hiL _) (hiR _), h1, h2, add_zero]
      have iD := pow_int (μ := P.prod μ) hDm hDb p
      have hDp : ∫ r, D r ^ p ∂(P.prod μ) ≤ B^p := by
        rw [integral_prod _ iD]
        refine (integral_mono iD.integral_prod_left (integrable_const (B^p))
          (fun x => sum_moment hp he (hms x) hB (fun y => (hbs x y).trans hb')
            (hs0 x) hN (hV x) (by omega : n ≤ N))).trans_eq ?_
        simp
      let R (r : α × (Fin n → α)) := (pairSum κ r.2 ^ p + T^p * D r ^ p) / T^2
      have iA : Integrable (fun r : α × (Fin n → α) => pairSum κ r.2 ^ p) (P.prod μ) :=
        pow_int ((hpm n).comp measurable_snd) (fun r => pairSum_abs hb r.2) p
      have iR : Integrable R (P.prod μ) := (iA.add (iD.const_mul _)).div_const _
      have hj' : ∫ Y, pairSum κ Y ^ p ∂μ ≤ (T*B)^p := by
        refine ih.trans ?_
        rw [← mul_div_assoc,div_le_iff₀ hn0,mul_comm ((T*B)^p)]
        gcongr; omega
      have rbd : coeff p * (∫ r, R r ∂(P.prod μ)) ≤ (T*B)^p/N := by
        unfold R
        rw [integral_div,integral_add iA (iD.const_mul _),integral_const_mul,
          integral_fun_snd fun Y => pairSum κ Y ^ p]
        simp only [probReal_univ,one_smul]
        calc _ ≤ coeff p * (((T*B)^p + T^p*B^p) / T^2) := by gcongr
             _ = 2 * coeff p * N * ((T*B)^p/N/T^2) := by rw [mul_pow]; field_simp; ring
             _ ≤ T^2 * ((T*B)^p/N/T^2) := by gcongr
             _ = _ := by field_simp
      rw [int_succ]
      simp only [pairSum_cons,Nat.cast_succ]
      refine (step (μ := μ) (hpm n) hDm (pairSum_abs hb) hDb hD0 iR
        (fun r => expansion_pair (x := pairSum κ r.2) (y := D r) hp he hT)).trans ?_
      rw [add_mul,one_mul]
      exact add_le_add ih rbd
  refine (key N le_rfl).trans_eq ?_
  field_simp

end OracleCount.RegularSecond.Continuous
