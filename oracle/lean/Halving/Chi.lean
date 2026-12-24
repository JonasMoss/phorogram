module

public import Halving.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # A table for the square of a normal variable

F(t) = P(Y² ≤ t) grows between s and t by at least √(2/π)(√t-√s)exp(-t/2) and by at most
√(2/π)(√t-√s)exp(-s/2) (`chi_inc`). The tables `tabLo` and `tabUp` add these up on the grid ℕ/512 in
exact arithmetic with rounding to the safe side. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Halving

theorem ioc_real {u v : ℝ} (huv : u ≤ v) :
    (gaussianReal 0 1).real (Ioc u v) = ∫ y in u..v, gaussianPDFReal 0 1 y := by
  rw [intervalIntegral.integral_of_le huv, measureReal_def,
    gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
  exact integral_nonneg fun y => gaussianPDFReal_nonneg _ _ _

theorem pdf_eq (y : ℝ) : gaussianPDFReal 0 1 y = (√(2*Real.pi))⁻¹ * Real.exp (-y^2/2) := by
  simp [gaussianPDFReal]

theorem pdf_ioc {u v lo up : ℝ} (huv : u ≤ v) (h1 : ∀ y ∈ Icc u v, lo ≤ y^2 ∧ y^2 ≤ up) :
    (√(2*Real.pi))⁻¹ * ((v-u)*Real.exp (-up/2)) ≤ (gaussianReal 0 1).real (Ioc u v) ∧
    (gaussianReal 0 1).real (Ioc u v) ≤ (√(2*Real.pi))⁻¹ * ((v-u)*Real.exp (-lo/2)) := by
  have i : IntervalIntegrable (gaussianPDFReal 0 1) volume u v :=
    (integrable_gaussianPDFReal 0 1).intervalIntegrable
  rw [ioc_real huv]
  constructor
  · have := intervalIntegral.integral_mono_on huv (intervalIntegrable_const
      (c := (√(2*Real.pi))⁻¹ * Real.exp (-up/2))) i fun y hy => by
        rw [pdf_eq]; gcongr; linarith [(h1 y hy).2]
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  · have := intervalIntegral.integral_mono_on huv i (intervalIntegrable_const
      (c := (√(2*Real.pi))⁻¹ * Real.exp (-lo/2))) fun y hy => by
        rw [pdf_eq]; gcongr; linarith [(h1 y hy).1]
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith

/-- The growth of the distribution function of Y². -/
theorem chi_inc {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    √(2/Real.pi) * ((√t-√s)*Real.exp (-t/2)) ≤ chi t - chi s ∧
    chi t - chi s ≤ √(2/Real.pi) * ((√t-√s)*Real.exp (-s/2)) := by
  have hn := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have hr : √s ≤ √t := Real.sqrt_le_sqrt hst
  have h0 := Real.sqrt_nonneg s
  have es := Real.sq_sqrt hs
  have et := Real.sq_sqrt (hs.trans hst)
  have b1 := pdf_ioc (lo := s) (up := t) hr fun y hy =>
    ⟨es ▸ pow_le_pow_left₀ h0 hy.1 2, et ▸ pow_le_pow_left₀ (h0.trans hy.1) hy.2 2⟩
  have b2 := pdf_ioc (lo := s) (up := t) (neg_le_neg hr) fun y hy => by
    have h1 : √s ≤ -y := by linarith [hy.2]
    have h2 : -y ≤ √t := by linarith [hy.1]
    have e : (-y)^2 = y^2 := by ring
    rw [← e]
    exact ⟨es ▸ pow_le_pow_left₀ h0 h1 2, et ▸ pow_le_pow_left₀ (h0.trans h1) h2 2⟩
  have c (r : ℝ) (hr : 0 ≤ r) : chi r = (gaussianReal 0 1).real (Ioc (-√r) √r) := by
    rw [measureReal_congr (Ioc_ae_eq_Icc (α := ℝ))]
    rw [chi]; congr 1; ext y
    exact (Real.sq_le hr)
  have dj : (gaussianReal 0 1).real (Ioc (-√t) √t) = (gaussianReal 0 1).real (Ioc (-√t) (-√s)) +
      (gaussianReal 0 1).real (Ioc (-√s) √s) + (gaussianReal 0 1).real (Ioc √s √t) := by
    rw [← Ioc_union_Ioc_eq_Ioc (b := √s) (by linarith) hr,
      measureReal_union (by rw [disjoint_left]; exact fun y h1 h2 => not_lt.2 h1.2 h2.1)
        measurableSet_Ioc, ← Ioc_union_Ioc_eq_Ioc (b := -√s) (by linarith) (by linarith),
      measureReal_union (by rw [disjoint_left]; exact fun y h1 h2 => not_lt.2 h1.2 h2.1)
        measurableSet_Ioc]
  have e : √(2/Real.pi) = 2*(√(2*Real.pi))⁻¹ := by
    have hp := Real.pi_pos
    rw [← Real.sqrt_inv, show 2/Real.pi = 2^2*(2*Real.pi)⁻¹ by field_simp,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [c t (hs.trans hst), c s hs, dj, e]
  have e2 : -√s - -√t = √t-√s := by ring
  rw [e2] at b2
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-! ### Constants -/

/-- √(2/(512π)). -/
def kap : ℝ := √(1/(256*Real.pi))
def rho : ℝ := Real.exp (-1/1024)

theorem kap_bounds : (38770812960:ℝ) ≤ M*kap ∧ M*kap ≤ 38770812962 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hp := Real.pi_pos
  have e : (M:ℝ)*kap = √(M^2/(256*Real.pi)) := by
    rw [kap, ← Real.sqrt_sq (Nat.cast_nonneg M), ← Real.sqrt_mul (by positivity),
      Real.sqrt_sq (Nat.cast_nonneg M)]
    congr 1; ring
  rw [e]
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by positivity), M]; norm_num; linarith
  · refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by positivity), M]; norm_num; linarith

theorem rho_bounds : (1098438410069:ℝ) ≤ M*rho ∧ M*rho ≤ 1098438410070 := by
  have h := Real.exp_bound (x := -1/1024) (by norm_num [abs_div]) (n := 6) (by norm_num)
  rw [abs_le] at h
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_div] at h
  rw [rho, M]
  norm_num
  constructor <;> linarith [h.1, h.2]

theorem kap_nonneg : 0 ≤ kap := Real.sqrt_nonneg _
theorem rho_pos : 0 < rho := Real.exp_pos _

/-- The growth on the grid. -/
theorem grid_inc (k : ℕ) :
    kap * ((√(k+1:ℕ)-√k)*rho^(k+1)) ≤ chi ((k+1:ℕ)*(1/512)) - chi (k*(1/512)) ∧
    chi ((k+1:ℕ)*(1/512)) - chi (k*(1/512)) ≤ kap * ((√(k+1:ℕ)-√k)*rho^k) := by
  have h := chi_inc (s := k*(1/512)) (t := (k+1:ℕ)*(1/512)) (by positivity) (by push_cast; linarith)
  have hp := Real.pi_pos
  have e1 (j : ℕ) : Real.exp (-(j*(1/512))/2) = rho^j := by
    rw [rho, ← Real.exp_natCast_mul]; congr 1; ring
  have e2 : √(2/Real.pi) * √(1/512) = kap := by
    rw [kap, ← Real.sqrt_mul (by positivity)]; congr 1; field_simp; norm_num
  have e3 (j : ℕ) : √((j:ℝ)*(1/512)) = √j*√(1/512) := Real.sqrt_mul (Nat.cast_nonneg j) _
  rw [e1, e1, e3, e3] at h
  have e4 (z : ℝ) : √(2/Real.pi) * ((√(k+1:ℕ)*√(1/512) - √k*√(1/512))*z) =
      kap * ((√(k+1:ℕ)-√k)*z) := by rw [← e2]; ring
  rw [e4, e4] at h
  exact h

/-! ### Square roots -/

/-- One step of Newton's method, rounded up. -/
def nxt (n q : ℕ) : ℕ := (q + n/q)/2+1

def root (n q : ℕ) : ℕ := nxt n (nxt n (nxt n (nxt n (nxt n (q+M)))))

theorem nxt_ge (n : ℕ) {q : ℕ} (hq : 0 < q) : √(n:ℝ) ≤ nxt n q := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.2 hq
  have h1 : (n:ℝ)/q < (n/q:ℕ) + 1 := by
    rw [div_lt_iff₀ hq']
    rw [add_mul, one_mul]
    exact_mod_cast Nat.lt_div_mul_add hq
  have h2 : ((q + n/q : ℕ):ℝ) < 2*nxt n q := by
    rw [nxt]
    exact_mod_cast (by omega : q + n/q < 2*((q + n/q)/2+1))
  have h3 : ((q + n/q : ℕ):ℝ) + 1 ≤ 2*nxt n q := by exact_mod_cast h2
  push_cast at h3
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h4 : (q:ℝ) + n/q ≤ 2*nxt n q := by linarith
  have h5 : (q:ℝ)*(n/q) = n := by field_simp
  have h6 : 0 ≤ (n:ℝ)/q := by positivity
  nlinarith [sq_nonneg ((q:ℝ) - n/q), pow_le_pow_left₀ (by positivity) h4 2]

theorem root_pos (n q : ℕ) : 0 < root n q := Nat.succ_pos _

theorem root_ge (k q : ℕ) : (M:ℝ)*√k ≤ root (k*M*M) q := by
  have h := nxt_ge (k*M*M) (q := nxt (k*M*M) (nxt (k*M*M) (nxt (k*M*M) (nxt (k*M*M) (q+M)))))
    (Nat.succ_pos _)
  have e : √((k*M*M:ℕ):ℝ) = M*√k := by
    push_cast
    rw [show (k:ℝ)*M*M = M^2*k by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rwa [e] at h

theorem div_le_root {k q : ℕ} (h : (M:ℝ)*√k ≤ q) : ((k*M*M/q:ℕ):ℝ) ≤ M*√k := by
  refine Nat.cast_div_le.trans ?_
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) k)
  have h0 : 0 ≤ (M:ℝ)*√k := by positivity
  refine div_le_of_le_mul₀ (by positivity) h0 ?_
  push_cast
  calc (k:ℝ)*M*M = (M*√k)*(M*√k) := by linear_combination -(M:ℝ)^2*hs
    _ ≤ _ := mul_le_mul_of_nonneg_left h h0

/-! ### Tables -/

/-- Arguments: number of steps, k, M ρᵏ, M √k, the entry. -/
def tabLo : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _, acc => [acc]
  | m+1, k, R, q, acc =>
    acc :: tabLo m (k+1) (R*1098438410069/M) (root ((k+1)*M*M) q)
      (acc + 38770812960*((k+1)*M*M/(root ((k+1)*M*M) q) - q)*(R*1098438410069/M)/(M*M))

def tabUp : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _, acc => [acc]
  | m+1, k, R, q, acc =>
    acc :: tabUp m (k+1) (R*1098438410070/M+1) (root ((k+1)*M*M) q)
      (Nat.min M (acc + (38770812962*(root ((k+1)*M*M) q - k*M*M/q)*R/(M*M)+1)))

theorem M_pos : (0:ℝ) < M := by rw [M]; norm_num

theorem tabLo_spec (m k R q acc : ℕ) (h1 : (R:ℝ) ≤ M*rho^k) (h2 : (M:ℝ)*√k ≤ q)
    (h3 : (acc:ℝ) ≤ M*chi (k*(1/512))) : (tabLo m k R q acc).length = m+1 ∧
      (tabLo m k R q acc).getD 0 0 = acc ∧
      (∀ i < m+1, ((tabLo m k R q acc).getD i 0 : ℝ) ≤ M*chi ((k+i:ℕ)*(1/512))) ∧
      ∀ i < m, (tabLo m k R q acc).getD i 0 ≤ (tabLo m k R q acc).getD (i+1) 0 := by
  induction m generalizing k R q acc with
  | zero =>
    refine ⟨rfl, rfl, fun i hi => ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    rw [Nat.lt_one_iff.1 hi]; exact h3
  | succ m ih =>
    have hM := M_pos
    set R' := R*1098438410069/M with hR
    set q' := root ((k+1)*M*M) q with hq
    set acc' := acc + 38770812960*((k+1)*M*M/q' - q)*R'/(M*M) with ha
    have g1 : (R':ℝ) ≤ M*rho^(k+1) := by
      refine Nat.cast_div_le.trans ?_
      rw [div_le_iff₀ hM]; push_cast
      calc (R:ℝ)*1098438410069 ≤ (M*rho^k)*(M*rho) :=
            mul_le_mul h1 rho_bounds.1 (by norm_num) (by have := rho_pos; positivity)
        _ = _ := by ring
    have g2 : (M:ℝ)*√(k+1:ℕ) ≤ q' := root_ge (k+1) q
    have g3 : (acc':ℝ) ≤ M*chi ((k+1:ℕ)*(1/512)) := by
      have r0 : 0 ≤ √(k+1:ℕ) - √k := sub_nonneg.2 (Real.sqrt_le_sqrt (by push_cast; linarith))
      have a1 : (((k+1)*M*M/q' - q : ℕ):ℝ) ≤ M*(√(k+1:ℕ) - √k) := by
        rcases le_total q ((k+1)*M*M/q') with h | h
        · rw [Nat.cast_sub h]; linarith [div_le_root g2]
        · rw [Nat.sub_eq_zero_of_le h]; simp
      have a2 : ((38770812960*((k+1)*M*M/q' - q)*R'/(M*M) : ℕ):ℝ) ≤
          M*(kap * ((√(k+1:ℕ)-√k)*rho^(k+1))) := by
        refine Nat.cast_div_le.trans ?_
        push_cast
        rw [div_le_iff₀ (by positivity)]
        have := kap_nonneg; have := rho_pos
        calc _ ≤ (M*kap)*(M*(√(k+1:ℕ) - √k))*(M*rho^(k+1)) := by
              refine mul_le_mul (mul_le_mul kap_bounds.1 ?_ (by positivity) (by positivity)) g1
                (by positivity) (by positivity)
              exact_mod_cast a1
          _ = _ := by push_cast; ring
      have a3 := mul_le_mul_of_nonneg_left (grid_inc k).1 hM.le
      rw [ha]; push_cast at a2 a3 h3 ⊢
      linarith
    obtain ⟨i1, i2, i3, i4⟩ := ih (k+1) R' q' acc' g1 g2 g3
    refine ⟨by rw [tabLo, List.length_cons, i1], rfl, fun i hi => ?_, fun i hi => ?_⟩
    · cases i with
      | zero => exact h3
      | succ i =>
        rw [tabLo, List.getD_cons_succ, show k+(i+1) = k+1+i by ring]
        exact i3 i (by omega)
    · cases i with
      | zero =>
        rw [tabLo, List.getD_cons_zero, List.getD_cons_succ, i2]
        exact Nat.le_add_right _ _
      | succ i =>
        rw [tabLo, List.getD_cons_succ, List.getD_cons_succ]
        exact i4 i (by omega)

theorem tabUp_spec (m k R q acc : ℕ) (h1 : (M:ℝ)*rho^k ≤ R) (h2 : (M:ℝ)*√k ≤ q)
    (h3 : (M:ℝ)*chi (k*(1/512)) ≤ acc) (h4 : acc ≤ M) : (tabUp m k R q acc).length = m+1 ∧
      (tabUp m k R q acc).getD 0 0 = acc ∧
      (∀ i < m+1, (M:ℝ)*chi ((k+i:ℕ)*(1/512)) ≤ ((tabUp m k R q acc).getD i 0 : ℝ)) ∧
      (∀ i < m, (tabUp m k R q acc).getD i 0 ≤ (tabUp m k R q acc).getD (i+1) 0) ∧
      ∀ i < m+1, (tabUp m k R q acc).getD i 0 ≤ M := by
  induction m generalizing k R q acc with
  | zero =>
    refine ⟨rfl, rfl, fun i hi => ?_, fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => ?_⟩ <;>
    rw [Nat.lt_one_iff.1 hi]
    exacts [h3, h4]
  | succ m ih =>
    have hM := M_pos
    set R' := R*1098438410070/M+1 with hR
    set q' := root ((k+1)*M*M) q with hq
    set D := 38770812962*(q' - k*M*M/q)*R/(M*M)+1 with hD
    set acc' := Nat.min M (acc + D) with ha
    have div_lt (a b : ℕ) (hb : (0:ℝ) < b) : (a:ℝ)/b ≤ (a/b+1:ℕ) := by
      rw [div_le_iff₀ hb]
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact_mod_cast (Nat.lt_div_mul_add (a := a) (Nat.cast_pos.1 hb)).le
    have g1 : (M:ℝ)*rho^(k+1) ≤ R' := by
      refine le_trans ?_ (div_lt _ _ hM)
      rw [le_div_iff₀ hM]; push_cast
      calc _ = (M*rho^k)*(M*rho) := by ring
        _ ≤ _ := mul_le_mul h1 rho_bounds.2 (by have := rho_pos; positivity) (by positivity)
    have g2 : (M:ℝ)*√(k+1:ℕ) ≤ q' := root_ge (k+1) q
    have g3 : (M:ℝ)*chi ((k+1:ℕ)*(1/512)) ≤ acc' := by
      have r0 : 0 ≤ √(k+1:ℕ) - √k := sub_nonneg.2 (Real.sqrt_le_sqrt (by push_cast; linarith))
      have a1 : (M:ℝ)*(√(k+1:ℕ) - √k) ≤ ((q' - k*M*M/q : ℕ):ℝ) := by
        have h : q' ≤ (q' - k*M*M/q) + k*M*M/q := by omega
        have h' : (q':ℝ) ≤ ((q' - k*M*M/q : ℕ):ℝ) + (k*M*M/q:ℕ) := by exact_mod_cast h
        linarith [div_le_root h2]
      have a2 : M*(kap * ((√(k+1:ℕ)-√k)*rho^k)) ≤ (D:ℝ) := by
        refine le_trans ?_ (div_lt _ _ (by push_cast; positivity))
        push_cast
        rw [le_div_iff₀ (by positivity)]
        have := kap_nonneg; have := rho_pos
        calc _ = (M*kap)*(M*(√(k+1:ℕ) - √k))*(M*rho^k) := by push_cast; ring
          _ ≤ _ := by
              refine mul_le_mul (mul_le_mul kap_bounds.2 ?_ (by positivity) (by positivity)) h1
                (by positivity) (by positivity)
              exact_mod_cast a1
      have a3 := mul_le_mul_of_nonneg_left (grid_inc k).2 hM.le
      have a4 : (M:ℝ)*chi ((k+1:ℕ)*(1/512)) ≤ (acc+D:ℕ) := by push_cast at a2 a3 h3 ⊢; linarith
      have a5 : (M:ℝ)*chi ((k+1:ℕ)*(1/512)) ≤ M := mul_le_of_le_one_right hM.le measureReal_le_one
      rw [ha]
      change _ ≤ ((min M (acc+D) : ℕ):ℝ)
      rw [Nat.cast_min]; exact le_min a5 a4
    have g4 : acc' ≤ M := Nat.min_le_left _ _
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (k+1) R' q' acc' g1 g2 g3 g4
    refine ⟨by rw [tabUp, List.length_cons, i1], rfl, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · cases i with
      | zero => exact h3
      | succ i =>
        rw [tabUp, List.getD_cons_succ, show k+(i+1) = k+1+i by ring]
        exact i3 i (by omega)
    · cases i with
      | zero =>
        rw [tabUp, List.getD_cons_zero, List.getD_cons_succ, i2]
        exact Nat.le_min.2 ⟨h4, Nat.le_add_right _ _⟩
      | succ i =>
        rw [tabUp, List.getD_cons_succ, List.getD_cons_succ]
        exact i4 i (by omega)
    · cases i with
      | zero => exact h4
      | succ i => rw [tabUp, List.getD_cons_succ]; exact i5 i (by omega)

/-- Lower bounds for F(k/512), k ≤ 700. -/
def FL : List ℕ := tabLo 700 0 M 0 0
/-- Upper bounds for F((k+1)/512), k < 2200. -/
def FU : List ℕ := (tabUp 2200 0 M 0 0).tail

theorem FL_length : FL.length = 701 := (tabLo_spec 700 0 M 0 0 (by simp) (by simp)
  (by simp [chi_zero])).1

theorem FL_le (k : ℕ) (hk : k < FL.length) : (FL.getD k 0 : ℝ) ≤ M*chi (k*(1/512)) := by
  have := (tabLo_spec 700 0 M 0 0 (by simp) (by simp) (by simp [chi_zero])).2.2.1 k
    (by rwa [FL_length] at hk)
  rwa [zero_add] at this

theorem FL_tab : Tab FL := by
  refine ⟨fun k hk => (tabLo_spec 700 0 M 0 0 (by simp) (by simp) (by simp [chi_zero])).2.2.2 k
    (by rw [FL_length] at hk; omega), fun k => ?_⟩
  rcases lt_or_ge k FL.length with h | h
  · have : (FL.getD k 0 : ℝ) ≤ M :=
      (FL_le k h).trans (mul_le_of_le_one_right M_pos.le measureReal_le_one)
    exact_mod_cast this
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; exact Nat.zero_le _

theorem FU_spec : (tabUp 2200 0 M 0 0).length = 2200+1 ∧ (tabUp 2200 0 M 0 0).getD 0 0 = 0 ∧
    (∀ i < 2200+1, (M:ℝ)*chi ((0+i:ℕ)*(1/512)) ≤ ((tabUp 2200 0 M 0 0).getD i 0 : ℝ)) ∧
    (∀ i < 2200, (tabUp 2200 0 M 0 0).getD i 0 ≤ (tabUp 2200 0 M 0 0).getD (i+1) 0) ∧
    ∀ i < 2200+1, (tabUp 2200 0 M 0 0).getD i 0 ≤ M :=
  tabUp_spec 2200 0 M 0 0 (by simp) (by simp) (by simp [chi_zero]) (Nat.zero_le _)

theorem FU_length : FU.length = 2200 := by rw [FU, List.length_tail, FU_spec.1]

theorem FU_get (k : ℕ) : FU.getD k 0 = (tabUp 2200 0 M 0 0).getD (k+1) 0 := by
  rw [FU, List.getD_eq_getElem?_getD, List.getElem?_tail, List.getD_eq_getElem?_getD]

theorem FU_ge (k : ℕ) (hk : k < FU.length) : M*chi ((k+1:ℕ)*(1/512)) ≤ (FU.getD k 0 : ℝ) := by
  rw [FU_length] at hk
  have := FU_spec.2.2.1 (k+1) (by omega)
  rwa [zero_add, ← FU_get] at this

theorem FU_tab : Tab FU := by
  refine ⟨fun k hk => ?_, fun k => ?_⟩
  · rw [FU_length] at hk
    rw [FU_get, FU_get]; exact FU_spec.2.2.2.1 (k+1) (by omega)
  rcases lt_or_ge k FU.length with h | h
  · rw [FU_length] at h; rw [FU_get]; exact FU_spec.2.2.2.2 (k+1) (by omega)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; exact Nat.zero_le _

end OracleCount.Halving
