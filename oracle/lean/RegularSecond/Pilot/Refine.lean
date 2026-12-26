module
public import RegularSecond.Pilot.Bounds
public import RegularSecond.Pilot.Noise

/-! # Empirical residual bound by geometric refinement

Compare a histogram with its fourfold refinement. Their pairing with
the pilot error depends only on the error within coarse bins. Iterating
up to n² bins per unit length recovers the empirical mean. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Pilot
open LineSpline

variable {f e g : ℝ → ℝ} {A D h : ℝ} {m K n : ℕ} {X : Fin n → ℝ}

private theorem nested (hh : 0 < h) (x : ℝ) :
    cell (h/4) 0 (bin (h/4) 0 x) ⊆ cell h 0 (bin h 0 x) := by
  let k := bin (h/4) 0 x
  let j := bin h 0 x
  have hk : x ∈ cell (h/4) 0 k := mem_bin (by positivity) x
  have hj : x ∈ cell h 0 j := mem_bin hh x
  have h1 : 4*j ≤ k := by
    by_contra! h
    have ht : (k:ℝ)+1 ≤ 4*j := by exact_mod_cast (by omega : k+1 ≤ 4*j)
    nlinarith [hk.2,hj.1]
  have h2 : k+1 ≤ 4*(j+1) := by
    by_contra! h
    have ht : 4*((j:ℝ)+1) ≤ k := by exact_mod_cast (by omega : 4*(j+1) ≤ k)
    nlinarith [hk.1,hj.2]
  have h1' : 4*(j:ℝ) ≤ k := by exact_mod_cast h1
  have h2' : (k:ℝ)+1 ≤ 4*(j+1) := by exact_mod_cast h2
  exact Ioc_subset_Ioc (by nlinarith) (by nlinarith)

/-- The residual measured at the coarse and at the fine resolution
differs by a single integral on the fine grid. -/
private theorem difference (he : MemLp e 2 volume) (hh : 0 < h) (X : Fin n → ℝ) :
    (∑ i, dev e h (X i)) / n =
      (∑ i, dev e (h/4) (X i)) / n + ∫ x, hist (h/4) 0 X x * dev e h x := by
  have ht : 0 < h/4 := by positivity
  have eq (x) : avg (dev e h) (h/4) 0 x = avg e (h/4) 0 x - avg e h 0 x := by
    let k := bin (h/4) 0 x
    have hc : ∫ y in cell (h/4) 0 k, avg e h 0 y = (h/4) * avg e h 0 x := by
      refine (setIntegral_congr_fun (g := fun _ => avg e h 0 x)
        (measurableSet_cell _ _ _) ?_).trans (setIntegral_const_cell ht _ _)
      intro y hy
      simp only [avg, (bin_eq_iff hh).mpr (nested hh x hy)]
    change (∫ y in cell (h/4) 0 k, e y - avg e h 0 y) / (h/4) = _ - _
    rw [integral_sub (memLp_cell he _ _) (memLp_cell (memLp_avg hh he) _ _),hc,
      sub_div,mul_div_cancel_left₀ _ ht.ne']
    rfl
  rw [hist_pair ht X (dev_memLp hh he),sum_dev,sum_dev]
  simp only [eq,Finset.sum_sub_distrib]
  ring

private theorem step (hf : Osc f A) (he : Osc e D) (hm : 0 < m) (hn : 0 < n)
    (hQ : Quiet f K X) (hk : K ≤ m) (ht : 4*m ≤ n^2) :
    |∫ x, hist (1/(m:ℝ)/4) 0 X x * dev e (1/m) x| ≤
      (2*A / (m:ℝ)^2 + 5 / √(m*n)) * D := by
  let h := 1/(m:ℝ)
  have hm' : (0:ℝ) < m := by positivity
  have hn' : (0:ℝ) < n := by positivity
  have hh : 0 < h := by unfold h; positivity
  have hh' : 0 < h/4 := by positivity
  have eq : (1/((4*m:ℕ):ℝ)) = h/4 := by unfold h; push_cast; ring
  have hA := hf.nonneg
  have hD := he.nonneg
  have Q := hQ (4*m) (by omega) ht
  rw [eq] at Q
  have hb : √(bias f (h/4) 0) ≤ A/m := by
    have t := hf.norm (4*m) (by omega)
    rw [eq] at t
    exact t.trans (by gcongr; omega)
  have hq : √(noise f (h/4) 0 X) ≤ 5 * √m / √n := by
    refine sqrt_le_iff.mpr ⟨by positivity,Q.trans ?_⟩
    rw [div_pow,mul_pow,sq_sqrt hm'.le,sq_sqrt hn'.le]
    unfold h
    field_simp
    norm_num
  let H := hist (h/4) 0 X
  have hi : MemLp H 2 volume := memLp_hist hh' X
  have hl : √(∫ x, (H x - f x)^2) ≤ A/m + 5*√m / √n := by
    change √(loss f (h/4) 0 X) ≤ _
    rw [loss_eq hh' hf.sq]
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have h1 := (sqrt_le_iff.mp hb).2
    have h2 := (sqrt_le_iff.mp hq).2
    nlinarith [show 0 ≤ A/m * (5 * √m / √n) by positivity]
  have h1 : |∫ x, (H x - f x) * dev e h x| ≤ (A/m + 5*√m / √n) * (D/m) :=
    (Spline.cs (hi.sub hf.sq) (dev_memLp hh he.sq)).trans
      (mul_le_mul hl (he.norm m hm) (sqrt_nonneg _) (by positivity))
  have h2 : |∫ x, f x * dev e h x| ≤ A/m * (D/m) := by
    rw [← cross_eq hh hf.sq he.sq]
    exact (Spline.cs (dev_memLp hh hf.sq) (dev_memLp hh he.sq)).trans
      (mul_le_mul (hf.norm m hm) (he.norm m hm) (sqrt_nonneg _) (by positivity))
  have eq' (x) : H x * dev e h x = (H x - f x)*dev e h x + f x*dev e h x := by ring
  change |∫ x, H x * dev e h x| ≤ _
  simp_rw [eq']
  have h3 : Integrable (fun x => (H x - f x)*dev e h x) :=
    (hi.sub hf.sq).integrable_mul (dev_memLp hh he.sq)
  have h4 : Integrable (fun x => f x*dev e h x) := hf.sq.integrable_mul (dev_memLp hh he.sq)
  rw [integral_add h3 h4]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  rw [sqrt_mul hm'.le]
  field_simp
  ring_nf
  simp [sq_sqrt hm'.le]
  ring

/-- Uniform deterministic estimate for *every* Sobolev error on the same sample. -/
theorem residual (hf : Osc f A) (he : Osc e D) (hn : 0 < n) (hX : ∀ i, X i ≠ 0)
    (hQ : Quiet f K X) {m : ℕ} (hm : 0 < m) (hk : K ≤ m) :
    |(∑ i, dev e (1/(m:ℝ)) (X i)) / n| ≤
      (2 / n + 4*A / (m:ℝ)^2 + 10 / √(m*n)) * D := by
  have hm' : (0:ℝ) < m := by positivity
  have hn' : (0:ℝ) < n := by positivity
  have hA := hf.nonneg
  have hD := he.nonneg
  by_cases ht : 4*m ≤ n^2
  · have ih := residual hf he hn hX hQ (by omega : 0 < 4*m) (by omega)
    have eq : 1 / ((4*m:ℕ):ℝ) = 1/(m:ℝ)/4 := by push_cast; ring
    rw [eq] at ih
    rw [difference he.sq (by positivity)]
    refine (abs_add_le _ _).trans ((add_le_add ih (step hf he hm hn hQ hk ht)).trans ?_)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hD
    push_cast
    rw [mul_assoc 4,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
      show √(4:ℝ) = 2 by norm_num]
    have hu : 0 ≤ A/(m:ℝ)^2 := by positivity
    ring_nf at hu ⊢
    linarith
  · have h0 : (n:ℝ)^2 ≤ 4*m := by exact_mod_cast (le_of_not_ge ht)
    have h1 : (n:ℝ) ≤ 2 * √m := by
      nlinarith [sq_sqrt hm'.le, sqrt_nonneg (m:ℝ)]
    have h2 : D/√m ≤ 2/n * D := by
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hn']
      linarith [mul_le_mul_of_nonneg_right h1 hD]
    rw [abs_div,abs_of_pos hn',div_le_iff₀ hn']
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h3 (i : Fin n) : |dev e (1/m) (X i)| ≤
        (2/n + 4*A / (m:ℝ)^2 + 10 / √(m*n)) * D :=
      (he.sup m hm _ (hX i)).trans (h2.trans
        (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (by positivity)).trans
          (le_add_of_nonneg_right (by positivity))) hD))
    refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => h3 i)).trans ?_
    simp [mul_comm]
termination_by n^2 - m
decreasing_by omega

/-- Score, up to a common term and a remainder proportional to slope error. -/
theorem score_bound (hf : Osc f A) (he : Osc (fun x => g x - f x) D) (hg : MemLp g 2 volume)
    (hn : 0 < n) (hX : ∀ i, X i ≠ 0) (hQ : Quiet f K X) (hm : 0 < m) (hk : K ≤ m) :
    |(∫ x, (hist (1/m) 0 X x - g x)^2) - lossAt f m X - base f g X| ≤
      2 * ((2 / n + 4*A / (m:ℝ)^2 + 10 / √(m*n)) * D) := by
  have hh : (0:ℝ) < 1 / m := by positivity
  rw [crit_eq hh hf.sq hg X,cross_eq hh hf.sq he.sq,rho,lossAt]
  convert mul_le_mul_of_nonneg_left (residual hf he hn hX hQ hm hk)
    (by norm_num : (0:ℝ) ≤ 2) using 1
  rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← abs_mul]
  congr 1; ring

end OracleCount.RegularSecond.Pilot
