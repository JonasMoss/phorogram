module

public import RegularSecond.LineFormula.Light
public import RegularSecond.LineFormula.Forms
public import RegularSecond.LineFormula.Overlap

/-! # The heavy bins of a grid

They form a family of weighted intervals. The statistic hardly changes when the partial sums change
by a logarithm, and its covariances are given by the overlaps. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineFormula
open Upper

variable {f : ℝ → ℝ} {h a h' a' l c : ℝ} {n : ℕ}

namespace Fam
variable {F : Fam} {ν : Measure ℝ} [IsProbabilityMeasure ν] {P : Finset ℝ}

/-- **Stability of the statistic.** -/
theorem stat_close (hF : F.Good P) (hc : ∀ j ∈ F.J, F.c j ≤ c) (hl : 0 < l) (hc0 : 0 ≤ c)
    (hlF : ∀ j ∈ F.J, l ≤ n * ν.real (F.ivl j)) {z z' : P → ℝ} {Δ θ : ℝ} (hθ : 0 < θ)
    (hz : ∀ s, |z s - z' s| ≤ Δ) :
    |F.stat ν n (F.inc z) - F.stat ν n (F.inc z')| ≤
      θ * (F.stat ν n (F.inc z') + c * n) + (1 / θ + 1) * (4 * Δ ^ 2) * (c * (n / l)) := by
  have hn : (0:ℝ) ≤ n := n.cast_nonneg
  have hm : ∑ j ∈ F.J, ν.real (F.ivl j) ≤ 1 := by
    rw [← measureReal_biUnion_finset (fun i hi j hj hij => hF.disj i hi j hj hij)
      fun j _ => measurableSet_Ioc]
    exact measureReal_le_one
  have hcard : (F.J.card : ℝ) ≤ n / l := by
    rw [le_div_iff₀ hl, ← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ _ _ hlF).trans ?_
    rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hn hm
  have h1 : ∑ j ∈ F.J, F.c j * F.inc z' j ^ 2 ≤ F.stat ν n (F.inc z') + c * n := by
    have : ∑ j ∈ F.J, F.c j * (n * ν.real (F.ivl j) * (1 - ν.real (F.ivl j))) ≤ c * n := by
      calc _ ≤ ∑ j ∈ F.J, c * (n * ν.real (F.ivl j)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have h3 : 0 ≤ ν.real (F.ivl j) := measureReal_nonneg
            have h4 : ν.real (F.ivl j) ≤ 1 := measureReal_le_one
            have h5 : 0 ≤ n * ν.real (F.ivl j) := by positivity
            exact mul_le_mul (hc j hj) (mul_le_of_le_one_right h5 (by linarith))
              (mul_nonneg h5 (by linarith)) hc0
        _ = c * n * ∑ j ∈ F.J, ν.real (F.ivl j) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hm
    have e : ∑ j ∈ F.J, F.c j * F.inc z' j ^ 2 = F.stat ν n (F.inc z') +
        ∑ j ∈ F.J, F.c j * (n * ν.real (F.ivl j) * (1 - ν.real (F.ivl j))) := by
      rw [stat, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hd (j : ℤ) (hj : j ∈ F.J) : (F.inc z j - F.inc z' j) ^ 2 ≤ 4 * Δ ^ 2 := by
    simp only [inc, dite_eq_left (hF.right j hj), dite_eq_left (hF.left j hj)]
    have h2 := abs_le.mp (hz ⟨_, hF.right j hj⟩)
    have h3 := abs_le.mp (hz ⟨_, hF.left j hj⟩)
    have : |z ⟨_, hF.right j hj⟩ - z ⟨_, hF.left j hj⟩ - (z' ⟨_, hF.right j hj⟩ - z' ⟨_, hF.left j hj⟩)| ≤
        2 * Δ := by rw [abs_le]; constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    rw [← sq_abs]
    calc _ ≤ (2 * Δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = _ := by ring
  calc _ = |∑ j ∈ F.J, F.c j * (F.inc z j ^ 2 - F.inc z' j ^ 2)| := by
        rw [stat, stat, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j ∈ F.J, F.c j * (θ * F.inc z' j ^ 2 + (1 / θ + 1) * (4 * Δ ^ 2)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        rw [abs_mul, abs_of_nonneg (hF.nonneg j hj)]
        refine mul_le_mul_of_nonneg_left ?_ (hF.nonneg j hj)
        have h2 := hd j hj
        set y := F.inc z j; set y' := F.inc z' j
        have h3 := two_mul_abs_le hθ y' (y - y')
        have h4 : (1 / θ + 1) * (y - y') ^ 2 ≤ (1 / θ + 1) * (4 * Δ ^ 2) := by gcongr
        rw [show y ^ 2 - y' ^ 2 = 2 * (y' * (y - y')) + (y - y') ^ 2 by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos two_pos, abs_of_nonneg (sq_nonneg (y - y'))]
        linarith
    _ = θ * ∑ j ∈ F.J, F.c j * F.inc z' j ^ 2 +
        (1 / θ + 1) * (4 * Δ ^ 2) * ∑ j ∈ F.J, F.c j := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ _ := by
        have h5 : ∑ j ∈ F.J, F.c j ≤ c * (n / l) := by
          calc _ ≤ F.J.card • c := Finset.sum_le_card_nsmul _ _ _ hc
            _ ≤ _ := by rw [nsmul_eq_mul, mul_comm]; gcongr
        gcongr

/-- The centred counts are the increments of the centred partial sums. -/
theorem inc_ecd (hF : F.Good P) {j : ℤ} (hj : j ∈ F.J) (X : Fin n → ℝ) :
    F.inc (ecd ν P X) j = dev ν (F.ivl j) X := by
  classical
  have h0 := hF.le j hj
  have hp : ν.real (F.ivl j) = cd ν (F.r j) - cd ν (F.l j) := by
    have h1 : Iic (F.r j) = Iic (F.l j) ∪ Ioc (F.l j) (F.r j) := (Iic_union_Ioc_eq_Iic h0).symm
    have h2 : Disjoint (Iic (F.l j)) (Ioc (F.l j) (F.r j)) := Set.disjoint_left.mpr fun x hx hx' =>
      absurd hx'.1 (not_lt.mpr hx)
    have h3 := measureReal_union (μ := ν) h2 measurableSet_Ioc
    rw [← h1] at h3
    rw [cd, cd, h3, ivl]; ring
  simp only [inc, dite_eq_left (hF.right j hj), dite_eq_left (hF.left j hj), ecd, dev, hp]
  rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib, ← mul_sub]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ivl, mem_Ioc]
  rcases le_or_gt (X i) (F.l j) with h | h
  · simp [h, h.trans h0]
  · simp [h, not_le.mpr h]

theorem stat_ecd (hF : F.Good P) (X : Fin n → ℝ) : F.stat ν n (F.inc (ecd ν P X)) =
    ∑ j ∈ F.J, F.c j * (dev ν (F.ivl j) X ^ 2 - n * ν.real (F.ivl j) * (1 - ν.real (F.ivl j))) :=
  Finset.sum_congr rfl fun j hj => by rw [inc_ecd hF hj]

end Fam

/-- The heavy bins of a grid. -/
def gridFam (f : ℝ → ℝ) (n : ℕ) (l h a : ℝ) : Fam where
  J := heavyF f n l h a
  l j := a + j * h
  r j := a + (j + 1) * h
  c _ := 1 / (n ^ 2 * h)

theorem gridFam_ivl (j : ℤ) : (gridFam f n l h a).ivl j = cell h a j := rfl

theorem gridFam_good (hh : 0 < h) {P : Finset ℝ}
    (hP : ∀ j ∈ heavyF f n l h a, a + j * h ∈ P ∧ a + (j + 1) * h ∈ P) :
    (gridFam f n l h a).Good P where
  le j _ := by change a + j * h ≤ a + (j + 1) * h; nlinarith
  left j hj := (hP j hj).1
  right j hj := (hP j hj).2
  disj _ _ _ _ hij := cell_disjoint hh hij
  nonneg _ _ := by change (0:ℝ) ≤ 1 / (n ^ 2 * h); positivity

/-- The deviation of the loss is the statistic plus the rest. -/
theorem loss_split (hh : 0 < h) {P : Finset ℝ}
    (hP : ∀ j ∈ heavyF f n l h a, a + j * h ∈ P ∧ a + (j + 1) * h ∈ P)
    [IsProbabilityMeasure (dlaw f)] (X : Fin n → ℝ) :
    loss f h a X - risk f n h a = (gridFam f n l h a).stat (dlaw f) n
      ((gridFam f n l h a).inc (ecd (dlaw f) P X)) + rest f h a (heavyF f n l h a) X := by
  rw [Fam.stat_ecd (gridFam_good hh hP), rest, sq2, Finset.mul_sum]
  simp only [gridFam_ivl]
  change _ = (∑ j ∈ heavyF f n l h a, 1 / (n ^ 2 * h) * _) + _
  ring

/-- The squared masses of the common pieces, for finitely many bins. -/
theorem ovl_finite (hf : WeakDensity f) (hh : 0 < h) (hh' : 0 < h') (J J' : Finset ℤ) :
    ∑ i ∈ J, ∑ j ∈ J', (dlaw f).real (cell h a i ∩ cell h' a' j) ^ 2 ≤ ovl f h a h' a' ∧
    ∀ δ : ℝ, 0 ≤ δ → (∀ i ∉ J, (dlaw f).real (cell h a i) ≤ δ) →
      (∀ j ∉ J', (dlaw f).real (cell h' a' j) ≤ δ) → ovl f h a h' a' ≤
        (∑ i ∈ J, ∑ j ∈ J', (dlaw f).real (cell h a i ∩ cell h' a' j) ^ 2) + δ := by
  have hp : IsProbabilityMeasure (dlaw f) := hf.isProbability
  let K (p : ℤ × ℤ) := cell h a p.1 ∩ cell h' a' p.2
  have hK (p) : MeasurableSet (K p) := measurableSet_inter_cell p
  have e0 (p) : (dlaw f).real (K p) = pieceMass f h a h' a' p := dlaw_real_weak hf (hK p)
  have e1 (p) : (dlaw f).real (K p) ^ 2 = ∫ x in K p, f x * cmass f h a h' a' x := by
    have : EqOn (fun x => f x * cmass f h a h' a' x) (fun x => f x * pieceMass f h a h' a' p) (K p) :=
      fun x hx => by
        simp only [cmass]; rw [(bin_eq_iff hh).mpr hx.1, (bin_eq_iff hh').mpr hx.2]
    rw [setIntegral_congr_fun (hK p) this, integral_mul_const, e0, sq]; rfl
  have hd : ∀ p ∈ J ×ˢ J', ∀ q ∈ J ×ˢ J', p ≠ q → Disjoint (K p) (K q) := by
    intro p _ q _ hpq
    refine Set.disjoint_left.mpr fun x hx hx' => hpq (Prod.ext ?_ ?_)
    · rw [← (bin_eq_iff hh).mpr hx.1, ← (bin_eq_iff hh).mpr hx'.1]
    · rw [← (bin_eq_iff hh').mpr hx.2, ← (bin_eq_iff hh').mpr hx'.2]
  have hi := ovl_int (h := h) (a := a) (h' := h') (a' := a') hf
  have h0 (x) : 0 ≤ f x * cmass f h a h' a' x := mul_nonneg (hf.nonneg x) (pieceMass_mem hf _).1
  set B := ⋃ p ∈ J ×ˢ J', K p
  have hB : MeasurableSet B := Finset.measurableSet_biUnion _ fun p _ => hK p
  have e2 : ∑ i ∈ J, ∑ j ∈ J', (dlaw f).real (cell h a i ∩ cell h' a' j) ^ 2 =
      ∫ x in B, f x * cmass f h a h' a' x := by
    rw [integral_biUnion_finset _ (fun p _ => hK p) hd fun p _ => hi.integrableOn,
      ← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ => e1 p
  rw [e2]
  refine ⟨setIntegral_le_integral hi (.of_forall h0), fun δ hδ h1 h2 => ?_⟩
  rw [ovl, ← integral_add_compl hB hi]
  refine add_le_add le_rfl ?_
  have h3 : ∀ x ∈ Bᶜ, f x * cmass f h a h' a' x ≤ δ * f x := by
    intro x hx
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hf.nonneg x)
    have hx1 : x ∈ cell h a (bin h a x) := (bin_eq_iff hh).mp rfl
    have hx2 : x ∈ cell h' a' (bin h' a' x) := (bin_eq_iff hh').mp rfl
    rw [cmass, ← e0]
    by_cases h4 : bin h a x ∈ J
    · have h5 : bin h' a' x ∉ J' := fun h5 => hx (mem_biUnion (x := (bin h a x, bin h' a' x))
        (Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨h4, h5⟩)) ⟨hx1, hx2⟩)
      exact (measureReal_mono inter_subset_right).trans (h2 _ h5)
    · exact (measureReal_mono inter_subset_left).trans (h1 _ h4)
  calc _ ≤ ∫ x in Bᶜ, δ * f x := setIntegral_mono_on hi.integrableOn
        (hf.integrable.const_mul _).integrableOn hB.compl h3
    _ ≤ ∫ x, δ * f x := setIntegral_le_integral (hf.integrable.const_mul _)
        (.of_forall fun x => mul_nonneg hδ (hf.nonneg x))
    _ = δ := by rw [integral_const_mul, hf.mass, mul_one]

/-- **Covariances and overlaps.** -/
theorem gridFam_cov (hf : WeakDensity f) (hh : 0 < h) (hh' : 0 < h') (hn : 0 < n) (hl : 0 < l) :
    (gridFam f n l h a).cov (dlaw f) n (gridFam f n l h' a') ≤
      2 / (n ^ 2 * h') * (ovl f h a h' a' / h) ∧
    2 / (n ^ 2 * h') * (ovl f h a h' a' / h - l / (n * h)) ≤
      (gridFam f n l h a).cov (dlaw f) n (gridFam f n l h' a') := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := ovl_finite (a := a) (a' := a') hf hh hh' (heavyF f n l h a) (heavyF f n l h' a')
  have h3 := h2 (l / n) (by positivity)
    (fun i hi => by rw [mem_heavyF hf hl hh, not_le] at hi; rw [le_div_iff₀ hn', mul_comm]; exact hi.le)
    (fun i hi => by rw [mem_heavyF hf hl hh', not_le] at hi; rw [le_div_iff₀ hn', mul_comm]; exact hi.le)
  set S := ∑ i ∈ heavyF f n l h a, ∑ j ∈ heavyF f n l h' a',
    (dlaw f).real (cell h a i ∩ cell h' a' j) ^ 2
  have e : (gridFam f n l h a).cov (dlaw f) n (gridFam f n l h' a') =
      2 / (n ^ 2 * h') * (S / h) := by
    have : (gridFam f n l h a).cov (dlaw f) n (gridFam f n l h' a') = 2 * n ^ 2 *
        ∑ i ∈ heavyF f n l h a, ∑ j ∈ heavyF f n l h' a',
          1 / (n ^ 2 * h) * (1 / (n ^ 2 * h')) * (dlaw f).real (cell h a i ∩ cell h' a' j) ^ 2 := rfl
    rw [this]
    simp only [← Finset.mul_sum]
    change 2 * n ^ 2 * (1 / (n ^ 2 * h) * (1 / (n ^ 2 * h')) * S) = _
    field_simp
  rw [e]
  constructor
  · gcongr
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : ovl f h a h' a' / h ≤ (S + l / n) / h := by gcongr
    rw [add_div, div_div] at this
    linarith

end OracleCount.RegularSecond.LineFormula
