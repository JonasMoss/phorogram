import Survey.EqualWords
import Survey.RoughRate
import PoleRisk.Main
import LogNeeded.Rough

/-! # One width for a whole class of rough densities

The class of the densities with f ≤ M and V_p(f) ≤ v, for p ≤ 1 or p = 2. With m equal bins, where m may depend on n but not
on f, the worst mean loss over the class is of order n^(-p/(p+1)). For p = 2/3 this is n^(-2/5), for bounded variation
n^(-1/2). Free bins have n^(-2/3), see `Survey/RoughClassBest.lean`. -/

open MeasureTheory Set Filter
noncomputable section
namespace Survey
open OracleCount OracleCount.RoughRisk OracleCount.JumpRisk

/-- The densities f on [0,1] with f ≤ M and V_p(f) ≤ v. Values outside [0,1] do not matter for the loss. -/
structure RoughClass (p M v : ℝ) (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ M
  mass : ∫ x in (0:ℝ)..1, f x = 1
  finite : FiniteRoughness p f
  rough : roughness p f ≤ v

variable {p M v a : ℝ} {f : ℝ → ℝ} {n m : ℕ}

theorem RoughClass.bdens (h : RoughClass p M v f) : BDens f M := ⟨h.meas, h.nonneg, h.le, h.mass⟩

theorem bdens_int (h : BDens f M) : IntegrableOn f (Ioc 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    ((intervalIntegrable_const (c := M)).mono_fun' h.meas.aestronglyMeasurable
      (ae_of_all _ fun x => by beta_reduce; rw [Real.norm_of_nonneg (h.nonneg x)]; exact h.le x))

theorem RoughClass.roughLE (h : RoughClass p M v f) : RoughLE f p v := by
  obtain ⟨V, hV⟩ := h.finite
  refine (roughLE_iff (bdens_int h.bdens)).mpr fun S hS => le_trans ?_ h.rough
  exact le_ciSup (f := fun S : {S // Disjoint01 S} => roughSum p f S)
    ⟨V, by rintro _ ⟨S, rfl⟩; exact hV S.1 S.2⟩ ⟨S, hS⟩

theorem RoughClass.of (h : BDens f M) (hr : RoughLE f p v) : RoughClass p M v f := by
  have h1 := (roughLE_iff (bdens_int h)).mp hr
  have : Nonempty {S // Disjoint01 S} := ⟨⟨∅, by simp, by simp⟩⟩
  exact ⟨h.meas, h.nonneg, h.le, h.mass, ⟨v, h1⟩, ciSup_le fun S => h1 S.1 S.2⟩

theorem bdens_sdens (h : BDens f M) : SquareRisk.Lower.SDens f where
  meas := h.meas
  nonneg := h.nonneg
  sq a b := (intervalIntegrable_const (c := M^2)).mono_fun' (h.meas.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => by
      beta_reduce; rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (h.nonneg x) (h.le x) 2)
  mass := h.mass

/-- The mean loss of m equal bins, as bias and noise. -/
theorem equal_mean (h : BDens f M) (hn : 1 ≤ n) (hm : 1 ≤ m) : ∫ X, squareLoss f n m X ∂samples f n =
    PoleRisk.evenBias f m + m/n * (1 - ∑ j ∈ Finset.range m, PoleRisk.mass f m j ^ 2) := by
  simp only [samples_eq, squareLoss, loss_hist]
  exact PoleRisk.mean_equal (bdens_sdens h) hn hm

/-! ### From above -/

/-- The equal bins are disjoint intervals. -/
theorem even_family (hm : 0 < m) : Family (FrequencyRule.evenBins m) := by
  obtain ⟨h, -⟩ := FrequencyRule.evenBins_short hm
  refine ⟨h.proper, fun I hI J hJ hIJ => ?_⟩
  rcases h.sep I hI J hJ with h1 | h1 | h1
  · exact absurd h1 hIJ
  · exact Ioc_disjoint_Ioc_of_le h1
  · exact (Ioc_disjoint_Ioc_of_le h1).symm

theorem even_sum (hm : 0 < m) (F : ℝ × ℝ → ℝ) : ∑ I ∈ FrequencyRule.evenBins m, F I =
    ∑ j ∈ Finset.range m, F ((j:ℝ)/m, ((j:ℝ)+1)/m) := by
  rw [FrequencyRule.evenBins, Finset.sum_image]
  intro i _ j _ hij
  have := (Prod.mk.inj hij).1
  rw [div_left_inj₀ (by positivity)] at this
  exact_mod_cast this

/-- **The bias of equal bins** is at most M^(2-p) v m^(-p). -/
theorem bias_class (h : RoughClass p M v f) (h0 : 0 < p) (h2 : p ≤ 2) (hm : 0 < m) :
    PoleRisk.evenBias f m ≤ M^(2-p) * v * (m:ℝ)^(-p) := by
  have hM : 0 < M := bound_pos h.bdens
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hr := h.roughLE _ (even_family hm)
  rw [even_sum hm fun I => (SharpRisk.bias f I.1 I.2 / (I.2 - I.1)) ^ (p/2) * (I.2 - I.1) ^ (1-p)] at hr
  have hw (j : ℕ) : ((j:ℝ)+1)/m - (j:ℝ)/m = 1/m := by ring
  simp only [hw] at hr
  have key (j : ℕ) : SharpRisk.bias f ((j:ℝ)/m) (((j:ℝ)+1)/m) ≤ M^(2-p) * (m:ℝ)^(-p) *
      ((SharpRisk.bias f ((j:ℝ)/m) (((j:ℝ)+1)/m) / (1/m)) ^ (p/2) * (1/(m:ℝ)) ^ (1-p)) := by
    have hl := PoleRisk.edge_lt hm j
    have b0 := SharpRisk.bias_nonneg (f := f) hl.le
    have b1 := bias_short h.bdens hl
    rw [hw] at b1
    set b := SharpRisk.bias f ((j:ℝ)/m) (((j:ℝ)+1)/m)
    obtain ⟨y, hy⟩ : ∃ y, y = b/(1/(m:ℝ)) := ⟨_, rfl⟩
    have y0 : 0 ≤ y := by rw [hy]; positivity
    have y1 : y ≤ M^2 := by rw [hy, div_le_iff₀ (by positivity)]; exact b1
    have e1 : b = y * (m:ℝ)^(-1:ℝ) := by rw [hy, Real.rpow_neg_one]; field_simp
    have e2 : (1/(m:ℝ))^(1-p) = (m:ℝ)^(p-1) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_mul hm0.le]; congr 1; ring
    have e3 : y ≤ M^(2-p) * y^(p/2) := by
      rcases y0.eq_or_lt with h3 | h3
      · rw [← h3, Real.zero_rpow (by positivity), mul_zero]
      calc y = y^(1-p/2) * y^(p/2) := by rw [← Real.rpow_add h3]; norm_num
        _ ≤ (M^2)^(1-p/2) * y^(p/2) := by gcongr; linarith
        _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]; congr 2; push_cast; ring
    rw [← hy, e1, e2]
    calc _ ≤ M^(2-p) * y^(p/2) * (m:ℝ)^(-1:ℝ) := by gcongr
      _ = M^(2-p) * y^(p/2) * ((m:ℝ)^(-p) * (m:ℝ)^(p-1)) := by rw [← Real.rpow_add hm0]; congr 2; ring
      _ = _ := by ring
  calc _ ≤ ∑ j ∈ Finset.range m, _ := Finset.sum_le_sum fun j _ => key j
    _ ≤ M^(2-p) * (m:ℝ)^(-p) * v := by rw [← Finset.mul_sum]; gcongr
    _ = _ := by ring

/-- **One width for the class.** For 0 < p ≤ 2 some number m of equal bins, which depends on n and p only, has the mean loss
C n^(-p/(p+1)) at every density of the class. -/
theorem equal_class_upper (h0 : 0 < p) (h2 : p ≤ 2) (hM : 0 < M) (hv : 0 < v) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    ∃ m : ℕ, 1 ≤ m ∧ ∀ f, RoughClass p M v f → ∫ X, squareLoss f n m X ∂samples f n ≤ C * (n:ℝ)^(-(p/(p+1))) := by
  refine ⟨M^(2-p) * v + 2, by positivity, fun n hn => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  set y := (n:ℝ)^(1/(p+1)) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hn1 (by positivity)
  have hy0 : 0 < y := by linarith
  have hk := Nat.le_ceil y
  have hm : 1 ≤ ⌈y⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hy0).ne'
  refine ⟨⌈y⌉₊, hm, fun f h => ?_⟩
  set t := (n:ℝ)^(-(p/(p+1))) with ht
  have e1 : y^(-p) = t := by rw [hy, ← Real.rpow_mul hn0.le, ht]; congr 1; ring
  have e2 : y/n = t := by
    rw [hy, ht, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn0]; congr 1; field_simp; ring
  rw [equal_mean h.bdens hn hm]
  have a1 : (⌈y⌉₊:ℝ)^(-p) ≤ t := by rw [← e1]; exact Real.rpow_le_rpow_of_nonpos hy0 hk (by linarith)
  have a2 : (⌈y⌉₊:ℝ)/n ≤ 2*t := by
    rw [← e2, ← mul_div_assoc]; gcongr; linarith [Nat.ceil_lt_add_one hy0.le]
  have a3 : 0 ≤ ∑ j ∈ Finset.range ⌈y⌉₊, PoleRisk.mass f ⌈y⌉₊ j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ M^(2-p) * v * (⌈y⌉₊:ℝ)^(-p) + (⌈y⌉₊:ℝ)/n * 1 := by
        refine add_le_add (bias_class h h0 h2 hm) ?_
        gcongr; linarith
    _ ≤ M^(2-p) * v * t + 2*t := by rw [mul_one]; gcongr
    _ = _ := by ring

end Survey
