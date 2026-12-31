module
public import Penalised.FastLocatePenalty
import Mathlib.Tactic

/-! Polynomial exceptional-sample bounds and integrability of the true fitted penalty. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LocateEmpirical
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate LocateCount LocateBudget LocateRaw MarkedPieces LocateLong MarkedMean LocatePenalty
open scoped Classical

variable {n k : ℕ} {μ : Measure (Fin n → ℝ)} {F : (Fin n → ℝ) → Bins}
    {D : Bins} {f g : ℝ → ℝ} {w α b U T : ℝ}

private theorem summand (ha : 0 ≤ α) (hk : α ≤ (k:ℝ))
    (hn : 1 ≤ (n:ℝ)) (hw : 1 ≤ (n:ℝ)*w) (X : Fin n → ℝ)
    {l r : ℝ} (hl : l < r) (hr : w ≤ r-l) :
    |sampleHeight X l r ^ α * (1-sampleMass X l r)| ≤ (n:ℝ)^k := by
  have hm := mass_bounds X l r
  have hy : sampleHeight X l r ∈ Icc (0:ℝ) n :=
    ⟨div_nonneg hm.1 (sub_nonneg.mpr hl.le),(div_le_iff₀ (sub_pos.mpr hl)).mpr
      (hm.2.trans (hw.trans (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))))⟩
  have hp := rpow_nonneg hy.1 α
  rw [abs_mul,abs_of_nonneg hp,abs_of_nonneg (sub_nonneg.mpr hm.2),← rpow_natCast]
  exact (mul_le_of_le_one_right hp (sub_le_self _ hm.1)).trans
    ((rpow_le_rpow hy.1 hy.2 ha).trans (rpow_le_rpow_of_exponent_le hn hk))

theorem integrable [IsFiniteMeasure μ] (ha : 0 ≤ α) (hn : 1 ≤ (n:ℝ))
    (hw : 0 < w) (hw' : 1 ≤ (n:ℝ)*w) (obs : EventMeas.Observable F μ)
    (hv : ∀ᵐ X ∂μ, Valid w (F X)) : Integrable (fun X => penalty α X (F X)) μ := by
  obtain ⟨k,hk⟩ := exists_nat_ge α
  refine RawMeas.integrable_of_bound (g := fun X e =>
    sampleHeight X e.1 e.2 ^ α * (1-sampleMass X e.1 e.2)) (M := (n:ℝ)^k)
    (RawMeas.single obs) hv hw ?_ (fun X _ _ he _ hr => summand ha hk hn hw' X he hr)
  exact ((OuterCode.height_meas measurable_fst measurable_snd.fst measurable_snd.snd).pow_const
    α).mul (measurable_const.sub (OuterCode.mass_meas measurable_fst
      measurable_snd.fst measurable_snd.snd))

theorem crude (P : MarkedCell.Model f g b U T) (ha : 0 ≤ α) (hk : α ≤ (k:ℝ))
    (hn : 1 ≤ (n:ℝ)) (hw : 0 < w) (hw' : 1 ≤ (n:ℝ)*w)
    (hd : Valid w D) (X : Fin n → ℝ) (d : ℝ) :
    |penalty α X D - proxyWeight f α d D| ≤ (1+2*U^α)*(n:ℝ)^(k+1) := by
  have hc : (D.card:ℝ) ≤ n := (mul_le_mul_iff_left₀ hw).mp (hd.card_mul_le.trans hw')
  have hp := LocateLong.weight P ha
  have h₁ : |penalty α X D| ≤ (n:ℝ)^(k+1) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (g := fun _ => (n:ℝ)^k)
      (fun e he => summand ha hk hn hw' X (hd.1.proper _ he).2.1 (hd.2 _ he))).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,pow_succ,mul_comm _ (n:ℝ)]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have h₂ (m) : |RawWeight.total m d (value f α) D| ≤ U^α*(n:ℝ)^(k+1) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (g := fun _ => U^α)
      (fun e he => RawWeight.bound hd.1 he hp.bound m d)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (hc.trans (le_self_pow₀ hn (by omega))) hp.pos
  exact (abs_sub ..).trans ((add_le_add h₁ ((abs_add_le ..).trans
    (add_le_add (h₂ false) (h₂ true)))).trans_eq (by ring))

theorem exceptional [IsProbabilityMeasure μ] {Y N : (Fin n → ℝ) → ℝ}
    {C A B : ℝ} {E : Set (Fin n → ℝ)} (he : MeasurableSet E)
    (hy : Integrable Y μ) (hn : Integrable N μ)
    (hc : ∀ᵐ X ∂μ, 0 ≤ A*N X+B ∧ |Y X| ≤ C ∧ (X ∉ E → |Y X| ≤ A*N X+B)) :
    |∫ X, Y X ∂μ| ≤ A*(∫ X, N X ∂μ) + B + C*μ.real E := by
  have hi : Integrable (fun X => A*N X+B) μ :=
    (hn.const_mul A).add (integrable_const B)
  have h₁ := MarkedMean.average (S := ∅) (F := fun _ => ∅) (R := fun _ => 0)
    he zero_lt_one (le_refl 0) hy hi (integrable_const _) (fun _ => le_rfl)
    (by simpa only [zero_mul,add_zero] using hc)
  rw [integral_add (hn.const_mul A) (integrable_const B),integral_const_mul,integral_const,
    probReal_univ,one_smul,zero_mul,add_zero] at h₁
  exact (abs_integral_le_integral_abs ..).trans h₁

end OracleCount.Penalised.Extreme.Fast.LocateEmpirical
