module

public import Count.Mesh

/-! Testing a finite set of Poisson jumps. The integral uses Lebesgue
measure while the jump term records the actual pre-jump values. -/

open MeasureTheory Set Filter Real ProbabilityTheory
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount

def realization (ε : ℝ) (τ : Finset ℝ) (H : ℝ → ℝ) : ℝ :=
  ε * (∑ t ∈ τ, H t) - (∫ t in (0:ℝ)..1, H t) / ε

def timeVariance (H : ℝ → ℝ) : ℝ := ∫ t in (0:ℝ)..1, H t ^ 2

section
variable {ε : ℝ} {τ : Finset ℝ} {H H' : ℝ → ℝ}

theorem realization_congr (hτ : ∀ t ∈ τ, t ∈ Ico (0:ℝ) 1)
    (h : EqOn H H' (Ico 0 1)) :
    realization ε τ H = realization ε τ H' := by
  unfold realization
  rw [Finset.sum_congr rfl (show ∀ t ∈ τ, H t = H' t from fun t ht => h (hτ t ht)),
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ico h]

theorem timeVariance_congr (h : EqOn H H' (Ico 0 1)) : timeVariance H = timeVariance H' := by
  unfold timeVariance
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico (fun t ht => congrArg (· ^ 2) (h ht))

theorem realization_sub (h : IntervalIntegrable H volume 0 1)
    (h' : IntervalIntegrable H' volume 0 1) :
    realization ε τ (fun t => H t - H' t) = realization ε τ H - realization ε τ H' := by
  unfold realization
  rw [Finset.sum_sub_distrib, intervalIntegral.integral_sub h h']
  ring

/-- A [0,1]-bounded squared test supported inside a measurable tube costs
at most the time spent in that tube. -/
theorem timeVariance_le {s : Set ℝ} (hs : MeasurableSet s)
    (h : ∀ t ∈ Ico (0:ℝ) 1, |H t| ≤ 1)
    (hz : ∀ t ∈ Ico (0:ℝ) 1, t ∉ s → H t = 0) :
    timeVariance H ≤ volume.real (s ∩ Ico 0 1) := by
  rw [timeVariance, intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc]
  by_cases hint : IntegrableOn (fun t => H t ^ 2) (Ico (0:ℝ) 1) volume
  · have h1 : IntegrableOn (fun _ => (1 : ℝ)) (Ico (0:ℝ) 1) volume := integrableOn_const
    have hle : ∀ t ∈ Ico (0:ℝ) 1, H t ^ 2 ≤ s.indicator (fun _ => (1:ℝ)) t := by
      intro t ht
      by_cases hm : t ∈ s
      · rw [indicator_of_mem hm, ← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (h t ht)
      · rw [indicator_of_notMem hm, hz t ht hm]
        norm_num
    apply le_trans (setIntegral_mono_on hint (h1.indicator hs) measurableSet_Ico hle)
    rw [setIntegral_indicator hs, setIntegral_const, inter_comm, smul_eq_mul, mul_one]
  · rw [integral_undef hint]
    exact measureReal_nonneg

theorem timeVariance_mem (h : ∀ t ∈ Ico (0:ℝ) 1, |H t| ≤ 1) :
    timeVariance H ∈ Icc (0:ℝ) 1 := by
  constructor
  · rw [timeVariance, intervalIntegral.integral_of_le zero_le_one]
    exact integral_nonneg (fun t => sq_nonneg _)
  · apply (timeVariance_le MeasurableSet.univ h (fun _ _ hn => (hn (mem_univ _)).elim)).trans
    rw [univ_inter, volume_real_Ico]
    norm_num

end

variable {Ω : Type*} {X : ℕ → ℕ → Ω → ℕ} {A : ℕ → Policy}

/-- An enumeration for passing finite jump sets to the mesh theorem. -/
def jumpTimes (τ : Finset ℝ) (i : Fin τ.card) : ℝ := (τ.equivFin.symm i).val

theorem meshPath_of_finset {w : Ω} {H : ℝ → ℝ} {τ : Finset ℝ}
    (hτ : ∀ t ∈ τ, t ∈ Ioc (0 : ℝ) 1)
    (hb : ∀ t, |H t| ≤ 1)
    (hr : ∀ᵐ t ∂volume, t ∈ Ioc (0 : ℝ) 1 → Tendsto H (𝓝[<] t) (𝓝 (H t)))
    (hpre : ∀ t ∈ τ, Tendsto H (𝓝[<] t) (𝓝 (H t)))
    (hp : ∀ n k, k < n → A n k (past (X n) k w) = H ((k : ℝ) / n))
    (hX : ∀ n k, k < n → X n k w = meshCounts (jumpTimes τ) n k) :
    MeshPath X A w H (∑ t ∈ τ, H t) := by
  refine ⟨hb, hr, hp, τ.card, jumpTimes τ, H, fun i => hτ _ (τ.equivFin.symm i).property,
    fun i => hpre _ (τ.equivFin.symm i).property, ?_, hX⟩
  exact ((τ.equivFin.symm.sum_comp (fun t : ↥τ => H t)).trans
    (Finset.sum_finset_coe H τ)).symm

theorem realization_bernstein [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → ℝ → ℝ} {τ : Ω → Finset ℝ} {ε v x : ℝ}
    (he : 0 < ε) (hv : 0 < v) (hp : 0 < x)
    (hx : ∀ n k, k < n → Measurable (X n k))
    (hlaw : ∀ n k, k < n → P.map (X n k) = poissonMeasure (cellRate ε n k))
    (hi : ∀ n, iIndepFun (fun k : Fin n => X n k.val) P)
    (ha : ∀ n k, k < n → ∀ u, |A n k u| ≤ 1)
    (hpath : ∀ᵐ w ∂P, MeshPath X A w (H w) (∑ t ∈ τ w, H w t)) :
    P.real {w | boundary ε v x < |realization ε (τ w) (H w)| ∧ timeVariance (H w) ≤ v}
      ≤ 2 * exp (-x) :=
  fixed_list_bernstein (H := H) (J := fun w => ∑ t ∈ τ w, H w t) he hv hp hx hlaw hi ha hpath

end OracleCount
