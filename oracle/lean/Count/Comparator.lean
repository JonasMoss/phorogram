module

public import Count.Snap
public import Count.WindowMax
public import Count.SnapCost
public import Count.LeafBound

/-! One integrable cost bound for competitors on every sufficiently fine
grid. Each possible bin uses a window fixed independently of the grid. -/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount

private theorem avoid_cdf (n : ℕ) (a : ℝ) :
    ∀ᵐ X ∂iidLaw linearLaw n, ∀ i, cdf (X i) ≠ a := by
  have h : ∀ᵐ t ∂linearLaw.map cdf, t ≠ a := by
    rw [linearLaw_map_cdf]
    apply ae_restrict_of_ae
    simp [ae_iff]
  have h' := ae_of_ae_map continuous_cdf.measurable.aemeasurable h
  exact ae_all_iff.mpr fun i =>
    (measurePreserving_eval (fun _ : Fin n => linearLaw) i).quasiMeasurePreserving.ae h'

theorem common_comparator :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ), 16 ≤ T → (n:ℝ) = T^3 →
    ∃ D : (Fin n → ℝ) → ℝ, Measurable D ∧ (∀ X, 0 ≤ D X) ∧ Integrable D (iidLaw linearLaw n) ∧
      (∫ X, D X ∂iidLaw linearLaw n) ≤ A*T ∧
      ∀ᵐ X ∂iidLaw linearLaw n, ∀ G : ℕ, 4*T ≤ (G:ℝ) →
        ∃ B, PartitionOn (OnGrid G) B ∧ (n:ℝ) * totalLoss X B ≤ D X := by
  obtain ⟨M,hM,hmax⟩ := fixed_sample_max
  refine ⟨2*(1+64*M), by positivity, ?_⟩
  intro n T hT hn
  obtain ⟨m,a,hm,ha,hsnap⟩ := snap_windows hT
  have ht : 0 < T := by linarith
  have hn' : 0 < n := by exact_mod_cast (show (0:ℝ) < n by rw [hn]; positivity)
  have hb : 0 < 4/T := by positivity
  have hh : 4/T ≤ 1/2 := (div_le_iff₀ ht).mpr (by linarith)
  have hnb : 1 ≤ (n:ℝ)*(4/T) := by
    rw [hn, show T^3 * (4/T) = 4*T^2 by field_simp]
    nlinarith
  let ε := 1/√((n:ℝ)*(4/T))
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε ≤ 1 := (div_le_one (by positivity)).mpr (one_le_sqrt.mpr hnb)
  have heq : (n:ℝ)*(4/T) = 1/ε^2 := by
    unfold ε
    rw [div_pow, sq_sqrt (by positivity)]
    field_simp
  choose K hk hk0 hi hmean hall using fun i =>
    hmax n hn' (a i) (4/T) ε (ha i).1 hb (ha i).2 hh hε hε' heq
  let D := fun X => ∑ i, (1 + 64 * K i X)
  have hint (i : Fin m) : Integrable (fun X => 1 + 64 * K i X) (iidLaw linearLaw n) :=
    (integrable_const _).add ((hi i).const_mul _)
  refine ⟨D, Finset.measurable_sum _ (fun i _ =>
    measurable_const.add (measurable_const.mul (hk i))), ?_,
    integrable_finsetSum _ (fun i _ => hint i), ?_, ?_⟩
  · intro X
    refine Finset.sum_nonneg fun i _ => ?_
    have := hk0 i X
    positivity
  · unfold D
    rw [integral_finsetSum _ (fun i _ => hint i)]
    calc
      _ ≤ ∑ _ : Fin m, (1 + 64 * M) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [integral_add (integrable_const _) ((hi i).const_mul _),
          integral_const_mul, integral_const, probReal_univ, one_smul]
        gcongr
        exact hmean i
      _ = (m:ℝ) * (1 + 64 * M) := by simp [mul_add]
      _ ≤ 2*(1+64*M)*T := by
        rw [mul_right_comm 2]
        exact mul_le_mul_of_nonneg_right hm (by positivity)
  · have havoid := ae_all_iff.mpr (fun i => avoid_cdf n (a i))
    filter_upwards [linearLaw_pi_interior n, sampleTimes_injective n, havoid,
      ae_all_iff.mpr hall] with X hx hi' hne hbnd
    intro G hG
    obtain ⟨B,e,hB,rfl,hinj,hwin⟩ := hsnap G hG
    refine ⟨_, hB, ?_⟩
    rw [totalLoss, Finset.sum_image hinj.injOn, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hl,hlr,hr⟩ := hB.proper (e i) (Finset.mem_image_of_mem e (Finset.mem_univ i))
    obtain ⟨hw,hw',hla,hra⟩ := hwin i
    exact snap_cost hT hn hx hi' (hne i) hl hlr hr hw hw' hla hra (hbnd i)

end OracleCount
