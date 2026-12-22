module

public import Count.Grid
public import Count.Energy

/-! # From sample counts to the energy of the fitted curve

The same half-open bins determine both sample membership and pointwise
heights. Changes of endpoint convention occur only in Lebesgue integrals.
-/

open MeasureTheory
noncomputable section
@[expose] public section
namespace OracleCount

variable {n : ℕ} {B : Bins} {allowed : ℝ → Prop} {x T : ℝ} {e : ℝ × ℝ}

def histogram (X : Fin n → ℝ) (B : Bins) (x : ℝ) : ℝ :=
  ∑ e ∈ B, (Set.Ico e.1 e.2).indicator (fun _ => sampleHeight X e.1 e.2) x

theorem PartitionOn.disjoint (h : PartitionOn allowed B) :
    Set.PairwiseDisjoint (↑B : Set (ℝ × ℝ)) (fun e => Set.Ico e.1 e.2) := by
  intro e he f hf hef
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases (h.sep e he f hf).resolve_left hef with h | h
  · exact hx.2.not_ge (h.trans hy.1)
  · exact hy.2.not_ge (h.trans hx.1)

theorem PartitionOn.union_eq (h : PartitionOn allowed B) :
    (⋃ e ∈ B, Set.Ico e.1 e.2) = Set.Ico (0 : ℝ) 1 := by
  apply Set.Subset.antisymm
  · exact Set.iUnion₂_subset fun e he =>
      Set.Ico_subset_Ico (h.proper e he).1 (h.proper e he).2.2
  · intro x hx
    obtain ⟨e, he, hx'⟩ := h.covers x hx
    exact Set.mem_iUnion₂.mpr ⟨e, he, hx'⟩

theorem PartitionOn.histogram_eq (h : PartitionOn allowed B) (X : Fin n → ℝ)
    (he : e ∈ B) (hx : x ∈ Set.Ico e.1 e.2) :
    histogram X B x = sampleHeight X e.1 e.2 := by
  rw [histogram, Finset.sum_eq_single_of_mem e he, Set.indicator_of_mem hx]
  intro f hf hfe
  exact Set.indicator_of_notMem (fun hy => Set.disjoint_left.mp
    (h.disjoint hf he hfe) hy hx) _

/-- Integrate a function of height and location by integrating it at the
constant fitted height on each bin. Continuity is only needed in location. -/
theorem PartitionOn.integrate (h : PartitionOn allowed B) (X : Fin n → ℝ)
    (φ : ℝ → ℝ → ℝ) (hφ : ∀ c, Continuous (φ c)) :
    IntervalIntegrable (fun z => φ (histogram X B z) z) volume 0 1 ∧
      (∫ z in (0 : ℝ)..1, φ (histogram X B z) z) =
        ∑ e ∈ B, ∫ z in e.1..e.2, φ (sampleHeight X e.1 e.2) z := by
  let g := fun z => φ (histogram X B z) z
  have heq (e : ℝ × ℝ) (he : e ∈ B) :
      Set.EqOn g (φ (sampleHeight X e.1 e.2)) (Set.Ico e.1 e.2) := by
    intro z hz
    simp only [g, h.histogram_eq X he hz]
  have hint (e : ℝ × ℝ) (he : e ∈ B) :
      IntegrableOn g (Set.Ico e.1 e.2) volume := by
    rw [integrableOn_congr_fun (heq e he) measurableSet_Ico,
      integrableOn_congr_set_ae Ico_ae_eq_Ioc]
    exact (hφ _).intervalIntegrable e.1 e.2 |>.1
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      ← integrableOn_congr_set_ae Ico_ae_eq_Ioc, ← h.union_eq]
    exact integrableOn_finset_iUnion.mpr hint
  · rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc,
      ← h.union_eq, integral_biUnion_finset B (fun _ _ => measurableSet_Ico) h.disjoint hint]
    apply Finset.sum_congr rfl
    intro e he
    rw [intervalIntegral.integral_of_le (h.proper e he).2.1.le,
      ← integral_Ico_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ico (heq e he)

theorem PartitionOn.histogram_integrable (h : PartitionOn allowed B) (X : Fin n → ℝ) :
    IntervalIntegrable (histogram X B) volume 0 1 :=
  (h.integrate X (fun c _ => c) fun _ => continuous_const).1

theorem PartitionOn.loss_integrable (h : PartitionOn allowed B) (X : Fin n → ℝ) :
    IntervalIntegrable (fun z => (histogram X B z - density z) ^ 2) volume 0 1 :=
  (h.integrate X (fun c z => (c - density z) ^ 2) (by intro c; unfold density; fun_prop)).1

theorem PartitionOn.totalLoss_eq (h : PartitionOn allowed B) (X : Fin n → ℝ) :
    totalLoss X B = ∫ z in (0 : ℝ)..1, (histogram X B z - density z) ^ 2 := by
  rw [(h.integrate X (fun c z => (c - density z) ^ 2) (by intro c; unfold density; fun_prop)).2]
  unfold totalLoss sampleLoss binLoss sampleHeight
  apply Finset.sum_congr rfl
  intro e _
  simp_rw [fun z => sub_sq_comm (density z) (sampleMass X e.1 e.2 / (e.2 - e.1))]

/-- The fitted CDF discrepancy in transformed time. Only values on [0,T]
are used, where the physical location is uniquely determined. -/
def fitCurve (X : Fin n → ℝ) (B : Bins) (T t : ℝ) : ℝ :=
  let x := Function.invFunOn (fun z => T * cdf z) (Set.Icc (0 : ℝ) 1) t
  T ^ 2 * ((∫ z in (0 : ℝ)..x, histogram X B z) - cdf x)

theorem fitCurve_eq (X : Fin n → ℝ) (B : Bins) (hT : 0 < T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    fitCurve X B T (T * cdf x) = T ^ 2 * ((∫ z in (0 : ℝ)..x, histogram X B z) - cdf x) := by
  have hm : StrictMonoOn (fun z => T * cdf z) (Set.Icc (0 : ℝ) 1) := by
    intro y hy z _ hyz
    apply mul_lt_mul_of_pos_left _ hT
    unfold cdf
    nlinarith [hy.1]
  have hi := hm.injOn.leftInvOn_invFunOn hx
  unfold fitCurve
  simp only [hi]

theorem PartitionOn.fitCurve_energy_local (h : PartitionOn allowed B) (X : Fin n → ℝ)
    (hT : 0 < T) (hn : (n : ℝ) = T ^ 3) {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
    HasEnergyOn (fitCurve X B T) (T * cdf l) (T * cdf r)
      (2 * n * ∫ z in l..r, (histogram X B z - density z) ^ 2) :=
  HasEnergyOn.of_histogram hT hn (h.histogram_integrable X) (h.loss_integrable X)
    (fun _ hx => fitCurve_eq X B hT hx) hl hlr hr

theorem PartitionOn.fitCurve_energy (h : PartitionOn allowed B) (X : Fin n → ℝ)
    (hT : 0 < T) (hn : (n : ℝ) = T ^ 3) :
    HasEnergyOn (fitCurve X B T) 0 T (2 * n * totalLoss X B) := by
  rw [h.totalLoss_eq]
  have h₀ : cdf 0 = 0 := by norm_num [cdf]
  have h₁ : cdf 1 = 1 := by norm_num [cdf]
  simpa only [h₀, h₁, mul_zero, mul_one] using
    h.fitCurve_energy_local X hT hn le_rfl zero_le_one le_rfl

end OracleCount
