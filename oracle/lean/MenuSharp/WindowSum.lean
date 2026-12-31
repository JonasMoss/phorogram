module

public import MenuSharp.WindowEnds
public import MenuSharp.Reference
import Mathlib.Tactic

/-! # One window over a level, summed over the shifts of the menu

`winLoss` is what the allowed points near the highest point of the window miss. `window_sum`: summed
over all shifts of a periodic menu, its mean over the event that the window passes its level is at
least the probability of this event times the sum of `peakMean` over a period, up to small terms. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

variable {k P G Nb J K m₀ a N : ℕ} {B : ℤ → Prop} {T : ℝ} {ε : ℝ≥0∞} {m : (ℕ → ℝ) → ℝ}

/-- The places of a window that are not near an end. -/
def inner (J n : ℕ) : Finset ℕ := (Finset.range (n+1)).filter fun j => J+1 ≤ j ∧ J+1 ≤ n-j

/-- What the allowed points near the highest point of the window at a miss. It is 0 if the highest
point is near an end. -/
def winLoss (k J : ℕ) (T : ℝ) (B : ℤ → Prop) (σ : ℤ) (a N : ℕ) (g ν : ℕ → ℝ) : ℝ≥0∞ :=
  ∑ j ∈ inner J (N-1), {s : ℕ → ℝ | Peak (N-1) j s}.indicator 1 (stepsFrom a g) *
    winMiss k J T B (σ + (k*(a+j) : ℕ)) a j g ν

theorem winLoss_measurable (k J : ℕ) (T : ℝ) (B : ℤ → Prop) (σ : ℤ) (a N : ℕ) :
    Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => winLoss k J T B σ a N q.1 q.2 := by
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  have h1 : Measurable fun q : (ℕ → ℝ) × (ℕ → ℝ) => stepsFrom a q.1 :=
    (steps_measurable a).comp measurable_fst
  have h2 := (measurable_one.indicator (peak_measurable (N-1) j) :
    Measurable ({s : ℕ → ℝ | Peak (N-1) j s}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞))).comp h1
  exact h2.mul (winMiss_measurable k J T B (σ + (k*(a+j) : ℕ)) a j)

/-- The sum of `peakMean` over the shifts. -/
theorem shift_sum (h : Pattern k P G Nb B) (J K : ℕ) (T : ℝ) (b : ℕ) :
    ∑ σ ∈ Finset.range (k*P), peakMean k J K T B ((σ:ℤ) + (b:ℕ)) =
      ∑ t ∈ Finset.range (k*P), peakMean k J K T B (t:ℤ) := by
  simp only [← pm_of]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => pm_nonneg _ _ _ _ _ _,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => pm_nonneg _ _ _ _ _ _]
  congr 1
  rw [← per_sum (f := fun x : ℕ => pm k J K T B (x:ℤ)) (Q := k*P) (fun x => by
    have := h.pm_per J K T (x:ℤ)
    push_cast at this ⊢; exact this) b]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1; push_cast; ring

/-- The sum over the places of the highest point. -/
theorem pass_total (hm : Measurable m) (a n : ℕ) :
    ∑ j ∈ Finset.range (n+1), gaussLaw (Pass a n j m) = gaussLaw {g | m g < top 0 (stepsFrom a g) n} := by
  have mt : MeasurableSet {g | m g < top 0 (stepsFrom a g) n} :=
    measurableSet_lt hm ((top_measurable 0 n).comp (steps_measurable a))
  have h0 (j : ℕ) : gaussLaw (Pass a n j m) =
      ∫⁻ g, (Pass a n j m).indicator 1 g ∂gaussLaw :=
    (lintegral_indicator_one (pass_measurable hm a n j)).symm
  simp only [h0]
  rw [← lintegral_indicator_one mt, ← lintegral_finsetSum _ fun j _ =>
    measurable_one.indicator (pass_measurable hm a n j)]
  have h1 := peak_one n
  rw [← steps_law a] at h1
  have h2 := ae_of_ae_map (steps_measurable a).aemeasurable h1
  refine lintegral_congr_ae ?_
  filter_upwards [h2] with g hg
  by_cases h3 : g ∈ {g | m g < top 0 (stepsFrom a g) n}
  · rw [indicator_of_mem h3, Pi.one_apply, ← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h4 : Peak n j (stepsFrom a g)
    · rw [indicator_of_mem (show g ∈ Pass a n j m from ⟨h3, h4⟩),
        indicator_of_mem (show stepsFrom a g ∈ {g | Peak n j g} from h4)]; rfl
    · rw [indicator_of_notMem fun h5 : g ∈ Pass a n j m => h4 h5.2,
        indicator_of_notMem (show stepsFrom a g ∉ {g | Peak n j g} from h4)]
  · rw [indicator_of_notMem h3]
    exact Finset.sum_eq_zero fun j _ => indicator_of_notMem (fun h5 : g ∈ Pass a n j m => h3 h5.1) _

/-- The mean of `winLoss` on the event, as a sum over the places. -/
theorem winLoss_mean (k J : ℕ) (T : ℝ) (B : ℤ → Prop) (σ : ℤ) (hm : Measurable m) (a N : ℕ) :
    ∑ j ∈ inner J (N-1), ∫⁻ f, (Pass a (N-1) j m).indicator 1 (groupSum k f) *
        winMiss k J T B (σ + (k*(a+j) : ℕ)) a j (groupSum k f) (noise k f) ∂gaussLaw =
      ∫⁻ f, {g | m g < high a N g}.indicator 1 (groupSum k f) *
        winLoss k J T B σ a N (groupSum k f) (noise k f) ∂gaussLaw := by
  have mq : Measurable fun f : ℕ → ℝ => (groupSum k f, noise k f) :=
    (groupSum_measurable k).prodMk (noise_measurable k)
  have hM (j : ℕ) : Measurable fun f => (Pass a (N-1) j m).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) (groupSum k f) *
      winMiss k J T B (σ + (k*(a+j) : ℕ)) a j (groupSum k f) (noise k f) := by
    have h1 : Measurable ((Pass a (N-1) j m).indicator (1 : (ℕ → ℝ) → ℝ≥0∞)) :=
      measurable_one.indicator (pass_measurable hm a (N-1) j)
    have h2 := (winMiss_measurable k J T B (σ + (k*(a+j) : ℕ)) a j).comp mq
    exact (h1.comp (groupSum_measurable k)).mul h2
  rw [← lintegral_finsetSum _ fun j _ => hM j]
  refine lintegral_congr fun f => ?_
  rw [winLoss, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc]
  congr 1
  set g := groupSum k f
  by_cases h3 : g ∈ {g | m g < high a N g}
  · rw [indicator_of_mem h3, Pi.one_apply, one_mul]
    by_cases h4 : Peak (N-1) j (stepsFrom a g)
    · rw [indicator_of_mem (show g ∈ Pass a (N-1) j m from ⟨h3, h4⟩),
        indicator_of_mem (show stepsFrom a g ∈ {g | Peak (N-1) j g} from h4)]; rfl
    · rw [indicator_of_notMem fun h5 : g ∈ Pass a (N-1) j m => h4 h5.2,
        indicator_of_notMem (show stepsFrom a g ∉ {g | Peak (N-1) j g} from h4)]
  · rw [indicator_of_notMem h3, zero_mul, indicator_of_notMem fun h5 : g ∈ Pass a (N-1) j m => h3 h5.1]

/-- **One window over a level, over all shifts of the menu.** -/
theorem window_sum (hB : Pattern k P G Nb B) (hKJ : J+1 ≤ K) (H : Lower K m₀ T ε) (hm : Measurable m)
    (hO : OutLevel a (N-1) m) :
    (∑ t ∈ Finset.range (k*P), peakMean k J K T B (t:ℤ)) * gaussLaw {g | m g < high a N g} ≤
      ∑ σ ∈ Finset.range (k*P), ∫⁻ f, {g | m g < high a N g}.indicator 1 (groupSum k f) *
        winLoss k J T B (σ:ℤ) a N (groupSum k f) (noise k f) ∂gaussLaw +
      (k*P : ℕ)*(2*ε*gaussLaw {g | m g < high a N g} +
        ENNReal.ofReal T*gaussLaw {g | m g < high a N g ∧ stepsFrom a g ∈ Ends (N-1) (K+m₀)}) := by
  classical
  set n := N-1 with hn
  set S := ∑ t ∈ Finset.range (k*P), peakMean k J K T B (t:ℤ) with hS
  have hST : S ≤ (k*P : ℕ)*ENNReal.ofReal T := by
    have h1 : ∀ t ∈ Finset.range (k*P), peakMean k J K T B (t:ℤ) ≤ ENNReal.ofReal T :=
      fun t _ => peakMean_le K (t:ℤ)
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]
  set mid := (Finset.range (n+1)).filter fun j => K+m₀ ≤ j ∧ K+m₀ ≤ n-j
  have cover : {g | m g < high a N g} ⊆ {g | m g < high a N g ∧ stepsFrom a g ∈ Ends n (K+m₀)} ∪
      ⋃ j ∈ mid, Pass a n j m := by
    intro g hg
    obtain ⟨j, hj⟩ := exists_peak n (stepsFrom a g)
    have hj' : j ∈ Finset.range (n+1) := Finset.mem_range.2 (by have := hj.1; omega)
    by_cases h : K+m₀ ≤ j ∧ K+m₀ ≤ n-j
    · right; simp only [mem_iUnion]
      exact ⟨j, Finset.mem_filter.2 ⟨hj', h⟩, hg, hj⟩
    · exact Or.inl ⟨hg, j, hj', hj, h⟩
  have h1 : gaussLaw {g | m g < high a N g} ≤
      gaussLaw {g | m g < high a N g ∧ stepsFrom a g ∈ Ends n (K+m₀)} +
        ∑ j ∈ mid, gaussLaw (Pass a n j m) :=
    (measure_mono cover).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
  have h2 : ∑ j ∈ mid, S*gaussLaw (Pass a n j m) ≤
      ∑ σ ∈ Finset.range (k*P), ∫⁻ f, {g | m g < high a N g}.indicator 1 (groupSum k f) *
        winLoss k J T B (σ:ℤ) a N (groupSum k f) (noise k f) ∂gaussLaw +
          (k*P : ℕ)*(2*ε*gaussLaw {g | m g < high a N g}) := by
    have h3 (j : ℕ) (hj : j ∈ mid) : S*gaussLaw (Pass a n j m) ≤ ∑ σ ∈ Finset.range (k*P),
        (∫⁻ f, (Pass a n j m).indicator 1 (groupSum k f) *
          winMiss k J T B ((σ:ℤ) + (k*(a+j) : ℕ)) a j (groupSum k f) (noise k f) ∂gaussLaw +
            2*ε*gaussLaw (Pass a n j m)) := by
      obtain ⟨-, q1, q2⟩ := Finset.mem_filter.1 hj
      have q3 := Finset.mem_range.1 (Finset.mem_filter.1 hj).1
      rw [hS, ← shift_sum hB J K T (k*(a+j)), Finset.sum_mul]
      exact Finset.sum_le_sum fun σ _ => window_mean hB.k_pos hKJ H q1 (by omega) hm hO _
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib]
    refine add_le_add (Finset.sum_le_sum fun σ _ => ?_) ?_
    · rw [← winLoss_mean k J T B σ hm a N]
      refine Finset.sum_le_sum_of_subset fun j hj => ?_
      obtain ⟨q0, q1, q2⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_filter.2 ⟨q0, by omega, by omega⟩
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      have h4 : ∑ j ∈ mid, gaussLaw (Pass a n j m) ≤ gaussLaw {g | m g < high a N g} :=
        (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans_eq (pass_total hm a n)
      gcongr
  calc S*gaussLaw {g | m g < high a N g} ≤ S*(gaussLaw {g | m g < high a N g ∧
        stepsFrom a g ∈ Ends n (K+m₀)} + ∑ j ∈ mid, gaussLaw (Pass a n j m)) := mul_le_mul' le_rfl h1
    _ = S*gaussLaw {g | m g < high a N g ∧ stepsFrom a g ∈ Ends n (K+m₀)} +
        ∑ j ∈ mid, S*gaussLaw (Pass a n j m) := by rw [mul_add, Finset.mul_sum]
    _ ≤ (k*P : ℕ)*ENNReal.ofReal T*gaussLaw {g | m g < high a N g ∧
        stepsFrom a g ∈ Ends n (K+m₀)} + _ := add_le_add (mul_le_mul' hST le_rfl) h2
    _ = _ := by ring

end OracleCount.MenuSharp
