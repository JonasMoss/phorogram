module

public import PhiFinite.LawWindows
public import PhiFinite.MixWindows
public import PhiFinite.MixPrice
public import PhiFinite.RoundSum
import Mathlib.Tactic

/-! # Rounding in a few random windows

For 9.4 of `oracle/notes/phi-law-finite.md`. The first part has the rules for `winMean`. The second
part has the two uses of the rounding on one path, with the bound of `round_set` as a hypothesis.

* `winMean_paths`: the mean over the windows and the mean over the path can be exchanged.
* `winMean_rest`: the mean number of windows that are not in T.
* `path_first`: all windows are fine, and a share θ of them becomes coarse. The windows do not
  depend on the chain, so this gives the factor θ on every path.
* `path_second`: the last windows become coarse. The chain depends on T here, so the good knots are
  counted in the fixed set `restPts` of the points of the other windows. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

/-! ### Means over the windows -/

theorem winMean_add (m : ℕ) (θ : ℝ) (F H : Finset ℕ → ℝ) :
    winMean m θ (fun T => F T + H T) = winMean m θ F + winMean m θ H := by
  simp only [winMean, mul_add, Finset.sum_add_distrib]

theorem winMean_mul (m : ℕ) (θ r : ℝ) (F : Finset ℕ → ℝ) :
    winMean m θ (fun T => r * F T) = r * winMean m θ F := by
  simp only [winMean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ => by ring

theorem winMean_sum {α : Type*} (m : ℕ) (θ : ℝ) (s : Finset α) (F : Finset ℕ → α → ℝ) :
    winMean m θ (fun T => ∑ x ∈ s, F T x) = ∑ x ∈ s, winMean m θ (fun T => F T x) := by
  simp only [winMean, Finset.mul_sum]
  exact Finset.sum_comm

theorem winMean_paths (m : ℕ) (θ : ℝ) {F : Finset ℕ → (ℕ → ℝ) → ℝ}
    (h : ∀ T, Integrable (F T) gaussLaw) : winMean m θ (fun T => ∫ g, F T g ∂gaussLaw) =
      ∫ g, winMean m θ (fun T => F T g) ∂gaussLaw ∧
    Integrable (fun g => winMean m θ (fun T => F T g)) gaussLaw := by
  have h1 (T : Finset ℕ) : Integrable
      (fun g => θ^T.card * (1-θ)^(m-T.card) * F T g) gaussLaw := (h T).const_mul _
  unfold winMean
  refine ⟨?_, integrable_finsetSum _ fun T _ => h1 T⟩
  rw [integral_finsetSum _ fun T _ => h1 T]
  exact Finset.sum_congr rfl fun T _ => (integral_const_mul _ _).symm

theorem winMean_if {m c : ℕ} (hc : c < m) (θ r : ℝ) :
    winMean m θ (fun T => if c ∈ T then r else 0) = θ * r := by
  rw [(winMean_mem hc (H := fun _ => r) (fun _ => rfl) θ).1, winMean_const]

/-- The mean number of windows that are not in T. -/
theorem winMean_rest (m : ℕ) (θ : ℝ) :
    winMean m θ (fun T => ((Finset.range m \ T).card : ℝ)) = m * (1-θ) := by
  have h (T : Finset ℕ) : ((Finset.range m \ T).card : ℝ) =
      ∑ c ∈ Finset.range m, if c ∈ T then (0:ℝ) else 1 := by
    rw [Finset.card_eq_sum_ones, Finset.sdiff_eq_filter, Finset.sum_filter]
    push_cast
    exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp_all
  simp only [h]
  rw [winMean_sum]
  have h1 : ∀ c ∈ Finset.range m, winMean m θ (fun T => if c ∈ T then (0:ℝ) else 1) = 1-θ :=
    fun c hc => by
      rw [(winMean_mem (Finset.mem_range.1 hc) (H := fun _ => (1:ℝ)) (fun _ => rfl) θ).2,
        winMean_const, mul_one]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The points of the windows that are not in T. -/
def restPts (N m : ℕ) (T : Finset ℕ) : Finset ℕ :=
  ((Finset.range m \ T) ×ˢ Finset.range N).image fun x => x.1 * N + x.2

theorem mem_restPts {N m p : ℕ} {T : Finset ℕ} (hN : 0 < N) (h : p / N ∈ Finset.range m \ T) :
    p ∈ restPts N m T := by
  refine Finset.mem_image.2 ⟨(p/N, p%N), Finset.mem_product.2 ⟨h, ?_⟩, Nat.div_add_mod' p N⟩
  exact Finset.mem_range.2 (Nat.mod_lt _ hN)

theorem restPts_card (N m : ℕ) (T : Finset ℕ) :
    (restPts N m T).card ≤ (Finset.range m \ T).card * N := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range]

/-! ### Means over the path -/

/-- f has a mean of at most C. -/
def MeanLe (f : (ℕ → ℝ) → ℝ) (C : ℝ) : Prop := Integrable f gaussLaw ∧ ∫ g, f g ∂gaussLaw ≤ C

theorem MeanLe.add {f f' : (ℕ → ℝ) → ℝ} {C C' : ℝ} (h : MeanLe f C) (h' : MeanLe f' C') :
    MeanLe (fun g => f g + f' g) (C + C') := by
  refine ⟨h.1.add h'.1, ?_⟩
  rw [integral_add h.1 h'.1]
  exact add_le_add h.2 h'.2

theorem MeanLe.mul {f : (ℕ → ℝ) → ℝ} {C r : ℝ} (hr : 0 ≤ r) (h : MeanLe f C) :
    MeanLe (fun g => r * f g) (r * C) := by
  refine ⟨h.1.const_mul r, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.2 hr

theorem MeanLe.const (r : ℝ) : MeanLe (fun _ => r) r :=
  ⟨integrable_const r, by simp⟩

theorem MeanLe.bound {f f' : (ℕ → ℝ) → ℝ} {C : ℝ} (h : MeanLe f C) (h' : Integrable f' gaussLaw)
    (hf : ∀ g, f' g ≤ f g) : ∫ g, f' g ∂gaussLaw ≤ C :=
  (integral_mono h' h.1 hf).trans h.2

theorem integral_of_lintegral {f : (ℕ → ℝ) → ℝ} {C : ℝ} (hf : Measurable f) (h0 : ∀ g, 0 ≤ f g)
    (hC : 0 ≤ C) (h : ∫⁻ g, ENNReal.ofReal (f g) ∂gaussLaw ≤ ENNReal.ofReal C) :
    MeanLe f C := by
  have h1 : Integrable f gaussLaw :=
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (ae_of_all _ h0)).1
      (h.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨h1, (ENNReal.ofReal_le_ofReal_iff hC).1 ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ h0)]

theorem goodKnot_measurable (δ ρ σ U Y : ℝ) (i p j : ℕ) :
    MeasurableSet {g : ℕ → ℝ | GoodKnot δ ρ σ U Y g i p j} := by
  have hk : Measurable fun g : ℕ → ℝ => |kink δ g i p j| :=
    (((slope_measurable p j).sub (slope_measurable i p)).div_const _).norm
  have h1 : Measurable fun g : ℕ → ℝ => |MeshExcess.slope g i p| := (slope_measurable i p).norm
  have h2 : Measurable fun g : ℕ → ℝ => |MeshExcess.slope g p j| := (slope_measurable p j).norm
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((measurableSet_le h1 measurable_const).inter ((measurableSet_le h2 measurable_const).inter
      ((measurableSet_le measurable_const hk).inter (measurableSet_le hk measurable_const))))))

theorem moveMain_measurable (δ : ℝ) (i p j : ℕ) : Measurable fun g => moveMain δ g i p j := by
  have hk : Measurable fun g : ℕ → ℝ => |kink δ g i p j| :=
    (((slope_measurable p j).sub (slope_measurable i p)).div_const _).norm
  have hg : Measurable fun g : ℕ → ℝ => g (p-1) := measurable_pi_apply _
  exact ((hk.const_mul _).mul hg.norm).add (((hg.pow_const 2).const_mul _).mul_const _)

theorem moveMain_nonneg {δ : ℝ} (hδ : 0 < δ) (g : ℕ → ℝ) {i p j : ℕ} (h1 : i < p) (h2 : p < j) :
    0 ≤ moveMain δ g i p j := by
  have := len_pos h1
  have := len_pos h2
  unfold moveMain; positivity

theorem moveRest_nonneg {δ : ℝ} (hδ : 0 < δ) (g : ℕ → ℝ) {i p j : ℕ} (h1 : i < p) (h2 : p < j) :
    0 ≤ moveRest δ g i p j := by
  have := len_pos h1
  have := len_pos h2
  have := len_pos (h1.trans h2)
  unfold moveRest; positivity

/-! ### The two uses of the rounding -/

/-- The mass of a knot. -/
def massAt (δ : ℝ) (g : ℕ → ℝ) (i p j : ℕ) : ℝ := δ * ((j:ℝ) - i) * (1 + g (p-1)^4)

theorem massAt_measurable (δ : ℝ) (i p j : ℕ) : Measurable fun g => massAt δ g i p j :=
  (((measurable_pi_apply (p-1)).pow_const 4).const_add 1).const_mul _

theorem massAt_nonneg {δ : ℝ} (hδ : 0 < δ) (g : ℕ → ℝ) {i p j : ℕ} (h1 : i < p) (h2 : p < j) :
    0 ≤ massAt δ g i p j := by
  have := len_pos (h1.trans h2)
  unfold massAt; positivity

/-- The price of rounding the knots in A. -/
def roundCost (δ K Kₑ : ℝ) (A : Set ℕ) (g : ℕ → ℝ) (i p j : ℕ) : ℝ :=
  open scoped Classical in
  if p ∈ A then K * moveMain δ g i p j + Kₑ * moveRest δ g i p j else 0

variable {δ e K Kₑ θ C x Y ρ σ U : ℝ} {N m : ℕ} {g : ℕ → ℝ} {T : Finset ℕ}

theorem path_first (hδ : 0 < δ) (hN : 0 < N) (hK : 0 ≤ K) (hKₑ : 0 ≤ Kₑ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hr : ∀ A : Set ℕ, (∀ k ∈ A, Odd k) → cost δ e (odds N ∅ ∪ A) (N*m) g ≤
      cost δ e (odds N ∅) (N*m) g + knotSum (chain δ e (odds N ∅) (N*m) g) (roundCost δ K Kₑ A g)) :
    winMean m θ (fun T => cost δ e (odds N T) (N*m) g) ≤ cost δ e (odds N ∅) (N*m) g +
      (θ * (K * knotSum (chain δ e (odds N ∅) (N*m) g) (moveMain δ g)) +
        Kₑ * knotSum (chain δ e (odds N ∅) (N*m) g) (moveRest δ g)) := by
  classical
  set P := chain δ e (odds N ∅) (N*m) g with hP
  have h2 (T : Finset ℕ) : cost δ e (odds N T) (N*m) g ≤ cost δ e (odds N ∅) (N*m) g +
      (knotSum P (fun i p j => if p / N ∈ T then K * moveMain δ g i p j else 0) +
        Kₑ * knotSum P (moveRest δ g)) := by
    have h3 := hr (odds N T) fun k hk => hk.1
    have h4 : odds N ∅ ∪ odds N T = odds N T := by
      ext k; simp [odds]
    rw [h4] at h3
    refine h3.trans (by
      gcongr
      rw [← knotSum_mul, ← knotSum_add]
      refine knotSum_le fun i p j a1 a2 => ?_
      have a3 := mul_nonneg hK (moveMain_nonneg hδ g a1.2.2.1 a2.2.2.1)
      have a4 := mul_nonneg hKₑ (moveRest_nonneg hδ g a1.2.2.1 a2.2.2.1)
      unfold roundCost
      by_cases a5 : p ∈ odds N T
      · rw [ite_eq_left a5, ite_eq_left a5.2]
      · rw [ite_eq_right a5]
        split_ifs <;> linarith)
  refine (winMean_mono h0 h1 fun T _ => h2 T).trans (le_of_eq ?_)
  rw [winMean_add, winMean_const, winMean_add, winMean_const]
  congr 2
  rw [← knotSum_mul, ← knotSum_mul]
  unfold knotSum
  rw [winMean_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have h3 := (Finset.mem_filter.1 hy).2
  have h4 : y.2.1 < N*m := h3.2.2.2.1.trans_le (pts_le h3.2.2.1)
  exact winMean_if ((Nat.div_lt_iff_lt_mul hN).2 (by rwa [mul_comm])) θ _

/-- The knots of `path_second`: they are not good, or they are counted, or they have a small
mass. -/
def goodAt (δ ρ σ U Y : ℝ) (A : Finset ℕ) (g : ℕ → ℝ) (i p j : ℕ) : ℝ :=
  open scoped Classical in if p ∈ A ∧ GoodKnot δ ρ σ U Y g i p j then 1 else 0

def badAt (δ ρ σ U Y : ℝ) (g : ℕ → ℝ) (i p j : ℕ) : ℝ :=
  open scoped Classical in if GoodKnot δ ρ σ U Y g i p j then 0 else moveMain δ g i p j

theorem path_second (hδ : 0 < δ) (hN : 0 < N) (hK : 0 ≤ K) (hKₑ : 0 ≤ Kₑ) (hC : 0 ≤ C) (hx : 0 < x)
    (hT : T ⊆ Finset.range m)
    (hr : ∀ A : Set ℕ, (∀ k ∈ A, Odd k) → cost δ e (odds N T ∪ A) (N*m) g ≤
      cost δ e (odds N T) (N*m) g + knotSum (chain δ e (odds N T) (N*m) g) (roundCost δ K Kₑ A g))
    (hm : ∀ i p j, Next (chain δ e (odds N T) (N*m) g) i p →
      Next (chain δ e (odds N T) (N*m) g) p j →
        moveMain δ g i p j ≤ C * (δ * ((j:ℝ) - i) * (1/x + x * (1 + g (p-1)^4)))) :
    let P := chain δ e (odds N T) (N*m) g
    cost δ e (odds N (Finset.range m)) (N*m) g ≤ cost δ e (odds N T) (N*m) g +
      (K * knotSum P (badAt δ ρ σ U Y g) +
        (K * C * (Y/x) * knotSum P (goodAt δ ρ σ U Y (restPts N m T) g) +
          (K * C * x * knotSum P (massAt δ g) + Kₑ * knotSum P (moveRest δ g)))) := by
  classical
  intro P
  have h3 := hr (odds N (Finset.range m \ T)) fun k hk => hk.1
  have h4 : odds N T ∪ odds N (Finset.range m \ T) = odds N (Finset.range m) := by
    ext k
    simp only [odds, mem_union, mem_ofPred_eq, Finset.mem_sdiff]
    constructor
    · rintro (⟨a, b⟩ | ⟨a, b, -⟩)
      exacts [⟨a, hT b⟩, ⟨a, b⟩]
    · rintro ⟨a, b⟩
      by_cases c : k / N ∈ T
      exacts [.inl ⟨a, c⟩, .inr ⟨a, b, c⟩]
  rw [h4] at h3
  refine h3.trans ?_
  gcongr
  rw [← knotSum_mul, ← knotSum_mul, ← knotSum_mul, ← knotSum_mul, ← knotSum_add, ← knotSum_add,
    ← knotSum_add]
  refine knotSum_le fun i p j a1 a2 => ?_
  have b1 := moveMain_nonneg hδ g a1.2.2.1 a2.2.2.1
  have b2 := mul_nonneg hKₑ (moveRest_nonneg hδ g a1.2.2.1 a2.2.2.1)
  have b3 := massAt_nonneg hδ g a1.2.2.1 a2.2.2.1
  have b4 : 0 ≤ K * C * x * massAt δ g i p j := by positivity
  have b5 := mul_nonneg hK b1
  unfold roundCost badAt goodAt
  by_cases a5 : p ∈ odds N (Finset.range m \ T)
  · rw [ite_eq_left a5]
    by_cases a6 : GoodKnot δ ρ σ U Y g i p j
    · rw [ite_eq_left a6, ite_eq_left ⟨mem_restPts hN a5.2, a6⟩]
      have b6 : K * moveMain δ g i p j ≤ K * C * (Y/x) + K * C * x * massAt δ g i p j := by
        calc _ ≤ K * (C * (δ * ((j:ℝ) - i) * (1/x + x * (1 + g (p-1)^4)))) := by
              gcongr; exact hm i p j a1 a2
          _ = K * C * ((δ * ((j:ℝ) - i))/x) + K * C * x * massAt δ g i p j := by
              unfold massAt; ring
          _ ≤ _ := by gcongr; exact a6.2.2.1
      linarith
    · rw [ite_eq_right a6, ite_eq_right fun h => a6 h.2]
      linarith
  · rw [ite_eq_right a5]
    split_ifs with a6 a7 a7
    · have : 0 ≤ Y := by
        have := len_pos (a1.2.2.1.trans a2.2.2.1)
        exact le_trans (by positivity) a6.2.2.1
      have : 0 ≤ K * C * (Y/x) := by positivity
      linarith
    · linarith
    · exact absurd a7.2 a6
    · linarith

end OracleCount.PhiFinite
