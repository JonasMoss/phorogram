module

public import WeakTrend.Paths
public import WeakTrend.Thirds
public import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! # The law of the gaps between the zeros, in the limit

`gapN n i L` is the mean number of gaps from the cell i to the cell i+L. `gaps_tendsto`: the mean of
the sum over the gaps of length times ψ(left end, right end) tends to the integral of ψ against the
density of `Thirds`. The proof: the density of the steps converges at every point and all masses are
at most one (Scheffé). -/

open MeasureTheory Set Finset Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

variable {n : ℕ}

/-- The mean number of gaps from the cell i to the cell i+L. -/
def gapN (n i L : ℕ) : ℝ := W i * (W L / L) * W (n-i-L) / W n

theorem tot_gaps (n : ℕ) (g : ℕ → ℕ → ℝ) :
    tot n n (fun l => ∑ p ∈ spots n, ind (Cons p.2 p.1 l) * g p.2 p.1) / W n =
      ∑ p ∈ spots n, gapN n p.2 p.1 * g p.2 p.1 := by
  rw [tot_sum, sum_div]
  refine sum_congr rfl fun p hp => ?_
  have h := mem_spots.mp hp
  simp only [mul_comm _ (g p.2 p.1)]
  rw [tot_mul, tot_cons h.1 h.2, gapN]; ring

theorem gapN_nonneg (n i L : ℕ) : 0 ≤ gapN n i L := by
  have := W_pos i; have := W_pos L; have := W_pos (n-i-L); have := W_pos n
  unfold gapN; positivity

theorem gapN_sum (hn : 0 < n) : ∑ p ∈ spots n, gapN n p.2 p.1 * ((p.1:ℝ)/n) ≤ 1 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hW := W_pos n
  rw [← tot_gaps n fun _ L => (L:ℝ)/n, div_le_one hW]
  have h : tot n n (fun l => ∑ p ∈ spots n, ind (Cons p.2 p.1 l) * ((p.1:ℝ)/n)) ≤
      tot n n fun _ => 1 := tot_mono' fun l => by
    have h1 := gapSum_le n l
    calc _ = (∑ p ∈ spots n, ind (Cons p.2 p.1 l) * (p.1:ℝ))/n := by
          rw [sum_div]; exact sum_congr rfl fun p _ => by ring
      _ ≤ 1 := (div_le_one hn0).mpr h1
  rwa [← W_eq] at h
where
  tot_mono' {M r : ℕ} {φ ψ : List ℕ → ℝ} (h : ∀ l, φ l ≤ ψ l) : tot M r φ ≤ tot M r ψ :=
    tot_mono fun l _ _ => h l

/-! ### Step functions -/

/-- The step function on squares of side 1/n with values A i L. -/
def steps (n : ℕ) (A : ℕ → ℕ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 ≤ p.1 ∧ 0 ≤ p.2 then A ⌊n*p.1⌋₊ ⌊n*p.2⌋₊ else 0

theorem steps_meas (n : ℕ) (A : ℕ → ℕ → ℝ) : Measurable (steps n A) := by
  refine Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_const measurable_snd)) ?_ measurable_const
  exact (Measurable.of_discrete (f := fun q : ℕ × ℕ => A q.1 q.2)).comp
    ((Nat.measurable_floor.comp (measurable_fst.const_mul _)).prodMk
      (Nat.measurable_floor.comp (measurable_snd.const_mul _)))

theorem steps_int (hn : 0 < n) {A : ℕ → ℕ → ℝ} (hA : ∀ i L, ¬ (1 ≤ L ∧ i + L ≤ n) → A i L = 0) :
    Integrable (steps n A) ∧ ∫ p, steps n A p = (∑ q ∈ spots n, A q.2 q.1)/n^2 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  let box (q : Σ _ : ℕ, ℕ) : Set (ℝ × ℝ) :=
    Set.Ico ((q.2:ℝ)/n) (((q.2:ℝ)+1)/n) ×ˢ Set.Ico ((q.1:ℝ)/n) (((q.1:ℝ)+1)/n)
  have hb (q) : MeasurableSet (box q) := measurableSet_Ico.prod measurableSet_Ico
  have hv (q) : volume (box q) = ENNReal.ofReal (1/n) * ENNReal.ofReal (1/n) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
    congr 2 <;> ring
  have hvr (q) : volume.real (box q) = 1/(n:ℝ)^2 := by
    rw [measureReal_def, hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    ring
  have mem (x : ℝ) (hx : 0 ≤ x) (i : ℕ) : x ∈ Set.Ico ((i:ℝ)/n) (((i:ℝ)+1)/n) ↔ i = ⌊n*x⌋₊ := by
    rw [eq_comm, Nat.floor_eq_iff (by positivity), Set.mem_Ico, div_le_iff₀ hn0, lt_div_iff₀ hn0,
      mul_comm x]
  have e : steps n A = fun p => ∑ q ∈ spots n, (box q).indicator (fun _ => A q.2 q.1) p := by
    funext ⟨s, x⟩
    by_cases h : 0 ≤ s ∧ 0 ≤ x
    · simp only [steps, h, and_self, ite_true]
      have hbox (q : Σ _ : ℕ, ℕ) : (s,x) ∈ box q ↔ q = ⟨⌊n*x⌋₊, ⌊n*s⌋₊⟩ := by
        obtain ⟨L, i⟩ := q
        simp only [box, Set.mem_prod, mem _ h.1, mem _ h.2, Sigma.mk.injEq, heq_eq_eq]
        exact and_comm
      by_cases hq : (⟨⌊n*x⌋₊, ⌊n*s⌋₊⟩ : Σ _ : ℕ, ℕ) ∈ spots n
      · rw [sum_eq_single_of_mem _ hq fun q _ hne => indicator_of_notMem (mt (hbox q).mp hne) _,
          indicator_of_mem ((hbox _).mpr rfl)]
      · rw [hA _ _ (mt mem_spots.mpr hq), sum_eq_zero]
        intro q hq'
        exact indicator_of_notMem (fun h' => hq ((hbox q).mp h' ▸ hq')) _
    · rw [steps, ite_eq_right h, sum_eq_zero]
      intro q _
      refine indicator_of_notMem (fun h' => h ⟨?_, ?_⟩) _
      · exact le_trans (by positivity) h'.1.1
      · exact le_trans (by positivity) h'.2.1
  have hi (q) : Integrable ((box q).indicator fun _ => A q.2 q.1) :=
    (integrable_indicator_iff (hb q)).mpr (integrableOn_const (by
      rw [hv]; exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne))
  rw [e]
  refine ⟨integrable_finsetSum _ fun q _ => hi q, ?_⟩
  rw [integral_finsetSum _ fun q _ => hi q, sum_div]
  refine sum_congr rfl fun q _ => ?_
  rw [integral_indicator_const _ (hb q), hvr, smul_eq_mul]; ring

/-! ### Scheffé's lemma with a bounded factor -/

theorem scheffe {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ} {G : ℕ → α → ℝ}
    {ψ : ℕ → α → ℝ} {ψ0 : α → ℝ} {C : ℝ} {T : Set α} (hT : ∀ x ∉ T, g x = 0)
    (hg0 : ∀ x, 0 ≤ g x) (hg : Integrable g μ) (hG0 : ∀ n x, 0 ≤ G n x)
    (hG : ∀ n, Integrable (G n) μ) (hle : ∀ᶠ n in atTop, ∫ x, G n x ∂μ ≤ ∫ x, g x ∂μ)
    (hlim : ∀ x ∈ T, Tendsto (fun n => G n x) atTop (𝓝 (g x)))
    (hψm : ∀ n, Measurable (ψ n)) (hψ0m : Measurable ψ0) (hψ : ∀ n x, |ψ n x| ≤ C)
    (hψl : ∀ x ∈ T, Tendsto (fun n => ψ n x) atTop (𝓝 (ψ0 x))) :
    Tendsto (fun n => ∫ x, G n x * ψ n x ∂μ) atTop (𝓝 (∫ x, g x * ψ0 x ∂μ)) := by
  have hC : ∀ x : α, 0 ≤ C := fun x => (abs_nonneg _).trans (hψ 0 x)
  have hψ0 : ∀ x ∈ T, |ψ0 x| ≤ C := fun x hx =>
    le_of_tendsto (hψl x hx).abs (Eventually.of_forall fun n => hψ n x)
  -- the positive part of the difference
  have a1 : Tendsto (fun n => ∫ x, max (g x - G n x) 0 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n x => max (g x - G n x) 0) (f := fun _ => 0) g
      (fun n => ((hg.sub (hG n)).pos_part).aestronglyMeasurable) hg
      (fun n => ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [hG0 n x]) (hg0 x))
      (ae_of_all _ fun x => by
        by_cases hx : x ∈ T
        · have := ((hlim x hx).const_sub (g x)).max (tendsto_const_nhds (x := (0:ℝ)))
          simpa using this
        · have : ∀ n, max (g x - G n x) 0 = 0 := fun n => max_eq_right (by
            rw [hT x hx]; linarith [hG0 n x])
          simp [this])
    simpa using h
  have a2 : Tendsto (fun n => ∫ x, g x * |ψ n x - ψ0 x| ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n x => g x * |ψ n x - ψ0 x|) (f := fun _ => 0) (fun x => g x * (2*C))
      (fun n => hg.aestronglyMeasurable.mul
        ((hψm n).sub hψ0m).norm.aestronglyMeasurable) (hg.mul_const _)
      (fun n => ae_of_all _ fun x => by
        by_cases hx : x ∈ T
        · rw [Real.norm_of_nonneg (mul_nonneg (hg0 x) (abs_nonneg _))]
          refine mul_le_mul_of_nonneg_left ?_ (hg0 x)
          have := abs_sub (ψ n x) (ψ0 x)
          linarith [hψ n x, hψ0 x hx]
        · simp [hT x hx])
      (ae_of_all _ fun x => by
        by_cases hx : x ∈ T
        · have := (((hψl x hx).sub_const (ψ0 x)).abs).const_mul (g x)
          simpa using this
        · simp [hT x hx])
    simpa using h
  have ig : Integrable (fun x => g x * ψ0 x) μ := by
    refine Integrable.mono' (g := fun x => g x * C) (hg.mul_const C)
      (hg.aestronglyMeasurable.mul hψ0m.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ T
    · rw [norm_mul, Real.norm_of_nonneg (hg0 x)]
      exact mul_le_mul_of_nonneg_left (hψ0 x hx) (hg0 x)
    · simp [hT x hx]
  have iG (n) : Integrable (fun x => G n x * ψ n x) μ :=
    (hG n).mul_bdd (c := C) (hψm n).aestronglyMeasurable (ae_of_all _ fun x => hψ n x)
  have ip (n) : Integrable (fun x => max (g x - G n x) 0) μ := (hg.sub (hG n)).pos_part
  have ig2 (n) : Integrable (fun x => g x * ψ n x) μ :=
    hg.mul_bdd (c := C) (hψm n).aestronglyMeasurable (ae_of_all _ fun x => hψ n x)
  have ia (n) : Integrable (fun x => g x * |ψ n x - ψ0 x|) μ := by
    refine ((ig2 n).sub ig).norm.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply]
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hg0 x), Real.norm_eq_abs]
  have a3 := (a1.const_mul (2*|C|)).add a2
  rw [mul_zero, add_zero] at a3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ a3
  filter_upwards [hle] with n hn
  rw [← integral_sub (iG n) ig]
  have idiff : Integrable (fun x => G n x - g x) μ := (hG n).sub hg
  have ibig : Integrable (fun x => |C| * ((G n x - g x) + 2*max (g x - G n x) 0)) μ :=
    (idiff.add ((ip n).const_mul 2)).const_mul _
  calc ‖∫ x, (G n x * ψ n x - g x * ψ0 x) ∂μ‖ ≤
        ∫ x, (|C| * ((G n x - g x) + 2*max (g x - G n x) 0) + g x * |ψ n x - ψ0 x|) ∂μ := by
        refine norm_integral_le_of_norm_le (ibig.add (ia n)) (ae_of_all _ fun x => ?_)
        have e : G n x * ψ n x - g x * ψ0 x = (G n x - g x)*ψ n x + g x*(ψ n x - ψ0 x) := by ring
        rw [e]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (hg0 x), Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs]
        have h1 : |G n x - g x| = (G n x - g x) + 2*max (g x - G n x) 0 := by
          rcases le_total (g x) (G n x) with h | h
          · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
          · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
        rw [← h1, mul_comm |C|]
        have := mul_le_mul_of_nonneg_left ((hψ n x).trans (le_abs_self C)) (abs_nonneg (G n x - g x))
        linarith
    _ = |C| * ((∫ x, G n x ∂μ - ∫ x, g x ∂μ) + 2*∫ x, max (g x - G n x) 0 ∂μ) +
        ∫ x, g x * |ψ n x - ψ0 x| ∂μ := by
        rw [integral_add ibig (ia n), integral_const_mul, integral_add idiff ((ip n).const_mul 2),
          integral_sub (hG n) hg, integral_const_mul]
    _ ≤ _ := by
        have : |C| * (∫ x, G n x ∂μ - ∫ x, g x ∂μ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (by linarith)
        nlinarith

end OracleCount.WeakTrend
