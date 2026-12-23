module

public import PhiFinite.LossDefs
import Mathlib.Tactic

/-! # The loss at a maximum as an alternating sum

(4.1) of `oracle/notes/phi-law-finite.md`. If the law of the first n steps does not change under
permutations (`Exch`), then the mean of `loss 0 0 s n` is the alternating sum of the means of the
positive parts of the partial sums, divided by the time. This covers walks with drift and walks with
a fixed end. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess

theorem exists_top (s : ℕ → ℝ) (n : ℕ) : ∃ j ≤ n, top 0 s n = psum s j := by
  rcases top_cases 0 s n with h | h
  · exact ⟨0, n.zero_le, by rw [h, MeshExcess.psum_zero]⟩
  · exact h

theorem top_nonneg (s : ℕ → ℝ) (n : ℕ) : 0 ≤ top 0 s n := floor_le_top 0 s n

theorem top_zero (s : ℕ → ℝ) : top 0 s 0 = 0 :=
  le_antisymm (top_le_iff.mpr ⟨le_rfl, fun j hj => by
    rw [Nat.le_zero.mp hj, MeshExcess.psum_zero]⟩) (top_nonneg s 0)

theorem top_le {s : ℕ → ℝ} {n : ℕ} {c : ℝ} (h : ∀ j ≤ n, psum s j ≤ c) : top 0 s n ≤ c :=
  top_le_iff.mpr ⟨by simpa [MeshExcess.psum] using h 0 n.zero_le, h⟩

/-! ### Exchangeable steps -/

/-- The law of the steps does not change under permutations of the first n places. -/
structure Exch (n : ℕ) (Q : Measure (ℕ → ℝ)) : Prop where
  perm : ∀ σ : ℕ → ℕ, Function.Injective σ → (∀ l, n ≤ l → σ l = l) →
    Q.map (fun s l => s (σ l)) = Q
  int : ∀ l < n, Integrable (fun s => s l) Q

variable {n k : ℕ} {Q : Measure (ℕ → ℝ)}

theorem Exch.mono (h : Exch n Q) (hk : k ≤ n) : Exch k Q :=
  ⟨fun σ h1 h2 => h.perm σ h1 fun l hl => h2 l (hk.trans hl), fun l hl => h.int l (hl.trans_le hk)⟩

theorem Exch.move (h : Exch n Q) {σ : ℕ → ℕ} (h1 : Function.Injective σ)
    (h2 : ∀ l, n ≤ l → σ l = l) {F : (ℕ → ℝ) → ℝ} (hF : Measurable F) :
    ∫ s, F (fun l => s (σ l)) ∂Q = ∫ s, F s ∂Q := by
  have hm : Measurable fun (s : ℕ → ℝ) l => s (σ l) := by fun_prop
  conv_rhs => rw [← h.perm σ h1 h2]
  exact (integral_map hm.aemeasurable hF.aestronglyMeasurable).symm

theorem Exch.move_int (h : Exch n Q) {σ : ℕ → ℕ} (h1 : Function.Injective σ)
    (h2 : ∀ l, n ≤ l → σ l = l) {F : (ℕ → ℝ) → ℝ} (hi : Integrable F Q) :
    Integrable (fun s => F fun l => s (σ l)) Q := by
  have hm : Measurable fun (s : ℕ → ℝ) l => s (σ l) := by fun_prop
  rw [← h.perm σ h1 h2] at hi
  exact hi.comp_measurable hm

theorem Exch.psum_int (h : Exch n Q) (hk : k ≤ n) : Integrable (fun s => psum s k) Q :=
  integrable_finsetSum _ fun l hl => h.int l ((Finset.mem_range.mp hl).trans_le hk)

theorem Exch.top_int (h : Exch n Q) : Integrable (fun s => top 0 s n) Q := by
  refine (integrable_finsetSum (Finset.range (n+1)) fun k hk =>
    (h.psum_int (k := k) (by have := Finset.mem_range.mp hk; omega)).abs).mono'
      (top_measurable 0 n).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  rw [Real.norm_of_nonneg (top_nonneg s n)]
  refine top_le fun j hj => (le_abs_self _).trans ?_
  exact Finset.single_le_sum (f := fun k => |psum s k|) (fun k _ => abs_nonneg _)
    (Finset.mem_range.mpr (by omega))

theorem Exch.topEven_int (h : Exch n Q) : Integrable (fun s => topPar 0 0 s n) Q := by
  refine h.top_int.mono' (topPar_measurable 0 0 n).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  rw [Real.norm_of_nonneg (floor_le_topPar 0 0 s n)]
  exact topPar_le_top 0 0 s n

/-- Lemma 6 for exchangeable steps. -/
theorem Exch.mean_least (h : Exch k Q) (hk : 0 < k) :
    ∫ s, max 0 (least (psum s) hk) ∂Q = (∫ s, max 0 (psum s k) ∂Q) / k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  let F (s : ℕ → ℝ) : ℝ := max 0 (least (psum s) hk)
  have e (s : ℕ → ℝ) : drift 0 s = psum s := by ext j; simp [drift]
  have hF : Measurable F := by
    have := least_meas 0 hk
    simp only [e] at this
    exact measurable_const.max this
  have hi : Integrable F Q := by
    refine (h.psum_int le_rfl).abs.mono' hF.aestronglyMeasurable (ae_of_all _ fun s => ?_)
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le (abs_nonneg _) ((least_le (psum s) hk hk le_rfl).trans (le_abs_self _))
  have key (s : ℕ → ℝ) : ∑ i ∈ Finset.range k, F (fun l => s (rot k i l)) =
      max 0 (psum s k) := by
    rw [MeshExcess.psum, ← rotation s hk]
    refine Finset.sum_congr rfl fun i _ => congrArg (max 0) ?_
    refine Finset.inf'_congr _ rfl fun j hj => ?_
    refine Finset.sum_congr rfl fun l hl => ?_
    exact congrArg s (ite_eq_left ((Finset.mem_range.mp hl).trans_le (Finset.mem_Icc.mp hj).2))
  have hr (i l : ℕ) (hl : k ≤ l) : rot k i l = l := by simp [rot, not_lt.mpr hl]
  rw [eq_div_iff hk'.ne']
  simp only [← key]
  rw [integral_finsetSum _ fun i _ => h.move_int (rot_injective i) (hr i) hi]
  simp only [h.move (rot_injective _) (hr _) hF, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  rw [mul_comm]

/-- One more step. The growth of the maximum is a least value for the reversed steps. -/
theorem top_succ (s : ℕ → ℝ) (n : ℕ) : top 0 s (n+1) = top 0 s n +
    max 0 (least (psum fun l => s (SharpCount.Mesh.refl (n+1) l)) n.succ_pos) := by
  have e (j : ℕ) (hj : j ≤ n+1) : psum (fun l => s (SharpCount.Mesh.refl (n+1) l)) j =
      psum s (n+1) - psum s (n+1-j) := by
    have := drift_back 0 s hj
    simp only [drift, zero_mul, zero_add] at this
    exact this.symm
  have h1 : least (psum fun l => s (SharpCount.Mesh.refl (n+1) l)) n.succ_pos =
      psum s (n+1) - top 0 s n := by
    refine le_antisymm ?_ (le_least _ fun j h2 h3 => ?_)
    · obtain ⟨j, hj, h2⟩ := exists_top s n
      have h3 := least_le (psum fun l => s (SharpCount.Mesh.refl (n+1) l)) n.succ_pos
        (j := n+1-j) (by omega) (by omega)
      rwa [e _ (by omega), show n+1-(n+1-j) = j by omega, ← h2] at h3
    · rw [e j h3]
      linarith [le_top (m := 0) (s := s) (n := n) (j := n+1-j) (by omega)]
  rw [h1]
  refine le_antisymm (top_le fun j hj => ?_) ?_
  · rcases Nat.lt_or_eq_of_le hj with h2 | rfl
    · linarith [le_top (m := 0) (s := s) (n := n) (j := j) (by omega),
        le_max_left 0 (psum s (n+1) - top 0 s n)]
    · linarith [le_max_right 0 (psum s (n+1) - top 0 s n)]
  · rw [← le_sub_iff_add_le']
    refine max_le (sub_nonneg.mpr (top_le fun j hj => le_top (m := 0) (s := s) (by omega))) ?_
    linarith [le_top (m := 0) (s := s) (n := n+1) (j := n+1) le_rfl]

/-- The mean of the maximum. -/
theorem Exch.mean_top (h : Exch n Q) : ∫ s, top 0 s n ∂Q =
    ∑ k ∈ Finset.range n, (∫ s, max 0 (psum s (k+1)) ∂Q) / ((k+1 : ℕ):ℝ) := by
  induction n with
  | zero => simp [top_zero]
  | succ n ih =>
    have h1 := h.mono n.le_succ
    let F (s : ℕ → ℝ) : ℝ := max 0 (least (psum s) n.succ_pos)
    have hr (l : ℕ) (hl : n+1 ≤ l) : SharpCount.Mesh.refl (n+1) l = l := by
      rw [SharpCount.Mesh.refl, ite_eq_right (by omega)]
    have hd (s : ℕ → ℝ) : F (fun l => s (SharpCount.Mesh.refl (n+1) l)) =
        top 0 s (n+1) - top 0 s n := by rw [top_succ]; ring
    have hF : Measurable F := by
      have := least_meas 0 n.succ_pos
      have e (s : ℕ → ℝ) : drift 0 s = psum s := by ext j; simp [drift]
      simp only [e] at this
      exact measurable_const.max this
    have h2 := h.move (SharpCount.Mesh.refl_injective (n+1)) hr hF
    simp only [hd] at h2
    rw [integral_sub h.top_int h1.top_int, h.mean_least n.succ_pos, ih h1] at h2
    rw [Finset.sum_range_succ]
    linarith

/-! ### Two steps at once -/

/-- The sums of two neighbouring steps. -/
def twoSteps (s : ℕ → ℝ) (l : ℕ) : ℝ := s (2*l) + s (2*l+1)

theorem psum_twoSteps (s : ℕ → ℝ) (j : ℕ) : psum (twoSteps s) j = psum s (2*j) := by
  induction j with
  | zero => simp [MeshExcess.psum]
  | succ j ih =>
    rw [psum_succ, ih, show 2*(j+1) = 2*j+1+1 by ring, psum_succ, psum_succ, twoSteps]; ring

theorem topEven_eq (s : ℕ → ℝ) (n : ℕ) : topPar 0 0 s n = top 0 (twoSteps s) (n/2) := by
  refine le_antisymm (topPar_le_iff.mpr ⟨top_nonneg _ _, fun j h1 h2 => ?_⟩)
    (top_le_iff.mpr ⟨floor_le_topPar 0 0 s n, fun j h1 => ?_⟩)
  · have := le_top (m := 0) (s := twoSteps s) (n := n/2) (j := j/2) (by omega)
    rwa [psum_twoSteps, show 2*(j/2) = j by omega] at this
  · rw [psum_twoSteps]
    exact le_topPar (by omega) (by omega)

theorem twoSteps_measurable : Measurable twoSteps := by
  unfold twoSteps; fun_prop

theorem Exch.two (h : Exch n Q) : Exch (n/2) (Q.map twoSteps) := by
  refine ⟨fun σ h1 h2 => ?_, fun l hl => ?_⟩
  · let τ (l : ℕ) : ℕ := 2*σ (l/2) + l%2
    have hτ : Function.Injective τ := by
      intro a b hab
      simp only [τ] at hab
      have h3 : σ (a/2) = σ (b/2) := by omega
      have h4 := h1 h3
      omega
    have h3 := h.perm τ hτ fun l hl => by
      simp only [τ]
      rw [h2 (l/2) (by omega)]; omega
    have m1 : Measurable fun (s : ℕ → ℝ) l => s (σ l) := by fun_prop
    have m2 : Measurable fun (s : ℕ → ℝ) l => s (τ l) := by fun_prop
    rw [Measure.map_map m1 twoSteps_measurable]
    conv_rhs => rw [← h3, Measure.map_map twoSteps_measurable m2]
    congr 1
    ext s l
    simp only [Function.comp, twoSteps, τ]
    rw [show 2*l/2 = l by omega, show (2*l+1)/2 = l by omega, show 2*l%2 = 0 by omega,
      show (2*l+1)%2 = 1 by omega, add_zero]
  · rw [integrable_map_measure (measurable_pi_apply l).aestronglyMeasurable
      twoSteps_measurable.aemeasurable]
    exact (h.int (2*l) (by omega)).add (h.int (2*l+1) (by omega))

/-- Taking away the odd places twice changes their sign. -/
theorem alt_split (a : ℕ → ℝ) (n : ℕ) : ∑ k ∈ Finset.range n, a k -
    ∑ j ∈ Finset.range (n/2), 2*a (2*j+1) = ∑ k ∈ Finset.range n, (-1)^k * a k := by
  have even (m : ℕ) : ∑ k ∈ Finset.range (2*m), a k - ∑ j ∈ Finset.range m, 2*a (2*j+1) =
      ∑ k ∈ Finset.range (2*m), (-1)^k * a k := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2*(m+1) = 2*m+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ _ m, Finset.sum_range_succ _ (2*m+1), Finset.sum_range_succ _ (2*m),
        ← ih, pow_succ, pow_mul]
      norm_num; ring
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [show 2*m/2 = m by omega, even]
  · rw [show (2*m+1)/2 = m by omega, Finset.sum_range_succ, Finset.sum_range_succ _ (2*m), ← even,
      pow_mul]
    norm_num; ring

/-- The mean of the maximum over the even times. -/
theorem Exch.mean_even (h : Exch n Q) : ∫ s, topPar 0 0 s n ∂Q = ∑ j ∈ Finset.range (n/2),
    (∫ s, max 0 (psum s (2*(j+1))) ∂Q) / ((j+1 : ℕ):ℝ) := by
  simp only [topEven_eq]
  rw [← integral_map (f := fun s => top 0 s (n/2)) twoSteps_measurable.aemeasurable
    (top_measurable 0 _).aestronglyMeasurable, h.two.mean_top]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_map (f := fun s => max 0 (psum s (j+1))) twoSteps_measurable.aemeasurable
    (measurable_const.max (MeshExcess.psum_measurable _)).aestronglyMeasurable]
  simp only [psum_twoSteps]

/-- **(4.1)** The mean of the loss, for exchangeable steps and any number of steps. -/
theorem Exch.mean_loss (h : Exch n Q) : ∫ s, loss 0 0 s n ∂Q =
    ∑ k ∈ Finset.range n, (-1)^k * ((∫ s, max 0 (psum s (k+1)) ∂Q) / ((k+1 : ℕ):ℝ)) := by
  have h1 : ∫ s, topPar 0 0 s n ∂Q = ∑ j ∈ Finset.range (n/2),
      2 * ((∫ s, max 0 (psum s (2*j+1+1)) ∂Q) / ((2*j+1+1 : ℕ):ℝ)) := by
    rw [h.mean_even]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 2*(j+1) = 2*j+1+1 by ring]
    push_cast; field_simp; ring
  simp only [loss]
  rw [integral_sub h.top_int h.topEven_int, h.mean_top, h1]
  exact alt_split (fun k => (∫ s, max 0 (psum s (k+1)) ∂Q) / ((k+1 : ℕ):ℝ)) n

end OracleCount.PhiFinite
