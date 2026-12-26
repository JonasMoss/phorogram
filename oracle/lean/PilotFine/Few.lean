module

public import Count.Stopping
public import GridH1.VisitLeafSum

/-! # Curves with few cells of large energy

For the minimizer of the loss of f itself the fitted curve has energy of order n^(1/3). A fit to
another target can have more, since its loss for f is not minimal and short runs of bins see the
extremes of the noise. What is needed below is less: the number of dyadic cells of depth d+j on
which the energy exceeds one is at most (21/20)^j F. The sums over the levels of the stopping tree
have a factor (9/10)^j to spare. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.PilotFine
open GridH1

/-- At most (21/20)^j F cells of depth d+j have energy above one, for all j < J. -/
def Few (v : ℝ → ℝ) (d J : ℕ) (F : ℝ) : Prop :=
  ∀ j < J, (((Finset.range (2^(d+j))).filter fun k =>
    ¬ HasEnergyOn v (left (d+j) k) (right (d+j) k) 1).card : ℝ) ≤ (21/20:ℝ)^j*F

theorem Few.mono {v : ℝ → ℝ} {d J : ℕ} {F F' : ℝ} (h : Few v d J F) (hF : F ≤ F') :
    Few v d J F' := fun j hj =>
  (h j hj).trans (mul_le_mul_of_nonneg_left hF (by positivity))

/-- Stop at the first cell with energy at most one, or at depth d+m. -/
theorem few_stopping {v : ℝ → ℝ} {d J m : ℕ} {F : ℝ} (hF : 0 ≤ F) (hv : Few v d J F) (hm : m ≤ J) :
    ∃ s : ∀ j : ℕ, Finset (Fin (2^(d+j))),
      (∀ j ≤ m, ((s j).card:ℝ) ≤ (21/20:ℝ)^j*((2:ℝ)^d + 2*F)) ∧
      (∀ j ≤ m, ∀ i ∈ s j, j = m ∨
        HasEnergyOn v (left (d+j) i) (left (d+j) i + width (d+j)) 1) ∧
      ∀ x ∈ Ioc (0:ℝ) 1, ∃ j ≤ m, ∃ i ∈ s j,
        x ∈ Ioc (left (d+j) i) (left (d+j) i + width (d+j)) := by
  have stop_right (d i : ℕ) : left d i + width d = right d i := by
    rw [← right_sub_left d i, add_sub_cancel]
  let pass (j i : ℕ) := HasEnergyOn v (left (d+j) i) (right (d+j) i) 1
  let s (j : ℕ) := Finset.univ.filter fun i : Fin (2^(d+j)) =>
    (j = m ∨ pass j i) ∧ (j = 0 ∨ ¬ pass (j-1) (i.val/2))
  have hs (j : ℕ) (i : Fin (2^(d+j))) :
      i ∈ s j ↔ (j = m ∨ pass j i) ∧ (j = 0 ∨ ¬ pass (j-1) (i.val/2)) := by simp [s]
  refine ⟨s, ?_, ?_, ?_⟩
  · rintro (_|j) hj
    · have hc : (s 0).card ≤ 2^d := by simpa using Finset.card_le_univ (s 0)
      have hc' : ((s 0).card:ℝ) ≤ 2^d := by exact_mod_cast hc
      rw [pow_zero, one_mul]
      linarith
    · let c := (s (j+1)).image Fin.val
      have hsub : c.image (fun i => i/2) ⊆ (Finset.range (2^(d+j))).filter fun k =>
          ¬ HasEnergyOn v (left (d+j) k) (right (d+j) k) 1 := by
        intro k hk
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (parent_valid l.isLt),
          ((hs (j+1) l).mp hl).2.resolve_left (Nat.succ_ne_zero j)⟩
      have h1 : (s (j+1)).card ≤ 2*(c.image (fun i => i/2)).card := by
        rw [← Finset.card_image_of_injective (s (j+1)) Fin.val_injective]
        exact children_card c
      have h2 := (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)).trans (hv j (by omega))
      have h3 : ((s (j+1)).card:ℝ) ≤ 2*((c.image (fun i => i/2)).card:ℝ) := by exact_mod_cast h1
      have h4 : (0:ℝ) < (21/20:ℝ)^j := by positivity
      have h5 : (0:ℝ) < 2^d := by positivity
      rw [pow_succ]
      nlinarith [mul_nonneg h4.le hF, mul_pos h4 h5]
  · intro j _ i hi
    rw [stop_right]
    exact ((hs j i).mp hi).1
  · intro x hx
    simp_rw [stop_right]
    have cover (j : ℕ) (hj : j ≤ m) (i : Fin (2^(d+j)))
        (hx' : x ∈ Ioc (left (d+j) i) (right (d+j) i)) (hp : j = m ∨ pass j i) :
        ∃ k ≤ m, ∃ l ∈ s k, x ∈ Ioc (left (d+k) l) (right (d+k) l) := by
      induction j with
      | zero => exact ⟨0, hj, i, (hs 0 i).mpr ⟨hp, Or.inl rfl⟩, hx'⟩
      | succ j ih =>
        by_cases hf : pass j (i.val/2)
        · exact ih (by omega) ⟨i.val/2, parent_valid i.isLt⟩
            (Ioc_subset_Ioc (parent_left (d+j) i) (parent_right _ _) hx') (Or.inr hf)
        · exact ⟨j+1, hj, i, (hs _ i).mpr ⟨hp, Or.inr hf⟩, hx'⟩
    obtain ⟨k, hk, hmem⟩ := Dyadic.level_covers_Ioc (d+m) hx
    exact cover m le_rfl ⟨k,hk⟩ hmem (Or.inl rfl)

/-- `leaf_sum_total` of `GridH1` with (21/20)^j D leaves at depth j. -/
theorem few_sum_total {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T A M : ℝ} {m : ℕ} {B : ℕ → ℕ} {K : ∀ j, Fin (B j) → Ω → ℝ} {D : Ω → ℝ}
    (hT : 0 ≤ T) (h0 : ∀ j < m, ∀ i w, 0 ≤ K j i w)
    (hi : ∀ j < m, ∀ i, Integrable (fun w => K j i w^4) P)
    (h4 : ∀ j < m, (∑ i, ∫ w, K j i w^4 ∂P) ≤ M*T*2^j)
    (hd0 : ∀ w, 0 ≤ D w) (hdi : Integrable D P) (ha : (∫ w, D w ∂P) ≤ A*T)
    (hAM : 0 ≤ (A+M)*T) :
    ∃ U : Ω → ℝ, Integrable U P ∧ (∀ w, 0 ≤ U w) ∧ (∫ w, U w ∂P) ≤ 20*(A+M)*T^2 ∧
      ∀ w, ∀ s : ∀ j, Finset (Fin (B j)), (∀ j < m, ((s j).card : ℝ) ≤ (21/20:ℝ)^j*D w) →
        (∑ j ∈ Finset.range m, ∑ i ∈ s j, T/√((2:ℝ)^j)*K j i w) ≤ U w := by
  let Y (j : ℕ) (w : Ω) := (∑ i, K j i w^4)/(2:ℝ)^j
  let Z (j : ℕ) (w : Ω) := T*(189/200:ℝ)^j*(D w + Y j w)
  have hy (j : ℕ) (hj : j < m) : Integrable (Y j) P :=
    (integrable_finsetSum Finset.univ (fun i _ => hi j hj i)).div_const _
  have hz (j : ℕ) (hj : j ∈ Finset.range m) : Integrable (Z j) P :=
    (hdi.add (hy j (Finset.mem_range.mp hj))).const_mul _
  have hY (j : ℕ) (hj : j < m) : (∫ w, Y j w ∂P) ≤ M*T := by
    unfold Y
    rw [integral_div, integral_finsetSum _ (fun i _ => hi j hj i)]
    exact (div_le_iff₀ (by positivity)).mpr (h4 j hj)
  have hY0 (j : ℕ) (w : Ω) : 0 ≤ Y j w :=
    div_nonneg (Finset.sum_nonneg fun i _ => by positivity) (by positivity)
  refine ⟨fun w => ∑ j ∈ Finset.range m, Z j w, integrable_finsetSum _ hz, fun w => ?_, ?_, ?_⟩
  · refine Finset.sum_nonneg fun j _ => ?_
    have h1 := hd0 w
    have h2 := hY0 j w
    positivity
  · have hgeo : (∑ j ∈ Finset.range m, (189/200:ℝ)^j) ≤ 20 := by
      linarith only [geom_sum_mul (189/200:ℝ) m, show (0:ℝ) ≤ (189/200:ℝ)^m by positivity]
    rw [integral_finsetSum _ hz]
    calc _ ≤ ∑ j ∈ Finset.range m, T*(189/200:ℝ)^j*((A+M)*T) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          unfold Z
          rw [integral_const_mul, integral_add hdi (hy j hj')]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [hY j hj']
      _ = (∑ j ∈ Finset.range m, (189/200:ℝ)^j)*(T*((A+M)*T)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 20*(T*((A+M)*T)) := mul_le_mul_of_nonneg_right hgeo (mul_nonneg hT hAM)
      _ = _ := by ring
  · intro w s hs
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    refine (leaf_level_le hT j (fun i => K j i w) (fun i => h0 j hj' i w) (s j)
      (hs j hj')).trans ?_
    have e : (189/200:ℝ)^j = (9/10)^j*(21/20)^j := by rw [← mul_pow]; norm_num
    have h1 : 1 ≤ (21/20:ℝ)^j := one_le_pow₀ (by norm_num)
    change _ ≤ T*(189/200:ℝ)^j*(D w + Y j w)
    rw [e]
    calc _ ≤ T*(9/10:ℝ)^j*((21/20:ℝ)^j*D w + (21/20:ℝ)^j*Y j w) := by
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
          exact le_mul_of_one_le_left (hY0 j w) h1
      _ = _ := by ring

end OracleCount.PilotFine
