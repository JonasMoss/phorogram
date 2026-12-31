module

public import MenuLower.Bar
public import MenuLower.Model
public import PhiFinite.CellsDefs
import PhiFinite.FirmPath
import PhiFinite.TiesCost
import PhiFinite.RunTools
import PhiFinite.ClusterCount
import Mathlib.Tactic

/-! # The least cost over a menu, and long periodic menus

`menu_part`: a partition with the least cost of the chains through A. `period_mean`: a long menu that
repeats a menu C costs at most the repetitions of C, up to two bins at the ends. -/

open MeasureTheory ProbabilityTheory Set Filter
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite MenuLower
open SharpCount.Mesh (best tot cst)

/-- The partition with the least cost of the chains from 0 to m through A. -/
def menuPart (A : Finset ℕ) (d : ℝ) (m : ℕ) (g : ℕ → ℝ) : Finset ℕ :=
  pts (barCost A m (modelCost 1 1 d g)) m

theorem cost_pos {d : ℝ} (hd : 0 < d) (g : ℕ → ℝ) {i j : ℕ} (h : i < j) :
    0 < modelCost 1 1 d g i j := by
  have : (0:ℝ) < (j:ℝ) - i := sub_pos.2 (Nat.cast_lt.2 h)
  unfold modelCost
  positivity

theorem menu_part {A : Finset ℕ} {d : ℝ} {m : ℕ} (hd : 0 < d) (hm : 0 < m) (hA : m ∈ A)
    (g : ℕ → ℝ) : Part (menuPart A d m g) m ∧ (∀ q ∈ menuPart A d m g, q = 0 ∨ q ∈ A) ∧
      tot (cst d (SharpCount.Mesh.path d g)) (menuPart A d m g) 0 m =
        opt (barCost A m (modelCost 1 1 d g)) m := by
  have hc : ∀ i j, i < j → 0 ≤ modelCost 1 1 d g i j := fun i j h => (cost_pos hd g h).le
  have hP : Part (menuPart A d m g) m := ⟨zero_mem_pts _ _, pts_self _ _, fun k hk => pts_le hk⟩
  have hq : ∀ q ∈ menuPart A d m g, q = 0 ∨ q ∈ A := by
    intro q hq
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    have h3 := (pts_cost (fun i j h _ => barCost_nonneg hm hc h) hq).2
    obtain ⟨i, hi, he⟩ := opt_eq (barCost A m (modelCost 1 1 d g)) (Nat.pos_of_ne_zero h1)
    have h4 := bar_nonneg (A := A) hm hc i
    have h5 := bar_le_one (c := modelCost 1 1 d g) hm hA
    have h6 := cost_pos hd g hi
    have h7 : barCost A m (modelCost 1 1 d g) i q = modelCost 1 1 d g i q + modelCost 1 1 d g 0 m := by
      simp [barCost, h2]
    linarith
  refine ⟨hP, hq, ?_⟩
  rw [← nextSum_pts, ← nextSum_tot _ _ hP.1 m hP.2.1 hP.2.2]
  refine nextSum_congr fun i j h => ?_
  have hj : j ∈ A := (hq j h.2.1).resolve_left (by have := h.2.2.1; omega)
  rw [barCost_mem hj, SharpCount.Mesh.modelCost_eq hd g h.2.2.1]

theorem menuPart_measurable (A : Finset ℕ) (d : ℝ) (m : ℕ) (Q : Finset ℕ) :
    MeasurableSet {g | menuPart A d m g = Q} := by
  refine pts_measurable (c := fun g => barCost A m (modelCost 1 1 d g)) (fun i j => ?_) m Q
  have h (i j : ℕ) : Measurable fun g : ℕ → ℝ => modelCost 1 1 d g i j :=
    Continuous.measurable (by unfold modelCost; fun_prop)
  unfold barCost
  exact (h i j).add (by split_ifs <;> [exact measurable_const; exact h 0 m])

/-- One block of a long menu. -/
theorem bar_block {A C : Finset ℕ} {M m q : ℕ} {c : ℕ → ℕ → ℝ} (hm : 0 < m) (hC : m ∈ C)
    (hc : ∀ i j, i < j → 0 ≤ c i j) (h : ∀ i ∈ C, 0 < i → i ≤ m → q+i ∈ A) :
    opt (barCost A M c) (q+m) ≤ opt (barCost A M c) q +
      opt (barCost C m fun i j => c (q+i) (q+j)) m := by
  have := le_bar (A := C) (c := fun i j => c (q+i) (q+j))
    (Φ := fun j => opt (barCost A M c) (q+j) - opt (barCost A M c) q) hm hC
    (fun i j h => hc _ _ (by omega)) (by simp) (fun i j hij hj _ hjC => by
      have := bar_step (c := c) (m := M) (h j hjC (by omega) hj) (show q+i < q+j by omega)
      linarith)
  linarith

/-- A larger menu costs less. -/
theorem bar_more {A C : Finset ℕ} {m : ℕ} {c : ℕ → ℕ → ℝ} (hm : 0 < m) (hA : m ∈ A)
    (hc : ∀ i j, i < j → 0 ≤ c i j) (h : ∀ i ∈ A, 0 < i → i ≤ m → i ∈ C) :
    opt (barCost C m c) m ≤ opt (barCost A m c) m :=
  le_bar hm hA hc (by rw [opt_zero]) fun _ j hij hj _ hjA => bar_step (h j hjA (by omega) hj) hij

theorem barRisk_more {A C : Finset ℕ} {m : ℕ} {d : ℝ} (hd : 0 < d) (hm : 0 < m) (hA : m ∈ A)
    (h : ∀ i ∈ A, 0 < i → i ≤ m → i ∈ C) : barRisk C 1 1 d m ≤ barRisk A 1 1 d m :=
  integral_mono (barModel_int hm (h m hA hm le_rfl) 1 zero_le_one hd.le)
    (barModel_int hm hA 1 zero_le_one hd.le) fun g =>
      bar_more hm hA (fun _ _ h => (cost_pos hd g h).le) h

/-- The mean cost of one bin. -/
theorem step_mean {d : ℝ} (hd : 0 < d) {i j m : ℕ} (h : i < j) (h2 : j ≤ i+m) :
    ∫ g, modelCost 1 1 d g i j ∂gaussLaw ≤ (m*d)^3/12 + 1 := by
  have h1 : (0:ℝ) < (j:ℝ) - i := sub_pos.2 (Nat.cast_lt.2 h)
  have h3 : (j:ℝ) - i ≤ m := by
    have : (j:ℝ) ≤ i + m := by exact_mod_cast h2
    linarith
  simp only [modelCost, one_mul, one_pow]
  rw [integral_add (integrable_const _) ((gaussLaw_sum_sq_integrable _).div_const _),
    integral_div _ fun g : ℕ → ℝ => (∑ l ∈ Finset.Ico i j, g l)^2, gaussLaw_sum_sq]
  simp only [integral_const, probReal_univ, one_smul, Nat.card_Ico]
  rw [Nat.cast_sub h.le, div_self h1.ne']
  gcongr

theorem shift_cost (d : ℝ) (g : ℕ → ℝ) (q i j : ℕ) :
    modelCost 1 1 d g (q+i) (q+j) = modelCost 1 1 d (fun l => g (q+l)) i j := by
  have h : ∑ l ∈ Finset.Ico (q+i) (q+j), g l = ∑ l ∈ Finset.Ico i j, g (q+l) := by
    rw [add_comm q i, add_comm q j, ← Finset.sum_Ico_add']
    exact Finset.sum_congr rfl fun l _ => by rw [add_comm]
  unfold modelCost
  rw [h]
  push_cast
  rw [add_sub_add_left_eq_sub]

/-- **A long menu.** From q₀ on it contains J copies of the menu C. -/
theorem period_mean {A C : Finset ℕ} {d : ℝ} {M m q₀ J : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hC : m ∈ C) (hq : q₀ = 0 ∨ q₀ ∈ A) (hqm : q₀ ≤ m) (hM : M ∈ A) (hM0 : 0 < M) (h1 : q₀+J*m ≤ M)
    (h2 : M ≤ q₀+J*m+m) (h : ∀ j < J, ∀ i ∈ C, 0 < i → i ≤ m → q₀+j*m+i ∈ A) :
    barRisk A 1 1 d M ≤ J*barRisk C 1 1 d m + 2*((m*d)^3/12+1) := by
  let S (i j : ℕ) (g : ℕ → ℝ) : ℝ := if i < j then modelCost 1 1 d g i j else 0
  have S1 (i j : ℕ) (hj : j ≤ i+m) : Integrable (S i j) gaussLaw ∧ ∫ g, S i j g ∂gaussLaw ≤
      (m*d)^3/12+1 := by
    by_cases hij : i < j
    · have e : S i j = fun g => modelCost 1 1 d g i j := by funext g; simp only [S, hij, ite_true]
      rw [e]
      exact ⟨modelCost_integrable _ _ _ _ _, step_mean hd hij hj⟩
    · have e : S i j = fun _ => 0 := by funext g; simp only [S, hij, ite_false]
      rw [e, integral_zero]
      exact ⟨integrable_const _, by positivity⟩
  let F (g : ℕ → ℝ) : ℝ := opt (barCost C m (modelCost 1 1 d g)) m
  have hF : Integrable F gaussLaw := barModel_int hm hC 1 zero_le_one hd.le
  have hFs (q : ℕ) : Integrable (fun g : ℕ → ℝ => F fun l => g (q+l)) gaussLaw ∧
      ∫ g, F (fun l => g (q+l)) ∂gaussLaw = barRisk C 1 1 d m := by
    have m1 : Measurable fun (g : ℕ → ℝ) l => g (q+l) :=
      measurable_pi_iff.2 fun l => measurable_pi_apply _
    have h3 := gaussLaw_shift q
    have h4 : Integrable F (gaussLaw.map fun g l => g (q+l)) := by rw [h3]; exact hF
    refine ⟨h4.comp_measurable m1, ?_⟩
    have h5 := integral_map m1.aemeasurable h4.aestronglyMeasurable
    rw [h3] at h5
    exact h5.symm
  have key (g : ℕ → ℝ) : opt (barCost A M (modelCost 1 1 d g)) M ≤
      S 0 q₀ g + ∑ j ∈ Finset.range J, F (fun l => g (q₀+j*m+l)) + S (q₀+J*m) M g := by
    have hc : ∀ i j, i < j → 0 ≤ modelCost 1 1 d g i j := fun i j h => (cost_pos hd g h).le
    have k1 : opt (barCost A M (modelCost 1 1 d g)) q₀ ≤ S 0 q₀ g := by
      rcases Nat.eq_zero_or_pos q₀ with h0 | h0
      · rw [h0, opt_zero]; simp [S]
      · have := bar_step (c := modelCost 1 1 d g) (m := M) (hq.resolve_left h0.ne') h0
        rw [opt_zero, zero_add] at this
        simpa only [S, h0, ite_true] using this
    have k2 (n : ℕ) (hn : n ≤ J) : opt (barCost A M (modelCost 1 1 d g)) (q₀+n*m) ≤
        S 0 q₀ g + ∑ j ∈ Finset.range n, F (fun l => g (q₀+j*m+l)) := by
      induction n with
      | zero => simpa using k1
      | succ n ih =>
        have h3 := bar_block (M := M) hm hC hc (h n (by omega))
        simp only [shift_cost] at h3
        rw [Finset.sum_range_succ, show q₀+(n+1)*m = q₀+n*m+m by ring]
        have := ih (by omega)
        simp only [F] at this ⊢
        linarith
    have k3 := k2 J le_rfl
    rcases h1.eq_or_lt with h3 | h3
    · rw [h3] at k3
      simp only [S, h3, lt_irrefl, ite_false, add_zero] at k3 ⊢
      exact k3
    · have := bar_step (c := modelCost 1 1 d g) (m := M) hM h3
      have h5 : S (q₀+J*m) M g = modelCost 1 1 d g (q₀+J*m) M := by simp only [S, h3, ite_true]
      rw [h5]; linarith
  have i1 := (S1 0 q₀ (by omega)).1
  have i2 := (S1 (q₀+J*m) M h2).1
  have i3 : Integrable (fun g : ℕ → ℝ => ∑ j ∈ Finset.range J, F (fun l => g (q₀+j*m+l))) gaussLaw :=
    integrable_finsetSum _ fun j _ => (hFs _).1
  have i4 : Integrable (fun g => S 0 q₀ g + ∑ j ∈ Finset.range J, F (fun l => g (q₀+j*m+l)))
    gaussLaw := i1.add i3
  refine (integral_mono (barModel_int hM0 hM 1 zero_le_one hd.le) (i4.add i2) key).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add i4 i2, integral_add i1 i3, integral_finsetSum _ fun j _ => (hFs _).1,
    Finset.sum_congr rfl fun j _ => (hFs _).2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith [(S1 0 q₀ (by omega)).2, (S1 (q₀+J*m) M h2).2]

end OracleCount.MenuSharp
