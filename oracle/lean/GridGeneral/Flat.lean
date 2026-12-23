module

public import GridGeneral.Sites
public import GridGeneral.Ties

/-! # Flat points

Lemma B6 of the note. At a point where f is positive and has slope zero, the probability that the
site is a knot between two short bins tends to zero. Joining the two bins would raise the cost only
if their heights agree, and in the limit they agree with probability zero. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {n : ℕ} {G : ℕ → ℕ} {l b δ : ℝ} {M i j : ℕ}

/-- In some best grid partition the site e is a knot between two bins of at most M cells. -/
def ShortAt (f : ℝ → ℝ) (n G M e : ℕ) : Set (Fin n → ℝ) := {X | ∃ B, GridFit f X G B ∧
  ∃ i j, i < e ∧ e < j ∧ e ≤ i + M ∧ j ≤ e + M ∧ (gp G i, gp G e) ∈ B ∧ (gp G e, gp G j) ∈ B}

theorem short_measurable (hf : Continuous f) (n G M e : ℕ) :
    MeasurableSet (ShortAt f n G M e) := someFit_measurable hf n G _

theorem short_sub_some (f : ℝ → ℝ) (n G M : ℕ) (x : ℝ) :
    ShortAt f n G M ⌊(G:ℝ)*x⌋₊ ⊆ KnotSome f n G x := by
  rintro X ⟨B, hB, i, j, -, -, -, -, h1, -⟩
  exact ⟨B, hB, knot_right hB.1 h1⟩

/-- Two neighbouring bins of the flat model have equal heights with probability zero. -/
theorem flat_tie (h1 : i < M) (h2 : M < j) : gaussLaw {ξ : ℕ → ℝ |
    (∑ l ∈ Finset.Ico i M, ξ l)/((M:ℝ)-i) = (∑ l ∈ Finset.Ico M j, ξ l)/((j:ℝ)-M)} = 0 := by
  refine null_of_lines (K := j) (fun ξ ξ' h h3 => ?_)
    (measurableSet_eq_fun (by fun_prop) (by fun_prop)) (fun l => if l < M then 1 else 0)
    fun ξ => ?_
  · have e1 : ∑ l ∈ Finset.Ico i M, ξ l = ∑ l ∈ Finset.Ico i M, ξ' l :=
      Finset.sum_congr rfl fun l hl => h l (by
        have := Finset.mem_Ico.1 hl; exact Finset.mem_range.2 (by omega))
    have e2 : ∑ l ∈ Finset.Ico M j, ξ l = ∑ l ∈ Finset.Ico M j, ξ' l :=
      Finset.sum_congr rfl fun l hl => h l (Finset.mem_range.2 (Finset.mem_Ico.1 hl).2)
    rw [mem_ofPred_eq] at h3 ⊢
    rwa [← e1, ← e2]
  · have h0 : (0:ℝ) < (M:ℝ) - i := sub_pos.2 (by exact_mod_cast h1)
    refine (Set.finite_singleton ((∑ l ∈ Finset.Ico M j, ξ l)/((j:ℝ)-M) -
      (∑ l ∈ Finset.Ico i M, ξ l)/((M:ℝ)-i))).subset fun t ht => ?_
    have e1 : ∑ l ∈ Finset.Ico i M, (ξ l + t * if l < M then 1 else 0) =
        ∑ l ∈ Finset.Ico i M, ξ l + t * ((M:ℝ)-i) := by
      have h (l) (hl : l ∈ Finset.Ico i M) : ξ l + t * (if l < M then 1 else 0) = ξ l + t := by
        rw [ite_eq_left (Finset.mem_Ico.1 hl).2, mul_one]
      rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
        nsmul_eq_mul, Nat.cast_sub h1.le, mul_comm t]
    have e2 : ∑ l ∈ Finset.Ico M j, (ξ l + t * if l < M then 1 else 0) =
        ∑ l ∈ Finset.Ico M j, ξ l := Finset.sum_congr rfl fun l hl => by
      rw [ite_eq_right (not_lt.2 (Finset.mem_Ico.1 hl).1), mul_zero, add_zero]
    simp only [mem_ofPred_eq, e1, e2, add_div, mul_div_cancel_right₀ _ h0.ne'] at ht
    rw [mem_singleton_iff, ← ht]; ring

/-- If the heights differ, joining two bins of the flat model raises the cost. -/
theorem flat_join (hb : 0 < b) (h1 : i < M) (h2 : M < j) {ξ : ℕ → ℝ}
    (h : (∑ l ∈ Finset.Ico i M, ξ l)/((M:ℝ)-i) ≠ (∑ l ∈ Finset.Ico M j, ξ l)/((j:ℝ)-M)) :
    modelCost 0 b δ ξ i j < modelCost 0 b δ ξ i M + modelCost 0 b δ ξ M j := by
  have hu : (0:ℝ) < (M:ℝ) - i := sub_pos.2 (by exact_mod_cast h1)
  have hv : (0:ℝ) < (j:ℝ) - M := sub_pos.2 (by exact_mod_cast h2)
  unfold modelCost
  rw [← Finset.sum_Ico_consecutive _ h1.le h2.le, show (j:ℝ) - i = (M-i) + (j-M) by ring]
  set S := ∑ l ∈ Finset.Ico i M, ξ l
  set T := ∑ l ∈ Finset.Ico M j, ξ l
  set u := (M:ℝ) - i
  set v := (j:ℝ) - M
  have h3 : 0 < b * (u*v/(u+v) * (S/u - T/v)^2) := by
    have := sub_ne_zero.2 h
    positivity
  have h4 : b * (u*v/(u+v) * (S/u - T/v)^2) = b*S^2/u + b*T^2/v - b*(S+T)^2/(u+v) := by
    field_simp; ring
  rw [h4] at h3
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div, zero_add]
  linarith

/-- Lemma B6 at one point. -/
theorem flat_site (hD : Dens f g) (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) {x : ℝ}
    (hx : x ∈ Ioo (0:ℝ) 1) (hd : HasDerivAt f 0 x) (hf : 0 < f x) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (iidLaw (densLaw f) n).real (ShortAt f n (G n) M ⌊(G n:ℝ)*x⌋₊) < ε := by
  have := hD.prob
  let U : Set (Fin 1 → ℕ → ℕ → ℝ) := {c | ∀ i ∈ Finset.range M, ∀ j ∈ Finset.Ioc M (M+M),
    c 0 i j < c 0 i M + c 0 M j}
  have hU : IsOpen U := by
    simp only [U, ofPred_forall]
    refine isOpen_biInter_finset fun i _ => isOpen_biInter_finset fun j _ => ?_
    have h (i j : ℕ) : Continuous fun c : Fin 1 → ℕ → ℕ → ℝ => c 0 i j := by fun_prop
    exact isOpen_lt (h i j) ((h i M).add (h M j))
  have hL : SeesUpTo U (M+M) := fun c c' h h1 i hi j hj => by
    have hi' := Finset.mem_range.1 hi
    have hj' := Finset.mem_Ioc.1 hj
    rw [← h 0 i j (by omega) hj'.2, ← h 0 i M hi' (by omega), ← h 0 M j hj'.1 hj'.2]
    exact h1 i hi j hj
  have hw := window_lower (N := 1) (x := fun _ => x) (a := fun _ => 0) hD hl hG (fun _ => hx)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hd) M (M+M) hU hL hε
  have h1 : gaussLaw.real {ξ | winModel f (fun _ : Fin 1 => x) (fun _ => 0) (1/l) (M+M) ξ ∈ U}
      = 1 := by
    have h3 : ∀ᵐ ξ ∂gaussLaw,
        ξ ∈ {ξ | winModel f (fun _ : Fin 1 => x) (fun _ => 0) (1/l) (M+M) ξ ∈ U} := by
      have h2 : ∀ᵐ ξ ∂gaussLaw, ∀ i ∈ Finset.range M, ∀ j ∈ Finset.Ioc M (M+M),
          (∑ l ∈ Finset.Ico i M, ξ l)/((M:ℝ)-i) ≠ (∑ l ∈ Finset.Ico M j, ξ l)/((j:ℝ)-M) := by
        refine (Finset.range M).eventually_all.2 fun i hi =>
          (Finset.Ioc M (M+M)).eventually_all.2 fun j hj => ?_
        rw [ae_iff]
        simp only [ne_eq, not_not]
        exact flat_tie (Finset.mem_range.1 hi) (Finset.mem_Ioc.1 hj).1
      filter_upwards [h2] with ξ h2 i hi j hj
      simp only [winModel, Fin.val_zero, mul_zero, zero_add]
      exact flat_join hf (Finset.mem_range.1 hi) (Finset.mem_Ioc.1 hj).1 (h2 i hi j hj)
    exact (measureReal_congr (eventuallyEqSet_univ.2 h3)).trans probReal_univ
  rw [h1] at hw
  filter_upwards [hw, win_ok hl hG hx M (M+M)] with n h2 ⟨h3, h4, h5⟩
  have h6 : {X : Fin n → ℝ | winCost f (G n) M (fun _ : Fin 1 => x) X ∈ U} ⊆
      (ShortAt f n (G n) M ⌊(G n:ℝ)*x⌋₊)ᶜ := by
    rintro X hX ⟨B, hB, i, j, a, b, c, d, h7, h8⟩
    rw [← h4] at a b c d h7 h8
    set k := winStart (G n) M x
    obtain ⟨i', rfl⟩ : ∃ i', i = k + i' := ⟨i - k, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = k + j' := ⟨j - k, by omega⟩
    exact absurd (fit_join hD.cont h3 hB h7 h8) (not_le.2
      (hX i' (Finset.mem_range.2 (by omega)) j' (Finset.mem_Ioc.2 ⟨by omega, by omega⟩)))
  have h7 := h2.trans_le (measureReal_mono (μ := iidLaw (densLaw f) n) h6)
  rw [probReal_compl_eq_one_sub (short_measurable hD.cont _ _ _ _)] at h7
  linarith

end OracleCount.GridGeneral
