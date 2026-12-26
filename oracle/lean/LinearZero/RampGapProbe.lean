module

public import LinearZero.RampGapTail

/-!
# Approximating inputs and values in the adaptive test

Outside the exceptional set all probe inequalities pass for every admissible
choice of centres and loss bounds. Thus the probability bound is uniform over
input rounding rules, even rules that depend on previous rounds.
-/

open Set
noncomputable section
@[expose] public section
namespace LinearZero.GapIntegral
open FreeCuts

variable {n : ℕ} {X Y : Fin n → ℝ} {s a η τ e : ℝ}

/-- Perturb only label `i` by `t`. -/
def shiftAt (X : Fin n → ℝ) (i : Fin n) (t : ℝ) := Function.update X i (X i + t)

/-- All endpoint and pairwise distances are greater than `s`. -/
def Room (X : Fin n → ℝ) (s : ℝ) : Prop :=
  ∀ i, s < X i ∧ X i < 1-s ∧ ∀ j, j ≠ i → s < |X i - X j|

private theorem nearby (hx : Room X (2*s)) (herr : ∀ i, |Y i - X i| ≤ η)
    (hs : 2*η < s) (hn : 0 < n) :
    Room Y s ∧ (∀ i j, X i < X j ↔ Y i < Y j) := by
  have hη := (abs_nonneg _).trans (herr ⟨0,hn⟩)
  have hlt {i j} (h : X i < X j) : Y i + s < Y j := by
    have hgap := (hx j).2.2 i (fun he => h.ne (congrArg X he))
    rw [abs_of_pos (sub_pos.mpr h)] at hgap
    linarith [(abs_le.mp (herr i)).2, (abs_le.mp (herr j)).1]
  refine ⟨fun i => ⟨by linarith [(hx i).1,(abs_le.mp (herr i)).1],
    by linarith [(hx i).2.1,(abs_le.mp (herr i)).2], ?_⟩, ?_⟩
  · intro j hj
    have hgap := (hx i).2.2 j hj
    rw [lt_abs] at hgap ⊢
    rcases hgap with h | h
    · left; linarith [hlt (show X j < X i by linarith)]
    · right; linarith [hlt (show X i < X j by linarith)]
  · intro i j
    constructor
    · intro h; linarith [hlt h]
    · intro h
      have hgap := (hx i).2.2 j (fun he => h.ne (congrArg Y he.symm))
      rw [lt_abs] at hgap
      rcases hgap with h' | h'
      · linarith [hlt (show X j < X i by linarith)]
      · linarith

theorem shifted (hx : Room X s) (hs : 0 < s) (i : Fin n) {t : ℝ} (ht : |t| ≤ s) :
    (∀ j, shiftAt X i t j ∈ Ioo (0:ℝ) 1) ∧ Function.Injective (shiftAt X i t) ∧
    ∀ j k, X j < X k ↔ shiftAt X i t j < shiftAt X i t k := by
  have hlt {j k} (h : X j < X k) : shiftAt X i t j < shiftAt X i t k := by
    have he : j ≠ k := fun e => h.ne (congrArg X e)
    have hgap := (hx k).2.2 j he
    rw [abs_of_pos (sub_pos.mpr h)] at hgap
    have ht' := abs_le.mp ht
    by_cases hj : j = i
    · subst j; simp [shiftAt, he.symm]; linarith
    by_cases hk : k = i
    · subst k; simp [shiftAt, he]; linarith
    simpa [shiftAt,hj,hk] using h
  have hne {j k} (he : j ≠ k) : X j ≠ X k := by
    intro e
    have hgap := (hx j).2.2 k he.symm
    rw [e,sub_self,abs_zero] at hgap
    linarith
  refine ⟨?_, ?_, fun j k => ⟨hlt, ?_⟩⟩
  · intro j
    have hb := hx j
    by_cases hj : j = i
    · subst j
      simp [shiftAt]
      constructor <;> linarith [hb.1,hb.2.1,(abs_le.mp ht).1,(abs_le.mp ht).2]
    simp [shiftAt, hj]
    constructor <;> linarith [hb.1,hb.2.1]
  · intro j k h
    by_contra he
    exact (hne he).lt_or_gt.elim (fun h' => (hlt h').ne h) (fun h' => (hlt h').ne h.symm)
  · intro h
    have he : j ≠ k := fun e => h.ne (congrArg _ e)
    exact (hne he).lt_or_gt.resolve_right fun h' => (hlt h').not_gt h

private theorem value_nearby (hn : 0 < n) (hs : 0 < s)
    (hx : Room X (2*s)) (herr : ∀ i, |Y i - X i| ≤ η)
    (hη : 2*η < s) (i : Fin n) {t : ℝ} (ht : |t| ≤ s) :
    |value (shiftAt Y i t) - value (shiftAt X i t)| ≤ 256*(n:ℝ)^3*η := by
  obtain ⟨hy,ord⟩ := nearby hx herr hη hn
  obtain ⟨hX,iX,oX⟩ := shifted hx (by linarith) i (ht.trans (by linarith))
  obtain ⟨hY,iY,oY⟩ := shifted hy hs i ht
  obtain ⟨P,hP⟩ := exists_optimal ramp_density hn (fun j => Ioo_subset_Icc_self (hX j))
  obtain ⟨Q,hQ⟩ := exists_optimal ramp_density hn (fun j => Ioo_subset_Icc_self (hY j))
  rw [value_eq iX hP,value_eq iY hQ]
  refine GapMove.lipschitz hn hP hQ hX hY
    (fun j k => (oX j k).symm.trans ((ord j k).trans (oY j k))) ?_
  intro j
  by_cases hj : j = i
  · subst j; simpa [shiftAt] using herr i
  simpa [shiftAt,hj] using herr j


/-- Each of the `2n + 1` loss calls is feasible and within tolerance. -/
def Accurate (Y : Fin n → ℝ) (s τ : ℝ) (U : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ i t, t = 0 ∨ t = s ∨ t = -s →
    value (shiftAt Y i t) ≤ U (shiftAt Y i t) ∧ U (shiftAt Y i t) ≤ value (shiftAt Y i t) + τ

/-- The spacing and numerical tests on the approximate sample. -/
def Pass (Y : Fin n → ℝ) (s e τ : ℝ) (U : (Fin n → ℝ) → ℝ) : Prop :=
  Room Y s ∧ ∀ i, -8*e < U (shiftAt Y i s) + U (shiftAt Y i (-s)) - 2 * U Y - 2*τ

theorem pass_implies {U : (Fin n → ℝ) → ℝ} (hu : Accurate Y s τ U) (hp : Pass Y s e τ U)
    (i : Fin n) : -8*e < diff (fun t => value (Function.update Y i t)) s (Y i) := by
  have hc := (hu i 0 (.inl rfl)).1
  have hd := hp.2 i
  have h₁ := (hu i s (.inr (.inl rfl))).2
  have h₂ := (hu i (-s) (.inr (.inr rfl))).2
  simp only [diff, shiftAt, add_zero, Function.update_eq_self, sub_eq_add_neg] at *
  linarith

/-- Any sample failing the numerical test belongs to the exceptional set at
the true coordinates. Rounding errors need no stochastic assumptions. -/
theorem pass_of_good (hn : 0 < n) (hs : 0 < s) (he : 0 < e) (hscale : a*s = 16*e)
    (hg : X ∉ ⋃ i, bad value s a (2*s) i)
    (herr : ∀ i, |Y i - X i| ≤ η) (hsmall : 2*η < s) (hη : 256*(n:ℝ)^3*η ≤ e/16)
    (hτ : τ ≤ e/8) {U : (Fin n → ℝ) → ℝ} (hu : Accurate Y s τ U) : Pass Y s e τ U := by
  have hgood (i : Fin n) : X ∉ bad value s a (2*s) i := fun h => hg (mem_iUnion.mpr ⟨i,h⟩)
  have hx : Room X (2*s) := by
    intro i
    refine ⟨lt_of_not_ge (fun h => hgood i (.inl h)),
      lt_of_not_ge (fun h => hgood i (.inr (.inl h))), ?_⟩
    intro j hj
    exact lt_of_not_ge (fun h => hgood i (.inr (.inr (.inl ⟨j,hj,h⟩))))
  refine ⟨(nearby hx herr hsmall hn).1, ?_⟩
  intro i
  have hd : -(a*s/4) < diff (fun t => value (Function.update X i t)) s (X i) :=
    lt_of_not_ge (fun h => hgood i (.inr (.inr (.inr h))))
  have vp := (abs_le.mp (value_nearby hn hs hx herr hsmall i (le_of_eq (abs_of_pos hs)))).1
  have vm := (abs_le.mp (value_nearby hn hs hx herr hsmall i
    (show |-s| ≤ s by simp [abs_of_pos hs]))).1
  have vc := (abs_le.mp (value_nearby hn hs hx herr hsmall i
    (show |(0:ℝ)| ≤ s by simp [hs.le]))).2
  have up := (hu i s (.inr (.inl rfl))).1
  have um := (hu i (-s) (.inr (.inr rfl))).1
  have uc := (hu i 0 (.inl rfl)).2
  simp only [diff, shiftAt, add_zero, Function.update_eq_self, sub_eq_add_neg] at hd vp vm vc up um uc ⊢
  linarith only [hd,vp,vm,vc,up,um,uc,hη,hτ,he,hscale]

/-- Explicit adaptive parameters `e = as/16`, `η = e/(16L)`. -/
theorem probe_pass (hn : 0 < n) (ha : 0 < a) (ha' : a ≤ 1) (j : ℕ)
    (hg : X ∉ exceptional n a j)
    (hs : s = probe n a j) (he : e = a*s/16)
    (herr : ∀ i, |Y i - X i| ≤ e/(16*(256*(n:ℝ)^3)))
    (hτ : τ ≤ e/8) {U : (Fin n → ℝ) → ℝ} (hu : Accurate Y s τ U) :
    Pass Y s e τ U := by
  have hs0 : 0 < s := hs.symm ▸ probe_pos hn ha j
  have he0 : 0 < e := he.symm ▸ (by positivity : 0 < a*s/16)
  have hx : X ∉ ⋃ i, bad value s a (2*s) i := by rw [hs]; exact hg
  refine pass_of_good hn hs0 he0 (by linarith) hx herr ?_ ?_ hτ hu
  · rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hn3 : (1:ℝ) ≤ (n:ℝ)^3 := one_le_pow₀ hn1
    linarith [mul_le_mul_of_nonneg_left hn3 hs0.le, mul_le_mul_of_nonneg_right ha' hs0.le]
  · apply le_of_eq
    field_simp

end LinearZero.GapIntegral
