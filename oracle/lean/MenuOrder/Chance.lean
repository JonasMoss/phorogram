import MenuOrder.Decay
import MenuOrder.Pair

/-! # The chance that a flagged point has a late calm level -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {n N : ℕ} {a b c d i j k R₀ : ℕ} {X : Fin n → ℝ}

section general
variable {Θ : Type*} [MeasurableSpace Θ] {ρ : Measure Θ} [IsProbabilityMeasure ρ]

/-- `pair_prob` with the numbers for level i. -/
theorem pair_dec (I₁ I₂ J : Finset (Fin n)) {E₁ E₂ D : Set Θ} (h₁ : MeasurableSet E₁)
    (h₂ : MeasurableSet E₂) (hD : MeasurableSet D) (hne : ∀ i ∈ I₁, i ∈ I₂ → Disjoint E₁ E₂)
    {p₁ p₂ y : ℝ} (hp₁ : I₁.card * ρ.real E₁ ≤ p₁) (hp₂ : I₂.card * ρ.real E₂ ≤ p₂) (i : ℕ)
    (hy : 0 < i → 9^(i-1) ≤ 27 * top f' * y)
    (hJ : 0 < i → J.card * ρ.real D ≤ (1 + eta i) * lim f' i * y) :
    (Measure.pi fun _ : Fin n => ρ).real {Y | (∃ i ∈ I₁, Y i ∈ E₁) ∧ (∃ i ∈ I₂, Y i ∈ E₂) ∧
      (0 < i → lim f' (i-1) * y ≤ ∑ i ∈ J, D.indicator (fun _ => (1:ℝ)) (Y i))} ≤ p₁ * p₂ * dec i := by
  have q1 : 0 ≤ I₁.card * ρ.real E₁ := by positivity
  have q2 : 0 ≤ I₂.card * ρ.real E₂ := by positivity
  have hp : (I₁.card * ρ.real E₁) * (I₂.card * ρ.real E₂) ≤ p₁ * p₂ :=
    mul_le_mul hp₁ hp₂ q2 (q1.trans hp₁)
  have hp0 : 0 ≤ p₁ * p₂ := (mul_nonneg q1 q2).trans hp
  rcases i with _ | i
  · have h := pair_prob (ρ := ρ) I₁ I₂ J h₁ h₂ hD hne le_rfl zero_le_one 0
    refine le_trans (measureReal_mono ?_) (h.trans ?_)
    · exact fun Y hY => ⟨hY.1, hY.2.1,
        Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _⟩
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero, zero_mul,
        sub_zero, Real.exp_zero, mul_one]
      exact hp.trans (le_mul_of_one_le_right hp0 one_le_dec)
  · have h := pair_prob (ρ := ρ) I₁ I₂ J h₁ h₂ hD hne (s := (1/2)^(i+1)/8) (by positivity) (by
      have h : ((1:ℝ)/2)^(i+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith) (lim f' i * y)
    refine le_trans (measureReal_mono ?_) (h.trans ?_)
    · exact fun Y hY => ⟨hY.1, hY.2.1, hY.2.2 i.succ_pos⟩
    · exact mul_le_mul hp (Real.exp_le_exp.2 (expo (hy i.succ_pos) (hJ i.succ_pos))) (Real.exp_pos _).le
        hp0

theorem one_prob (I : Finset (Fin n)) {E : Set Θ} (hE : MeasurableSet E) :
    (Measure.pi fun _ : Fin n => ρ).real {Y | ∃ i ∈ I, Y i ∈ E} ≤ I.card * ρ.real E := by
  have e : {Y : Fin n → Θ | ∃ i ∈ I, Y i ∈ E} = ⋃ i ∈ I, (fun Y => Y i) ⁻¹' E := by ext Y; simp
  rw [e]
  refine (measureReal_biUnion_finset_le _ _).trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun i _ => (measurePreserving_eval (fun _ : Fin n => ρ) i).measureReal_preimage
    hE.nullMeasurableSet, Finset.sum_const, nsmul_eq_mul]

end general

/-- The mass of cells. -/
theorem mass_eq (hD : Dens f f') (hN : 0 < N) (hab : a ≤ b) (hb : b ≤ N) :
    N * (densLaw f).real (Ico (gp N a) (gp N b)) = ∑ l ∈ Finset.Ico a b, mea f N l := by
  rw [densLaw_Ico hD (gp_nonneg _ _) (gp_mono N hab) ((gp_le_one hN).2 hb), Finset.sum_Ico_eq_sub _ hab]
  change _ = psum _ b - psum _ a
  rw [psum_mea, psum_mea]; ring

theorem mass_le (hD : Dens f f') (hN : 0 < N) (hab : a ≤ b) (hb : b ≤ N) :
    N * (densLaw f).real (Ico (gp N a) (gp N b)) ≤ top f' * ((b:ℝ) - a) := by
  rw [mass_eq hD hN hab hb]
  refine (Finset.sum_le_card_nsmul _ _ (top f') fun l hl => mea_le hD ?_).trans (le_of_eq ?_)
  · have := (Finset.mem_Ico.1 hl).2; omega
  · rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab]; ring

/-- The density changes little on some cells. -/
def Even (f : ℝ → ℝ) (N c d i : ℕ) : Prop := ∀ l ∈ Finset.Ico c d, ∀ l' ∈ Finset.Ico c d,
  0 < mea f N l ∧ mea f N l ≤ (1 + eta i) * mea f N l'

theorem share (hD : Dens f f') (hN : 0 < N) (h : Even f N c d i) (hcd : c < d) (hd : d ≤ N) (ha : c ≤ a)
    (hab : a ≤ b) (hb : b ≤ d) :
    0 < (densLaw f).real (Ico (gp N c) (gp N d)) ∧
    (densLaw f).real (Ico (gp N a) (gp N b)) * ((d:ℝ) - c) ≤
      (1 + eta i) * ((b:ℝ) - a) * (densLaw f).real (Ico (gp N c) (gp N d)) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  constructor
  · refine pos_of_mul_pos_right (a := (N:ℝ)) ?_ hN'.le
    rw [mass_eq hD hN hcd.le hd]
    exact Finset.sum_pos (fun l hl => (h l hl l hl).1) (Finset.nonempty_Ico.2 hcd)
  · refine le_of_mul_le_mul_left ?_ hN'
    have e1 := mass_eq hD hN hab (hb.trans hd)
    have e2 := mass_eq hD hN hcd.le hd
    have h1 : ∀ l ∈ Finset.Ico a b, mea f N l * ((d:ℝ) - c) ≤
        (1 + eta i) * ∑ l' ∈ Finset.Ico c d, mea f N l' := fun l hl => by
      rw [Finset.mul_sum, ← Nat.cast_sub hcd.le, ← Nat.card_Ico, mul_comm, ← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun l' hl' =>
        (h l (Finset.Ico_subset_Ico ha hb hl) l' hl').2
    have h2 := Finset.sum_le_sum h1
    rw [← Finset.sum_mul, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hab,
      ← e1, ← e2] at h2
    linarith

/-- The chance for one new point. -/
theorem cond_share (hD : Dens f f') (hN : 0 < N) (h : Even f N c d i) (hcd : c < d) (hd : d ≤ N)
    (ha : c ≤ a) (hab : a ≤ b) (hb : b ≤ d) :
    ((densLaw f)[|Ico (gp N c) (gp N d)]).real (Ico (gp N a) (gp N b)) * ((d:ℝ) - c) ≤
      (1 + eta i) * ((b:ℝ) - a) := by
  obtain ⟨h1, h2⟩ := share hD hN h hcd hd ha hab hb
  rw [measureReal_def, cond_apply measurableSet_Ico, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def,
    inter_eq_self_of_subset_right (Ico_subset_Ico (gp_mono N ha) (gp_mono N hb)), mul_assoc,
    inv_mul_le_iff₀ h1]
  linarith

/-- Number of observations in a block, as a number of indices. -/
theorem cnt_card (X : Fin n → ℝ) (N a b : ℕ) :
    ((Finset.univ.filter fun i => X i ∈ Ico (gp N a) (gp N b)).card : ℝ) = cnt X N a b := by
  unfold cnt; simp [indicator, Finset.sum_boole]

end OracleCount.MenuOrder
