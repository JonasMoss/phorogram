import CountCurve.Joint

/-! # The rule with two halves exists, and a concrete case -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.CountCurve
open BinNumber GeneralPilot FrequencyRule SharpRisk

variable {n b : ℕ} {w v τ σ : ℝ}

theorem gapOf_meas {f : ℝ → ℝ} (h : H1Density f) (hv : 0 < v)
    {d : ∀ k : Numbers v, (Fin b → ℝ) → Fin (k + 1) → ℝ} (hd : Fits v σ d) (k : Numbers v) :
    Measurable fun X => gapOf f X (cutBins (d k X)) :=
  ((hd.loss_meas hv h k).sub_const _).sub (hd.score_meas hv k)

theorem pair_meas {g : (Fin b → ℝ) → ℝ} (hg : Measurable g) {F : (Fin b → ℝ) → (Fin b → ℝ) → ℝ}
    (hF : Measurable fun p : (Fin b → ℝ) × (Fin b → ℝ) => F p.1 p.2) :
    Measurable fun p : (Fin b → ℝ) × (Fin b → ℝ) =>
      (g p.1 + g p.2)/2 - F p.1 p.2 - F p.2 p.1 :=
  ((((hg.comp measurable_fst).add (hg.comp measurable_snd)).div_const 2).sub hF).sub
    (hF.comp measurable_swap)

theorem splitGap_meas (hv : 0 < v) {d : ∀ k : Numbers v, (Fin b → ℝ) → Fin (k + 1) → ℝ}
    (hd : Fits v σ d) (k : Numbers v) :
    Measurable fun p : (Fin b → ℝ) × (Fin b → ℝ) => splitGap (d k) p.1 p.2 := by
  -- the value does not depend on the density that is used to split it up
  have h := linear_density.1.h1
  generalize (fun x : ℝ => 1/2 + x) = f at h
  have hC : ∀ X, BinNumber.Cuts (d k X) := fun X => (hd.near k X).wide.cuts hv
  have e0 : (fun p : (Fin b → ℝ) × (Fin b → ℝ) => splitGap (d k) p.1 p.2) = fun p =>
      (gapOf f p.1 (cutBins (d k p.1)) + gapOf f p.2 (cutBins (d k p.2)))/2 -
        crossErr f p.1 p.2 (d k p.1) - crossErr f p.2 p.1 (d k p.2) :=
    funext fun p => splitGap_eq h (hC p.1) (hC p.2)
  rw [e0]
  have g := gapOf_meas h hv hd k
  exact pair_meas g (F := fun X Y => crossErr f X Y (d k X)) (crossErr_meas h (hd.meas k) hC)

/-- The nearest numbers of bins: some m k with m k v within v of k w. -/
theorem exists_near (hw : 0 < w) (hv : 0 < v) (hv1 : v ≤ 1) :
    ∃ m : Numbers w → Numbers v, ∀ k, |m k*v - k*w| ≤ v := by
  refine ⟨fun k => ⟨max 1 ⌊k*w/v⌋₊, le_max_left _ _, ?_⟩, fun k => ?_⟩
  all_goals
    have hk : 0 ≤ (k:ℕ)*w/v := by positivity
    have h1 := Nat.floor_le hk
    have h2 := Nat.lt_floor_add_one ((k:ℕ)*w/v)
    rw [le_div_iff₀ hv] at h1
    rw [div_lt_iff₀ hv] at h2
    rcases le_total 1 ⌊(k:ℕ)*w/v⌋₊ with h3 | h3
  · rw [max_eq_right h3]; exact h1.trans k.2.2
  · rw [max_eq_left h3]; simpa using hv1
  · simp only [max_eq_right h3]
    rw [abs_le]; constructor <;> linarith
  · have h4 : (⌊(k:ℕ)*w/v⌋₊:ℝ) ≤ 1 := by exact_mod_cast h3
    simp only [max_eq_left h3, Nat.cast_one]
    have h5 : 0 < (k:ℕ)*w := mul_pos (by exact_mod_cast k.2.1) hw
    have h6 : (⌊(k:ℕ)*w/v⌋₊:ℝ)*v ≤ 1*v := by gcongr
    rw [abs_le]; constructor <;> linarith

/-- Two disjoint parts of size b, when 2 b ≤ n. -/
theorem exists_split (h : 2*b ≤ n) : ∃ s : Fin b ⊕ Fin b → Fin n, Function.Injective s :=
  ⟨Fin.castLE (by omega) ∘ finSumFinEquiv (m := b) (n := b),
    (Fin.castLE_injective _).comp finSumFinEquiv.injective⟩

/-- Everything the rule needs exists, with measurable fits and a measurable choice. -/
theorem exists_halves (s : Fin b ⊕ Fin b → Fin n) (hw : 0 < w) (hw1 : w ≤ 1) (hv : 0 < v)
    (hv1 : v ≤ 1) (hτ : 0 < τ) (hσ : 0 < σ) :
    ∃ (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ)
      (d : ∀ k : Numbers v, (Fin b → ℝ) → Fin (k + 1) → ℝ) (m : Numbers w → Numbers v)
      (K : (Fin n → ℝ) → Numbers w), Fits w τ c ∧ Fits v σ d ∧ (∀ k, |m k*v - k*w| ≤ v) ∧
        HalvesChoice c d s m K := by
  choose c hc hc' using fun k : Numbers w => exists_nearBest n hw k.2.1 k.2.2 hτ
  choose d hd hd' using fun k : Numbers v => exists_nearBest b hv k.2.1 k.2.2 hσ
  have hF : Fits w τ c := ⟨hc, hc'⟩
  have hG : Fits v σ d := ⟨hd, hd'⟩
  obtain ⟨m, hm⟩ := exists_near hw hv hv1
  have hp : Measurable fun X : Fin n → ℝ => (part₁ s X, part₂ s X) :=
    Measurable.prodMk (Measurable.of_eval fun i => measurable_pi_apply (s (.inl i)))
      (Measurable.of_eval fun i => measurable_pi_apply (s (.inr i)))
  have : Nonempty (Numbers w) := ⟨⟨1, le_rfl, by simpa using hw1⟩⟩
  have := numbers_finite hw
  have corr := fun k => ((splitGap_meas hv hG (m k)).comp hp).const_mul (b*v/(n*w))
  obtain ⟨K, h1, h2⟩ := exists_least (S := fun X k => score X (cutBins (c k X)) +
    b*v/(n*w)*splitGap (d (m k)) (part₁ s X) (part₂ s X)) fun k => (hF.score_meas hw k).add (corr k)
  exact ⟨c, d, m, K, hF, hG, hm, h1, h2⟩

/-- The same for the joint list. -/
theorem exists_joint (s : Fin b ⊕ Fin b → Fin n) (hw : 0 < w) (hw1 : w ≤ 1) (hv : 0 < v)
    (hv1 : v ≤ 1) (hτ : 0 < τ) (hσ : 0 < σ) :
    ∃ (c : ∀ k : Numbers w, (Fin n → ℝ) → Fin (k + 1) → ℝ)
      (d : ∀ k : Numbers v, (Fin b → ℝ) → Fin (k + 1) → ℝ) (m : Numbers w → Numbers v)
      (K : (Fin n → ℝ) → Numbers w ⊕ Numbers w), Fits w τ c ∧ Fits v σ d ∧
        (∀ k, |m k*v - k*w| ≤ v) ∧ JointChoice c d s m K := by
  obtain ⟨c, d, m, -, hF, hG, hm, -⟩ := exists_halves s hw hw1 hv hv1 hτ hσ
  have hp : Measurable fun X : Fin n → ℝ => (part₁ s X, part₂ s X) :=
    Measurable.prodMk (Measurable.of_eval fun i => measurable_pi_apply (s (.inl i)))
      (Measurable.of_eval fun i => measurable_pi_apply (s (.inr i)))
  have : Nonempty (Numbers w) := ⟨⟨1, le_rfl, by simpa using hw1⟩⟩
  have := numbers_finite hw
  have corr := fun k => ((splitGap_meas hv hG (m k)).comp hp).const_mul (b*v/(n*w))
  obtain ⟨K, h1, h2⟩ := exists_least (S := fun X i => score X (cutBins (joint c i X)) +
      jointCorrection d s m X i) fun i => by
    rcases i with k | k
    · exact (hF.score_meas hw k).add (corr k)
    · have e := fun X : Fin n → ℝ => score_eq (evenCuts_cuts k.2.1) X
      change Measurable fun X => score X (cutBins (evenCuts k)) + 2*(k:ℕ)/n
      simp only [e]
      exact ((Finset.measurable_sum _ fun j _ =>
        ((mass_meas measurable_const measurable_const).pow_const 2).div_const _).neg).add_const _
  exact ⟨c, d, m, K, hF, hG, hm, h1, h2⟩

/-- The width (n+1)^(-1/3), with tolerance 1/(n+1). -/
def cubeWidth (n : ℕ) : ℝ := ((n:ℝ)+1)^(-(1/3):ℝ)

theorem cubeWidth_pos (n : ℕ) : 0 < cubeWidth n := Real.rpow_pos_of_pos (by positivity) _

theorem cubeWidth_le (n : ℕ) : cubeWidth n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
  (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)

theorem cubeWidth_tol : Tendsto (fun n : ℕ => n*cubeWidth n*(1/((n:ℝ)+1))) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hw0 : Tendsto cubeWidth atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num)).comp hn
  refine squeeze_zero (fun n => by have := cubeWidth_pos n; positivity) (fun n => ?_) hw0
  have := cubeWidth_pos n
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  linarith [mul_comm (n:ℝ) (cubeWidth n)]

theorem cubeWidth_lim : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*cubeWidth n) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (n:ℝ)/((n:ℝ)+1)) atTop (𝓝 1) := tendsto_natCast_div_add_atTop 1
  have h2 := h1.rpow_const (p := (1/3:ℝ)) (.inl one_ne_zero)
  rw [Real.one_rpow] at h2
  refine h2.congr fun n => ?_
  rw [Real.div_rpow (Nat.cast_nonneg _) (by positivity), cubeWidth, Real.rpow_neg (by positivity),
    div_eq_mul_inv]

/-- All hypotheses of `halves_match` hold together for f = 1/2 + x, with halves of size ⌊n/2⌋. -/
theorem halves_example : ∃ (s : ∀ n, Fin (n/2) ⊕ Fin (n/2) → Fin n)
    (c : ∀ n, ∀ k : Numbers (cubeWidth n), (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (d : ∀ n, ∀ k : Numbers (cubeWidth (n/2)), (Fin (n/2) → ℝ) → Fin (k + 1) → ℝ)
    (m : ∀ n, Numbers (cubeWidth n) → Numbers (cubeWidth (n/2)))
    (K : ∀ n, (Fin n → ℝ) → Numbers (cubeWidth n)),
    (∀ n, Function.Injective (s n)) ∧ (∀ n, HalvesChoice (c n) (d n) (s n) (m n) (K n)) ∧
    Tendsto (fun n => (∫ X, listLoss (fun x => 1/2 + x) (c n) (K n X) X
        ∂sampleLaw (fun x => 1/2 + x) n) /
      ∫ X, hindsight (fun x => 1/2 + x) (c n) X ∂sampleLaw (fun x => 1/2 + x) n) atTop (𝓝 1) := by
  choose s hs using fun n : ℕ => exists_split (b := n/2) (n := n) (by omega)
  choose c d m K hc hd hm hK using fun n : ℕ => exists_halves (s n) (cubeWidth_pos n) (cubeWidth_le n)
    (cubeWidth_pos (n/2)) (cubeWidth_le (n/2)) (τ := 1/((n:ℝ)+1)) (σ := 1/(((n/2:ℕ):ℝ)+1))
    (by positivity) (by positivity)
  have hb : Tendsto (fun n : ℕ => n/2) atTop atTop := Nat.tendsto_div_const_atTop two_ne_zero
  exact ⟨s, c, d, m, K, hs, hK, halves_match linear_density.1 linear_density.2 hb one_pos
    cubeWidth_lim (cubeWidth_lim.comp hb) (fun n => by positivity) cubeWidth_tol
    (fun n => by positivity) (cubeWidth_tol.comp hb) hc hd hm hs hK⟩

/-- All hypotheses of `joint_match` hold together in the same case. -/
theorem joint_example : ∃ (s : ∀ n, Fin (n/2) ⊕ Fin (n/2) → Fin n)
    (c : ∀ n, ∀ k : Numbers (cubeWidth n), (Fin n → ℝ) → Fin (k + 1) → ℝ)
    (d : ∀ n, ∀ k : Numbers (cubeWidth (n/2)), (Fin (n/2) → ℝ) → Fin (k + 1) → ℝ)
    (m : ∀ n, Numbers (cubeWidth n) → Numbers (cubeWidth (n/2)))
    (K : ∀ n, (Fin n → ℝ) → Numbers (cubeWidth n) ⊕ Numbers (cubeWidth n)),
    (∀ n, Function.Injective (s n)) ∧ (∀ n, JointChoice (c n) (d n) (s n) (m n) (K n)) ∧
    Tendsto (fun n => (∫ X, listLoss (fun x => 1/2 + x) (joint (c n)) (K n X) X
        ∂sampleLaw (fun x => 1/2 + x) n) /
      ∫ X, hindsight (fun x => 1/2 + x) (joint (c n)) X ∂sampleLaw (fun x => 1/2 + x) n)
      atTop (𝓝 1) := by
  choose s hs using fun n : ℕ => exists_split (b := n/2) (n := n) (by omega)
  choose c d m K hc hd hm hK using fun n : ℕ => exists_joint (s n) (cubeWidth_pos n)
    (cubeWidth_le n) (cubeWidth_pos (n/2)) (cubeWidth_le (n/2)) (τ := 1/((n:ℝ)+1))
    (σ := 1/(((n/2:ℕ):ℝ)+1)) (by positivity) (by positivity)
  have hb : Tendsto (fun n : ℕ => n/2) atTop atTop := Nat.tendsto_div_const_atTop two_ne_zero
  exact ⟨s, c, d, m, K, hs, hK, joint_match linear_density.1 linear_density.2 hb one_pos
    cubeWidth_lim (cubeWidth_lim.comp hb) (fun n => by positivity) cubeWidth_tol
    (fun n => by positivity) (cubeWidth_tol.comp hb) hc hd hm hs hK⟩

end OracleCount.CountCurve
