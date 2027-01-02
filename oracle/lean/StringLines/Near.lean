module

public import StringLines.Lines
import Mathlib.Tactic

/-! # The squared error of the pilot for a good sample

`good_on`: if the counts of the sample and the runs in it are regular, the pilot is close to a
piecewise smooth density on every quiet block. `good_off`: elsewhere it is not worse than the
string. `PieceSmooth.slant`: the density is steep near each point with f'(x) ≠ 0. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.StringLines
open StringSlope GeneralPilot TautString

variable {n m k i : ℕ} {X : Fin n → ℝ} {f S : ℝ → ℝ} {t w : ℕ → ℝ}
  {ε H M η r x a b lam : ℝ} {Z : Finset ℝ}

/-- The lines, cut to the interval [0,√n]. -/
def pilotLines (n m k : ℕ) (lam : ℝ) (t w : ℕ → ℝ) (x : ℝ) : ℝ := max 0 (min √n (lines m k lam t w x))

theorem pilotLines_near (h0 : 0 ≤ f x) (h1 : f x ≤ √n) :
    |pilotLines n m k lam t w x - f x| ≤ |lines m k lam t w x - f x| := by
  unfold pilotLines
  set l := lines m k lam t w x
  rcases le_total √(n:ℝ) l with h2 | h2
  · rw [min_eq_left h2, max_eq_right (Real.sqrt_nonneg _), abs_of_nonneg (by linarith)]
    exact (by linarith : √(n:ℝ) - f x ≤ l - f x).trans (le_abs_self _)
  · rw [min_eq_right h2]
    rcases le_total l 0 with h3 | h3
    · rw [max_eq_left h3, zero_sub, abs_neg, abs_of_nonneg h0]
      exact (by linarith : f x ≤ -(l - f x)).trans (neg_le_abs _)
    · rw [max_eq_right h3]

theorem pilotLines_mem (n m k : ℕ) (lam : ℝ) (t w : ℕ → ℝ) (x : ℝ) :
    pilotLines n m k lam t w x ∈ Icc 0 √n :=
  ⟨le_max_left _ _, max_le (Real.sqrt_nonneg _) (min_le_left _ _)⟩

/-- The square of a, and that of b within the distance lam of the points of Z. -/
def errSq (Z : Finset ℝ) (lam a b x : ℝ) : ℝ :=
  a^2 + ∑ z ∈ Z, (Icc (z-lam) (z+lam)).indicator (fun _ => b^2) x

theorem errSq_nonneg : 0 ≤ errSq Z lam a b x :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => sq_nonneg _) _)

theorem errSq_int (Z : Finset ℝ) (hl : 0 ≤ lam) (a b : ℝ) : Integrable (errSq Z lam a b) unitVol ∧
    ∫ x, errSq Z lam a b x ∂unitVol ≤ a^2 + Z.card*(2*lam*b^2) := by
  have : IsProbabilityMeasure unitVol := ⟨by simp [unitVol]⟩
  have i1 (z : ℝ) : Integrable ((Icc (z-lam) (z+lam)).indicator fun _ : ℝ => b^2) unitVol :=
    (integrable_const _).indicator measurableSet_Icc
  have i2 := integrable_finsetSum Z fun z _ => i1 z
  refine ⟨(integrable_const _).add i2, ?_⟩
  unfold errSq
  rw [integral_add (integrable_const _) i2, integral_finsetSum Z fun z _ => i1 z, integral_const,
    probReal_univ, one_smul]
  refine add_le_add_right ((Finset.sum_le_card_nsmul Z _ (2*lam*b^2) fun z _ => ?_).trans_eq
    (nsmul_eq_mul _ _)) _
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [Measure.real, unitVol, Measure.restrict_apply measurableSet_Icc]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (measure_mono inter_subset_left).trans_eq ?_
  rw [Real.volume_Icc]; congr 1; ring

theorem small_noise (hf : H1Density f) (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hM1 : 1 ≤ M)
    (hn : 3 ≤ n) (hX : GridErr f n X) (hr : 0 < r) (hr1 : r ≤ 1) (hr3 : r^3 = Real.log n/n) :
    SmallNoise f X (40*M^2) r := by
  intro y z hy hyz hz
  refine (hX.gapErr hf hM hM1 hn hy hyz hz).trans ?_
  have h1 := mass_le hf hM hy hyz hz
  have h0 : 0 ≤ ∫ x in y..z, f x := intervalIntegral.integral_nonneg hyz fun x hx =>
    hf.nonneg x ⟨hy.trans hx.1, hx.2.trans hz⟩
  have hl : 0 ≤ z-y := sub_nonneg.mpr hyz
  set p := ∫ x in y..z, f x
  set l := z-y
  have hr2 : r^3 ≤ r^2 := by nlinarith [sq_nonneg r]
  have h2 : √(p*r^3) ≤ M*(r*(l+r)) := by
    rw [Real.sqrt_le_left (by positivity)]
    calc p*r^3 ≤ M*l*r^3 := by gcongr
      _ ≤ M^2*(l*r^3) := by nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ M) (sub_nonneg.mpr hM1)) (by positivity : 0 ≤ l*r^3)]
      _ ≤ M^2*(r^2*(l+r)^2) := by
        have : l*r^3 ≤ r^2*(l+r)^2 := by
          nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg l), mul_nonneg hl (pow_nonneg hr.le 3), pow_nonneg hr.le 4]
        gcongr
      _ = _ := by ring
  unfold errBound
  rw [← hr3]
  have h3 : √(p*r^3) + r^3 ≤ M*(2*r^2+r*l) := by nlinarith [mul_nonneg (sub_nonneg.mpr hM1) (sq_nonneg r)]
  calc 40*M*(√(p*r^3) + r^3) ≤ 40*M*(M*(2*r^2+r*l)) := by gcongr
    _ = _ := by ring

/-- What the sample has to satisfy. -/
structure GoodSample (f : ℝ → ℝ) (n k : ℕ) (X : Fin n → ℝ) : Prop where
  inj : Function.Injective X
  err : GridErr f n X
  run : NoRun f k n X

/-- **The error at a point of a quiet block, for a good sample.** -/
theorem good_on (T : Taut (upCdf X) (loCdf X) S ε m t w) (hf : H1Density f)
    (h : PieceSmooth f Z H) (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hM1 : 1 ≤ M) (hn : 3 ≤ n)
    (hnM : 2*M ≤ n) (hnM' : M ≤ √n) (Q : GoodSample f n k X) (hK : 81*M*Real.log n < k)
    (hη : 0 ≤ η) (hκ : 2048*M^2*H^2*(Real.log n^3/((n:ℝ)^2*k)) ≤ η^6)
    (hx : x ∈ Ioo (0:ℝ) 1) (hi : On m k lam t w i x) :
    (pilotLines n m k lam t w x - f x)^2 ≤
      errSq Z lam (40*M*η + H*lam^2) (40*M*η + H*lam) x := by
  have hk : 0 < k := by
    have : (0:ℝ) < k := by
      refine lt_of_le_of_lt ?_ hK
      have : 0 ≤ Real.log n := Real.log_natCast_nonneg n
      positivity
    exact_mod_cast this
  have hx' := Ioo_subset_Icc_self hx
  obtain ⟨a, b, H', ha, hb⟩ := hi.1.stretch T
  have h1 := join_err T hf h hi hk (κ := 40*M*η) (fun l l1 l2 =>
    avg_err T hf h H' hM hM1 hn hnM Q.inj Q.err Q.run hK (by omega) (by omega) hη hκ) hx
  have h2 := pilotLines_near (n := n) (m := m) (k := k) (lam := lam) (t := t) (w := w)
    (hf.nonneg x hx') ((hM x hx').trans hnM')
  rw [lines_on T hi] at h2
  have pos : 0 ≤ ∑ z ∈ Z, (Icc (z-lam) (z+lam)).indicator (fun _ => (40*M*η + H*lam)^2) x :=
    Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => sq_nonneg _) _
  unfold errSq
  rcases h1 with h1 | ⟨⟨z, hz, hz'⟩, h1⟩
  · have h3 := abs_le.mp (h2.trans h1)
    linarith [sq_le_sq' h3.1 h3.2]
  · have h3 := abs_le.mp (h2.trans h1)
    have h4 := sq_le_sq' h3.1 h3.2
    have h5 := Finset.single_le_sum (f := fun z => (Icc (z-lam) (z+lam)).indicator
      (fun _ => (40*M*η + H*lam)^2) x) (fun _ _ => indicator_nonneg (fun _ _ => sq_nonneg _) _) hz
    rw [indicator_of_mem (show x ∈ Icc (z-lam) (z+lam) from
      ⟨by linarith [(abs_le.mp hz').1], by linarith [(abs_le.mp hz').2]⟩)] at h5
    linarith [sq_nonneg (40*M*η + H*lam^2)]

/-- Elsewhere the pilot is not worse than the string. -/
theorem good_off (T : Taut (upCdf X) (loCdf X) S ε m t w) (h0 : 0 ≤ f x) (hM : f x ≤ √n)
    (h : ∀ i, ¬ On m k lam t w i x) (hi : i < m) (hx : x ∈ Ico (t i) (t (i+1))) :
    (pilotLines n m k lam t w x - f x)^2 ≤ (w i - f x)^2 := by
  have h1 := pilotLines_near (n := n) (m := m) (k := k) (lam := lam) (t := t) (w := w) h0 hM
  rw [lines_off T h hi hx] at h1
  exact sq_le_sq.mpr h1

/-- A density with f'(x) ≠ 0 is steep near x. -/
theorem PieceSmooth.slant (h : PieceSmooth f Z H) (hx : x ∈ Ioo (0:ℝ) 1)
    (hZ : x ∉ Z) (hd : deriv f x ≠ 0) :
    ∃ σ c p q, Slant f σ c p q ∧ p < x ∧ x < q := by
  classical
  have hd0 : 0 < |deriv f x| := abs_pos.mpr hd
  have hH := h.H0
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ z ∈ Z, δ ≤ |z-x| := by
    have hcl : IsClosed (Z : Set ℝ) := Z.finite_toSet.isClosed
    obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl x hZ
    refine ⟨δ, hδ, fun z hz => ?_⟩
    by_contra! h2
    exact h1 (by rwa [Metric.mem_ball, Real.dist_eq]) hz
  obtain ⟨ρ, h0, h1, h2, h3, h4⟩ : ∃ ρ > 0, ρ < x ∧ ρ < 1-x ∧ ρ < δ ∧ H*ρ ≤ |deriv f x|/2 := by
    refine ⟨min (min x (1-x)) (min δ (|deriv f x|/(H+1)))/2, ?_, ?_, ?_, ?_, ?_⟩
    · have := sub_pos.mpr hx.2; have := hx.1; positivity
    · have : min (min x (1-x)) (min δ (|deriv f x|/(H+1))) ≤ x :=
        (min_le_left _ _).trans (min_le_left _ _)
      linarith [hx.1]
    · have : min (min x (1-x)) (min δ (|deriv f x|/(H+1))) ≤ 1-x :=
        (min_le_left _ _).trans (min_le_right _ _)
      linarith [hx.2]
    · have : min (min x (1-x)) (min δ (|deriv f x|/(H+1))) ≤ δ :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith
    · have h5 : min (min x (1-x)) (min δ (|deriv f x|/(H+1))) ≤ |deriv f x|/(H+1) :=
        (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by linarith)] at h5
      have : 0 ≤ min (min x (1-x)) (min δ (|deriv f x|/(H+1))) := by
        have := sub_pos.mpr hx.2; have := hx.1; positivity
      linarith
  obtain ⟨σ, hσ, hσd⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * deriv f x = |deriv f x| := by
    rcases le_total 0 (deriv f x) with h5 | h5
    · exact ⟨1, .inl rfl, by rw [abs_of_nonneg h5, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [abs_of_nonpos h5]; ring⟩
  refine ⟨σ, |deriv f x|/2, x-ρ, x+ρ, ⟨hσ, half_pos hd0, by linarith, by linarith, ?_⟩,
    by linarith, by linarith⟩
  have hsub : Icc (x-ρ) (x+ρ) ⊆ Ioo 0 1 := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hZ' (y : ℝ) (hy : y ∈ Icc (x-ρ) (x+ρ)) : y ∉ Z := fun h5 => by
    have := hδ' y h5
    have : |y-x| ≤ ρ := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    linarith
  have hsl (y : ℝ) (hy : y ∈ Icc (x-ρ) (x+ρ)) : |deriv f x|/2 ≤ σ * deriv f y := by
    have h5 := h.lip y (hsub hy) x hx fun z hz hz' =>
      hZ' z (uIcc_subset_Icc hy ⟨by linarith, by linarith⟩ hz') hz
    have h6 : |y-x| ≤ ρ := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h7 := abs_le.mp (h5.trans (mul_le_mul_of_nonneg_left h6 hH))
    rcases hσ with rfl | rfl <;> linarith
  have hm : MonotoneOn (fun y => σ * f y - |deriv f x|/2 * y) (Icc (x-ρ) (x+ρ)) := by
    have hD (y) (hy : y ∈ Icc (x-ρ) (x+ρ)) : HasDerivAt (fun y => σ * f y - |deriv f x|/2 * y)
        (σ * deriv f y - |deriv f x|/2) y := by
      have h5 := ((h.bdd y (hsub hy) (hZ' y hy)).1.hasDerivAt.const_mul σ).sub
        ((hasDerivAt_id' y).const_mul (|deriv f x|/2))
      rw [mul_one] at h5; exact h5
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun y hy => (hD y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hD y (interior_subset hy)).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [(hD y (interior_subset hy)).deriv]
    linarith [hsl y (interior_subset hy)]
  intro y z hy hyz hz
  have := hm ⟨hy, hyz.trans hz⟩ ⟨hy.trans hyz, hz⟩ hyz
  simp only at this; linarith

end OracleCount.StringLines
