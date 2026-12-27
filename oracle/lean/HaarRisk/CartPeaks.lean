module
public import HaarRisk.CartSweep
import Mathlib.Tactic

/-! Extra deterministic comparisons and the two-look decision for the
remaining CART lengths. Sampling, enclosure of actual paths and the
doubling estimate remain hypotheses. See cart-peaks.md. -/

noncomputable section
@[expose] public section
namespace OracleCount.Cart.Peaks

/-- A numerical estimate of the crossing need not be accurate. Any
interior breakpoint gives a cover if used on both sides. -/
theorem subdivide {lo r hi t : ℝ} (h : t ∈ Set.Icc lo hi) :
    t ∈ Set.Icc lo r ∨ t ∈ Set.Icc r hi := by
  rcases le_total t r with ht | ht
  · exact Or.inl ⟨h.1,ht⟩
  · exact Or.inr ⟨ht,h.2⟩

/-- If the candidate wins with a negative score then it must beat the
witness in that direction at the left endpoint of the drift range.
The right endpoint gives the corresponding positive test. -/
theorem sign_at_edge {a b v w lo t hi : ℝ}
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hl : lo ≤ t) (hh : t ≤ hi)
    (hwin : |b+t*w| ≤ |a+t*v|) :
    (a+t*v ≤ 0 → (a+lo*v)+(b+lo*w) ≤ 0) ∧
    (0 ≤ a+t*v → 0 ≤ (a+hi*v)+(b+hi*w)) := by
  constructor
  · intro hn
    rw [abs_of_nonpos hn] at hwin
    linarith [le_abs_self (b+t*w), mul_le_mul_of_nonneg_right hl hv,
      mul_le_mul_of_nonneg_right hl hw]
  · intro hp
    rw [abs_of_nonneg hp] at hwin
    linarith [neg_le_abs (b+t*w), mul_le_mul_of_nonneg_right hh hv,
      mul_le_mul_of_nonneg_right hh hw]

/-- The final box comparison is strict and uses a fixed signed
witness line. The actual winning sign of the competitor may vary. -/
theorem eliminate {p u v x y : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hl : |x| < u) (hr : |y| < v) :
    |(1-p)*x+p*y| < (1-p)*u+p*v := by
  have h := Sweep.endpoints hp hp' (le_refl |x|) (le_refl |y|)
  have h1 := mul_le_mul_of_nonneg_left hl.le (sub_nonneg.mpr hp')
  rcases hp.eq_or_lt with h0|h0
  · subst p
    simpa using hl
  · linarith [mul_lt_mul_of_pos_left hr h0]

/-- One block of the integer verifier. x is the current scaled product
and n/d is an entire block of positive factors. -/
theorem product_step (l h n d : ℕ) (x : ℝ) (hd : 0 < d) (hl : l ≤ x) (hh : x ≤ h) :
    ((l*n/d : ℕ) : ℝ) ≤ x*n/d ∧ x*n/d ≤ (((h*n+d-1)/d : ℕ) : ℝ) := by
  have hu : h*n ≤ (h*n+d-1)/d*d := by
    have hmod := Nat.mod_lt (h*n+d-1) hd
    have hdiv := Nat.div_add_mod (h*n+d-1) d
    rw [mul_comm d _] at hdiv
    omega
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  constructor
  · apply (le_div_iff₀ hd').mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg n))
    exact_mod_cast Nat.div_mul_le_self (l*n) d
  · apply (div_le_iff₀ hd').mpr
    refine le_trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n)) ?_
    exact_mod_cast hu

open MeasureTheory ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- At either prespecified sample size each true null has probability
at most 1/20000 of passing. No independence between looks is needed. -/
theorem look {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ}
    (hind : iIndepFun X μ) (hm : ∀ t, Measurable (X t))
    (hb : ∀ t ω, 0 ≤ X t ω ∧ X t ω ≤ 8)
    (hnull : ∀ t, ∫ ω, X t ω ∂μ ≤ 3.081) :
    μ.real {ω | 20000 ≤ ∏ t, Anchor.factor (X t ω)} ≤ 0.00005 := by
  linarith [Anchor.product_bound 20000 hind hm hb hnull]

/-- The suffix requires all its products to pass at the same look.
A single bad slab suffices to control the whole decision, including
the case where only the first look is actually made. -/
def accept (initial : Set Ω) (first second : Fin 4096 → Set Ω) : Set Ω :=
  {ω | ω ∈ initial ∧ ((∀ i : Fin 4096, 128 ≤ i.val → ω ∈ first i) ∨
                        (∀ i : Fin 4096, 128 ≤ i.val → ω ∈ second i))}

/-- The initial range is tested once at level 1/10000. Each of the two
suffix looks has level 1/20000. Either side can supply the bad length. -/
theorem joint {initial : Set Ω} {first second : Fin 4096 → Set Ω}
    {a : ℝ} (ha : a ∈ Set.Icc (1:ℝ) 2)
    (hp : a ≤ 1+128/4096 → μ.real initial ≤ 0.0001)
    (h₁ : ∀ i : Fin 4096, 128 ≤ i.val → a ∈ Sweep.slab i → μ.real (first i) ≤ 0.00005)
    (h₂ : ∀ i : Fin 4096, 128 ≤ i.val → a ∈ Sweep.slab i → μ.real (second i) ≤ 0.00005) :
    μ.real (accept initial first second) ≤ 0.0001 := by
  by_cases h : a ≤ 1+128/4096
  · have hsub : accept initial first second ⊆ initial := fun _ hw => hw.1
    exact (measureReal_mono hsub).trans (hp h)
  obtain ⟨i,hi⟩ := Sweep.cover (m := 4096) (by decide) ha.1
    (by norm_num; linarith [ha.2])
  have hk : 128 ≤ i.val := by
    by_contra! hn
    have h' : (i.val:ℝ) ≤ 127 := by exact_mod_cast (show i.val ≤ 127 by omega)
    linarith [show a ≤ 1+((i.val:ℝ)+1)/4096 from hi.2]
  have hsub : accept initial first second ⊆ first i ∪ second i := by
    rintro ω ⟨_,hw | hw⟩
    · exact Or.inl (hw i hk)
    · exact Or.inr (hw i hk)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith [h₁ i hk hi, h₂ i hk hi]

open Long

/-- If the uniform risk gap fails then passing the entire octave has
probability at most 1/10000 under the stated test and alignment bounds. -/
theorem gap_test {initial : Set Ω} {first second : Fin 4096 → Set Ω}
    {B C : ℕ → Phase → ℝ} (scale : Phase → ℝ)
    (hs : ∀ s, scale s ∈ Set.Icc (1:ℝ) 2)
    (hp : ∀ s, B 0 s ≤ 3.08 → scale s ≤ 1+128/4096 → μ.real initial ≤ 0.0001)
    (h₁ : ∀ s, B 0 s ≤ 3.08 → ∀ i : Fin 4096, 128 ≤ i.val →
      scale s ∈ Sweep.slab i → μ.real (first i) ≤ 0.00005)
    (h₂ : ∀ s, B 0 s ≤ 3.08 → ∀ i : Fin 4096, 128 ≤ i.val →
      scale s ∈ Sweep.slab i → μ.real (second i) ≤ 0.00005)
    (hdrop : ∀ n s, B n s - B (n+1) s ≤ Align.score 20 2.72*0.55^n)
    (hcost : ∀ n s, B n s ≤ C n s)
    (hnull : ¬ ∃ ε > 0, ∀ n s, 3.018 + ε ≤ C n s) :
    μ.real (accept initial first second) ≤ 0.0001 := by
  have hbad : ¬ ∀ s, 3.08 ≤ B 0 s := fun h => hnull (Align.branch_gap h hdrop hcost)
  push Not at hbad
  obtain ⟨s,hsmall⟩ := hbad
  exact joint (hs s) (hp s hsmall.le) (h₁ s hsmall.le) (h₂ s hsmall.le)

end OracleCount.Cart.Peaks
