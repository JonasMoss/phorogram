module
public import GridCounts.PriceWeightedGood
public import GridCounts.LLNBad
public import GridCounts.LLNBadGaussian
import Mathlib.Tactic

/-! # Flagged counts per unit of time

For oracle/notes/ratio-one-general.md §5, Step 4, bad windows.
Choose a single flag tolerance for sample and Gaussian counts. A sum
exceeding εT forces a nonempty family and an average exceeding ε.
-/

open Real Set MeasureTheory Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- Simultaneously control all choices of zero-price sample fits, allowing
a separate target with bounded slope on each flagged window. -/
def PriceFits {n : ℕ} {G R : ℝ} {ι : Type} [Fintype ι]
    (w : ι → CountWindow (cubeTime n) (G/cubeTime n) R) (D ε : ℝ)
    (E : ι → Set ((Fin n → ℝ) × (∀ j, (w j).Path)))
    (z : (Fin n → ℝ) × (∀ j, (w j).Path)) : Prop :=
  ∀ k : ι → ℕ, (∀ i, z ∈ E i → ∃ (g : ℝ → ℝ) (t : ℕ → ℝ),
    BoundedSlope (w i).l (w i).r D g ∧
    BestPath (latticeSites (w i).l (1/G))
      (histogramFee (leftCDF z.1) g (samplePrice n (cubeTime n) G 0)) t (k i) ∧
    t 0 = (w i).l ∧ t (k i) = (w i).r) →
    (∑ i, (E i).indicator (fun _ => (k i:ℝ)/(G/cubeTime n)^((1:ℝ)/5)) z) ≤ ε*cubeTime n

variable {f : ℝ → ℝ} [IsProbabilityMeasure (densLaw f)] {G : ℕ → ℝ}
  {R h D C ε η : ℝ}

theorem price_weighted_flags (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 < f u) (hg : LLNGrid G)
    (hC : 0 < C) (A : ℝ) (hR : 0 < R) (hh : 0 < h) (hD : 0 ≤ D)
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∀ᶠ n in atTop, ∀ {ι : Type} [Fintype ι]
      {w : ι → CountWindow (cubeTime n) (G n/cubeTime n) R} (a : CountExperiment f n C A w),
      (Fintype.card ι : ℝ) ≤ cubeTime n →
      ∀ {E : ι → Set ((Fin n → ℝ) × (∀ j, (w j).Path))}, (∀ i, MeasurableSet (E i)) →
        (∀ i, a.law.real (E i) ≤ δ) →
        a.law.real {z | ¬ PriceFits w D ε E z} ≤ η ∧
        ∀ {S : ι → (Fin n → ℝ) → ℝ} {ζ e : ℝ}, LLNSlopes f n R ζ D e w S →
          ∀ β : ℝ, |β| ≤ h → a.law.real {z | ε*cubeTime n <
            ∑ i, (E i).indicator (fun u => (w i).count f β (u.2 i,S i u.1)) z} ≤ η := by
  obtain ⟨B,hB,hfit⟩ := lln_bad_fits hf hp hg hR.le hD hh.le
  obtain ⟨M,hM,hm⟩ := lln_moment hf hp hg hR hC A hD hh.le
  have hhalf := half_pos (mul_pos hη hε)
  let δ := (η*ε/2)^2 / (B+M)
  have hd : 0 < δ := by unfold δ; positivity
  have hs : √((B+M)*δ) ≤ η*ε/2 := by
    unfold δ
    rw [mul_div_cancel₀ _ (by positivity),sqrt_sq hhalf.le]
  have hfit' : √(B*δ)/ε ≤ η := by
    rw [div_le_iff₀ hε]
    exact (sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hM.le) hd.le)).trans (hs.trans (half_le_self (by positivity)))
  have hlim := log_grid_limit (by norm_num : (1:ℝ) ≤ 11/10) hg.fine hg.rate
  have htail : Tendsto (fun n => 2*R*(G n/cubeTime n)*((A+8)/cubeTime n)) atTop (𝓝 0) := by
    convert hlim.const_mul (2*R*(A+8)) using 1
    · ext n
      ring
    · simp
  refine ⟨δ,hd,?_⟩
  filter_upwards [hfit,hm,hg.fine.eventually_ge_atTop 1,hg.regime.root,
    htail.eventually_le_const hhalf] with n hfitn hmn hΛ hn htail'
  intro ι _ w a hc E hE hδ
  rcases isEmpty_or_nonempty ι with hi | hi
  · simp [PriceFits,not_lt.mpr (mul_pos hε hn).le,(mul_pos hε hn).le,hη.le]
  have he : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hbig {x : ℝ} (hx : ε*cubeTime n < x) : ε < x/Fintype.card ι :=
    (lt_div_iff₀ he).mpr ((mul_le_mul_of_nonneg_left hc hε.le).trans_lt hx)
  constructor
  · have h := hfitn a.sample w (fun i => (w i).l) hε hE (lln_share hδ)
    refine (measureReal_mono ?_).trans (h.trans hfit')
    intro z hz
    change ¬ PriceFits w D ε E z at hz
    unfold PriceFits at hz
    push Not at hz
    obtain ⟨k,hk,hsum⟩ := hz
    refine ⟨k,?_,hbig hsum⟩
    intro i hi
    obtain ⟨g,t,hg',ht⟩ := hk i hi
    exact ⟨g,0,t,hg',by rw [abs_zero]; positivity,ht⟩
  intro S ζ e hS β hβ
  have h := a.bad_gaussian hf.continuousOn hΛ hS (β := fun _ => β)
    (fun _ => hβ) hM hmn hε hE hδ
  refine (measureReal_mono ?_).trans (h.trans ?_)
  · intro z hz
    exact (hbig hz).trans_le (le_abs_self _)
  rw [div_le_iff₀ hε]
  exact (add_le_add ((sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hB) hd.le)).trans hs) htail').trans_eq (add_halves _)

/-- Combine the two signs by a union bound. The exceptional sets for
the sample fits need no measurable selection of minimizers. -/
theorem CountExperiment.price_failure {n : ℕ} {G H ω τ A : ℝ}
    {ι : Type} [Fintype ι] {w : ι → CountWindow (cubeTime n) (G/cubeTime n) R}
    (a : CountExperiment f n C A w)
    {E : ι → Set ((Fin n → ℝ) × (∀ j, (w j).Path))}
    {g : (Fin n → ℝ) → ℝ → ℝ} {S : ι → (Fin n → ℝ) → ℝ}
    {U : Set ((Fin n → ℝ) × (∀ j, (w j).Path))}
    (hh : 0 < h) (hU : a.law.real U ≤ η)
    (hc : ∀ i, ∀ z ∉ E i, PriceControl f G R D h H ω τ (w i) z.1 (z.2 i))
    (hs : ∀ z ∉ U, ∀ i, let q := stepLine f (w i).x (S i z.1)
      BoundedSlope (w i).l (w i).r D (g z.1) ∧ BoundedSlope (w i).l (w i).r D q ∧
        BoundedSlope (w i).l (w i).r ω (g z.1-q))
    (hfit : a.law.real {z | ¬ PriceFits w D ε E z} ≤ η)
    (hg : ∀ β : ℝ, |β| ≤ h → a.law.real {z | ε*cubeTime n <
      ∑ i, (E i).indicator (fun u => (w i).count f β (u.2 i,S i u.1)) z} ≤ η)
    (hcen : ∀ β : ℝ, |β| ≤ h → a.law.real {z | ε*cubeTime n <
      |∑ i, a.fluctuation S (fun _ => β) i z|} ≤ η) :
    a.law.real {z | ¬ a.PriceGood D H ω h τ ε E g S z} ≤ 6*η := by
  have union {V W : Set ((Fin n → ℝ) × (∀ j, (w j).Path))} {x y : ℝ}
      (hV : a.law.real V ≤ x) (hW : a.law.real W ≤ y) :
      a.law.real (V ∪ W) ≤ x+y :=
    (measureReal_union_le _ _).trans (add_le_add hV hW)
  have h₁ := (abs_of_pos hh).le
  have h₂ := (abs_neg h).le.trans h₁
  have ht := union (union hU hfit) (union
    (union (hg h h₁) (hg (-h) h₂)) (union (hcen h h₁) (hcen (-h) h₂)))
  refine (measureReal_mono ?_).trans (ht.trans_eq (by ring))
  intro z hz
  by_contra hu
  simp only [mem_union,mem_ofPred_eq,not_or,not_not,not_lt] at hu
  obtain ⟨⟨hz',hfit'⟩,⟨hgp,hgm⟩,hcp,hcm⟩ := hu
  refine hz ⟨fun i => hc i z,hs z hz',?_,?_,?_⟩
  · intro k hk
    refine hfit' k ?_
    intro i hi
    obtain ⟨t,ht⟩ := hk i hi
    exact ⟨g z.1,t,(hs z hz' i).1,ht⟩
  · rintro β (rfl|hβ)
    · exact hgp
    rw [mem_singleton_iff.mp hβ]
    exact hgm
  · rintro β (rfl|hβ)
    · exact hcp
    rw [mem_singleton_iff.mp hβ]
    exact hcm

end OracleCount.GridCone
