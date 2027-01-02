import SplineRule.Basic

/-! # Stay close to a pilot

Propositions 1 and 7 of splines/learning.md. Neither is about splines.

* `close_to_pilot`: Proposition 1 in any metric space. `rule_loss`: for the fits in any class of spaces.
  `rule_separate`, `rule_smooth`: for spline spaces.
* `implied_abstract`: Proposition 7 in any inner product space. `implied_pilot`: for the fits in any class of
  spaces. `converse_fails`: a point can be closest to its own implied pilot without the best score. -/

open MeasureTheory Set
noncomputable section
namespace SplineRule
variable {n s : ℕ} {X : Fin n → ℝ} {f g : Fun} {τ ε : ℝ}
  {𝒱 : Set (Submodule ℝ Fun)} {V W : Submodule ℝ Fun}

/-! ## Definitions -/

/-- The spaces of separate pieces of order `s`, for all finite sets of cuts in (0,1). -/
def separateSpaces (s : ℕ) : Set (Submodule ℝ Fun) :=
  {V | ∃ Z : Finset ℝ, (∀ z ∈ Z, z ∈ Ioo (0:ℝ) 1) ∧ V = pieces s Z}

/-- The spaces of smooth splines of order `s`, for all finite sets of knots in (0,1). -/
def smoothSpaces (s : ℕ) : Set (Submodule ℝ Fun) :=
  {V | ∃ Z : Finset ℝ, (∀ z ∈ Z, z ∈ Ioo (0:ℝ) 1) ∧ V = smooth s Z}

/-- The loss of the oracle: the least loss at this sample of a fit in a space of the class. -/
def best (𝒱 : Set (Submodule ℝ Fun)) (f : Fun) (X : Fin n → ℝ) : ℝ := ⨅ V : 𝒱, loss f (fit V X)

/-- The fit in `V` is closest to `g` in the class, up to `τ` in squared distance. -/
def Closest (𝒱 : Set (Submodule ℝ Fun)) (g : Fun) (X : Fin n → ℝ) (V : Submodule ℝ Fun) (τ : ℝ) : Prop :=
  V ∈ 𝒱 ∧ ∀ V' ∈ 𝒱, loss g (fit V X) ≤ loss g (fit V' X) + τ

/-- The score of `h` without a pilot, ∫ h² - (1+ε) ∫ (Qh)², where `Q` is the projection on `W`. -/
def score (W : Submodule ℝ Fun) (ε : ℝ) (h : Fun) : ℝ :=
  pair h h - (1 + ε) * pair (proj W h) (proj W h)

/-! ## Proposition 1 -/

/-- **Proposition 1 in any metric space.** Among the points `u j`, let `u i` be closest to the pilot `g` up to
`τ`. Then it is almost as close to `f` as any of them. -/
theorem close_to_pilot {E ι : Type*} [PseudoMetricSpace E] {u : ι → E} {f g : E} (hτ : 0 ≤ τ) {i : ι}
    (h : ∀ j, dist (u i) g ^ 2 ≤ dist (u j) g ^ 2 + τ) :
    dist (u i) f ≤ (⨅ j, dist (u j) f) + 2 * dist g f + √τ := by
  have : Nonempty ι := ⟨i⟩
  suffices h1 : dist (u i) f - 2 * dist g f - √τ ≤ ⨅ j, dist (u j) f by linarith
  refine le_ciInf fun j => ?_
  have h2 : dist (u i) g ≤ dist (u j) g + √τ := by
    refine le_of_sq_le_sq ((h j).trans ?_) (by positivity)
    nlinarith [Real.sq_sqrt hτ, mul_nonneg (dist_nonneg (x := u j) (y := g)) (Real.sqrt_nonneg τ)]
  have h3 := dist_triangle (u i) g f
  have h4 := dist_triangle (u j) f g
  rw [dist_comm f g] at h4
  linarith

theorem best_le (hV : V ∈ 𝒱) : best 𝒱 f X ≤ loss f (fit V X) :=
  ciInf_le (f := fun V : 𝒱 => loss f (fit V X)) ⟨0, forall_mem_range.mpr fun _ => loss_nonneg _ _⟩ ⟨V, hV⟩

/-- **Proposition 1.** For every sample, every class of spaces and every square integrable `f` and `g`. The
pilot `g` may come from the same sample. For observations in [0,1) the fits exist, by `isFit_fit`. -/
theorem rule_loss (h𝒱 : ∀ V ∈ 𝒱, FitSpace V) (hf : Square f) (hg : Square g) (hτ : 0 ≤ τ)
    (h : Closest 𝒱 g X V τ) :
    √(loss f (fit V X)) ≤ √(best 𝒱 f X) + 2 * √(loss f g) + √τ := by
  have hm (W : 𝒱) : Square (fit W X) := (h𝒱 W W.2).square _ (fit_mem _ _)
  have : Nonempty 𝒱 := ⟨V, h.1⟩
  have h1 := close_to_pilot (u := fun W : 𝒱 => (hm W).toLp _) (f := hf.toLp f) (g := hg.toLp g) hτ
    (i := ⟨V, h.1⟩) fun W => by
      rw [← sqrt_loss hg (hm _), ← sqrt_loss hg (hm _), Real.sq_sqrt (loss_nonneg _ _),
        Real.sq_sqrt (loss_nonneg _ _)]
      exact h.2 W W.2
  rw [← sqrt_loss hf hg, ← sqrt_loss hf (hm _)] at h1
  refine h1.trans ?_
  gcongr
  refine Real.le_sqrt_of_sq_le (le_ciInf fun W => ?_)
  rw [← Real.sq_sqrt (loss_nonneg f (fit W X)), sqrt_loss hf (hm W)]
  exact pow_le_pow_left₀ (Real.iInf_nonneg fun _ => dist_nonneg)
    (ciInf_le ⟨0, forall_mem_range.mpr fun _ => dist_nonneg⟩ W) 2

/-- With a tolerance there is always a closest space. -/
theorem exists_closest (h𝒱 : 𝒱.Nonempty) (g : Fun) (X : Fin n → ℝ) (hτ : 0 < τ) :
    ∃ V, Closest 𝒱 g X V τ := by
  have := h𝒱.to_subtype
  obtain ⟨V, hV⟩ := exists_lt_of_ciInf_lt (show best 𝒱 g X < best 𝒱 g X + τ by linarith)
  exact ⟨V, V.2, fun W hW => hV.le.trans (by gcongr; exact best_le hW)⟩

theorem separate_fitSpace : ∀ V ∈ separateSpaces s, FitSpace V := by
  rintro _ ⟨Z, -, rfl⟩; exact .pieces s Z

theorem smooth_fitSpace : ∀ V ∈ smoothSpaces s, FitSpace V := by
  rintro _ ⟨Z, -, rfl⟩; exact .smooth s Z

theorem separate_nonempty : (separateSpaces s).Nonempty := ⟨_, ∅, by simp, rfl⟩

theorem smooth_nonempty : (smoothSpaces s).Nonempty := ⟨_, ∅, by simp, rfl⟩

theorem sqrt_inv_nat (n : ℕ) : √(1 / (n:ℝ)) = 1 / √n := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Proposition 1 for separate pieces of order `s`. -/
theorem rule_separate (hf : Square f) (hg : Square g) (h : Closest (separateSpaces s) g X V (1 / n)) :
    √(loss f (fit V X)) ≤ √(best (separateSpaces s) f X) + 2 * √(loss f g) + 1 / √n := by
  rw [← sqrt_inv_nat]; exact rule_loss separate_fitSpace hf hg (by positivity) h

/-- Proposition 1 for smooth splines of order `s`. -/
theorem rule_smooth (hf : Square f) (hg : Square g) (h : Closest (smoothSpaces s) g X V (1 / n)) :
    √(loss f (fit V X)) ≤ √(best (smoothSpaces s) f X) + 2 * √(loss f g) + 1 / √n := by
  rw [← sqrt_inv_nat]; exact rule_loss smooth_fitSpace hf hg (by positivity) h

/-! ## Proposition 7 -/

section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped RealInnerProductSpace

/-- The argument: only ⟪u j, q k⟫ = ⟪q j, q k⟫ is used of the projections `q j` of the `u j`. -/
theorem implied_core {u q : ι → E} (hε : -1 ≤ ε) (hq : ∀ j k, ⟪u j, q k⟫ = ⟪q j, q k⟫) {i : ι}
    (h : ∀ j, ‖u i‖ ^ 2 - (1 + ε) * ‖q i‖ ^ 2 ≤ ‖u j‖ ^ 2 - (1 + ε) * ‖q j‖ ^ 2) (j : ι) :
    ‖u i - (1 + ε) • q i‖ ^ 2 ≤ ‖u j - (1 + ε) • q i‖ ^ 2 := by
  have e (k : ι) : ‖u k - (1 + ε) • q i‖ ^ 2 =
      ‖u k‖ ^ 2 - 2 * (1 + ε) * ⟪q k, q i⟫ + (1 + ε) ^ 2 * ‖q i‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, hq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have h1 : 2 * ⟪q j, q i⟫ ≤ ‖q j‖ ^ 2 + ‖q i‖ ^ 2 := by
    linarith [norm_sub_sq_real (q j) (q i), sq_nonneg ‖q j - q i‖]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + ε by linarith)
  have h3 := h j
  rw [e, e, real_inner_self_eq_norm_sq]
  linarith

/-- **Proposition 7 in any inner product space.** Let `Q` be an orthogonal projection. If `u i` has the least
score ‖u‖² - (1+ε)‖Qu‖², it is the point that is closest to the pilot (1+ε) Q(u i). -/
theorem implied_abstract {Q : E →ₗ[ℝ] E} (hQ : Q.IsSymmetricProjection) (hε : -1 ≤ ε) {u : ι → E} {i : ι}
    (h : ∀ j, ‖u i‖ ^ 2 - (1 + ε) * ‖Q (u i)‖ ^ 2 ≤ ‖u j‖ ^ 2 - (1 + ε) * ‖Q (u j)‖ ^ 2) (j : ι) :
    ‖u i - (1 + ε) • Q (u i)‖ ≤ ‖u j - (1 + ε) • Q (u i)‖ := by
  refine le_of_sq_le_sq (implied_core (q := fun j => Q (u j)) hε (fun j k => ?_) h j) (norm_nonneg _)
  have h1 : Q (Q (u k)) = Q (u k) := LinearMap.congr_fun hQ.isIdempotentElem (u k)
  rw [hQ.isSymmetric, h1]

/-- The converse of `implied_abstract` fails, for the points 1 and -2 of the line, `Q` the identity and
`ε = 1`: the point 1 is closest to its implied pilot 2, but -2 has a better score. -/
theorem converse_fails : ∃ (Q : ℝ →ₗ[ℝ] ℝ) (u : Bool → ℝ), Q.IsSymmetricProjection ∧
    (∀ j, ‖u true - (1 + 1:ℝ) • Q (u true)‖ ≤ ‖u j - (1 + 1:ℝ) • Q (u true)‖) ∧
    ‖u false‖ ^ 2 - (1 + 1) * ‖Q (u false)‖ ^ 2 < ‖u true‖ ^ 2 - (1 + 1) * ‖Q (u true)‖ ^ 2 := by
  refine ⟨LinearMap.id, fun b => if b then 1 else -2, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact LinearMap.ext fun _ => rfl
  · exact fun _ _ => rfl
  · intro j; cases j <;> norm_num
  · norm_num

end

/-- The score in the other form: the distance to the smooth part, less ε times the size of that part. -/
theorem score_eq (hW : FitSpace W) {h : Fun} (hh : Square h) :
    score W ε h = loss (proj W h) h - ε * pair (proj W h) (proj W h) := by
  have hp := isProj_proj hW hh
  rw [loss_expand (hW.square _ hp.mem) hh, ← hp.eq _ hp.mem, score]; ring

/-- **Proposition 7.** Let `W` be the smoother space. If the fit in `V` has the least score in the class, then
`V` is the member of the class that is closest to the pilot (1+ε) Q ĝ_V. -/
theorem implied_pilot (h𝒱 : ∀ V ∈ 𝒱, FitSpace V) (hW : FitSpace W) (hε : -1 ≤ ε) (hV : V ∈ 𝒱)
    (h : ∀ V' ∈ 𝒱, score W ε (fit V X) ≤ score W ε (fit V' X)) :
    Closest 𝒱 ((1 + ε) • proj W (fit V X)) X V 0 := by
  have hm (V : 𝒱) : Square (fit V X) := (h𝒱 V V.2).square _ (fit_mem _ _)
  have hp (V : 𝒱) := isProj_proj hW (hm V)
  have hs (V : 𝒱) : Square (proj W (fit V X)) := hW.square _ (hp V).mem
  refine ⟨hV, fun V' hV' => ?_⟩
  have h1 := implied_core (u := fun V : 𝒱 => (hm V).toLp _) (q := fun V : 𝒱 => (hs V).toLp _)
    (i := ⟨V, hV⟩) hε (fun j k => by
      rw [inner_toLp (hm j) (hs k), inner_toLp (hs j) (hs k)]; exact ((hp j).eq _ (hp k).mem).symm)
    (fun V' => by
      simp only [← real_inner_self_eq_norm_sq, inner_toLp]; exact h V' V'.2) ⟨V', hV'⟩
  have e (V' : 𝒱) : loss ((1 + ε) • proj W (fit V X)) (fit V' X) =
      ‖(hm V').toLp _ - (1 + ε) • (hs ⟨V, hV⟩).toLp _‖ ^ 2 := by
    rw [← MemLp.toLp_const_smul, ← dist_eq_norm, ← sqrt_loss ((hs ⟨V, hV⟩).const_smul _) (hm V'),
      Real.sq_sqrt (loss_nonneg _ _)]
  rw [add_zero, e ⟨V, hV⟩, e ⟨V', hV'⟩]
  exact h1

/-- A finite class has a member with the least score, so the hypothesis of `implied_pilot` can be met. -/
theorem exists_least_score (h0 : 𝒱.Nonempty) (h1 : 𝒱.Finite) (W : Submodule ℝ Fun) (ε : ℝ)
    (X : Fin n → ℝ) : ∃ V ∈ 𝒱, ∀ V' ∈ 𝒱, score W ε (fit V X) ≤ score W ε (fit V' X) :=
  h1.exists_minimalFor _ _ h0 |>.imp fun V h => ⟨h.1, fun V' hV' => by
    by_contra! h2; exact (h.2 hV' h2.le).not_gt h2⟩

end SplineRule
