module

public import Intrinsic.Regular

open MeasureTheory Set Finset
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.Layout

/-- Expected continuous affine approximation error plus a dimension penalty,
for the minimizer of the raw ordered-pair score. All layouts use the same
sample. The comparator may be any sufficiently fine candidate. -/
theorem selected_affine {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : MemLp g 2 (volume.restrict (Ioc 0 1)))
    (ftc : ∀ l x, 0 ≤ l → l ≤ x → x ≤ 1 → f x - f l = ∫ t in l..x, g t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
    ∀ {α ι : Type} [Fintype α] [Fintype ι] {n : ℕ} (_ : 2 ≤ n)
      {w M : ℝ} (_ : 0 ≤ M) (P : CellLaw α) (_ : ∀ a, P.p a ≤ M*w)
      (D : ι → Layout α w) (_ : ∀ i, (D i).Masses P f)
      (s : (Fin n → α) → ι) (j : ι),
    (D j).q * w < δ → (∀ x, (D (s x)).score x ≤ (D j).score x) →
    ∀ t : ℝ, 0 < t →
    ∃ A B : ι → ℕ → ℝ, (∀ i, (D i).sampleLine (A i) (B i) = P.row (D i).kernel) ∧
      P.expect (fun x => (D (s x)).lineLoss f (A (s x)) (B (s x)) + 24*(D (s x)).k/n) ≤
      12 * (3 * (((D j).q*w)^2 * ε + C*w^2 + 2*(D j).k/n) +
        8 * (Fintype.card ι * (M/n)) +
        4 * (t + 1/t * ∑ i, 2 * (M*(4*(D i).k)) / ((n:ℝ)-1)^2)) +
      12 * w^2 * ∫ x in (0:ℝ)..1, g x^2 := by
  obtain ⟨δ,C,hd,hC,hcomp⟩ := comparator hf hg ftc hε
  refine ⟨δ,C,hd,hC,?_⟩
  intro α ι _ _ n hn w M hM P hp D hm s j hj hmin t ht
  choose A B hfit hline using fun i => (D i).continuous_bias P hf (hm i) hg ftc
  refine ⟨A,B,hfit,?_⟩
  have H := selection P hn hf hM hp D hm s j hmin ht
  have J := hcomp (D j) P (hm j) hj
  let R := fun x => (D (s x)).risk P f + 2*(D (s x)).k/n
  let E := 12*w^2 * ∫ x in (0:ℝ)..1, g x^2
  refine le_trans (b := P.expect (fun x => 12 * R x + E)) ?_ ?_
  · apply P.expect_mono
    intro x
    have h := hline (s x)
    rw [← (D (s x)).bias_identity P hf (hm (s x))] at h
    unfold R E risk
    simp only [div_eq_mul_inv]
    linarith only [h]
  rw [CellLaw.expect_add, CellLaw.expect_mul, CellLaw.expect_const]
  unfold R E
  linarith only [H,J]

end OracleCount.Intrinsic.Layout
