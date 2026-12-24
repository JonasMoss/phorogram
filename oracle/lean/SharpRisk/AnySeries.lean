module

public import GeneralPilot.Legendre
public import SharpRisk.FivePilots

/-! # Any orthonormal systems in one cross-validation

Linear splines compete with any finite list of continuous orthonormal systems on [0,1]. The splines
keep the risk of the chosen pilot small, so nothing is assumed about how well the systems
approximate a density. `legendre_sharp` is the case of the cosines and the Legendre polynomials. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpRisk
open GeneralPilot

variable {α : Type}

/-- Linear splines, and the first J+1 functions of each system. -/
def seriesPool (e : α → ℕ → ℝ → ℝ) : Option α → ℕ → ℝ → ℝ → ℝ
  | none => hatKernel
  | some a => fun J => seriesKernel (e a) (fun _ => 1) J

/-- **Any orthonormal systems.** One cross-validation chooses the system and the order J, a power of
two. The histogram closest to the chosen estimate has the risk of the oracle for every density in
H¹[0,1]. -/
theorem any_series_sharp [Fintype α] (e : α → ℕ → ℝ → ℝ) (he : ∀ a k, Continuous (e a k))
    (ho : ∀ a, Series.Ortho (e a)) {D : ℝ}
    (hD : ∀ a (J : ℕ), 0 < J → ∀ t ∈ Ioc (0:ℝ) 1,
      ∑ k ∈ Finset.range (J+1), e a k t ^ 2 ≤ D * (J:ℝ)^2) (b : ℕ) :
    ∃ s B, SharpPooledRule (dyadicPool (seriesPool e) b) (poolGrid b) s B := by
  refine dyadic_sharp (dyadic_ok b (D := max D 4) (by positivity) ?_ ?_) none rfl
  · intro a J hJ
    have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
    cases a with
    | none => exact relaxColumn (hatKernel_good' hJ) (by nlinarith [le_max_right D 4])
    | some a =>
      refine Series.good (he a) (ho a) (fun _ => ⟨zero_le_one, le_rfl⟩) fun t ht => ?_
      simp only [one_mul]
      exact (hD a J hJ t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · intro a J _ t
    cases a with
    | none => exact hatSum_memLp J _
    | some a => exact Series.column (he a) _ _ t

inductive Basis
  | cosines | legendres
  deriving Fintype

def bases : Basis → ℕ → ℝ → ℝ
  | .cosines => cosine
  | .legendres => legendre

/-- **Splines, cosines and Legendre polynomials.** One cross-validation chooses the family and the
order, and the histogram closest to the chosen estimate has the risk of the oracle for every density
in H¹[0,1]. -/
theorem legendre_sharp (b : ℕ) :
    ∃ s B, SharpPooledRule (dyadicPool (seriesPool bases) b) (poolGrid b) s B := by
  refine any_series_sharp bases ?_ ?_ (D := 4) ?_ b
  · intro a k
    cases a
    exacts [cosine_cont k, legendre_cont k]
  · intro a
    cases a
    exacts [cosine_ortho, legendre_ortho]
  · intro a J hJ t ht
    have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
    cases a with
    | cosines =>
      have h : ∑ k ∈ Finset.range (J+1), cosine k t ^ 2 ≤ ((J:ℝ)+1) * 2 := by
        refine (Finset.sum_le_sum fun k _ => cosine_sq_le k t).trans_eq ?_
        simp
      change ∑ k ∈ Finset.range (J+1), cosine k t ^ 2 ≤ _
      nlinarith
    | legendres =>
      have h := legendre_sum J (Ioc_subset_Icc_self ht)
      change ∑ k ∈ Finset.range (J+1), legendre k t ^ 2 ≤ _
      nlinarith

/-- The five families of `five`, and the Legendre series as `none`. -/
def six : Option Family → ℕ → ℝ → ℝ → ℝ
  | none => fun J => seriesKernel legendre (fun _ => 1) J
  | some a => five a

/-- **Any pool of the six families that contains the splines,** on any grid with G/n^(1/3) → ∞. -/
theorem six_sharp {β : Type} [Fintype β] (g : β → Option Family) {i : β}
    (hi : g i = some .spline) (b : ℕ) {G : ℕ → ℕ} (h0 : ∀ n, 0 < G n)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop atTop) :
    ∃ s B, SharpPooledRule (dyadicPool (fun j => six (g j)) b) G s B := by
  have hc : (4:ℝ) ≤ 4 + 72 / Real.pi := le_add_of_nonneg_right (by positivity)
  refine MenuOK.sharp (dyadic_ok b (D := 4 + 72 / Real.pi) (by positivity) ?_ ?_)
    (fun n j => ⟨(i,⟨j, by omega⟩), ?_⟩) h0 hG
  · intro j J hJ
    have hj : (1:ℝ) ≤ J := by exact_mod_cast hJ
    change GoodKernel 1 _ (six (g j) J)
    cases g j with
    | some a => exact five_good a J hJ
    | none =>
      refine Series.good legendre_cont legendre_ortho (fun _ => ⟨zero_le_one, le_rfl⟩) fun t ht => ?_
      simp only [one_mul]
      have h := legendre_sum J (Ioc_subset_Icc_self ht)
      nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg (J:ℝ))]
  · intro j J _ t
    cases g j with
    | some a => exact five_cols a J t
    | none => exact Series.column legendre_cont _ _ t
  · change six (g i) (2^(j:ℕ)) = hatKernel (2^(j:ℕ))
    rw [hi]; rfl

end OracleCount.SharpRisk
