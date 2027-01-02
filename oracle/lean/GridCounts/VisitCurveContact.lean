module
public import GridCounts.VisitCurveBound
public import GridCounts.VisitQuiet
public import GridCounts.ConeLimit
import Mathlib.Tactic

/-! # Contact with the time-changed process in one block

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). Restrict a
minimizer to the extreme knots of any family in the block. The
interpolant through that segment meets every selected knot in
probability time, with at most one jump of discrepancy between
the two conventions for a cumulative count.
-/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem visitContact_of_count {w : Batch} {v : ℝ → ℝ} {y : ℝ}
    (hinj : Function.Injective w.2) (hpos : ∀ i, 0 < w.2 i)
    (he : √(w.1:ℝ) * v y = (countIn (Ioc 0 y) w:ℝ) - w.1*y) :
    VisitContact w v y := by
  have hc : (countIn (Ioc 0 y) w:ℝ) = ∑ i, if w.2 i ≤ y then (1:ℝ) else 0 := by
    simp [countIn,mem_Ioc,hpos]
  obtain ⟨hl,hu⟩ := before_close hinj y
  rw [VisitContact,he,hc,sub_sub_sub_cancel_right,abs_le]
  constructor <;> linarith only [hl,hu]

variable {n j : ℕ} {a T G β β₀ R A B D E m M W l r : ℝ} {x : ℕ → ℝ}
  {f q : ℝ → ℝ} {z X : Fin n → ℝ} {P : Finset ℝ}

theorem BestPath.visit_contact
    (hx : BestPath (latticeSites a (1/G))
      (histogramFee (observedMass n (draw n z)) q (samplePrice n T G β)) x j)
    (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, m ≤ f t) (hu : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ M)
    (hE : BoundedSlope A B E f) (hD : BoundedSlope A B D q)
    (h₀ : 0 ≤ A) (h₁ : B ≤ 1) (ht : 0 < T) (hg : 0 < G) (hn : T^3 = (n:ℝ))
    (hgrid : 1 ≤ G/T) (hβ : |β| ≤ β₀) (hR : T*(B-A) ≤ R)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, countIn (Ioc 0 (visitClock f t)) (sampleTimes n X) =
      countIn (Ioc 0 t) (draw n z))
    (hinj : Function.Injective (sampleTimes n X).2) (hpos : ∀ i, 0 < (sampleTimes n X).2 i)
    (hP : ∀ y ∈ P, ∃ i ≤ j, x i ∈ Icc A B ∧ visitClock f (x i) = y)
    (hL : l ∈ P) (hU : r ∈ P) (hspan : ∀ y ∈ P, y ∈ Icc l r) (hlt : l < r)
    (hw : |((countIn (Ioc 0 r) (sampleTimes n X):ℝ)-n*r)-
      ((countIn (Ioc 0 l) (sampleTimes n X):ℝ)-n*l)| ≤ W*√(n*(r-l))) :
    ∃ v : ℝ → ℝ, HasEnergyOn v 0 1 ((M*W^2+(2*D^2+2*E^2)*R^3+2*β₀*R)/m) ∧
      ∀ y ∈ P, VisitContact (sampleTimes n X) v y := by
  obtain ⟨p,hp,hp',he⟩ := hP l hL
  obtain ⟨u,hu',hu'',he'⟩ := hP r hU
  have hs := (visitClock_strict hf hm hl).mono (Icc_subset_Icc h₀ h₁)
  have hpu : x p < x u := (hs.lt_iff_lt hp' hu'').mp (by rw [he,he']; exact hlt)
  obtain ⟨b,k,hb₀,hbk,hb,hset⟩ := hx.restrict_set ⟨p,hp,rfl⟩ ⟨u,hu',rfl⟩ hpu
  have hbR : T*(b k-b 0) ≤ R := by
    rw [hb₀,hbk]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub hu''.2 hp'.1) ht.le).trans hR
  obtain ⟨v,hv,hev⟩ := hb.visit_curve (W := W) hf hm hl hu hE hD h₀ h₁
    (hp'.1.trans hb₀.ge) (hbk.le.trans hu''.2) (by rw [hb₀,hbk]; exact hpu)
    ht hg hn hgrid hβ hbR hc (by dsimp only; rw [hb₀,hbk,he,he']; exact hw)
  refine ⟨v,hv 0 1,?_⟩
  intro y hy
  obtain ⟨i,hi,hi',hiy⟩ := hP y hy
  have hmem : x i ∈ b '' Iic k := by
    rw [← hset]
    refine ⟨⟨i,hi,rfl⟩,(hs.le_iff_le hp' hi').mp ?_,(hs.le_iff_le hi' hu'').mp ?_⟩
    · rw [he,hiy]
      exact (hspan y hy).1
    · rw [he',hiy]
      exact (hspan y hy).2
  obtain ⟨t,ht',het⟩ := hmem
  rw [← hiy,← het]
  exact visitContact_of_count hinj hpos (hev t ht')

end OracleCount.GridCone
