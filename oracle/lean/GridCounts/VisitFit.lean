module
public import GridCounts.VisitSpan
public import GridCounts.VisitCurveContact
public import GridCounts.VisitTransportAE
public import GridCounts.VisitOscPair
public import GridCounts.VisitOscProduct
import Mathlib.Tactic

/-! # Simultaneous visits of histogram minimizers in probability time

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). On any subset
of contacts use its two extreme knots to compare with a single bin.
Select the depth from the distance between the endpoints. A span
shorter than the final mesh already visits at most two cells.
-/

open MeasureTheory Set Real Filter OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- The density and target bounds are used locally on [A,B]. The
density bounds for the change of time hold throughout the support. -/
structure VisitData (f : ℝ → ℝ) (n : ℕ) (T G A B m M E R : ℝ) : Prop where
  cont : ContinuousOn f (Icc 0 1)
  pos : 0 < m
  lower : ∀ t ∈ Icc (0:ℝ) 1, m ≤ f t
  upper : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ M
  slope : BoundedSlope A B E f
  start : 0 ≤ A
  stop : B ≤ 1
  ordered : A ≤ B
  time : 0 < T
  grid : 0 < G
  cube : T^3 = (n:ℝ)
  fine : 1 ≤ G/T
  size : T*(B-A) ≤ R

def VisitFit (z : Fin n → ℝ) (T G a A B D β₀ : ℝ) (x : ℕ → ℝ) (j : ℕ) : Prop :=
  ∃ q β, BoundedSlope A B D q ∧ |β| ≤ β₀ ∧ BestPath (latticeSites a (1/G))
    (histogramFee (observedMass n (draw n z)) q (samplePrice n T G β)) x j

variable {n d k J : ℕ} {f : ℝ → ℝ} {T G a A B m M E D R β₀ : ℝ}

theorem VisitData.max_ge (h : VisitData f n T G A B m M E R) : m ≤ M :=
  (h.lower 0 ⟨le_rfl,zero_le_one⟩).trans (h.upper _ ⟨le_rfl,zero_le_one⟩)

theorem VisitData.size_nonneg (h : VisitData f n T G A B m M E R) : 0 ≤ R :=
  (mul_nonneg h.time.le (sub_nonneg.mpr h.ordered)).trans h.size

theorem VisitData.fit_block (h : VisitData f n T G A B m M E R)
    {X z : Fin n → ℝ} {U W : ℝ} (hU : 0 ≤ U)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, countIn (Ioc 0 (visitClock f t)) (sampleTimes n X) =
      countIn (Ioc 0 t) (draw n z))
    (hinj : Function.Injective (sampleTimes n X).2) (hpos : ∀ i, 0 < (sampleTimes n X).2 i)
    (hv : VisitSpan (sampleTimes n X) d k J U)
    (ho : ∀ j ≤ J,
      ∀ y ∈ Ioc (left d k) (right d k), ∀ u ∈ Ioc (left d k) (right d k),
      width (d+j)/2 ≤ u-y → u-y ≤ width (d+j) →
      |((countIn (Ioc 0 u) (sampleTimes n X):ℝ)-n*u) -
       ((countIn (Ioc 0 y) (sampleTimes n X):ℝ)-n*y)| ≤
        (6*(41/40:ℝ)^j*W)*√((n:ℝ)*(u-y)))
    {x : ℕ → ℝ} {j : ℕ} (hx : VisitFit z T G a A B D β₀ x j) (P : Finset ℝ)
    (hP : ∀ y ∈ P, ∃ i ≤ j, x i ∈ Icc A B ∧ visitClock f (x i) = y)
    (hp : ∀ y ∈ P, y ∈ Ioc (left d k) (right d k)) :
    ((P.image (cellOf (d+J))).card:ℝ) ≤
      2*visitFactor m M D E R β₀*(1+U*(1+W^2))*√((2:ℝ)^J) := by
  obtain ⟨q,β,hD,hβ,hx⟩ := hx
  have hb := (abs_nonneg β).trans hβ
  have hM := h.pos.le.trans h.max_ge
  have hf := visitFactor_ge (D := D) (E := E) h.pos hM h.size_nonneg hb
  have hsmall : (P.image (cellOf (d+J))).card ≤ 2 →
      ((P.image (cellOf (d+J))).card:ℝ) ≤
        2*visitFactor m M D E R β₀*(1+U*(1+W^2))*√((2:ℝ)^J) := by
    intro hs
    refine (show ((P.image (cellOf (d+J))).card:ℝ) ≤ 2 by exact_mod_cast hs).trans ?_
    have he : 1 ≤ (1+U*(1+W^2)) := le_add_of_nonneg_right (by positivity)
    have hj := one_le_sqrt.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := J))
    calc
      _ = 2 * (1:ℝ) * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr
  rcases P.eq_empty_or_nonempty with rfl|hne
  · exact hsmall (by simp)
  obtain ⟨l,hl,hlo⟩ := Finset.exists_min_image P id hne
  obtain ⟨u,hu,hhi⟩ := Finset.exists_max_image P id hne
  have hspan (y) (hy : y ∈ P) : y ∈ Icc l u := ⟨hlo y hy,hhi y hy⟩
  rcases le_or_gt (u-l) (width (d+J)) with hs|hs
  · exact hsmall (visit_roots_card (fun y hy => (left_nonneg _ _).trans_lt (hp y hy).1)
      (fun y hy t ht => (sub_le_sub (hspan t ht).2 (hspan y hy).1).trans hs))
  have ht := (sub_le_sub (hp u hu).2 (hp l hl).1.le).trans_eq (right_sub_left d k)
  obtain ⟨i,hi,hlo',hhi'⟩ := visit_choose_depth hs ht
  have hlt := sub_pos.mp ((width_pos _).trans hs)
  obtain ⟨v,he,hh⟩ := hx.visit_contact h.cont h.pos h.lower h.upper h.slope hD h.start
    h.stop h.time h.grid h.cube h.fine hβ h.size hc hinj hpos hP hl hu hspan hlt
    (ho i hi l (hp _ hl) u (hp _ hu) hlo' hhi')
  exact (hv i hi P v _ he hp hh (fun y hy t ht =>
    (sub_le_sub (hspan t ht).2 (hspan y hy).1).trans hhi')).trans
    (visit_absorb hi h.pos hM h.size_nonneg hb hU)

end OracleCount.GridCone
