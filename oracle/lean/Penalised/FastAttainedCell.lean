module
public import Penalised.FastAttainedModel
import Mathlib.Tactic

/-! A long cell pays at most its projection gap plus a constant times one and its squared standardised count, in sample units. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.AttainedCell
open Real MeasureTheory Set Filter Topology MarkedBase ShapeHeight
open scoped Classical

variable {f g : ℝ → ℝ} {b U T γ : ℝ} {n : ℕ} {X : Fin n → ℝ} {D : Bins}

theorem bound (H : MarkedCell.Model f g b U T) (hg : 0 ≤ γ) :
    ∃ A > (0:ℝ), ∀ {n : ℕ} {X : Fin n → ℝ} {w K : ℝ} {e : ℝ × ℝ},
      2 ≤ n → Bias.Inside e → w ≤ e.2-e.1 → Heights f X w b U K →
      (n:ℝ)*MarkedBase.cell γ f X e ≤ (n:ℝ)*Bias.gap f (Bias.phi γ) e +
        A*(1+score (densLaw f) (Ico e.1 e.2) X ^ 2) := by
  obtain ⟨m,B,hm,h1,hm',hB,hF⟩ := power_range H.dens.cont H.positive H.pos U
  obtain ⟨C,hC,hk⟩ := curvature_cap hm (h1.1.trans h1.2) γ
  have hpos := zero_lt_one.trans_le h1.2
  refine ⟨2*C*B*B+C*B,by positivity,?_⟩
  intro n X w K e hn hi hw hX
  let a := Bias.avg f e
  let y := sampleHeight X e.1 e.2
  let z := score (densLaw f) (Ico e.1 e.2) X ^ 2
  have hz : 0 ≤ z := sq_nonneg _
  obtain ⟨t,ht,he⟩ := Bias.avg_attained H.dens.cont hi
  have ha : Bias.avg f e ∈ Icc m B := he ▸ hF t (Icc_subset_Icc hi.1 hi.2.2 (Ioo_subset_Icc_self ht))
  change a ∈ Icc m B at ha
  have hy := (hX _ _ hi.1 hi.2.2 hw).2.2
  have hy' : y ∈ Icc m B := ⟨hm'.trans hy.1,hy.2.trans hB⟩
  have hs := (le_abs_self _).trans (MarkedBias.smoothing hg hm h1 hC hk hn hi ha hy')
  have hdev := power_quadratic hg hm hk ha hy'
  rw [sub_sq_comm a y] at hdev
  have heq : (n:ℝ)*(e.2-e.1)*(y-a)^2 = z*a :=
    ShapeResidual.score_eq H.dens H.slopes H.pos hn hi.1 hi.2.1 hi.2.2 X
  have hq : (n:ℝ)*(e.2-e.1)*powerDev γ a y ≤ C*B*z := by
    have hw' := sub_pos.mpr hi.2.1
    refine (mul_le_mul_of_nonneg_left hdev (by positivity)).trans ?_
    rw [mul_left_comm,heq]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha.2 hz) hC.le).trans_eq (by ring)
  unfold MarkedBase.cell powerDev
  rw [Bias.decomposition H.dens.cont ((Bias.phi_cont hg).comp H.dens.cont) hi]
  change (n:ℝ)*(_ + (e.2-e.1)*powerDev γ a (mixHeight (mix γ n) y)) ≤
    (n:ℝ)*_ + _*(1+z)
  linarith only [hs,hq,show 0 ≤ 2*C*B*B*z by positivity,show 0 ≤ C*B by positivity]

def squares (f : ℝ → ℝ) (X : Fin n → ℝ) (D : Bins) :=
  ∑ e ∈ D, score (densLaw f) (Ico e.1 e.2) X ^ 2

theorem upper (H : MarkedCell.Model f g b U T) (hg : 0 ≤ γ) :
    ∃ A > (0:ℝ), ∀ {n : ℕ} {X : Fin n → ℝ} {w K d L : ℝ} {D : Bins},
      2 ≤ n → 0 < d → 0 < L → (n:ℝ) = d^3*L → Valid w D → Heights f X w b U K →
      d^2*powerLoss γ (mix γ n) f X (longs D (splitAt d L)) ≤
        Bias.scaledBias f γ d D + A*((D.card:ℝ)/d + squares f X (longs D (splitAt d L))/d)/L := by
  obtain ⟨A,hA,hb⟩ := bound H hg
  refine ⟨A,hA,?_⟩
  intro n X w K d L D hn hd hl hnd hv hx
  let S := longs D (splitAt d L)
  have hsub : S ⊆ D := Finset.filter_subset _ _
  have hgap : total S (Bias.gap f (Bias.phi γ)) ≤ total D (Bias.gap f (Bias.phi γ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ => ?_
    have hi := hv.1.proper e he
    obtain ⟨x,hxx,heq⟩ := Bias.avg_attained H.dens.cont hi
    have hp := H.positive x (Icc_subset_Icc hi.1 hi.2.2 (Ioo_subset_Icc_self hxx))
    rw [← Bias.centered H.dens.cont ((Bias.phi_cont hg).comp H.dens.cont) hi (Bias.psi γ),← heq]
    refine intervalIntegral.integral_nonneg hi.2.1.le fun y hy => ?_
    have hy' := H.positive y (Icc_subset_Icc hi.1 hi.2.2 hy)
    simpa only [zero_mul] using Bias.curvature hg hy' hp (k := 0)
      (fun t ht => rpow_nonneg ((lt_min hy' hp).trans_le ht.1).le _)
  have he : (n:ℝ)*powerLoss γ (mix γ n) f X S ≤
      (n:ℝ)*total S (Bias.gap f (Bias.phi γ)) + A*((S.card:ℝ)+squares f X S) := by
    have hh := Finset.sum_le_sum (s := S) fun e he =>
      hb hn (hv.1.proper e (hsub he)) (hv.2 _ (hsub he)) hx
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
      Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
    exact hh
  have hcard : (S.card:ℝ) ≤ D.card := Nat.cast_le.mpr (Finset.card_le_card hsub)
  have h := he.trans (add_le_add (mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (add_le_add_left hcard _) hA.le))
  rw [hnd] at h
  unfold Bias.scaledBias
  field_simp
  linarith only [h]

end OracleCount.Penalised.Extreme.Fast.AttainedCell
