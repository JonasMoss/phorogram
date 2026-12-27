module
public import Penalised.FastLocateShort
import Mathlib.Tactic

/-! Sample penalty weight versus population powers at the two types of endpoints. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.LocatePenalty
open Real MeasureTheory Set Filter Topology MarkedBase ScanPooled ScanSampleRate LocateCount LocateBudget LocateRaw MarkedPieces LocateLong MarkedMean ShapeHeight
open scoped Classical

variable {n : ℕ} {D : Bins} {f g : ℝ → ℝ} {α b U T w d K J : ℝ} {X : Fin n → ℝ}

def chosen (d : ℝ) (e : ℝ × ℝ) := if e.2-e.1 ≤ d then e.1 else e.2

def proxyWeight (f : ℝ → ℝ) (α d : ℝ) (D : Bins) :=
  RawWeight.total false d (value f α) D + RawWeight.total true d (value f α) D

theorem terminal (P : MarkedCell.Model f g b U T) (ha : 0 ≤ α)
    (hd : FreePartition D) (d : ℝ) :
    |(∑ e ∈ D, value f α (chosen d e)) - proxyWeight f α d D| ≤ U^α := by
  have hv := LocateLong.weight P ha
  unfold proxyWeight RawWeight.total
  rw [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  have he (e) (h : e ∈ D) (h' : e.2 ≠ 1) :
      value f α (chosen d e) - (RawWeight.weight false d (value f α) e +
        RawWeight.weight true d (value f α) e) = 0 := by
    have hr := lt_of_le_of_ne (hd.proper _ h).2.2 h'
    by_cases hs : e.2-e.1 ≤ d
    · simp [RawWeight.weight,chosen,EventRaw.keep,EventRaw.point,hs,not_lt.mpr hs]
    simp [RawWeight.weight,chosen,EventRaw.keep,EventRaw.point,hs,lt_of_not_ge hs,hr]
  refine LocateJunction.single (m := false) (q := 1) hd hv.pos ?_ he
  intro e h
  by_cases hr : e.2 = 1
  · have hu := hv.bound e.2 (RawWeight.point_mem hd h false)
    have hw : ¬ e.2 < 1 := by rw [hr]; exact lt_irrefl _
    by_cases hs : e.2-e.1 ≤ d
    · simpa [RawWeight.weight,chosen,EventRaw.keep,EventRaw.point,hs,hw] using hv.pos
    simpa [RawWeight.weight,chosen,EventRaw.keep,EventRaw.point,hs,hw] using hu
  rw [he e h hr,abs_zero]
  exact hv.pos

theorem lipschitz (hb : 0 < b) (U α : ℝ) :
    ∃ J ≥ (0:ℝ), ∀ x ∈ Icc (b/2) (2*U), ∀ y ∈ Icc (b/2) (2*U),
      |x^α-y^α| ≤ J*|x-y| := by
  have hc : ContDiffOn ℝ 1 (fun t : ℝ => t^α) (Icc (b/2) (2*U)) := by
    intro t ht
    exact (Real.contDiffAt_rpow_const_of_ne ((half_pos hb).trans_le ht.1).ne').contDiffWithinAt
  obtain ⟨J,hj⟩ := hc.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  exact ⟨J,J.coe_nonneg,fun x hx y hy => by simpa only [Real.dist_eq] using hj.dist_le_mul x hx y hy⟩

theorem compare (P : MarkedCell.Model f g b U T) (ha : 0 ≤ α)
    (hd : Valid w D) (hx : Heights f X w b U K) (hj : 0 ≤ J)
    (hl : ∀ x ∈ Icc (b/2) (2*U), ∀ y ∈ Icc (b/2) (2*U), |x^α-y^α| ≤ J*|x-y|)
    (d : ℝ) :
    |penalty α X D - proxyWeight f α d D| ≤ J*ShapeHeight.rate n w K*D.card + (J*T+2*U^α) := by
  have hU := P.pos.trans_le P.ordered
  have he (e : ℝ × ℝ) (h : e ∈ D) :
      |sampleHeight X e.1 e.2 ^ α * (1-sampleMass X e.1 e.2) - value f α (chosen d e)| ≤
        J*ShapeHeight.rate n w K + J*T*(e.2-e.1) + U^α*sampleMass X e.1 e.2 := by
    have hi := hd.1.proper e h
    have ht : chosen d e ∈ Icc e.1 e.2 := by
      unfold chosen
      split
      · exact left_mem_Icc.mpr hi.2.1.le
      exact right_mem_Icc.mpr hi.2.1.le
    have hg := Icc_subset_Icc hi.1 hi.2.2 ht
    have hy := hx _ _ hi.1 hi.2.2 (hd.2 e h)
    let y := sampleHeight X e.1 e.2
    let a := f (chosen d e)
    let m := sampleMass X e.1 e.2
    have hu : a ∈ Icc (b/2) (2*U) :=
      ⟨(half_le_self P.pos.le).trans (P.lower _ hg),(P.upper _ hg).trans (by linarith)⟩
    have hb : |y-a| ≤ ShapeHeight.rate n w K + T*(e.2-e.1) := by
      refine (abs_sub_le _ (Bias.avg f e) _).trans (add_le_add hy.2.1 ?_)
      rw [abs_sub_comm]
      exact MarkedBias.oscillation P.dens.cont P.nn P.lip hi ht
    have hm : m ∈ Icc (0:ℝ) 1 := mass_bounds X _ _
    change |y^α*(1-m)-a^α| ≤ _
    rw [show y^α*(1-m)-a^α = (y^α-a^α)*(1-m)-a^α*m by ring]
    refine (abs_sub ..).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hm.2)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ hm.1)).trans
        ((hl _ hy.2.2 _ hu).trans ((mul_le_mul_of_nonneg_left hb hj).trans_eq (by ring)))
    rw [abs_mul,abs_of_nonneg hm.1]
    exact mul_le_mul_of_nonneg_right ((LocateLong.weight P ha).bound _ hg) hm.1
  have hu := (unit_partition (G := 1) (by decide)).free
  have hm := (refines_unit hd.1).sum_sampleMass hu hd.1 (b := (0,1)) (by simp) X
  rw [children_unit hd.1] at hm
  have hw : ∑ e ∈ D, (e.2-e.1) = 1 := by
    simpa using sum_integral_eq hd.1 (intervalIntegrable_const (c := (1:ℝ)))
  refine (abs_sub_le _ (∑ e ∈ D, value f α (chosen d e)) _).trans
    ((add_le_add (b := J*ShapeHeight.rate n w K*D.card + J*T + U^α) ?_
      (terminal P ha hd.1 d)).trans_eq (by ring))
  unfold penalty
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum he).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
    ← Finset.mul_sum,← Finset.mul_sum,hw,hm,nsmul_eq_mul,mul_one,mul_comm (D.card:ℝ)]
  exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (mass_bounds X 0 1).2)

end OracleCount.Penalised.Extreme.Fast.LocatePenalty
