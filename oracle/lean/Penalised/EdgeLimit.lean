module
public import Penalised.EdgeAssemble
public import Penalised.EdgeBound
public import Penalised.ExpectedTransfer
import Mathlib.Tactic

/-! Sharp MISE for the global least-squares estimator, including arbitrary density zeros. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.Penalised
variable {c p δ : ℝ} {f : ℝ → ℝ} {w : ℕ → ℝ}

def edgeTarget (f : ℝ → ℝ) (c p x : ℝ) :=
  f x * Local.lossConstant (localSlope f c x) p / c

theorem edge_target_eq (f : ℝ → ℝ) (c p : ℝ) {a b : ℝ} (hab : a≤b) :
    (∫ x in a..b, edgeTarget f c p x) = Local.patchLoss f a b c p/c := by
  rw [intervalIntegral.integral_of_le hab]
  unfold edgeTarget Local.patchLoss
  rw [integral_div]

theorem edge_mean_limit (hf : H1Density f) (hc : 0<c) (hp : 0≤p) (hd : 0<δ)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    Tendsto (edgeMean f w p δ 0 1) atTop (𝓝 (miseConstant f c p)) := by
  obtain ⟨A,hA,hbound⟩ := edge_bound hf hc hp hd hw
  let T := edgeTarget f c p
  let g := (Ioc (0:ℝ) 1).indicator (deriv f)
  let G := fun x => 64*c^2*(g x)^2 + A*f x + T x
  have hti : IntervalIntegrable T volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((profileLoss_int hf c hp).div_const c)
  have hfi : IntervalIntegrable f volume 0 1 := hf.ac.continuousOn.intervalIntegrable
  have hgi : IntervalIntegrable G volume 0 1 :=
    (((hf.dens.sq 0 1).const_mul _).add (hfi.const_mul _)).add hti
  have htz (x) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ T x :=
    div_nonneg (mul_nonneg (hf.nonneg x hx) (Local.lossConstant_bounds _ hp).1) hc.le
  have hz (x) (hx : x ∈ Ioo (0:ℝ) 1) (h : f x = 0) : G x = 0 := by
    have hmin : IsLocalMin f x := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
      exact h.trans_le (hf.nonneg t (Ioo_subset_Icc_self ht))
    simp [G,g,T,edgeTarget,h,indicator_of_mem (Ioo_subset_Ioc_self hx),hmin.deriv_eq_zero]
  have hg (x) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ G x :=
    add_nonneg (add_nonneg (by positivity) (mul_nonneg hA (hf.nonneg x hx))) (htz x hx)
  let E := fun a b n => edgeMean f w p δ a b n - ∫ x in a..b, T x
  have ht : (∫ x in (0:ℝ)..1, T x) = miseConstant f c p := edge_target_eq f c p zero_le_one
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h : Tendsto (E 0 1) atTop (𝓝 0) := by
    refine edge_assemble hf hgi hz hg E ?_ ?_ ?_
    · intro a b d ha hab hbd hd'
      filter_upwards [edge_add hf ha hab hbd hd' hc hp hd hw] with n hn
      have i₁ : IntervalIntegrable T volume a b := hti.mono_set (by
        rw [uIcc_of_le hab.le,uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha (hbd.le.trans hd'))
      have i₂ : IntervalIntegrable T volume b d := hti.mono_set (by
        rw [uIcc_of_le hbd.le,uIcc_of_le zero_le_one]; exact Icc_subset_Icc (ha.trans hab.le) hd')
      unfold E
      rw [hn,← intervalIntegral.integral_add_adjacent_intervals i₁ i₂]
      ring
    · intro a b ha hab hb hpos
      have hl := Local.patch_mise_limit hf ha hab hb hpos hc hp hd hw
      unfold E edgeMean edgeLoss T
      simp_rw [integral_const_mul,edge_target_eq f c p hab.le]
      simpa using hl.sub_const (Local.patchLoss f a b c p/c)
    · intro a b ha hab hb ε he
      filter_upwards [hbound a b ha hab hb ε he] with n hn
      have sub : uIcc a b ⊆ uIcc (0:ℝ) 1 := by
        rw [uIcc_of_le hab.le,uIcc_of_le zero_le_one]
        exact Icc_subset_Icc ha hb
      have i₁ := (hf.dens.sq a b).const_mul (64*c^2)
      have i₂ := (hfi.mono_set sub).const_mul A
      have heq : (∫ x in a..b, G x) = 64*c^2*edgeEnergy f a b +
          A*(∫ x in a..b, f x) + ∫ x in a..b, T x := by
        unfold G g edgeEnergy
        erw [intervalIntegral.integral_add (i₁.add i₂) (hti.mono_set sub),
          intervalIntegral.integral_add i₁ i₂,intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
      have hz₁ : 0 ≤ ∫ x in a..b, T x := intervalIntegral.integral_nonneg hab.le
        (fun x hx => htz x (Icc_subset_Icc ha hb hx))
      have hz₂ : 0 ≤ edgeMean f w p δ a b n := integral_nonneg fun X =>
        mul_nonneg (by positivity)
          (intervalIntegral.integral_nonneg_of_forall hab.le (fun _ => sq_nonneg _))
      unfold E
      rw [heq,abs_le]
      constructor <;> linarith
  simp_rw [Real.dist_eq,← ht]
  simpa using h.abs

/-- Unconditional sharp risk limit for the sample-only global estimator at critical width. -/
theorem estimator_mise_limit (hf : H1Density f) (hc : 0<c) (hp : 0≤p) (hd : 0<δ)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) * mise f (estimator n (w n) p δ))
      atTop (𝓝 (miseConstant f c p)) := by
  apply (edge_mean_limit hf hc hp hd hw).congr'
  filter_upwards with n
  unfold edgeMean edgeLoss mise histLoss
  rw [integral_const_mul]
  simp_rw [show ∀ X t, (f t - histogram X (estimator n (w n) p δ X) t)^2 =
    (histogram X (estimator n (w n) p δ X) t - f t)^2 by intros; ring]

end OracleCount.Penalised
