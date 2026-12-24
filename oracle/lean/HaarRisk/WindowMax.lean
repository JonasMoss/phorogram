module

public import HaarRisk.Tree
import Mathlib.Tactic

/-! # A finite-window L² maximal inequality

The past is represented by a finite vector of observations. The only
martingale input is orthogonality of each remaining increment to square
integrable functions of a finite past including the current observation.
No path regularity or filtration on a continuum of times is needed. -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.HaarRisk
namespace WindowMax

private def stake (p x : ℝ) : ℝ :=
  if 0 ≤ x then max p |x| - p else p - max p |x|

private theorem stake_meas {Ω : Type*} [MeasurableSpace Ω] {p x : Ω → ℝ}
    (hp : Measurable p) (hx : Measurable x) : Measurable (fun ω => stake (p ω) (x ω)) :=
  Measurable.ite (measurableSet_le measurable_const hx)
    ((hp.max (show Measurable (fun ω => |x ω|) by simpa only [Real.norm_eq_abs] using hx.norm)).sub hp) (hp.sub (hp.max (show Measurable (fun ω => |x ω|) by simpa only [Real.norm_eq_abs] using hx.norm)))

private theorem step (p x z : ℝ) :
    (max p |x|)^2 ≤ p^2 + 2*(max p |x| * |z| - p*|z|) - 2*(stake p x*(z-x)) := by
  unfold stake
  rcases le_total |x| p with h|h
  · rw [max_eq_left h]
    split <;> simp
  rw [max_eq_right h]
  split
  · rename_i hx
    rw [abs_of_nonneg hx] at h ⊢
    nlinarith only [sq_nonneg (x-p),mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (le_abs_self z))]
  · rename_i hx
    rw [abs_of_neg (lt_of_not_ge hx)] at h ⊢
    nlinarith only [sq_nonneg (-x-p),mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (neg_le_abs z))]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem update {p x z : Ω → ℝ} (hp : MemLp p 2 μ) (hx : MemLp x 2 μ)
    (hz : MemLp z 2 μ) (hs : MemLp (fun ω => stake (p ω) (x ω)) 2 μ)
    (he : ∫ ω, stake (p ω) (x ω) * (z ω - x ω) ∂μ = 0)
    (h : (∫ ω, p ω ^ 2 ∂μ) ≤ 2 * ∫ ω, p ω * |z ω| ∂μ) :
    (∫ ω, (max (p ω) |x ω|)^2 ∂μ) ≤ 2 * ∫ ω, max (p ω) |x ω| * |z ω| ∂μ := by
  let q := fun ω => max (p ω) |x ω|
  have hq : MemLp q 2 μ := hp.sup hx.abs
  have ip : Integrable (fun ω => p ω * |z ω|) μ := hp.integrable_mul hz.abs
  have iq : Integrable (fun ω => q ω * |z ω|) μ := hq.integrable_mul hz.abs
  have isub : Integrable (fun ω => q ω * |z ω| - p ω * |z ω|) μ := iq.sub ip
  have ist : Integrable (fun ω => stake (p ω) (x ω) * (z ω - x ω)) μ :=
    hs.integrable_mul (hz.sub hx)
  have ht := integral_mono hq.integrable_sq
    ((hp.integrable_sq.add (isub.const_mul 2)).sub (ist.const_mul 2))
    (fun ω => step (p ω) (x ω) (z ω))
  rw [integral_sub' (hp.integrable_sq.add (isub.const_mul 2)) (ist.const_mul 2),
    integral_add' hp.integrable_sq (isub.const_mul 2),integral_const_mul,integral_const_mul,
    integral_sub iq ip,he] at ht
  change (∫ ω, q ω ^ 2 ∂μ) ≤ 2 * ∫ ω, q ω * |z ω| ∂μ
  linarith only [h,ht]

private theorem finish {p z : Ω → ℝ} (hp : MemLp p 2 μ) (hz : MemLp z 2 μ)
    (h : (∫ ω, p ω ^ 2 ∂μ) ≤ 2 * ∫ ω, p ω * |z ω| ∂μ) :
    (∫ ω, p ω ^ 2 ∂μ) ≤ 4 * ∫ ω, z ω ^ 2 ∂μ := by
  have ip : Integrable (fun ω => p ω * |z ω|) μ := hp.integrable_mul hz.abs
  have ht := integral_mono (ip.const_mul 4)
    (hp.integrable_sq.add (hz.integrable_sq.const_mul 4)) (fun ω => by
      change 4*(p ω * |z ω|) ≤ p ω ^ 2 + 4 * z ω ^ 2
      nlinarith only [sq_nonneg (p ω - 2*|z ω|),sq_abs (z ω)])
  rw [integral_add' hp.integrable_sq (hz.integrable_sq.const_mul 4),
    integral_const_mul,integral_const_mul] at ht
  linarith only [h,ht]

end WindowMax
open WindowMax

set_option maxHeartbeats 750000 in
/-- Doob's L² bound on an arbitrary finite set of observation times. -/
public theorem window_max {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ}
    {l r : ℝ} (hlr : l ≤ r) (hX : ∀ t ∈ Icc l r, Measurable (X t))
    (hi : ∀ t ∈ Icc l r, Integrable (fun ω => (X t ω - X l ω)^2) μ)
    (hort : ∀ t ∈ Icc l r, ∀ S : Finset ℝ, (∀ u ∈ S, u ∈ Icc l t) →
      ∀ φ : (S → ℝ) → ℝ, Measurable φ →
        Integrable (fun ω => φ (fun u => X u.val ω - X l ω)^2) μ →
          ∫ ω, φ (fun u => X u.val ω - X l ω) * (X r ω-X t ω) ∂μ = 0)
    (S : Finset ℝ) (hS : ∀ t ∈ S, t ∈ Icc l r) :
    ∃ M : Ω → ℝ, Measurable M ∧ Integrable (fun ω => M ω ^2) μ ∧
      (∀ ω, ∀ t ∈ S, |X t ω-X l ω| ≤ M ω) ∧
      (∫ ω, M ω^2 ∂μ) ≤ 4 * ∫ ω, (X r ω-X l ω)^2 ∂μ := by
  let Y := fun t ω => X t ω - X l ω
  have my (t) (ht : t ∈ Icc l r) : Measurable (Y t) :=
    (hX t ht).sub (hX l (left_mem_Icc.mpr hlr))
  have iy (t) (ht : t ∈ Icc l r) : MemLp (Y t) 2 μ :=
    (memLp_two_iff_integrable_sq (my t ht).aestronglyMeasurable).mpr (hi t ht)
  have iz := iy r (right_mem_Icc.mpr hlr)
  have aux : ∃ p : Ω → ℝ, Measurable p ∧ MemLp p 2 μ ∧
      (∀ ω, ∀ t ∈ S, |Y t ω| ≤ p ω) ∧
      ((∫ ω, p ω ^ 2 ∂μ) ≤ 2 * ∫ ω, p ω * |Y r ω| ∂μ) ∧
      ∃ F : (S → ℝ) → ℝ, Measurable F ∧ ∀ ω, F (fun u => Y u.val ω) = p ω := by
    induction S using Finset.induction_on_max with
    | empty =>
      exact ⟨fun _ => 0,measurable_const,MemLp.zero,by simp,by simp,
        fun _ => 0,measurable_const,fun _ => rfl⟩
    | insert t S hs ih =>
      have ht := hS t (Finset.mem_insert_self _ _)
      have hx := my t ht
      have ix := iy t ht
      obtain ⟨p,mp,ip,bp,hp,F,mF,hF⟩ := ih fun u hu => hS u (Finset.mem_insert_of_mem hu)
      let q := fun ω => max (p ω) |Y t ω|
      have iq : MemLp q 2 μ := ip.sup ix.abs
      have mq : Measurable q := mp.max (by simpa only [Real.norm_eq_abs] using hx.norm)
      let T := insert t S
      let k : ↥T := ⟨t,Finset.mem_insert_self _ _⟩
      let G := fun x : T → ℝ => F (fun u => x ⟨u.val,Finset.mem_insert_of_mem u.property⟩)
      have mG : Measurable G := mF.comp (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
      have hG (ω) : G (fun u => Y u.val ω) = p ω := hF ω
      refine ⟨q,mq,iq,?_,?_,fun x => max (G x) |x k|,?_,?_⟩
      · intro ω u hu
        rcases Finset.mem_insert.mp hu with rfl|hu
        · exact le_max_right _ _
        · exact (bp ω u hu).trans (le_max_left _ _)
      · have ms := stake_meas mp hx
        have is' : MemLp (fun ω => stake (p ω) (Y t ω)) 2 μ := by
          apply (iq.sub ip).mono ms.aestronglyMeasurable
          filter_upwards with ω
          rw [Pi.sub_apply,Real.norm_eq_abs,Real.norm_eq_abs]
          unfold stake q
          split
          · exact le_rfl
          · exact (abs_sub_comm _ _).le
        refine update ip ix iz is' ?_ hp
        have hpast (u) (hu : u ∈ T) : u ∈ Icc l t := by
          refine ⟨(hS u hu).1,?_⟩
          rcases Finset.mem_insert.mp hu with rfl|hu
          · exact le_rfl
          exact (hs u hu).le
        have h := hort t ht T hpast (fun x => stake (G x) (x k))
          (stake_meas mG (measurable_pi_apply _)) (by
            change Integrable (fun ω => stake (G (fun u => Y u.val ω)) (Y t ω) ^ 2) μ
            simp_rw [hG]
            exact is'.integrable_sq)
        change ∫ ω, stake (G (fun u => Y u.val ω)) (Y t ω) * (X r ω-X t ω) ∂μ = 0 at h
        have e (ω) : Y r ω-Y t ω = X r ω-X t ω := by unfold Y;ring
        simp_rw [hG] at h
        simp_rw [e]
        exact h
      · exact mG.max (by simpa only [Real.norm_eq_abs] using
          (measurable_pi_apply (X:=fun _ : T => ℝ) k).norm)
      · intro ω
        change max (G (fun u => Y u.val ω)) |Y t ω| = q ω
        rw [hG]
  obtain ⟨p,mp,ip,bp,hp,-⟩ := aux
  exact ⟨p,mp,ip.integrable_sq,bp,finish ip iz hp⟩

end OracleCount.HaarRisk
