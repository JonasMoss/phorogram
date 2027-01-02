module
public import GridCounts.VisitCurve
public import GridCounts.ConeSampleCentre
public import GridCounts.ConeDensityGuard
import Mathlib.Tactic

/-! # The cumulative mass clock and centred counts

For oracle/notes/ratio-one-general.md, §3, Lemma 2(i). The same
half-open intervals define the mass clock, the histogram loss and
the vertical values of the curve. The equalities hold for each batch,
before imposing any law on the observations.
-/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

def visitClock (f : ℝ → ℝ) (x : ℝ) := (densLaw f).real (Ioc 0 x)

def visitNoise (n : ℕ) (f : ℝ → ℝ) (w : Batch) (x : ℝ) :=
  observedMass n w x - visitClock f x

variable {f : ℝ → ℝ} {m a b : ℝ}

theorem visitClock_sub (hf : ContinuousOn f (Icc 0 1))
    (hl : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    visitClock f b - visitClock f a = ∫ t in a..b, f t := by
  have hi (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : IntervalIntegrable f volume 0 x :=
    (hf.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
  rw [visitClock,visitClock,densLaw_interval hf hl le_rfl (ha.trans hab) hb,
    densLaw_interval hf hl le_rfl ha (hab.trans hb),
    intervalIntegral.integral_interval_sub_left (hi _ ⟨ha.trans hab,hb⟩) (hi _ ⟨ha,hab.trans hb⟩)]

theorem visitClock_lower (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m)
    (hl : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    m*(b-a) ≤ visitClock f b - visitClock f a := by
  have hp := fun x hx => hm.le.trans (hl x hx)
  rw [visitClock_sub hf hp ha hab hb,← densLaw_interval hf hp ha hab hb,mul_comm]
  exact densLaw_lower hf hm hl ha hab hb

theorem visitClock_upper {M : ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hl : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (hu : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    visitClock f b - visitClock f a ≤ M*(b-a) := by
  rw [visitClock_sub hf hl ha hab hb,← densLaw_interval hf hl ha hab hb,mul_comm]
  exact densLaw_upper hf hl hu ha hab hb

theorem visitClock_strict (hf : ContinuousOn f (Icc 0 1)) (hm : 0 < m)
    (hl : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) : StrictMonoOn (visitClock f) (Icc 0 1) :=
  fun _ ha _ hb hab => sub_pos.mp ((mul_pos hm (sub_pos.mpr hab)).trans_le
    (visitClock_lower hf hm hl ha.1 hab.le hb.2))

theorem visitNoise_centred {S : Set ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hl : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x) (hs : S ⊆ Icc 0 1) (n : ℕ) (w : Batch) :
    CentredOn S (observedMass n w) f (visitNoise n f w) := by
  intro x hx y hy hxy
  rw [visitNoise,visitNoise,sub_sub_sub_comm,
    visitClock_sub hf hl (hs hx).1 hxy.le (hs hy).2]

theorem visitNoise_count {n : ℕ} (hn : 0 < n) (f : ℝ → ℝ) (w : Batch) (x : ℝ) :
    (n:ℝ)*visitNoise n f w x = (countIn (Ioc 0 x) w:ℝ) - n*visitClock f x := by
  rw [visitNoise,mul_sub,observedMass,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

end OracleCount.GridCone
