module

public import Count.JointShift
public import Count.Tanaka
public import Count.SignMesh

/-! Count jumps across a curve with strictly positive margins on both sides. -/

open MeasureTheory Real Set OracleCount.Dyadic
noncomputable section
@[expose] public section
namespace OracleCount

/-- The compensated process including a possible jump at t. -/
def postState (ε : ℝ) (s : Finset ℝ) (t : ℝ) : ℝ :=
  ε * (∑ r ∈ s, if r ≤ t then (1:ℝ) else 0) - t / ε

theorem postState_eq (ε : ℝ) (s : Finset ℝ) (t : ℝ) :
    postState ε s t = preState ε s t + if t ∈ s then ε else 0 := by
  have he (r : ℝ) : (if r ≤ t then (1:ℝ) else 0) =
      (if r < t then 1 else 0) + (if t = r then 1 else 0) := by
    rcases lt_trichotomy r t with h|h|h
    · simp [h,h.le,h.ne']
    · simp [h]
    · simp [h.not_ge,h.not_gt,h.ne]
  unfold postState preState
  simp_rw [he, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq]
  split <;> ring

def crossings (ε β : ℝ) (s : Finset ℝ) (u : ℝ → ℝ) : Finset ℝ :=
  s.filter fun t => preState ε s t - u t < -β*ε ∧ β*ε < postState ε s t - u t

variable {ε θ β B η : ℝ} {s : Finset ℝ} {u v : ℝ → ℝ} {j : ℕ}

/-- Charge the small remainders to the jump part of the tube mass.
Every other nonzero remainder is paid for by a robust crossing. -/
theorem jumpRem_sum_le (he : 0 < ε) (ht : 0 < θ) (ht' : θ ≤ 1/4)
    (hb : β ≤ θ/4) (hs : ∀ t ∈ s, t ∈ Ico (0:ℝ) 1)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, |u t - v t| ≤ θ*ε/4)
    (hq : tubeMass ε s u (2*ε) ≤ B * (2*ε)) :
    (∑ t ∈ s, jumpRem ε (-θ*ε) (preState ε s t - v t)) ≤
      4*B*θ + (crossings ε β s u).card * ε := by
  have hsum := Finset.sum_le_sum (s := s) fun t h =>
    jumpRem_upper (z := preState ε s t) he ht ht' hb (hv t (Ico_subset_Icc_self (hs t h)))
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hc : (s.filter fun t => preState ε s t - u t < -β*ε ∧
      β*ε < preState ε s t + ε - u t) = crossings ε β s u := by
    exact Finset.filter_congr fun t h => by rw [postState_eq, ite_eq_left h]
  rw [hc] at hsum
  refine hsum.trans (add_le_add_left ?_ _)
  unfold tubeMass at hq
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hq
  have h₀ := (le_add_of_nonneg_left measureReal_nonneg).trans hq
  apply le_of_mul_le_mul_right _ he
  linarith only [mul_le_mul_of_nonneg_right h₀ ht.le]

/-- Use a shifted sign test at a grid fine enough relative to θε.
The argument is deterministic and applies to every curve on one event. -/
theorem crossings_lower (he : 0 < ε) (he' : ε ≤ 1/512)
    (ht : 0 < θ) (ht' : θ ≤ 1/4) (hB : 4*B*θ ≤ 1/32)
    (hb : β ≤ θ/4) (hb' : β ≤ 1/32)
    (hη : 0 ≤ η) (hη' : η ≤ 1/512) (hj : width j ≤ θ*ε/4)
    (hs : ∀ t ∈ s, t ∈ Ico (0:ℝ) 1)
    (hpos : 1/8 < max (preState ε s 1) 0 - signIntegral ε s)
    (hu : HasEnergyOn u 0 1 (η^2)) (ha : ∀ t ∈ Icc (0:ℝ) 1, |u t| ≤ η)
    (hq : tubeMass ε s u (2*ε) ≤ B * (2*ε))
    (hd : ∀ v, Rounded u j v →
      |realization ε s (fun t => if -θ*ε < preState ε s t - v t then 1 else 0) -
        signIntegral ε s| < 1/32) :
    β / ε ≤ ((crossings ε β s u).card : ℝ) := by
  have hη₁ : η ≤ 1 := by linarith
  obtain ⟨v,hv,_,hvar⟩ := exists_rounded_energy hη hη₁ hu j
  obtain ⟨n,t,hcut⟩ := exists_cuts hs (hu.mono le_rfl le_rfl (pow_le_one₀ hη hη₁)) hv
  have htv : ∑ i ∈ Finset.range n, |v (t i) - v (t (i+1))| ≤ 2*η := by
    rw [Finset.sum_range]
    exact le_trans (Finset.sum_le_sum fun i _ => (abs_sub_comm _ _).le) (hvar hcut.intervals)
  have hw : θ*ε ≤ ε := mul_le_of_le_one_left he.le (by linarith)
  have hval (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |v x| ≤ η + ε := by
    have h := hv.approx x hx
    rw [abs_sub_comm] at h
    linarith only [abs_sub_abs_le_abs_sub (v x) (u x),h,ha x hx,hj,hw,he]
  have hl := jumpRem_lower (-θ*ε) he hs hcut
  rw [abs_mul, abs_neg, abs_of_pos ht, abs_of_pos he] at hl
  have hr := jumpRem_sum_le he ht ht' hb hs (fun t h => (hv.approx _ h).trans hj) hq
  apply (div_le_iff₀ he).mpr
  linarith only [hl,hr,htv,hval 0 (left_mem_Icc.mpr zero_le_one),
    hval 1 (right_mem_Icc.mpr zero_le_one),hpos, (abs_lt.mp (hd v hv)).2,
    hw,he',hη',hb',hB]

end OracleCount
