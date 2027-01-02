module

public import PseudoRegular.Intensities
import Mathlib.Tactic

/-! Either two regions already improve the regular constant or no number does.
The criterion uses cumulative mass, so no division by local mass is needed. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {f : ℝ → ℝ} {k : ℕ}

def totalEnergy (f : ℝ → ℝ) := cellInt (energy f) (0,1)

def Proportional (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, cellInt (energy f) (0,x) = totalEnergy f * cellInt f (0,x)

theorem fixedC_one_eq (h : H1Density f) : fixedC f 1 = regional (totalEnergy f) 1 := by
  rw [fixedC_one h,regional,Real.one_rpow,mul_one]
  rfl

theorem fixedC_flat (h : H1Density f) (he : Proportional f) (hk : 0 < k) :
    fixedC f k = fixedC f 1 := by
  have := admissible hk
  refine le_antisymm (fixedC_anti h one_pos hk) (le_ciInf fun P => ?_)
  have hb := P.2.1
  have ha : 0 ≤ totalEnergy f := intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have hd (e) (hm : e ∈ P.1) : cellInt (energy f) e = cellInt f e * totalEnergy f := by
    obtain ⟨hl,hw,hr⟩ := hb.proper _ hm
    have add (g : ℝ → ℝ) (hg : IntervalIntegrable g volume 0 1) :
        cellInt g (0,e.1) + cellInt g e = cellInt g (0,e.2) := by
      exact intervalIntegral.integral_add_adjacent_intervals
        (hg.mono_set (by rw [uIcc_of_le hl,uIcc_of_le zero_le_one]
                         exact Icc_subset_Icc_right (hw.le.trans hr))) (int_cell hg hb hm)
    have hd := add (energy f) h.sq
    rw [he _ ⟨hl,hw.le.trans hr⟩,he _ ⟨hl.trans hw.le,hr⟩,← add f (int_density h)] at hd
    linarith
  rw [fixedC_one_eq h]
  have hs : ∑ e ∈ P.1, cellInt f e = 1 := (sum_cells (int_density h) hb).trans h.mass
  calc
    _ = ∑ e ∈ P.1, cellInt f e * regional (totalEnergy f) 1 := by
      rw [← Finset.sum_mul,hs,one_mul]
    _ ≤ regionSum f P.1 := le_of_eq <| Finset.sum_congr rfl fun e hm => by
      rw [hd e hm,← regional_scale ha zero_le_one (cell_nonneg h.nonneg hb hm),mul_one]

theorem charge_rigid {A p u : ℝ} (ha : 0 ≤ A) (hp : 0 ≤ p) (hu : 0 < u)
    (he : charge A p u = regional A p) : A = 6*p*u^3 := by
  rcases hp.eq_or_lt with hp|hp
  · subst p
    simp [charge,regional,Real.zero_rpow,show (2/3:ℝ) ≠ 0 by norm_num,
      div_eq_zero_iff,hu.ne'] at he
    simp [he]
  rcases ha.eq_or_lt with ha|ha
  · subst A
    simp [charge,regional,Real.zero_rpow,hp.ne',hu.ne'] at he
  rw [(charge_eq_iff ha hp hu).mp he,bestRate_cube ha hp]

theorem two_improve (h : H1Density f) (hne : ¬ Proportional f) :
    fixedC f 2 < fixedC f 1 := by
  unfold Proportional at hne
  push Not at hne
  obtain ⟨x,hx,hx'⟩ := hne
  have h0 : 0 < x := hx.1.lt_of_ne (by rintro rfl; simp [cellInt] at hx')
  have h1 : x < 1 := hx.2.lt_of_ne (by rintro rfl; simp [totalEnergy,cellInt,h.mass] at hx')
  let B : Bins := {(0,x),(x,1)}
  have hb : FreePartition B := by
    simpa [B,splitBin] using unit_free.split (Finset.mem_singleton_self _) h0 h1 trivial
  have hc : B.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have hxB : ((0:ℝ),x) ∈ B := by simp [B]
  have hn (e) (he : e ∈ B) := cell_nonneg (g := energy f) (fun _ _ => sq_nonneg _) hb he
  have hs : ∑ e ∈ B, cellInt (energy f) e = totalEnergy f := sum_cells h.sq hb
  have ha : 0 < totalEnergy f := by
    have hle := (Finset.single_le_sum hn hxB).trans_eq hs
    refine lt_of_le_of_ne ((hn _ hxB).trans hle) fun he => hx' ?_
    rw [← he,zero_mul]
    exact le_antisymm (hle.trans_eq he.symm) (hn _ hxB)
  let u := bestRate (totalEnergy f) 1
  have hu : 0 < u := bestRate_pos ha one_pos
  refine lt_of_le_of_lt (fixedC_le h hb hc) ?_
  calc
    regionSum f B < totalCharge f B (fun _ => u) := by
      refine Finset.sum_lt_sum (fun e he =>
        regional_le (hn _ he) (cell_nonneg h.nonneg hb he) hu) ⟨_,hxB,?_⟩
      refine lt_of_le_of_ne (regional_le (hn _ hxB) (cell_nonneg h.nonneg hb hxB) hu) ?_
      intro he
      have hrate : 6*1*u^3 = totalEnergy f := bestRate_cube ha one_pos
      apply hx'
      rw [charge_rigid (hn _ hxB) (cell_nonneg h.nonneg hb hxB) hu he.symm,← hrate]
      ring
    _ = charge (totalEnergy f) 1 u := by
      unfold totalCharge charge
      rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_mul,hs,
        sum_cells (int_density h) hb,h.mass]
    _ = fixedC f 1 := by rw [fixedC_one_eq h]; exact (charge_eq_iff ha one_pos hu).mpr rfl

theorem fixedC_dichotomy (h : H1Density f) :
    fixedC f 2 < fixedC f 1 ∨ ∀ j : ℕ, 0 < j → fixedC f j = fixedC f 1 := by
  by_cases he : Proportional f
  · exact Or.inr fun _ hk => fixedC_flat h he hk
  · exact Or.inl (two_improve h he)

end OracleCount.PseudoRegular
