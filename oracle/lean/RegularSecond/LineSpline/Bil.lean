module

public import RegularSecond.LineSpline.Dom
public import RegularSecond.Spline.Bil

/-! # The bilinear form on the line

The line is cut into unit intervals. Every bin of width 1/m lies in one of them, so the statements on
[0,1] apply, and the sum over the intervals uses Cauchy–Schwarz. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open OracleCount.GeneralPilot (unitVol)
open OracleCount.RegularSecond.Spline (av av_cell mem_tag saw wav wav_abs saw_abs tag_ucell
  mul_bdd_memLp int_mul_bdd_sq_le measurable_saw_mul measurable_wav_mul)
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U : Set ℝ} {f v e w u φ : ℝ → ℝ} {h x : ℝ} {m : ℕ} {i : ℤ}

/-- Cauchy–Schwarz for sums over pieces. -/
theorem sum_cs {ι : Type*} {a V W : ι → ℝ} {A Vs Ws c : ℝ} (hc : 0 ≤ c) (ha : HasSum a A) (hV : HasSum V Vs)
    (hW : HasSum W Ws) (hV0 : ∀ i, 0 ≤ V i) (hW0 : ∀ i, 0 ≤ W i)
    (h : ∀ i, |a i| ≤ c * (√(V i) * √(W i))) : |A| ≤ c * (√Vs * √Ws) := by
  refine le_of_tendsto (Filter.Tendsto.abs ha) (.of_forall fun S => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Real.sum_sqrt_mul_sqrt_le S hV0 hW0).trans ?_) hc
  exact mul_le_mul (sqrt_le_sqrt (sum_le_hasSum S (fun i _ => hV0 i) hV))
    (sqrt_le_sqrt (sum_le_hasSum S (fun i _ => hW0 i) hW)) (sqrt_nonneg _) (sqrt_nonneg _)

/-- The function on the unit interval that starts at i. -/
def sh (i : ℤ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := φ (x + i)

theorem unit_piece (i : ℤ) (φ : ℝ → ℝ) : ∫ x in cell 1 0 i, φ x = ∫ x, sh i φ x ∂unitVol := by
  have h : cell 1 0 i = Ioc ((0:ℝ) + i) (1 + i) := by simp only [cell]; congr 1 <;> ring
  rw [h, unitVol]
  have := (measurePreserving_add_right volume (i:ℝ)).setIntegral_preimage_emb
    (measurableEmbedding_addRight (i:ℝ)) φ (Ioc ((0:ℝ) + i) (1 + i))
  rw [← this]
  congr 2
  ext x; simp

theorem sh_memLp (hu : MemLp u 2 volume) (i : ℤ) : MemLp (sh i u) 2 unitVol :=
  (hu.comp_measurePreserving (measurePreserving_add_right volume (i:ℝ))).restrict _

theorem units (hφ : Integrable φ) : HasSum (fun i => ∫ x, sh i φ x ∂unitVol) (∫ x, φ x) := by
  simpa only [unit_piece] using hasSum_cells (a := 0) one_pos hφ

theorem unit_ae : ∀ᵐ x ∂unitVol, x ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc

theorem sh_cell (hm : 0 < m) {j : ℕ} (i : ℤ) : (x + i ∈ cell (1 / (m:ℝ)) 0 (i * m + j)) ↔ x ∈ ucell m j := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  simp only [cell, mem_ucell, mem_Ioc, zero_add]
  push_cast
  have e1 : ((i:ℝ) * m + j) * (1 / m) = j / m + i := by field_simp; ring
  have e2 : ((i:ℝ) * m + j + 1) * (1 / m) = (j + 1) / m + i := by field_simp; ring
  rw [e1, e2, add_lt_add_iff_right, add_le_add_iff_right]

theorem sh_avg (hm : 0 < m) (i : ℤ) (u : ℝ → ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
    avg u (1 / m) 0 (x + i) = av m (sh i u) x := by
  have hh : (0:ℝ) < 1 / m := by positivity
  set j := meshTag m x with hj
  have hxj := (mem_tag hm hx).2
  have h1 : bin (1 / (m:ℝ)) 0 (x + i) = i * m + j := (bin_eq_iff hh).mpr ((sh_cell hm i).mpr hxj)
  rw [avg, h1, av, rise, mass, div_div_eq_mul_div, div_one, mul_comm]
  congr 1
  have := (measurePreserving_add_right volume (i:ℝ)).setIntegral_preimage_emb
    (measurableEmbedding_addRight (i:ℝ)) u (cell (1 / (m:ℝ)) 0 (i * m + j))
  rw [← this]
  congr 2
  ext y; exact sh_cell hm i

theorem sh_saw (m : ℕ) (i : ℤ) (x : ℝ) : saw (m * (x + i)) = saw (m * x) := by
  have : (m:ℝ) * (x + i) = m * x + ((m * i : ℤ) : ℝ) := by push_cast; ring
  rw [this, saw, saw, Int.fract_add_intCast]

theorem sh_wav (m : ℕ) (i : ℤ) (x : ℝ) : wav (m * (x + i)) = wav (m * x) := by
  rw [wav, wav, sh_saw]

/-- The primitive on the closed unit interval. -/
theorem H1.prim (H : H1 U e w) (hU : IsDom U) (i : ℤ) : ∃ E, Prim E (sh i w) ∧
    ∀ x ∈ Ioc (0:ℝ) 1, E x = sh i e x := by
  have hii : ∀ a b, IntervalIntegrable (sh i w) volume a b := ii_of
    (H.slope.comp_measurePreserving (measurePreserving_add_right volume (i:ℝ)))
  refine ⟨fun x => e (1 + i) + ∫ t in (1:ℝ)..x, sh i w t, fun x _ => ?_, fun x hx => ?_⟩
  · rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)]
  · have h1 : (1:ℝ) + i ∈ cell 1 0 i := by constructor <;> linarith
    have h2 : x + i ∈ cell 1 0 i := by constructor <;> linarith [hx.1, hx.2]
    have h3 := H.incell hU one_pos h1 h2
    simp only [sh]
    rw [intervalIntegral.integral_comp_add_right w]
    linarith

/-- **The bilinear form.** -/
theorem bil (H : H1 U f v) (H' : H1 U e w) (hU : IsDom U) (hm : 0 < m) :
    |(∫ x, dev f (1 / m) x * dev e (1 / m) x) - 1 / m ^ 2 * ∫ x, v x * w x * saw (m * x)| ≤
      2 / m ^ 2 * (√(∫ x, dev v (1 / m) x ^ 2) * √(∫ x, w x ^ 2)) := by
  have hh : (0:ℝ) < 1 / m := by positivity
  have hsw : MemLp (fun x => w x * saw (m * x)) 2 volume :=
    mul_bdd_memLp H'.slope (measurable_saw_mul m) fun x => saw_abs _
  have i1 : Integrable fun x => dev f (1 / m) x * dev e (1 / m) x :=
    (dev_memLp hh H.sq).integrable_mul (dev_memLp hh H'.sq)
  have i2 : Integrable fun x => v x * w x * saw (m * x) := by
    have : Integrable fun x => v x * (w x * saw (m * x)) := H.slope.integrable_mul hsw
    simpa only [mul_assoc] using this
  refine sum_cs (by positivity) ((units i1).sub ((units i2).mul_left _))
    (units (dev_memLp hh H.slope).integrable_sq) (units H'.slope.integrable_sq)
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun _ => integral_nonneg fun _ => sq_nonneg _)
    fun i => ?_
  obtain ⟨E1, p1, q1⟩ := H.prim hU i
  obtain ⟨E2, p2, q2⟩ := H'.prim hU i
  have key := Spline.bil hm p1 (sh_memLp H.slope i) p2 (sh_memLp H'.slope i)
  have hav {E u : ℝ → ℝ} (q : ∀ x ∈ Ioc (0:ℝ) 1, E x = sh i u x) (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
      E x - av m E x = sh i (dev u (1 / m)) x := by
    rw [sh, dev, sh_avg hm i u hx, q x hx, sh]
    congr 1
    simp only [av, rise]
    congr 1
    exact setIntegral_congr_fun (measurableSet_ucell _ _) fun y hy =>
      q y (ucell_subset hm (mem_tag hm hx).1 hy)
  have e1 : ∫ x, (E1 x - av m E1 x) * (E2 x - av m E2 x) ∂unitVol =
      ∫ x, sh i (fun x => dev f (1 / m) x * dev e (1 / m) x) x ∂unitVol := by
    refine integral_congr_ae ?_
    filter_upwards [unit_ae] with x hx
    rw [hav q1 x hx, hav q2 x hx]; rfl
  have e2 : ∫ x, sh i v x * sh i w x * saw (m * x) ∂unitVol =
      ∫ x, sh i (fun x => v x * w x * saw (m * x)) x ∂unitVol := by
    congr 1; ext x; simp only [sh, sh_saw]
  have e3 : ∫ x, (sh i v x - av m (sh i v) x) ^ 2 ∂unitVol =
      ∫ x, sh i (fun x => dev v (1 / m) x ^ 2) x ∂unitVol := by
    refine integral_congr_ae ?_
    filter_upwards [unit_ae] with x hx
    rw [hav (fun _ _ => rfl) x hx]; rfl
  rw [e1, e2, e3] at key
  exact key

end OracleCount.RegularSecond.LineSpline
