module
public import GeneralPilot.Regular
import Mathlib.Tactic

/-! Averages over the half-open cells of a grid. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.CountFits
open GeneralPilot

variable {G i J : ℕ} {u v f g : ℝ → ℝ} {x t : ℝ}

/-- The cell [i/G,(i+1)/G) of x, or G outside [0,1). -/
def tag (G : ℕ) (x : ℝ) : ℕ := if x ∈ Ico (0:ℝ) 1 then ⌊(G:ℝ)*x⌋₊ else G

/-- The mean of u over cell i. -/
def cellMean (G : ℕ) (u : ℝ → ℝ) (i : ℕ) : ℝ :=
  if i < G then G*∫ x in ((i:ℝ)/G)..(((i:ℝ)+1)/G), u x else 0

/-- The step function of the cell means. It vanishes outside [0,1). -/
def avg (G : ℕ) (u : ℝ → ℝ) (x : ℝ) : ℝ := cellMean G u (tag G x)

theorem tag_iff (hG : 0 < G) (hi : i < G) : tag G x = i ↔ x ∈ Ico ((i:ℝ)/G) (((i:ℝ)+1)/G) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  rw [mem_Ico,div_le_iff₀ hG',lt_div_iff₀ hG',mul_comm x]
  unfold tag
  split_ifs with h
  · exact Nat.floor_eq_iff (mul_nonneg hG'.le h.1)
  · refine ⟨fun h' => absurd h' hi.ne',fun h' => absurd ⟨?_,?_⟩ h⟩
    · have : (0:ℝ) ≤ G*x := (Nat.cast_nonneg i).trans h'.1
      exact nonneg_of_mul_nonneg_right this hG'
    · have h1 : ((i:ℝ)+1) ≤ G := by exact_mod_cast hi
      by_contra h2
      have := mul_le_mul_of_nonneg_left (not_lt.mp h2) hG'.le
      linarith [h'.2]

theorem tag_le (G : ℕ) (x : ℝ) : tag G x ≤ G := by
  unfold tag
  split_ifs with h
  · exact Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg G) h.2.le)
  · exact le_rfl

theorem tag_measurable (G : ℕ) : Measurable (tag G) :=
  Measurable.ite measurableSet_Ico (Nat.measurable_floor.comp (measurable_id.const_mul _)) measurable_const

theorem tag_ae (hG : 0 < G) : ∀ᵐ x ∂unitVol, tag G x = meshTag G x := by
  have hc : (range fun i : ℕ => ((i:ℝ)+1)/G).Countable := countable_range _
  filter_upwards [unit_ae,(hc.ae_notMem (volume : Measure ℝ)).filter_mono (ae_mono Measure.restrict_le_self)]
    with x hx hn
  obtain ⟨h1,h2,h3⟩ := meshTag_spec hG hx
  exact (tag_iff hG h1).mpr ⟨h2.le,h3.lt_of_ne fun h => hn ⟨_,h.symm⟩⟩

theorem avg_ae (hG : 0 < G) (u : ℝ → ℝ) : avg G u =ᵐ[unitVol] kerOp (regular G) u := by
  filter_upwards [unit_ae,tag_ae hG] with x hx h
  obtain ⟨h1,-⟩ := meshTag_spec hG hx
  rw [regular_eq hG h1 rfl u,avg,h,cellMean,ite_eq_left h1]

theorem avg_memLp (G : ℕ) (u : ℝ → ℝ) : MemLp (avg G u) 2 unitVol := by
  have hm := (measurable_of_countable (cellMean G u)).comp (tag_measurable G)
  refine MemLp.of_bound hm.aestronglyMeasurable (∑ i ∈ Finset.range (G+1),‖cellMean G u i‖)
    (Filter.Eventually.of_forall fun x => ?_)
  exact Finset.single_le_sum (f := fun i => ‖cellMean G u i‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (tag_le G x)))

theorem avg_contract (hG : 0 < G) (hu : MemLp u 2 unitVol) :
    (∫ x in (0:ℝ)..1, avg G u x^2) ≤ ∫ x in (0:ℝ)..1, u x^2 := by
  refine le_trans (le_of_eq ?_) (regular_contract hG hu)
  rw [unitVol_int,unitVol_int]
  exact integral_congr_ae ((avg_ae hG u).mono fun x h => by simp only [h])

theorem cellMean_finset (s : Finset ℕ) (c : ℕ → ℝ) (b : ℕ → ℝ → ℝ)
    (hb : ∀ k, IntervalIntegrable (b k) volume 0 1) (i : ℕ) :
    cellMean G (fun x => ∑ k ∈ s, c k*b k x) i = ∑ k ∈ s, c k*cellMean G (b k) i := by
  unfold cellMean
  split_ifs with h
  · rw [intervalIntegral.integral_finsetSum fun k _ => (cell_integrable (hb k) h).const_mul (c k),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul]; ring
  · simp

theorem avg_sub (hu : IntervalIntegrable u volume 0 1) (hv : IntervalIntegrable v volume 0 1) :
    avg G (fun x => u x-v x) x = avg G u x-avg G v x := by
  unfold avg cellMean
  split_ifs with h
  · rw [intervalIntegral.integral_sub (cell_integrable hu h) (cell_integrable hv h)]; ring
  · simp

theorem avg_cell (hG : 0 < G) (hi : i < G) (hv : MemLp v 2 unitVol) :
    ∫ x in ((i:ℝ)/G)..(((i:ℝ)+1)/G), avg G u x*v x =
      cellMean G u i*∫ x in ((i:ℝ)/G)..(((i:ℝ)+1)/G), v x := by
  rw [← intervalIntegral.integral_const_mul]
  refine cell_congr fun x hx => ?_
  rw [avg,(tag_iff hG hi).mpr ⟨hx.1.le,hx.2⟩]

/-- Averaging is symmetric. -/
theorem avg_symm (hG : 0 < G) (hu : MemLp u 2 unitVol) (hv : MemLp v 2 unitVol) :
    (∫ x in (0:ℝ)..1, avg G u x*v x) = ∫ x in (0:ℝ)..1, u x*avg G v x := by
  have i1 : IntervalIntegrable (fun x => avg G u x*v x) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ((avg_memLp G u).integrable_mul hv)
  have i2 : IntervalIntegrable (fun x => u x*avg G v x) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (hu.integrable_mul (avg_memLp G v))
  rw [← sum_cells hG i1,← sum_cells hG i2]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  simp only [mul_comm (u _)]
  rw [avg_cell hG hi hv,avg_cell hG hi hu]
  unfold cellMean
  rw [ite_eq_left hi,ite_eq_left hi]; ring

/-- The means over cells of length 1/G miss a function in H¹ by O(1/G). -/
theorem avg_error (hD : Dens f g) (hG : 0 < G) :
    sqDist (avg G f) f ≤ (∫ x in (0:ℝ)..1, g x^2)/(G:ℝ)^2 := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hf := cont_memLp hD.cont
  have i1 : IntervalIntegrable (fun x => (avg G f x-f x)^2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ((avg_memLp G f).sub hf).integrable_sq
  have i2 : IntervalIntegrable (fun x => g x^2/(G:ℝ)^2) volume 0 1 := (hD.sq 0 1).div_const _
  rw [sqDist,← intervalIntegral.integral_div,← sum_cells hG i1]
  refine sum_cells_le hG i2 fun i hi => ?_
  have hlt : (i:ℝ)/G < ((i:ℝ)+1)/G := by gcongr; linarith
  have hlen : ((i:ℝ)+1)/G-(i:ℝ)/G = 1/G := by ring
  set l := (i:ℝ)/G
  set r := ((i:ℝ)+1)/G
  set E := ∫ x in l..r, g x^2
  have osc (y z : ℝ) (hy : l ≤ y) (hyz : y ≤ z) (hz : z ≤ r) : (f z-f y)^2 ≤ 1/G*E := by
    rcases hyz.eq_or_lt with rfl|h
    · have : 0 ≤ E := intervalIntegral.integral_nonneg hlt.le fun _ _ => sq_nonneg _
      rw [sub_self,zero_pow two_ne_zero]; exact mul_nonneg (by positivity) this
    · rw [hD.ftc]
      refine (integral_cauchy h (hD.int _ _) (hD.sq _ _)).trans (mul_le_mul (by linarith) ?_
        (intervalIntegral.integral_nonneg hyz fun _ _ => sq_nonneg _) (by positivity))
      exact intervalIntegral.integral_mono_interval hy hyz hz (ae_of_all _ fun _ => sq_nonneg _) (hD.sq _ _)
  have osc' (y z : ℝ) (hy : y ∈ Icc l r) (hz : z ∈ Icc l r) : (f z-f y)^2 ≤ 1/G*E := by
    rcases le_total y z with h|h
    · exact osc y z hy.1 h hz.2
    · rw [show (f z-f y)^2 = (f y-f z)^2 by ring]; exact osc z y hz.1 h hy.2
  have key : ∀ x ∈ Ioo l r, (avg G f x-f x)^2 ≤ 1/G*E := by
    intro x hx
    have hx' := Ioo_subset_Icc_self hx
    have e : avg G f x-f x = G*∫ z in l..r, (f z-f x) := by
      rw [avg,(tag_iff hG hi).mpr ⟨hx.1.le,hx.2⟩,cellMean,ite_eq_left hi,
        intervalIntegral.integral_sub (hD.cont.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const,smul_eq_mul,hlen]
      change _ = (G:ℝ)*((∫ z in l..r, f z)-1/G*f x)
      field_simp
      rfl
    have h1 := integral_cauchy hlt ((hD.cont.sub continuous_const).intervalIntegrable (μ := volume) l r)
      (((hD.cont.sub continuous_const).pow 2).intervalIntegrable l r) (g := fun z => f z-f x)
    have h2 : ∫ z in l..r, (f z-f x)^2 ≤ 1/G*(1/G*E) := by
      refine (intervalIntegral.integral_mono_on hlt.le
        (((hD.cont.sub continuous_const).pow 2).intervalIntegrable l r) intervalIntegrable_const
        fun z hz => osc' x z hx' hz).trans_eq ?_
      rw [intervalIntegral.integral_const,smul_eq_mul,hlen]
    rw [hlen] at h1
    rw [e,mul_pow]
    calc
      (G:ℝ)^2*(∫ z in l..r, (f z-f x))^2 ≤ (G:ℝ)^2*(1/G*(1/G*(1/G*E))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity)
      _ = 1/G*E := by field_simp
  have h3 : ∫ x in l..r, (avg G f x-f x)^2 ≤ ∫ _x in l..r, 1/G*E :=
    intervalIntegral.integral_mono_on_of_le_Ioo hlt.le (cell_integrable i1 hi) intervalIntegrable_const key
  refine h3.trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,hlen,intervalIntegral.integral_div]
  field_simp
  rfl

end OracleCount.CountFits
