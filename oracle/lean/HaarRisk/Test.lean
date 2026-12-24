module
public import HaarRisk.Occupied
public import HaarRisk.Parameters
public import HaarRisk.Condition
public import HaarRisk.Gap
public import HaarRisk.Occupancy
import Mathlib.Tactic

/-! An exponential count test on the cells contained in a positive region. -/
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal Topology
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open GeneralPilot Information SharpRisk

variable {f : ℝ → ℝ} {d u v : ℝ} {n : ℕ}

def cellRate (f : ℝ → ℝ) (n : ℕ) (e : ℝ × ℝ) : ℝ≥0 :=
  n * ((densLaw f) (Ico e.1 e.2)).toNNReal

def obs (X : Fin n → ℝ) (e : ℝ × ℝ) := countIn (Ico e.1 e.2) (draw n X)

theorem obs_mass (X : Fin n → ℝ) (e : ℝ × ℝ) :
    sampleMass X e.1 e.2 = (obs X e : ℝ) / n := by
  rw [sampleMass_card]
  simp [obs,countIn,draw,Finset.sum_boole]
  congr 3

theorem cell_charge (hf : H1Density f) (hd : 0 < d) (hfd : ∀ x ∈ Icc u v, d ≤ f x)
    (hn : 0 < n) (X : Fin n → ℝ) (e : ℝ × ℝ) (h0 : 0 ≤ e.1)
    (hw : e.1 < e.2) (h1 : e.2 ≤ 1) (hu : u ≤ e.1) (hv : e.2 ≤ v) :
    d * occWeight (cellRate f n e) (obs X e) ≤ n * binLossOf f X e.1 e.2 := by
  let p := prim (ext f) e.2 - prim (ext f) e.1
  have eq : (cellRate f n e : ℝ) = n * p := by
    rw [cellRate,NNReal.coe_mul,NNReal.coe_natCast,← hf.law_ext]
    exact congrArg ((n:ℝ) * ·) (densLaw_Ico hf.dens h0 hw.le h1)
  have hp : d*(e.2-e.1) ≤ p := by
    unfold p
    rw [prim_sub hf.dens.cont]
    have h := intervalIntegral.integral_mono_on hw.le (μ := volume)
      (intervalIntegrable_const (c := d)) (hf.dens.cont.intervalIntegrable _ _) (fun x hx => by
        rw [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨h0.trans hx.1,hx.2.trans h1⟩)]
        exact hfd x ⟨hu.trans hx.1,hx.2.trans hv⟩)
    simpa [mul_comm] using h
  have hw' := sub_pos.mpr hw
  have hp' := (mul_pos hd hw').trans_le hp
  have hl : binLossOf f X e.1 e.2 = binLossOf (ext f) X e.1 e.2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hw.le]
    intro x hx
    simp only [ext_eq (show x ∈ Icc (0:ℝ) 1 from ⟨h0.trans hx.1,hx.2.trans h1⟩)]
  rw [hl,binLossOf_bias hf.dens.cont X hw, mul_add,eq]
  apply le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) (SharpRisk.bias_nonneg hw.le))
  rw [massErr,obs_mass]
  change _ ≤ (n:ℝ)*(((obs X e:ℝ)/n-p)^2/(e.2-e.1))
  calc
    _ ≤ p/(e.2-e.1) * occWeight ((n:ℝ)*p) (obs X e) :=
      mul_le_mul_of_nonneg_right ((le_div_iff₀ hw').mpr hp) (occWeight_nonneg (by positivity) _)
    _ = _ := by unfold occWeight; field_simp

def inside (B : Bins) (u v : ℝ) := B.filter fun e => u ≤ e.1 ∧ e.2 ≤ v

def countTest {ι : Type} [Fintype ι] (d : ℝ) (r : ι → ℝ≥0) (k : ι → ℕ) :=
  exp (occTime d * ((Finset.univ.filter (fun i => 0 < k i)).card : ℝ)
       - d * ∑ i, occWeight (r i) (k i))

theorem test_bound {ι : Type} [Fintype ι] (hd : 0 < d) (r : ι → ℝ≥0) (k : ι → ℕ) :
    countTest d r k ≤ exp (occTime d * Fintype.card ι) := by
  unfold countTest
  apply Real.exp_le_exp.mpr
  apply le_trans (sub_le_self _ (mul_nonneg hd.le (Finset.sum_nonneg fun i _ => by
    unfold occWeight; positivity)))
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_univ _) (occTime_pos hd).le

def stat (f : ℝ → ℝ) (d u v : ℝ) (B : Bins) (X : Fin n → ℝ) :=
  countTest d (fun e : ↥(inside B u v) => cellRate f n e.val) (fun e => obs X e.val)

theorem stat_int (hf : H1Density f) (hd : 0 < d) (B : Bins) :
    Integrable (stat (n := n) f d u v B) (sampleLaw f n) := by
  have := sampleLaw_prob hf n
  let I := inside B u v
  let K (X : Fin n → ℝ) := fun e : ↥I => obs X e.val
  have hk : Measurable K := Measurable.of_eval fun e =>
    (measurable_countIn measurableSet_Ico).comp (measurable_draw n)
  let F := countTest d (fun e : ↥I => cellRate f n e.val)
  have hF : Measurable F := measurable_of_countable F
  refine Integrable.of_bound (hF.comp hk).aestronglyMeasurable
    (exp (occTime d * Fintype.card ↥I)) (ae_of_all _ fun X => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (show 0 < stat f d u v B X from exp_pos _)]
  exact test_bound hd _ _

theorem stat_mean (hf : H1Density f) (hd : 0 < d) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ B, FreePartition B →
      (∫ X, stat f d u v B X ∂sampleLaw f n) ≤ C * √n := by
  have := hf.prob
  obtain ⟨C,hC,h⟩ := iid_count_transfer (densLaw f)
  refine ⟨C,?_⟩
  intro n hn B hb
  let I := inside B u v
  let S := fun e : ↥I => Ico e.val.1 e.val.2
  have hmem (e : ↥I) : e.val ∈ B := (Finset.mem_filter.mp e.property).1
  have hdj : Pairwise (fun i j => Disjoint (S i) (S j)) :=
    fun i j hij => hb.disjoint (hmem i) (hmem j) (fun eq => hij (Subtype.ext eq))
  let r := fun e : ↥I => cellRate f n e.val
  refine (h n hn (fun _ => measurableSet_Ico) hdj (countTest d r)
    (fun k => (exp_pos _).le) ⟨_,test_bound hd r⟩).trans ?_
  exact mul_le_of_le_one_right (mul_nonneg (zero_le_one.trans hC) (sqrt_nonneg _))
    (poisson_occTest_pi hd r)

theorem sum_charge (hf : H1Density f) (hd : 0 < d) (hfd : ∀ x ∈ Icc u v, d ≤ f x)
    (hn : 0 < n) (X : Fin n → ℝ) {B : Bins} (hb : FreePartition B) :
    d * ∑ e : ↥(inside B u v), occWeight (cellRate f n e.val) (obs X e.val) ≤ n * lossOf f X B := by
  rw [← Finset.sum_subtype (inside B u v) (fun _ => Iff.rfl)
    (fun e => occWeight (cellRate f n e) (obs X e)), lossOf, Finset.mul_sum, Finset.mul_sum]
  trans ∑ e ∈ inside B u v, (n:ℝ)*binLossOf f X e.1 e.2
  · apply Finset.sum_le_sum
    intro e he
    obtain ⟨hem,hu,hv⟩ := Finset.mem_filter.mp he
    obtain ⟨h0,hw,h1⟩ := hb.proper e hem
    exact cell_charge hf hd hfd hn X e h0 hw h1 hu hv
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun e he _ => mul_nonneg (Nat.cast_nonneg _) (OracleCount.binLossOf_nonneg (hb.proper e he).2.1.le))

theorem occ_card (hn : 0 < n) (X : Fin n → ℝ) (B : Bins) :
    (Finset.univ.filter (fun e : ↥(inside B u v) => 0 < obs X e.val)).card =
      occupied X B u v := by
  have eq : B.filter (fun e => u ≤ e.1 ∧ e.2 ≤ v ∧ sampleMass X e.1 e.2 ≠ 0) =
      (inside B u v).filter (fun e => 0 < obs X e) := by
    ext e
    simp only [Finset.mem_filter,inside,obs_mass,ne_eq,div_eq_zero_iff,Nat.cast_eq_zero,
      hn.ne',or_false,← Nat.pos_iff_ne_zero,and_assoc]
  unfold occupied
  rw [eq,Finset.card_filter,Finset.card_filter,← Finset.sum_subtype (inside B u v)
    (fun _ => Iff.rfl) (fun e => if 0 < obs X e then 1 else 0)]

/-- Uniform in the number and placement of cells, including arbitrarily many empty ones. -/
theorem rare_occupied (hf : H1Density f) (hd : 0 < d) (hfd : ∀ x ∈ Icc u v, d ≤ f x)
    {k R a : ℝ} (hk : R+a+1 ≤ occTime d*k) :
    ∀ᶠ n in atTop, ∀ B : Bins, FreePartition B → ∀ S : Set (Fin n → ℝ),
      (∀ X ∈ S, k*widthScale n ≤ occupied X B u v ∧ widthScale n^2 * lossOf f X B ≤ R) →
      (sampleLaw f n).real S ≤ exp (-(a*widthScale n)) := by
  obtain ⟨C,hC⟩ := stat_mean (u := u) (v := v) hf hd
  filter_upwards [sqrt_absorb C,eventually_gt_atTop 0,scale_top.eventually (eventually_gt_atTop 0)]
    with n hc hn hm
  intro B hb S hS
  let m := widthScale n
  let z := exp ((a+1)*m)
  have sub : S ⊆ {X | z ≤ stat f d u v B X} := by
    intro X hx
    obtain ⟨ho,hr⟩ := hS X hx
    change exp _ ≤ countTest _ _ _
    unfold countTest
    apply Real.exp_le_exp.mpr
    rw [occ_card hn X B]
    have hl := sum_charge hf hd hfd hn X hb
    rw [← scale_cube] at hl
    unfold m
    linarith only [mul_le_mul_of_nonneg_right hk hm.le,
      mul_le_mul_of_nonneg_left ho (occTime_pos hd).le,
      mul_le_mul_of_nonneg_left hr hm.le,hl]
  have := sampleLaw_prob hf n
  refine (measureReal_mono sub).trans ?_
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => (exp_pos _).le) (stat_int (u := u) (v := v) hf hd B (n := n)) z
  apply le_of_mul_le_mul_left _ (show 0 < z from exp_pos _)
  refine (h.trans ((hC n hn B hb).trans hc)).trans_eq ?_
  unfold z m
  rw [← Real.exp_add]
  congr 1
  ring
end OracleCount.HaarRisk
