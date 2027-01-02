module

public import PseudoRegular.Regional
public import H1Counts.Public
import Mathlib.Tactic

/-! The fixed region constants and the lower bound for every segmentation. -/

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {B : Bins} {k l : ℕ} {f g : ℝ → ℝ}

def energy (f : ℝ → ℝ) (x : ℝ) := deriv f x ^ 2

def cellInt (g : ℝ → ℝ) (e : ℝ × ℝ) : ℝ := ∫ x in e.1..e.2, g x

def regionSum (f : ℝ → ℝ) (B : Bins) : ℝ :=
  ∑ e ∈ B, regional (cellInt (energy f) e) (cellInt f e)

/-- k counts regions, each of which may contain any positive number of equal bins. -/
def fixedC (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ⨅ B : {B : Bins // FreePartition B ∧ B.card ≤ k}, regionSum f B

def limitingC (f : ℝ → ℝ) : ℝ := regularK * ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ)

theorem unit_free : FreePartition {(0,1)} := (unit_partition (G := 1) one_pos).free

theorem admissible (hk : 0 < k) : Nonempty {B : Bins // FreePartition B ∧ B.card ≤ k} :=
  ⟨⟨_,unit_free,by rw [Finset.card_singleton]; exact hk⟩⟩

theorem int_density (h : H1Density f) : IntervalIntegrable f volume 0 1 :=
  h.ac.continuousOn.intervalIntegrable

theorem int_cell (hg : IntervalIntegrable g volume 0 1) (hb : FreePartition B)
    {e} (he : e ∈ B) : IntervalIntegrable g volume e.1 e.2 := by
  obtain ⟨hl,hw,hr⟩ := hb.proper e he
  exact hg.mono_set (by rw [uIcc_of_le hw.le,uIcc_of_le zero_le_one]; exact Icc_subset_Icc hl hr)

theorem cell_nonneg (hg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ g x) (hb : FreePartition B)
    {e} (he : e ∈ B) : 0 ≤ cellInt g e := by
  obtain ⟨hl,hw,hr⟩ := hb.proper e he
  exact intervalIntegral.integral_nonneg hw.le fun x hx => hg x (Icc_subset_Icc hl hr hx)

theorem sum_cells (hg : IntervalIntegrable g volume 0 1) (hb : FreePartition B) :
    ∑ e ∈ B, cellInt g e = ∫ x in (0:ℝ)..1, g x := by
  have hi (e) (he : e ∈ B) : IntegrableOn g (Ico e.1 e.2) := by
    rw [integrableOn_congr_set_ae Ico_ae_eq_Ioc]
    exact (int_cell hg hb he).1
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc,
    ← hb.union_eq, integral_biUnion_finset B (fun _ _ => measurableSet_Ico) hb.disjoint hi]
  exact Finset.sum_congr rfl fun e he => by
    rw [cellInt, intervalIntegral.integral_of_le (hb.proper _ he).2.1.le,
      integral_Ico_eq_integral_Ioc]

theorem sum_nonneg (h : H1Density f) (hb : FreePartition B) : 0 ≤ regionSum f B :=
  Finset.sum_nonneg fun _ he => regional_nonneg (cell_nonneg (fun _ _ => sq_nonneg _) hb he)
    (cell_nonneg h.nonneg hb he)

theorem fixedC_le (h : H1Density f) (hb : FreePartition B) (hk : B.card ≤ k) :
    fixedC f k ≤ regionSum f B :=
  ciInf_le (f := fun P : {P : Bins // FreePartition P ∧ P.card ≤ k} => regionSum f P.1)
    ⟨0,forall_mem_range.mpr fun P => sum_nonneg h P.2.1⟩ ⟨B,hb,hk⟩

theorem fixedC_anti (h : H1Density f) (hk : 0 < k) (hkl : k ≤ l) :
    fixedC f l ≤ fixedC f k := by
  have := admissible hk
  exact le_ciInf fun P => fixedC_le h P.2.1 (P.2.2.trans hkl)

theorem unit_of_card_one (hb : FreePartition B) (hc : B.card ≤ 1) : B = {(0,1)} := by
  obtain ⟨e,he,hl,_⟩ := hb.covers 0 ⟨le_rfl,one_pos⟩
  have hs : B = {e} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨he,fun a ha => Finset.card_le_one.mp hc a ha e he⟩
  have hr := (hb.proper e he).2.2
  have eq : e.2 = 1 := by
    by_contra hn
    obtain ⟨d,hd,_,ht⟩ := hb.covers e.2 ⟨(hb.proper _ he).1.trans
      (hb.proper _ he).2.1.le,lt_of_le_of_ne hr hn⟩
    exact ht.ne (congrArg Prod.snd (Finset.card_le_one.mp hc e he d hd))
  exact hs.trans (congrArg _ (Prod.ext (le_antisymm hl (hb.proper _ he).1) eq : e = (0,1)))

theorem fixedC_one (h : H1Density f) :
    fixedC f 1 = regularK * (∫ x in (0:ℝ)..1, deriv f x ^ 2)^(1/3:ℝ) := by
  have := admissible (k := 1) one_pos
  have he : regionSum f {(0,1)} = regularK * (∫ x in (0:ℝ)..1, deriv f x ^ 2)^(1/3:ℝ) := by
    simp [regionSum,regional,cellInt,energy,h.mass]
  rw [← he]
  refine le_antisymm (fixedC_le h unit_free (Finset.card_singleton _).le) (le_ciInf fun P => ?_)
  rw [unit_of_card_one P.2.1 P.2.2]

def localCost (f : ℝ → ℝ) (x : ℝ) := regional (energy f x) (f x)

theorem int_localCost (h : H1Density f) : IntervalIntegrable (localCost f) volume 0 1 := by
  have ha : IntervalIntegrable (energy f) volume 0 1 := h.sq
  have hp := int_density h
  refine ((ha.div_const (12*1^2)).add (hp.mul_const 1)).mono_fun ?_ ?_
  · exact regional_cont.comp_aestronglyMeasurable
      ((intervalIntegrable_iff.mp ha).aestronglyMeasurable.prodMk
      (intervalIntegrable_iff.mp hp).aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [uIoc_of_le zero_le_one] at hx
    have hp' := h.nonneg x (Ioc_subset_Icc_self hx)
    have ha' : 0 ≤ energy f x := sq_nonneg _
    rw [localCost, Real.norm_of_nonneg (regional_nonneg ha' hp')]
    exact (regional_le ha' hp' one_pos).trans (le_abs_self _)

theorem localCost_eq (h : H1Density f) : (∫ x in (0:ℝ)..1, localCost f x) = limitingC f := by
  rw [limitingC, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx => regional_at _ (h.nonneg x ?_)
  rwa [uIcc_of_le zero_le_one] at hx

theorem cell_lower (h : H1Density f) (hb : FreePartition B) {e} (he : e ∈ B) :
    cellInt (localCost f) e ≤ regional (cellInt (energy f) e) (cellInt f e) := by
  obtain ⟨hl,hw,hr⟩ := hb.proper e he
  refine (regional_glb (A := cellInt (energy f) e) (cell_nonneg (fun _ _ => sq_nonneg _) hb he)
    (cell_nonneg h.nonneg hb he)).2 ?_
  rintro _ ⟨u,hu,rfl⟩
  have ha : IntervalIntegrable (energy f) volume e.1 e.2 := int_cell h.sq hb he
  have hp := int_cell (int_density h) hb he
  unfold charge cellInt
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_add (ha.div_const _) (hp.mul_const _)]
  exact intervalIntegral.integral_mono_on hw.le (int_cell (int_localCost h) hb he)
    ((ha.div_const _).add (hp.mul_const _)) fun x hx =>
      regional_le (sq_nonneg _) (h.nonneg x (Icc_subset_Icc hl hr hx)) hu

theorem limitingC_le (h : H1Density f) (hk : 0 < k) : limitingC f ≤ fixedC f k := by
  have := admissible hk
  refine le_ciInf fun P => ?_
  rw [← localCost_eq h, ← sum_cells (int_localCost h) P.2.1]
  exact Finset.sum_le_sum fun _ he => cell_lower h P.2.1 he

end OracleCount.PseudoRegular
