module
public import Penalised.FastStationaryCost
public import Penalised.FastSlopeSumFlats
import Mathlib.Tactic

/-! Adaptive count bound on every interval with a local Lipschitz estimate. See oracle/notes/critical-optimum.md, Positive stationary points. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.StationaryWindow
open Real Set MeasureTheory Filter Topology ShapeReplace ScanSampleRate ScanPower ShapePairRate SlopeSumEnvelope SlopeSumRefine SlopeSumWide ShapeSeparation ShapeSplit SlopeSumContrast SlopeSumCubic MarkedBase MarkedBias PressureValue SlopeSumUnion SlopeSumLoss StationaryGeometry ShapePacking ShapeSparse ShapeResidual StationaryCost
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C : Bins} {e : ℝ × ℝ}
    {a b w h L U l α K M T R γ s D c v m : ℝ}
    {N : ℕ → ℕ} {V W A : ℕ → ℝ}

variable {d : ℝ × ℝ} {z : ℝ}

def meets (B : Bins) (d : ℝ × ℝ) :=
  B.filter fun e => ∃ x ∈ Ico e.1 e.2, x ∈ Ico d.1 d.2

/-- Choose a tile length a*h. The cost of the density drift is quadratic
in its oscillation and linear in a. -/
structure Window (f : ℝ → ℝ) (d : ℝ × ℝ) (T L a s : ℝ) : Prop where
  inside : Bias.Inside d
  scale : a ∈ Icc (1:ℝ) (L^3)
  nn : 0 ≤ s
  localLip : ∀ x ∈ Icc d.1 d.2, ∀ y ∈ Icc d.1 d.2, |f x-f y| ≤ s*|x-y|
  small : s^2*a^3 ≤ T^2

theorem ready (hl : 0 < l) (hr : ShapeResidual.Ready n w K α l T h L) (hm : M ∈ Icc (0:ℝ) T) :
    ShapeResidual.Ready n w K α l M h L := by
  have hh := hr.pos.le
  have hL : 0 ≤ L := by linarith [hr.level]
  have hu : ShapeResidual.relative n w K l M h ≤ ShapeResidual.relative n w K l T h :=
    div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm.2 hh))
      (half_pos hl).le
  refine ⟨hr.size,hr.level,hr.pos,hr.cube,?_,?_,hu.trans hr.radius,?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm.2 hh)
      (by positivity)) hr.shift
  · refine le_trans ?_ hr.tiny
    unfold ShapeResidual.drift
    have := hm.1
    gcongr
    exact hm.2
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hL)
    (add_nonneg (mul_nonneg (by norm_num) (mod_nonneg _))
      (mul_nonneg (by norm_num) (mod_nonneg _)))) hr.error

def factor (l T : ℝ) := ShapeAbsorb.K (ShapeSparse.budget l 1 T)

theorem factor_pos (hl : 0 < l) (T : ℝ) : 0 < factor l T :=
  ShapeAbsorb.K_pos (ShapeSparse.budget_ge hl zero_le_one T)

theorem count (H : Sample f g l U w h L K α v Y B)
    (hr : ShapeResidual.Ready n w K α l T h L) (hT : 0 ≤ T)
    (hu : 1/(l/2)^α ≤ L) (hpack : Packing (densLaw f) w (h*L^3) z Y R)
    (hz : z ∈ Icc (0:ℝ) (101/100*L)) (hv : v ∈ Icc (98/100*L) (2*L))
    (hR : 0 ≤ R) (hd : Window f d T L a s) :
    ((meets B d).card:ℝ) ≤ factor l T*(1+4*(d.2-d.1)/(a*h)+R/L) := by
  obtain ⟨ha,ht,hb⟩ := hd.inside
  have hh := hr.pos
  have hl := zero_lt_one.trans_le H.level
  have hA := zero_lt_one.trans_le hd.scale.1
  have hs := hd.nn
  have hw : 0 < min (a*h/4) (d.2-d.1) := lt_min (by positivity) (sub_pos.mpr ht)
  obtain ⟨I,hI,hsize,hcard⟩ := SlopeSumRefine.patch (e := d) (u := a*h) hw
    (by linarith [min_le_left (a*h/4) (d.2-d.1)]) (min_le_right ..)
  have htiles : Tiles f I Prod.fst Prod.snd h L a (s*a) := by
    refine ⟨?_,fun e he => ha.trans (hI.1.proper e he).1,
      fun e he => (hI.1.proper e he).2.2.trans hb,?_,?_⟩
    · intro e he b hb hne
      refine Set.disjoint_left.mpr fun x hx hy => ?_
      rcases (hI.1.sep e he b hb).resolve_left hne with h'|h'
      · exact hx.2.not_ge (h'.trans hy.1)
      exact hy.2.not_ge (h'.trans hx.1)
    · intro e he
      exact (hsize _ he).trans ((mul_le_mul_of_nonneg_right hd.scale.2 hh.le).trans_eq
        (mul_comm ..))
    intro e he
    obtain ⟨hl,_,hr⟩ := hI.1.proper _ he
    refine Or.inl ⟨hsize e he,?_⟩
    intro x hx y hy
    refine (hd.localLip _ (Icc_subset_Icc hl hr hx) _ (Icc_subset_Icc hl hr hy)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hs
    refine le_trans ?_ (hsize e he)
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
  have hid : meets B d ⊆ meeting B I Prod.fst Prod.snd := by
    intro e he
    obtain ⟨he,x,hx,hxd⟩ := Finset.mem_filter.mp he
    obtain ⟨b,hb,h⟩ := hI.1.covers _ hxd
    exact Finset.mem_filter.mpr ⟨he,b,hb,hx.1.trans h.2.le,h.1.trans hx.2.le⟩
  have hc : ((meets B d).card:ℝ) ≤ (meeting B I Prod.fst Prod.snd).card :=
    by exact_mod_cast Finset.card_le_card hid
  have hq : (s*a)^2*a ≤ T^2 := by convert hd.small using 1;ring
  have hm : s*a ≤ T := by
    have h₂ := (le_mul_of_one_le_right (sq_nonneg (s*a)) hd.scale.1).trans hq
    exact (le_abs_self _).trans ((sq_le_sq.mp h₂).trans_eq (abs_of_nonneg hT))
  have H₁ := ready H.positive hr ⟨mul_nonneg hs hA.le,hm⟩
  have H₀ := ready H.positive hr ⟨le_rfl,hT⟩
  have hcontrol := (ShapeSparse.deterministic H.dens H.slopes H.positive H.power hA.le
    H.width H₁ H₀ hu H.heights hpack hz hv H.fit htiles).2
  have hk : ShapeAbsorb.K (ShapeSparse.budget l a (s*a)) ≤ factor l T := by
    have hx := H.positive
    unfold factor ShapeAbsorb.K ShapeSparse.budget ShapeResidual.drift
    rw [mul_one,div_mul_eq_mul_div,mul_assoc 2]
    gcongr
  have he := hc.trans ((le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hl.le)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))).trans hcontrol)
  exact he.trans (mul_le_mul hk (add_le_add hcard le_rfl)
    (by positivity) (factor_pos H.positive T).le)

end OracleCount.Penalised.Extreme.Fast.StationaryWindow
