module
public import Penalised.FastCombRedraw
import Mathlib.Tactic

/-! Realize the law of two independent fine draws with identical exterior and coarse observations. The shared normal enters along the negative comb direction. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CombMix
open Real Set MeasureTheory ProbabilityTheory RefreshNormal PressureGaussian CombSpace
open scoped Classical

variable {m : ℕ}
abbrev gaussian (m : ℕ) := joint (Fin m)
abbrev Input (m : ℕ) := ℝ × Vec m × Vec m
abbrev trial (m : ℕ) := normal.prod ((gaussian m).prod (gaussian m))

variable (q : ℕ) (d l r : ℝ) (v : Vec m)

def origin (a : Vec m) := a - CombGaussian.dot a v • v - proj m q d l r a
def draw (a : Vec m) (s : ℝ) (z : Vec m) := proj m q d l r z + origin q d l r v a + s • v
def duo (a : Vec m) (p : Input m) :=
  (draw q d l r v a p.1 p.2.1,draw q d l r v a p.1 p.2.2)
def first (p : Vec m × Input m) := ((duo q d l r v p.1 p.2).1,p.2.2.2)
def link (p : Vec m × Vec m) := (p.1,CombRedraw.replace m q d l r p)

theorem first_law (hv : PressureGaussian.energy v = 1) (hp : proj m q d l r v = 0) :
    MeasurePreserving (first q d l r v) ((gaussian m).prod (trial m))
      ((gaussian m).prod (gaussian m)) := by
  let γ := gaussian m
  have h₁ := (measurePreserving_prodAssoc γ normal (γ.prod γ)).symm
  have h₂ := ((CombGaussian.redraw v hv).prod (MeasurePreserving.id (γ.prod γ))).comp h₁
  have h₃ := (measurePreserving_prodAssoc γ γ γ).symm.comp h₂
  have h₄ := ((CombRedraw.law (m:=m) q d l r).prod (MeasurePreserving.id γ)).comp h₃
  convert h₄ using 1
  funext p
  change (draw q d l r v p.1 p.2.1 p.2.2.1,p.2.2.2) =
    (CombRedraw.replace m q d l r (CombGaussian.replace v (p.1,p.2.1),p.2.2.1),p.2.2.2)
  simp only [draw,origin,CombRedraw.replace,CombGaussian.replace,map_add,map_sub,map_smul,hp,
    smul_zero,sub_zero,add_zero]
  congr 1
  abel

theorem link_first (hp : proj m q d l r v = 0) (p : Vec m × Input m) :
    link q d l r (first q d l r v p) = duo q d l r v p.1 p.2 := by
  have hh (x : Vec m) : proj m q d l r (proj m q d l r x) = proj m q d l r x :=
    fixed (inside x)
  simp only [link,first,duo,draw,origin,CombRedraw.replace,map_add,map_sub,map_smul,hp,hh,
    smul_zero,sub_zero,add_zero]
  congr 1
  abel

theorem link_meas : Measurable (link (m:=m) q d l r) := by
  have h := (CombRedraw.law (m:=m) q d l r).measurable
  exact measurable_fst.prodMk h

theorem average {S : Set (Vec m × Vec m)} (hs : MeasurableSet S)
    (hv : PressureGaussian.energy v = 1) (hp : proj m q d l r v = 0)
    {δ : ℝ} (hd : 0 ≤ δ) (h : ∀ a, (trial m).real (duo q d l r v a ⁻¹' S) ≤ δ) :
    ((gaussian m).prod (gaussian m)).real (link q d l r ⁻¹' S) ≤ δ := by
  have hl := hs.preimage (link_meas q d l r)
  have hf := first_law q d l r v hv hp
  rw [← hf.measureReal_preimage hl.nullMeasurableSet,Measure.real_def,
    Measure.prod_apply (hl.preimage hf.measurable)]
  have h' (a : Vec m) : trial m (Prod.mk a ⁻¹' (first q d l r v ⁻¹' (link q d l r ⁻¹' S))) ≤
      ENNReal.ofReal δ := by
    have he : Prod.mk a ⁻¹' (first q d l r v ⁻¹' (link q d l r ⁻¹' S)) =
        duo q d l r v a ⁻¹' S := by
      ext p
      simp only [mem_preimage,link_first q d l r v hp]
    rw [he]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le
      (ENNReal.ofReal_le_ofReal (h a))
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq (ENNReal.toReal_ofReal hd)
  exact (lintegral_mono (g := fun _ => ENNReal.ofReal δ) h').trans_eq (by simp)

end OracleCount.Penalised.Extreme.Fast.CombMix
