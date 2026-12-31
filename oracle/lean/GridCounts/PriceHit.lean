module
public import GridCounts.PriceTrace
public import GridCounts.TieDiscrepancy
public import GridCounts.RatioPhysical
import Mathlib.Tactic

/-! # Measuring a knot of the stationary optimizer

For oracle/notes/ratio-one-general.md §3, (3.2). Test the central site
by two finite minimum costs and then let both endpoints recede.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u price z : ℝ} {p : Path × Path} {Y : ℝ → ℝ}

def centreHit (u price : ℝ) (m : ℕ) : Set (ℝ → ℝ) :=
  {Y | ∃ x j, BestPath (latticeSites 0 u) (fee Y id price) x j ∧
    x 0 = -(u*m) ∧ x j = u*m ∧ (0:ℝ) ∈ x '' Iic j}

private theorem hit_minimum {S : Set ℝ} {l r : ℝ} {F : ℝ → ℝ → ℝ}
    (hs : (S ∩ Icc l r).Finite) :
    (∃ x j, BestPath S F x j ∧ x 0 = l ∧ x j = r ∧ (0:ℝ) ∈ x '' Iic j) ↔
      (edgeFamily S l r (fun x i => (0:ℝ) ∈ x '' Iic i)).Nonempty ∧
        sInf (routeCosts S l r (fun x i => (0:ℝ) ∈ x '' Iic i) F) =
          sInf (routeCosts S l r (fun _ _ => True) F) := by
  let P := fun (x : ℕ → ℝ) (i : ℕ) => (0:ℝ) ∈ x '' Iic i
  constructor
  · rintro ⟨x,j,hx,hl,hr,hz⟩
    have h := hx.route hl hr
    have h₁ := h.minimum (P := P) hz hs F
    have h₂ := h.minimum (P := fun _ _ => True) trivial hs F
    obtain ⟨y,k,hy,_,he⟩ := mem_routeCosts.mp h₂.1
    obtain ⟨v,m,hv,_,hv'⟩ := mem_routeCosts.mp h₁.1
    refine ⟨⟨_,x,j,h,hz,rfl⟩,le_antisymm ?_ ?_⟩
    · exact (h₁.2 (mem_routeCosts.mpr ⟨x,j,h,hz,rfl⟩)).trans
        ((hx.best y k (hy.left.trans hl.symm) (hy.right.trans hr.symm) hy.mem hy.inc).trans_eq he)
    · exact h₂.2 (mem_routeCosts.mpr ⟨v,m,hv,trivial,hv'⟩)
  · rintro ⟨⟨_,x,k,hx,hz,_⟩,he⟩
    have h₁ := hx.minimum (P := P) hz hs F
    have h₂ := hx.minimum (P := fun _ _ => True) trivial hs F
    obtain ⟨y,m,hy,hyz,hy'⟩ := mem_routeCosts.mp h₁.1
    refine ⟨y,m,⟨hy.mem,hy.inc,?_⟩,hy.left,hy.right,hyz⟩
    intro v i hl hr hm hi
    rw [hy',he]
    exact h₂.2 (mem_routeCosts.mpr
      ⟨v,i,⟨hl.trans hy.left,hr.trans hy.right,hm,hi⟩,trivial,rfl⟩)

theorem measurableSet_centreHit (hu : 0 < u) (price : ℝ) (m : ℕ) :
    MeasurableSet (centreHit u price m) := by
  have hs := sampleSites_finite 0 (-(u*m)) (u*m) hu
  have hm (s : ℝ) (_ : s ∈ latticeSites 0 u ∩ Icc (-(u*m)) (u*m))
      (t : ℝ) (_ : t ∈ latticeSites 0 u ∩ Icc (-(u*m)) (u*m)) (_ : s < t) :
      Measurable (fun Y => fee Y id price s t) := by unfold fee energy; fun_prop
  unfold centreHit
  simp_rw [hit_minimum hs]
  exact (MeasurableSet.const _).inter (measurableSet_eq_fun
    (measurable_routeMinimum hs hm _) (measurable_routeMinimum hs hm _))

def stableHit (u price : ℝ) : Set (ℝ → ℝ) :=
  {Y | ∀ᶠ m : ℕ in atTop, Y ∈ centreHit u price m}

theorem measurableSet_stableHit (hu : 0 < u) (price : ℝ) :
    MeasurableSet (stableHit u price) := by
  have he : stableHit u price = ⋃ n : ℕ, ⋂ m ≥ n, centreHit u price m := by
    ext Y
    simp only [stableHit,mem_ofPred_eq,eventually_atTop,mem_iUnion,mem_iInter]
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun _ => measurableSet_centreHit hu price m

theorem priceTrace_centreHit (m : ℕ) :
    priceTrace z p ∈ centreHit u price m ↔
      ∃ x j, BestPath (latticeSites z u) (fee (linePath p) id price) x j ∧
        x 0 = z-u*m ∧ x j = z+u*m ∧ z ∈ x '' Iic j := by
  constructor
  · rintro ⟨x,j,hx,hl,hr,i,hi,he⟩
    have h := hx.price_shift (-z) (-linePath p z)
    simp only [priceTrace,zero_add,add_neg_cancel_left,sub_neg_eq_add,sub_add_cancel] at h
    exact ⟨_,j,h,by linarith,by linarith,i,hi,by linarith⟩
  · rintro ⟨x,j,hx,hl,hr,i,hi,he⟩
    have h := hx.price_shift z (linePath p z)
    rw [sub_self] at h
    exact ⟨_,j,h,by linarith,by linarith,i,hi,by linarith⟩

end OracleCount.GridCone
