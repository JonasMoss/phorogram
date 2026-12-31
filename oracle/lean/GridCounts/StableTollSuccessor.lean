module
public import GridCounts.StableTollShift
import Mathlib.Tactic

/-! # Recovering the next zero-price knot under a height shift

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The two zero-price optima are near each other in cost on both samples.
Their forced successors must therefore coincide.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r a b z e f s R σ γ v d c : ℝ} {W V : ℝ → ℝ}
    {x y : ℕ → ℝ} {i j m n : ℕ}

/-- The next knot is forced for every nearby route on this sample.
Regularity is imposed only on the two bins incident to z. -/
def tollSuccessor (S : Set ℝ) (l r z e s R : ℝ) (W : ℝ → ℝ) : Prop :=
  ¬ visitAvoid S l r e 0 (6*s*R) W ∧
    ∃ x j, turnNear S l r 0 W x j ∧ ∃ i : ℕ, i+2 ≤ j ∧ x (i+1) = z ∧ x (i+2) = e ∧
      z-x i ≤ s ∧ e-z ≤ s ∧ R ≤ splitRadius z (x i) e

theorem turnNear.toll_best (h : turnNear S l r 0 W x j) (hs : (S ∩ Icc l r).Finite) :
    BestPath S (fee W id 0) x j := by
  refine ⟨h.1.mem,h.1.inc,?_⟩
  intro y m hl hr hm hi
  simpa using h.le hs (show Route S l r y m from
    ⟨hl.trans h.1.left,hr.trans h.1.right,hm,hi⟩)

private theorem toll_successor_le (hs : (S ∩ Icc l r).Finite)
    (he : tollSuccessor S l r z e s R W) (hf : tollSuccessor S l r z f s R V)
    (hd : |d| ≤ R) (hv : ∀ a ∈ S ∩ Icc l r, V a = W a + if a=z then d else 0) :
    e ≤ f := by
  obtain ⟨_,x,j,hx,i,hi,hz,rfl,h₁,h₂,h₃⟩ := he
  obtain ⟨ha,y,m,hy,k,hk,hz',rfl,h₄,h₅,h₆⟩ := hf
  have hv' (a) (h : a ∈ S ∩ Icc l r) : W a = V a + if a=z then -d else 0 := by
    rw [hv a h]; split <;> ring
  have hc := hx.1.toll_change (hx.toll_best hs) hi hz h₁ h₂ hd h₃ hv
  have hc' := hy.1.toll_change (hy.toll_best hs) hk hz' h₄ h₅ (by rwa [abs_neg]) h₆ hv'
  have hu : UsesSite x j (y (k+2)) := by
    by_contra hn
    apply ha
    refine (visitAvoid.iff_costs hs).mpr ⟨x,j,hx.1,hn,?_⟩
    intro w n hw
    linarith only [hc,hc',hx.le hs hy.1,hy.le hs hw]
  obtain ⟨p,hp,hp'⟩ := hu
  rw [← hp']
  apply hx.1.mono.monotoneOn hi hp
  by_contra! h
  have he' := hx.1.mono.monotoneOn hp (show i+1 ≤ j by omega) (show p ≤ i+1 by omega)
  rw [hz,hp',← hz'] at he'
  exact (hy.1.inc (k+1) hk).not_ge he'

theorem tollSuccessor.eq (hs : (S ∩ Icc l r).Finite)
    (he : tollSuccessor S l r z e s R W) (hf : tollSuccessor S l r z f s R V)
    (hd : |d| ≤ R) (hv : ∀ a ∈ S ∩ Icc l r, V a = W a + if a=z then d else 0) :
    e = f := by
  refine le_antisymm (toll_successor_le hs he hf hd hv)
    (toll_successor_le (d:=-d) hs hf he (by rwa [abs_neg]) ?_)
  intro a ha
  rw [hv a ha]; split <;> ring

theorem tollSuccessor.congr (hs : (S ∩ Icc l r).Finite)
    (hv : ∀ a ∈ S ∩ Icc l r, V a = W a + c) :
    tollSuccessor S l r z e s R W ↔ tollSuccessor S l r z e s R V := by
  unfold tollSuccessor
  rw [visitAvoid.congr hs hv]
  refine and_congr_right fun _ => ?_
  constructor <;> rintro ⟨x,j,hx,h⟩
  · exact ⟨x,j,turnNear_shift hv hx,h⟩
  exact ⟨x,j,turnNear_shift (c:=-c) (fun a ha => by rw [hv a ha]; ring) hx,h⟩

theorem measurableSet_tollSuccessor {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ → ℝ}
    (hs : (S ∩ Icc l r).Finite)
    (hw : ∀ a ∈ S ∩ Icc l r, Measurable (fun ω => Y ω a)) (z e s R : ℝ) :
    MeasurableSet {ω | tollSuccessor S l r z e s R (Y ω)} :=
  (measurableSet_visitAvoid hs hw e 0 (6*s*R)).compl.inter
    (measurableSet_near_pred hs hw (fun x j => ∃ i : ℕ, i+2 ≤ j ∧ x (i+1) = z ∧ x (i+2) = e ∧
      z-x i ≤ s ∧ e-z ≤ s ∧ R ≤ splitRadius z (x i) e) 0)

end OracleCount.GridCone
