module
public import GridCounts.StableVisitContents
public import GridCounts.StableVisitOdds
import Mathlib.Tactic

/-! # An exponential bound for a prescribed direction in every group

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Score each strip with the same functional of its contacts in the
group and the unchanged exterior heights. On a strict preference,
the signs at the destination recover the entire exchange mask. The
Gaussian density is charged just once, for the whole block.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {ι : Type*} {k : ℕ} {D u K J H κ : ℝ} {S : VisitScheme k} {v : Fin k → ℝ}
  {U : ι → Set (Fin k)}

def VisitScheme.scoreGap (S : VisitScheme k) (D : ℝ) (U : Set (Fin k))
    (g : (Fin k → ℝ) → (Fin k → Option ℝ) → ℝ) (v : Fin k → ℝ) :=
  let R := S.record D U v
  g (S.exterior v) (fun i => (R i).1) - g (S.exterior v) (fun i => (R i).2)

theorem VisitScheme.fits.score_swap (h : S.fits u D K J H κ v)
    (hd : Pairwise (fun a b => Disjoint (U a) (U b))) (f : ι → Bool) (a : ι)
    (g : (Fin k → ℝ) → (Fin k → Option ℝ) → ℝ) :
    S.scoreGap D (U a) g ((S.restrict (visitMask U f)).swap D v) =
      if f a then -S.scoreGap D (U a) g v else S.scoreGap D (U a) g v := by
  have hr := funext (h.record_swap hd f a)
  unfold VisitScheme.scoreGap
  rw [hr,S.exterior_swap]
  cases f a <;> simp

theorem visit_exchange_bias [Fintype ι] (S : VisitScheme k)
    (hd : Pairwise (fun a b => Disjoint (U a) (U b)))
    (g : ι → (Fin k → ℝ) → (Fin k → Option ℝ) → ℝ)
    {E : Set (Fin k → ℝ)} (hu : 0 < u) (hκ : 0 < κ) (hH : 0 < H)
    (hE : MeasurableSet E) (h : ∀ v ∈ E, S.fits u D K J H κ v)
    (hp : ∀ v ∈ E, ∀ a, 0 < S.scoreGap D (U a) (g a) v) :
    let μ := normalProduct (0 : Fin k → ℝ) (fun _ => u.toNNReal)
    2^(Fintype.card ι)*μ.real E ≤ exp (4*J*κ*(H+κ)) *
      μ.real (⋃ f : ι → Bool, (S.restrict (visitMask U f)).swap D '' E) := by
  let T := fun f : ι → Bool => S.restrict (visitMask U f)
  have hdis (f l : ι → Bool) (v) (hv : v ∈ E) (w) (hw : w ∈ E)
      (he : (T f).swap D v = (T l).swap D w) : f = l := by
    funext a
    have ha := congrArg (S.scoreGap D (U a) (g a)) he
    unfold T at ha
    rw [(h v hv).score_swap hd f a,(h w hw).score_swap hd l a] at ha
    cases hf : f a <;> cases hl : l a <;> try rfl
    all_goals
      simp only [hf,hl,Bool.false_eq_true,ite_true,ite_false] at ha
      linarith only [ha,hp v hv a,hp w hw a]
  have hh := visit_exchange_odds (D:=D) T hu hκ hH hE
    (fun f v hv => (h v hv).restrict (visitMask U f)) hdis
  simpa only [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] using hh

end OracleCount.GridCone
