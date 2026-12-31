module
public import GridCounts.StableSlideHit
import Mathlib.Tactic

/-! # Forced visits at a signed price

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
An interval is forced when no optimal route avoids it. Test this
by comparing the minimum on the avoiding family to the full minimum.
-/

open Set MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def signedHit (S : Set ℝ) (L a c v : ℝ) (p : Path × Path) : Prop :=
  ∀ ⦃y : ℕ → ℝ⦄ ⦃m : ℕ⦄, Route S 0 L y m → BestPath S (fee (linePath p) id v) y m →
    ∃ i ≤ m, a < y i ∧ y i < c

theorem measurableSet_signed_best {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ → ℝ}
    {S : Set ℝ} {l r : ℝ} (hf : (S ∩ Icc l r).Finite)
    (hw : ∀ a ∈ S ∩ Icc l r, Measurable (fun p => Y p a))
    (P : (ℕ → ℝ) → ℕ → Prop) (v : ℝ) :
    MeasurableSet {p | ∃ x j, Route S l r x j ∧ BestPath S (fee (Y p) id v) x j ∧ P x j} := by
  let F (p) := fee (Y p) id v
  let M (p) := sInf (routeCosts S l r (fun _ _ => True) (F p))
  have hm (a) (ha : a ∈ S ∩ Icc l r) (b) (hb : b ∈ S ∩ Icc l r) (_ : a < b) :
      Measurable (fun p => F p a b) := by
    have h₁ := hw a ha
    have h₂ := hw b hb
    unfold F fee energy
    fun_prop
  have he (p) : (∃ x j, Route S l r x j ∧ BestPath S (fee (Y p) id v) x j ∧ P x j) ↔
      (∃ x j, Route S l r x j ∧ P x j) ∧ sInf (routeCosts S l r P (F p)) ≤ M p := by
    constructor
    · rintro ⟨x,j,hx,hb,hp⟩
      refine ⟨⟨x,j,hx,hp⟩,((hx.minimum hp hf (F p)).2
        (mem_routeCosts.mpr ⟨x,j,hx,hp,rfl⟩)).trans ?_⟩
      obtain ⟨z,m,hz,_,he⟩ := mem_routeCosts.mp
        (hx.minimum (P:=fun _ _ => True) trivial hf (F p)).1
      exact (hb.best z m (hz.left.trans hx.left.symm)
        (hz.right.trans hx.right.symm) hz.mem hz.inc).trans_eq he
    rintro ⟨⟨x,j,hx,hp⟩,hc⟩
    obtain ⟨z,m,hz,hq,he⟩ := mem_routeCosts.mp (hx.minimum hp hf (F p)).1
    refine ⟨z,m,hz,⟨hz.mem,hz.inc,?_⟩,hq⟩
    intro y n hy₀ hy₁ hy hinc
    exact he.trans_le (hc.trans ((hx.minimum (P:=fun _ _ => True) trivial hf (F p)).2
      (mem_routeCosts.mpr ⟨y,n,⟨hy₀.trans hz.left,hy₁.trans hz.right,hy,hinc⟩,trivial,rfl⟩)))
  simp_rw [he]
  exact (MeasurableSet.const _).inter
    (measurableSet_le (measurable_routeMinimum hf hm P) (measurable_routeMinimum hf hm _))

theorem measurableSet_signedHit {S : Set ℝ} {L : ℝ} (hf : (S ∩ Icc 0 L).Finite) (a c v : ℝ) :
    MeasurableSet {p | signedHit S L a c v p} := by
  let skips (y : ℕ → ℝ) (m : ℕ) := ¬ ∃ i ≤ m, a < y i ∧ y i < c
  have he := measurableSet_signed_best (Y:=linePath) hf
    (fun _ _ => by unfold linePath; fun_prop) skips v
  refine he.compl.congr ?_
  ext p
  simp only [mem_compl_iff,mem_ofPred_eq]
  constructor
  · intro h y m hy hb
    exact by_contra fun hn => h ⟨y,m,hy,hb,hn⟩
  · rintro h ⟨y,m,hy,hb,hn⟩
    exact hn (h hy hb)

end OracleCount.GridCone
