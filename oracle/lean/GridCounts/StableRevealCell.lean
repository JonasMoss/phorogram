module
public import GridCounts.StableRevealSlot
import Mathlib.Tactic

/-! # An adaptive signed crossing in a cell

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Sum the signed bridge estimates over possible observations and endpoints.
Each observation fixes at most one endpoint. Charge all choices in a cell
to the same forced zero-price visit using the exterior cost drops.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S T : Set ℝ} {L a b c s g v r η u A B e : ℝ} {N i j m : ℕ}
    {x y : ℕ → ℝ} {W V : ℝ → ℝ} {rule : ℝ → Finset ℝ → ℝ} {p : Path × Path}

def revealCell (S : Set ℝ) (L a c s g u r η v : ℝ) (N : ℕ)
    (rule : ℝ → Finset ℝ → ℝ) : Set (Path × Path) :=
  {p | ∃ b ∈ S ∩ Icc 0 L, ∃ e ∈ S ∩ Icc 0 L,
    p ∈ revealSlot S L a c b e s g u r η v N rule}

theorem measurableSet_revealHit (hs : (S ∩ Icc 0 L).Finite) (a c : ℝ) :
    MeasurableSet {p | revealHit S L a c p} := by
  let skips (y : ℕ → ℝ) (m : ℕ) := ¬ ∃ i ≤ m, a ≤ y i ∧ y i < c
  have he := measurableSet_signed_best (Y:=linePath) hs
    (fun _ _ => by unfold linePath; fun_prop) skips 0
  refine he.compl.congr ?_
  ext p
  simp only [Set.mem_compl_iff,Set.mem_ofPred_eq]
  constructor
  · intro h y m hy hb
    exact by_contra fun hn => h ⟨y,m,hy,hb,hn⟩
  · rintro h ⟨y,m,hy,hb,hn⟩
    exact hn (h hy hb)

theorem revealChoice.count (hs : (S ∩ Icc 0 L).Finite)
    (h₀ : 0 ∈ S) (hL : L ∈ S) (ha : 0 < a) (hc : c ≤ L) (hs' : 0 ≤ s)
    (hg : 0 < g) (I : Finset (ℝ × ℝ)) (p : Path × Path) (rule : ℝ → Finset ℝ → ℝ) :
    let J := I.filter fun t => revealChoice S L a c t.1 t.2 s g rule (outsideTrace t.1 c p)
    (J.card:ℝ) ≤ s^3/2/g * {p | revealHit S L a c p}.indicator (fun _ => (1:ℝ)) p := by
  intro J
  have h₁ (t : ℝ × ℝ) (ht : t ∈ J) :
      revealPivot S L a c t.1 s g (linePath p) := by
    have h := (mem_filter.mp ht).2.1
    exact (revealPivot.trace h.1.2 h.1.1).mp h
  rcases J.eq_empty_or_nonempty with h|⟨t,ht⟩
  · rw [h,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  rw [Set.indicator_of_mem (show p ∈ {p | revealHit S L a c p} from
    (h₁ t ht).hit hs hg.le),mul_one,le_div_iff₀ hg]
  have inj : Set.InjOn Prod.fst (J : Set (ℝ × ℝ)) := by
    rintro ⟨b,e⟩ he ⟨b',f⟩ hf heq
    change b = b' at heq
    subst b'
    exact Prod.ext rfl ((mem_filter.mp he).2.2.eq (mem_filter.mp hf).2.2)
  rw [← card_image_of_injOn inj]
  refine revealPivot.count (W:=linePath p) hs h₀ hL ha hc hs' _ ?_
  intro b hb
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
  exact h₁ t ht

theorem reveal_cell_bound (hs : (S ∩ Icc 0 L).Finite) (h₀ : 0 ∈ S) (hL : L ∈ S)
    (ha : 0 < a) (hc : c ≤ L) (hs' : 0 ≤ s) (hg : 0 < g)
    (hu : 0 < u) (hr : 0 ≤ r) (hη : 0 < η) (hη' : η ≤ 1/2)
    (hn : 0 < N) (htr : √(2*π*u) ≤ 2*η*r*√N) (v : ℝ) (rule : ℝ → Finset ℝ → ℝ) :
    MeasurableSet (revealCell S L a c s g u r η v N rule) ∧
      lineLaw.real (revealCell S L a c s g u r η v N rule) ≤
        8*η*(s^3/2/g)*lineLaw.real {p | revealHit S L a c p} := by
  let J := hs.toFinset
  let I := J ×ˢ J
  let U (t : ℝ × ℝ) := revealSlot S L a c t.1 t.2 s g u r η v N rule
  let V (t : ℝ × ℝ) := {p | revealChoice S L a c t.1 t.2 s g rule (outsideTrace t.1 c p)}
  let f t := (V t).indicator fun _ => (1:ℝ)
  let H := {p | revealHit S L a c p}
  have hU : revealCell S L a c s g u r η v N rule = ⋃ t ∈ I, U t := by
    ext p
    constructor
    · rintro ⟨b,hb,e,he,h⟩
      exact Set.mem_iUnion₂.mpr ⟨(b,e),mem_product.mpr
        ⟨hs.mem_toFinset.mpr hb,hs.mem_toFinset.mpr he⟩,h⟩
    intro h
    obtain ⟨⟨b,e⟩,ht,hp⟩ := Set.mem_iUnion₂.mp h
    exact ⟨b,hs.mem_toFinset.mp (mem_product.mp ht).1,
      e,hs.mem_toFinset.mp (mem_product.mp ht).2,hp⟩
  have hb (t : ℝ × ℝ) (ht : t ∈ I) :
      MeasurableSet (U t) ∧ lineLaw.real (U t) ≤ 8*η*lineLaw.real (V t) :=
    reveal_slot_bound hs (hs.mem_toFinset.mp (mem_product.mp ht).1).2.1
      (hs.mem_toFinset.mp (mem_product.mp ht).2).2.2 hu hr hη hη' hn htr rule
  have hm (t) : MeasurableSet (V t) :=
    (measurableSet_revealChoice hs _ _ _ _ _ _ rule).preimage (measurable_outsideTrace _ _)
  have hi t (_ : t ∈ I) : Integrable (f t) lineLaw := (integrable_const _).indicator (hm t)
  have hH : MeasurableSet H := measurableSet_revealHit hs _ _
  have hp (p : Path × Path) : ∑ t ∈ I, f t p ≤
      s^3/2/g * H.indicator (fun _ => (1:ℝ)) p := by
    simp only [f,V,Set.indicator,sum_boole]
    exact revealChoice.count hs h₀ hL ha hc hs' hg I p rule
  have hsum := integral_mono (integrable_finsetSum _ hi)
    (((integrable_const (1:ℝ)).indicator hH).const_mul (s^3/2/g)) hp
  rw [integral_finsetSum _ hi,integral_const_mul] at hsum
  have hsum' := hsum.trans_eq (congrArg (fun t => s^3/2/g*t) (integral_indicator_one (μ:=lineLaw) hH))
  rw [hU,mul_assoc (8*η)]
  refine ⟨MeasurableSet.biUnion I.countable_toSet fun i hi => (hb i hi).1,
    (measureReal_biUnion_finset_le I U).trans ((sum_le_sum fun t ht => (hb t ht).2).trans ?_)⟩
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left ((sum_congr rfl fun t _ =>
    (integral_indicator_one (μ:=lineLaw) (hm t)).symm).trans_le hsum') (by positivity)

end OracleCount.GridCone
