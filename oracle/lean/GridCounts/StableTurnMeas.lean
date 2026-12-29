module
public import GridCounts.StableTurnDef
import Mathlib.Tactic

/-! # Measuring disputed turns

For oracle/notes/ratio-one-general.md §8, hypothesis (J).
Enumerate pairs of neighbors before comparing costs, so that each
minimum is taken over a fixed family of paths. Shifting every height
by the same constant does not affect the decision.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {l r p s R σ γ c : ℝ} {W W' : ℝ → ℝ}

private theorem turnNear_shift {x : ℕ → ℝ} {j : ℕ}
    (he : ∀ a ∈ S ∩ Icc l r, W' a = W a + c) (h : turnNear S l r γ W x j) :
    turnNear S l r γ W' x j := by
  have hh (a) (ha : a ∈ S ∩ Icc l r) (b) (hb : b ∈ S ∩ Icc l r) (_ : a < b) :
      fee W' id 0 a b = fee W id 0 a b := by
    simp only [fee,energy,he _ ha,he _ hb,add_sub_add_right_eq_sub]
  have ht : routeCosts S l r (fun _ _ => True) (fee W' id 0) =
      routeCosts S l r (fun _ _ => True) (fee W id 0) := by
    ext z
    rw [mem_routeCosts,mem_routeCosts]
    constructor <;> rintro ⟨y,m,hy,_,rfl⟩ <;> refine ⟨y,m,hy,trivial,?_⟩ <;> rw [hy.cost_eq hh]
  refine ⟨h.1,?_⟩
  rw [h.1.cost_eq hh,ht]
  exact h.2

private theorem disputedTurn_shift_all (he : ∀ a ∈ S ∩ Icc l r, W' a = W a + c)
    (h : disputedTurn S l r p s R σ γ W) : disputedTurn S l r p s R σ γ W' := by
  obtain ⟨⟨x,j,hx,i,hi,hp,hs,hr⟩,y,m,hy,ha⟩ := h
  refine ⟨⟨x,j,turnNear_shift he hx,i,hi,hp,hs,?_⟩,y,m,turnNear_shift he hy,ha⟩
  have hmem : p ∈ S ∩ Icc l r := hp ▸ hx.1.site (show i+1 ≤ j by omega)
  rw [splitChord,he _ hmem,he _ (hx.1.site (show i ≤ j by omega)),he _ (hx.1.site hi),
    add_sub_add_right_eq_sub]
  unfold splitChord at hr
  linarith only [hr]

theorem disputedTurn_congr (he : ∀ a ∈ S ∩ Icc l r, W' a = W a + c) :
    disputedTurn S l r p s R σ γ W ↔ disputedTurn S l r p s R σ γ W' := by
  refine ⟨disputedTurn_shift_all he,disputedTurn_shift_all (c := -c) ?_⟩
  intro a ha
  rw [he a ha]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ → ℝ}

private theorem measurableSet_near_pred (hs : (S ∩ Icc l r).Finite)
    (hw : ∀ a ∈ S ∩ Icc l r, Measurable (fun ω => Y ω a))
    (P : (ℕ → ℝ) → ℕ → Prop) (γ : ℝ) :
    MeasurableSet {ω | ∃ x j, turnNear S l r γ (Y ω) x j ∧ P x j} := by
  let F := fun ω => fee (Y ω) id 0
  let M := fun ω => sInf (routeCosts S l r (fun _ _ => True) (F ω))
  have hF (a) (ha : a ∈ S ∩ Icc l r) (b) (hb : b ∈ S ∩ Icc l r) (_ : a < b) :
      Measurable (fun ω => F ω a b) := by
    have h₁ := hw a ha
    have h₂ := hw b hb
    unfold F fee energy
    fun_prop
  have hm : Measurable M := measurable_routeMinimum hs hF _
  have he (ω : Ω) : (∃ x j, turnNear S l r γ (Y ω) x j ∧ P x j) ↔
      (∃ x j, Route S l r x j ∧ P x j) ∧ sInf (routeCosts S l r P (F ω)) ≤ M ω + γ := by
    constructor
    · rintro ⟨x,j,⟨hx,hc⟩,hp⟩
      exact ⟨⟨x,j,hx,hp⟩,((hx.minimum hp hs (F ω)).2
        (mem_routeCosts.mpr ⟨x,j,hx,hp,rfl⟩)).trans hc⟩
    · rintro ⟨⟨x,j,hx,hp⟩,hc⟩
      obtain ⟨y,m,hy,hq,eq⟩ := mem_routeCosts.mp (hx.minimum hp hs (F ω)).1
      exact ⟨y,m,⟨hy,eq.trans_le hc⟩,hq⟩
  simp_rw [he]
  exact (MeasurableSet.const _).inter
    (measurableSet_le (measurable_routeMinimum hs hF P) (hm.add_const γ))

theorem measurableSet_disputedTurn {W : Ω → ℝ → ℝ} (hs : (S ∩ Icc l r).Finite)
    (hw : ∀ a ∈ S ∩ Icc l r, Measurable (fun ω => W ω a)) (p s R σ γ : ℝ) :
    MeasurableSet {ω | disputedTurn S l r p s R σ γ (W ω)} := by
  let T := S ∩ Icc l r
  let P (a b : T) (x : ℕ → ℝ) (j : ℕ) := ∃ i : ℕ, i+2 ≤ j ∧
    x (i+1) = p ∧ p - x i ≤ s ∧ x i = a.val ∧ x (i+2) = b.val
  have he (ω : Ω) : disputedTurn S l r p s R σ γ (W ω) ↔
      (∃ a b : T, (∃ x j, turnNear S l r γ (W ω) x j ∧ P a b x j) ∧
        R ≤ σ*(W ω p - splitChord (W ω) p a.val b.val)) ∧
      (∃ y m, turnNear S l r γ (W ω) y m ∧ ¬ UsesSite y m p) := by
    refine and_congr_left fun _ => ?_
    constructor
    · rintro ⟨x,j,hx,i,hi,hp,hw',hr⟩
      exact ⟨⟨_,hx.1.site (show i ≤ j by omega)⟩,⟨_,hx.1.site hi⟩,
        ⟨x,j,hx,i,hi,hp,hw',rfl,rfl⟩,hr⟩
    · rintro ⟨a,b,⟨x,j,hx,i,hi,hp,hw',ha,hb⟩,hr⟩
      exact ⟨x,j,hx,i,hi,hp,hw',by rwa [ha,hb]⟩
  by_cases hp : p ∈ T
  · have : Finite T := hs.to_subtype
    simp_rw [he]
    rw [ofPred_and]
    refine MeasurableSet.inter ?_ (measurableSet_near_pred hs hw (fun y m => ¬ UsesSite y m p) γ)
    rw [ofPred_exists]
    refine MeasurableSet.iUnion fun a => ?_
    rw [ofPred_exists]
    refine MeasurableSet.iUnion fun b => ?_
    have hm : Measurable (fun ω => σ*(W ω p - splitChord (W ω) p a.val b.val)) := by
      have h₁ := hw _ a.property
      have h₂ := hw _ b.property
      have h₃ := hw _ hp
      unfold splitChord
      fun_prop
    exact (measurableSet_near_pred hs hw (P a b) γ).inter (measurableSet_le measurable_const hm)
  · have hh (ω) : ¬ disputedTurn S l r p s R σ γ (W ω) := by
      rintro ⟨⟨x,j,hx,i,hi,he',_⟩,_⟩
      exact hp (he' ▸ hx.1.site (show i+1 ≤ j by omega))
    simp [hh]

end OracleCount.GridCone
