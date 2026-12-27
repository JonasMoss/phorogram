module

public import HaarRisk.KnotTail
public import HaarRisk.KnotTilt
public import HaarRisk.KnotMesh
public import HaarRisk.KnotPruning

/-! # Choosing a tree on the same data

Finite-sample control for (7) in oracle/notes/knot-stein.md. Each menu
lives in its own coordinates. Only their marginal laws matter. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Many
open MeasureTheory Real Finset

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {L d : ℝ}

structure Tree (P : Measure Ω) (L : ℝ) where
  ι : Type
  [de : DecidableEq ι]
  [ft : Fintype ι]
  T : SplitTree ι
  M : Menu ι
  width : T.width = L
  valid : T.Valid M.μ
  allows : ∀ S ∈ M.sets, T.Allows S
  z : Ω → ι → ℝ
  marginal : MeasurePreserving z P (law ι)
  root : Ω → ℝ

attribute [instance] Tree.de Tree.ft

def base (L : ℝ) := L^3/12+1
def rate (d : ℝ) := 3/(2*d)

namespace Tree
variable (A : Tree P L)

def widthCost (d : ℝ) (S : Finset A.ι) : ℝ := A.T.widthCost d S / L

def risk (ω : Ω) (S : Finset A.ι) : ℝ :=
  A.T.byBin (fun l y => l^3/12 + y^2) (A.z ω) S (A.root ω) / L

def deficit (ω : Ω) (S : Finset A.ι) : ℝ :=
  (A.M.high (A.z ω) - A.M.score (A.z ω) S) / L

theorem width_eq (hd : 0 < d) (hd3 : d^3 = 6) {S : Finset A.ι} (h : S ∈ A.M.sets) :
    A.widthCost d S = (A.M.fixed (base L) S - rate d*L)/L := by
  rw [widthCost, SplitTree.widthCost_eq A.valid (A.allows _ h) hd hd3, A.width]
  rfl

theorem join_cost (hd : 0 < d) (hd3 : d^3 = 6) (s : Finset (Finset A.ι))
    (_ : s.Nonempty) (hs : s ⊆ A.M.sets) :
    rate d * L ≤ A.M.fixed (base L) (s.biUnion id) := by
  have ha : A.T.Allows (s.biUnion id) :=
    SplitTree.allows_biUnion fun S hS => A.allows _ (hs hS)
  have h := SplitTree.line_lower A.valid ha hd hd3
  rw [A.width] at h
  exact h

theorem base_bound : energy A.M.μ univ ≤ base L := by
  have he : A.M.sets.biUnion id = univ := by
    ext i
    simp only [mem_biUnion, id_eq, mem_univ, iff_true]
    exact A.M.cover i
  have ha : A.T.Allows (A.M.sets.biUnion id) := SplitTree.allows_biUnion A.allows
  have h := SplitTree.bias_nonneg A.valid ha
  rw [A.width, he] at h
  unfold base energy
  linarith

theorem width_pos (hd : 0 < d) (hd3 : d^3 = 6) {S : Finset A.ι} (h : S ∈ A.M.sets) :
    0 ≤ A.widthCost d S := by
  rw [A.width_eq hd hd3 h]
  have he := SplitTree.line_lower A.valid (A.allows _ h) hd hd3
  rw [A.width] at he
  exact div_nonneg (sub_nonneg.mpr he) (A.width ▸ A.valid.width_pos.le)

/-- A single error variable controls every pruning of this menu. -/
theorem tree_error {b a : ℝ} (hd : 0 < d) (hd3 : d^3 = 6)
    (hb : 0 < b) (hb' : b ≤ 1/16)
    (ha : 0 < a) (ha' : a ≤ 1) (hL : 1 ≤ L) (hbig : 24000 ≤ a*L) :
    ∃ V : Ω → ℝ, Integrable V P ∧ (∀ ω, 0 ≤ V ω) ∧
      (∫ ω, V ω ∂P) ≤ (30002/a)*exp (-((a/10000)^2/5)*L) ∧
      ∀ ω S, S ∈ A.M.sets →
        b^3 * slack (rate d) b (A.widthCost d S) (A.risk ω S) ≤
          3*a + V ω + (if a < A.deficit ω S then 2 else 0) + 1/L := by
  have hbi (s : Finset (Finset A.ι)) (_ : s.Nonempty) (_ : s ⊆ A.M.sets) :
      ((s.biUnion id).card : ℝ) ≤ A.M.fixed (base L) (s.biUnion id) := by
    rw [A.M.fixed_bias]
    exact le_add_of_nonneg_left (A.M.bias_pos A.base_bound _)
  have hr : 0 ≤ rate d := by unfold rate; positivity
  obtain ⟨V, hi, hp, he, hv⟩ := A.M.tail A.valid A.allows A.base_bound hr
    (rate_le_one hd hd3) hb hb' ha ha' hL hbig (fun hs =>
      A.M.tilt_bound hs (filter_subset _ _) (A.join_cost hd hd3) hbi hb hb')
  have heq : (∫ ω, V (A.z ω) ∂P) = ∫ z, V z ∂law A.ι := by
    have hz := A.marginal
    rw [← hz.map_eq, integral_map hz.measurable.aemeasurable (by rw [hz.map_eq]; exact hi.1)]
  refine ⟨V ∘ A.z, A.marginal.integrable_comp_of_integrable hi, fun _ => hp _, heq.le.trans he, ?_⟩
  intro ω S hS
  have hL' : 0 < L := by linarith
  have hq : b^3 ≤ 1 := pow_le_one₀ hb.le (by linarith)
  have hs := hv (A.z ω) S hS
  simp only [slack, mul_max_of_nonneg _ _ (pow_nonneg hb.le 3), mul_zero, Function.comp_apply,
    deficit, max_le_iff]
  constructor
  · have := hp (A.z ω)
    split_ifs <;> positivity
  rw [A.width_eq hd hd3 hS, risk, SplitTree.line_loss A.valid (A.allows _ hS), A.width]
  unfold line
  unfold Menu.tiltedCost Menu.loss base at hs
  unfold base
  have hsq : 0 ≤ b^3 * (A.root ω)^2 / L := by positivity
  have hq' : b^3 / L ≤ 1 / L := div_le_div_of_nonneg_right hq hL'.le
  simp only [div_eq_mul_inv] at hs hsq hq' ⊢
  linarith only [hs, hsq, hq']

end Tree

/-- The observations W, R and e are the width cost, actual loss and
within-menu score deficit, all per unit length. No best-tree condition. -/
structure Selection (P : Measure Ω) (L d : ℝ) where
  size : ℕ
  trees : Fin size → Tree P L
  W : Ω → ℝ
  R : Ω → ℝ
  e : Ω → ℝ
  hw : Integrable W P
  hx : Integrable R P
  hm : Measurable e
  chosen : ∀ ω, ∃ (j : Fin size) (S : Finset (trees j).ι), S ∈ (trees j).M.sets ∧
    W ω = (trees j).widthCost d S ∧ R ω = (trees j).risk ω S ∧ e ω = (trees j).deficit ω S

namespace Selection

variable (A : Selection P L d)

theorem width_pos (hd : 0 < d) (hd3 : d^3 = 6) (ω : Ω) : 0 ≤ A.W ω := by
  obtain ⟨j,S,hS,he,_⟩ := A.chosen ω
  rw [he]
  exact (A.trees j).width_pos hd hd3 hS

variable [IsProbabilityMeasure P]

theorem finite_bound {b a : ℝ} (hd : 0 < d) (hd3 : d^3 = 6)
    (hb : 0 < b) (hb' : b ≤ 1/16) (ha : 0 < a) (ha' : a ≤ 1) (hL : 1 ≤ L)
    (hbig : 24000 ≤ a*L) :
    b^3 * (∫ ω, slack (rate d) b (A.W ω) (A.R ω) ∂P) ≤
      3*a + A.size*((30002/a)*exp (-((a/10000)^2/5)*L)) +
        2*P.real {ω | a < A.e ω} + 1/L := by
  classical
  choose V hi hp he hv using fun j => (A.trees j).tree_error hd hd3 hb hb' ha ha' hL hbig
  let E := {ω | a < A.e ω}
  have hE : MeasurableSet E := measurableSet_lt measurable_const A.hm
  have hs := integrable_finsetSum univ fun j _ => hi j
  have he' := (integrable_const (μ := P) (2:ℝ)).indicator hE
  have hf := (integrable_const (3*a)).fun_add hs
  have H := integral_mono ((slack_int A.hw A.hx (rate d) b).const_mul (b^3))
    ((hf.fun_add he').fun_add (integrable_const (1/L))) (by
      intro ω
      obtain ⟨j,S,hS,hw,hx,hd⟩ := A.chosen ω
      simp only [hw,hx,Set.indicator, E, Set.mem_ofPred_eq, hd]
      exact (hv j ω S hS).trans (by
        gcongr
        exact single_le_sum (f := fun k => V k ω) (fun k _ => hp k ω) (mem_univ j)))
  rw [integral_const_mul, integral_add (hf.fun_add he') (integrable_const _), integral_add hf he',
    integral_add (integrable_const _) hs, integral_finsetSum _ (fun j _ => hi j),
    integral_indicator hE, setIntegral_const, smul_eq_mul, mul_comm _ (2:ℝ)] at H
  simp only [integral_const, probReal_univ, one_smul] at H
  refine H.trans ?_
  have h := sum_le_sum (s := univ) (fun j _ => he j)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact add_le_add_left (add_le_add_left (add_le_add_right h _) _) _

end Selection
end OracleCount.Knot.Many
