module
public import GridCounts.StableVisitResetSum
public import GridCounts.StableFar
public import GridCounts.StableSigned
import Mathlib.Tactic

/-! # Every signed optimum is locally optimal at zero after few cuts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose a single price interval before the mesh. The cuts cover every
unpriced improvement of any length. All competitors on the full lattice
are allowed, with no bound on their counts.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


/-- Every segment avoiding the cuts is exactly optimal at zero.
The exceptional event may depend on the assigned price. -/
def visitResetTest (k : ℕ) (u β e : ℝ) (p : Path × Path) : Prop :=
  ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route (latticeSites 0 u) 0 (u*k) x j →
    BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u β)) x j →
      ∃ C : Finset ℝ, (C.card:ℝ) ≤ e ∧ visitReset (latticeSites 0 u) (linePath p) x j C

theorem stable_visit_reset {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ β : ℝ, |β| ≤ a →
        let t := (1/u)^((1:ℝ)/5)
        let L := (k:ℝ)*u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, visitResetTest k u β (ε*L*t) p := by
  have hq' : 0 < q/4 := by positivity
  have hε' : 0 < ε/4 := by positivity
  obtain ⟨s,hs,B,hB,δ,hδ,htri⟩ := stable_triples hR hε' hq'
  obtain ⟨g,hg,hturn⟩ := stable_visit_signed_turns hs hB hε' hq'
  obtain ⟨K,hK,hbudget⟩ := stable_near_budget hR hq'
  obtain ⟨J,hJ,hsg⟩ := stable_signed hR hq'
  let η := min δ 1
  have hη : 0 < η := lt_min hδ one_pos
  obtain ⟨a,ha,ha'⟩ := ((hsg η hη).and (Ioo_mem_nhdsGT
    (show 0 < min 1 (ε/4*g/(J+K)) by positivity))).exists
  refine ⟨a,ha'.1,?_⟩
  filter_upwards [htri,hturn,hbudget,ha,self_mem_nhdsWithin]
    with u htri hturn hbudget hsg hu k hk hl hr β hβ t L
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  obtain ⟨hβ₁,hβ₂⟩ := le_min_iff.mp (hβ.trans ha'.2.le)
  obtain ⟨E,hE,he⟩ := htri k hk hl hr
  obtain ⟨F,hF,hf⟩ := hturn k hk hl β hβ₁
  obtain ⟨G,hG,hg'⟩ := hbudget k hk hl hr
  obtain ⟨H,hH,hh⟩ := hsg k hk hl hr
  refine ⟨(E ∪ F) ∪ (G ∪ H),(measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add hE hF))
    ((measureReal_union_le _ _).trans (add_le_add hG hH))).trans_eq (by ring)),?_⟩
  intro p hp x j hx ox
  obtain ⟨hp₁,hp₂⟩ := not_or.mp hp
  obtain ⟨hpe,hpf⟩ := not_or.mp hp₁
  obtain ⟨hpg,hph⟩ := not_or.mp hp₂
  obtain ⟨hj,hx'⟩ := hh p hph hβ hx ox
  obtain ⟨N,hN,hc⟩ := hf p hpf
  obtain ⟨y,m,hy,hle,C,hc,hcard⟩ := hc.reset (sampleSites_finite 0 0 (u*k) hu)
    (by positivity) hx ox
  have hy' : turnNear (latticeSites 0 u) 0 (u*k) (min (η*L*u) (1/4)) (linePath p) y m :=
    ⟨hy,hle.trans hx'.2⟩
  have hδ' : min (η*L*u) (1/4) ≤ δ*L*u :=
    (min_le_left _ _).trans (by unfold η; gcongr; exact min_le_left _ _)
  have h₁ := he p hpe (hx'.mono hδ')
  have h₂ := he p hpe (hy'.mono hδ')
  have hh' : min (η*L*u) (1/4) ≤ L*u :=
    (min_le_left _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left hL.le (min_le_right _ _)) hu.le)
  have hm := (markBudget_ge ht hy.inc).trans (hg' p hpg (hy'.mono hh'))
  have hw : (u^3)^((2:ℝ)/5) = 1/t^6 := by
    obtain ⟨ht₁,ht₂,_⟩ := jump_units hu (show t = _ from rfl)
    apply (eq_div_iff (by positivity)).mpr
    rw [← ht₂] at ht₁
    convert ht₁ using 1
    ring
  have hcost : ((j:ℝ)+m)*|linePrice u β|/(g/t^6) ≤ ε/4*L*t := by
    rw [linePrice,hw,abs_mul,abs_of_pos (by positivity : 0 < 1/t^6)]
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul (add_le_add hj hm)
      (mul_le_mul_of_nonneg_right hβ₂ (by positivity)) (by positivity) (by positivity))
      (by positivity)) ?_
    calc
      _ = ε/4*t := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hε'.le hl) ht.le
  refine ⟨C,hcard.trans ?_,hc⟩
  exact (add_le_add (add_le_add (add_le_add hN h₁) h₂) hcost).trans_eq (by unfold L t; ring)

end OracleCount.GridCone
