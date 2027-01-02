module

public import HaarRisk.KnotRefitWidth
public import HaarRisk.KnotListWiener
import Mathlib.Tactic

/-! # A simultaneous comparison with adaptive floors and prices

See oracle/notes/knot-noise.md, "A uniform gap for independent refitting"
and "Unequal widths and spare length". The failure probability is O(1/L),
uniformly over all Brownian realisations and all feasible fits. -/

noncomputable section
@[expose] public section
namespace OracleCount.Knot.Free.Refit
open MeasureTheory ProbabilityTheory Set ListGap
open scoped NNReal
universe u

/-- The constants can be chosen before the probability space and the path.
The exceptional set is measured by outer probability. -/
def Uniform (K : Set ℝ) : Prop :=
  ∃ c A : ℝ, 0 < c ∧ 0 < A ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → ℝ), IsPreBrownianReal W P → (∀ ω, Continuous (W · ω)) →
      (∀ t, Measurable (W t)) → ∀ L : ℝ, A ≤ L →
      P.real {ω | ¬ Holds K L c (path W ω)} ≤ A/L

theorem uniform_band {d : ℝ} (hd : 0 < d) : Uniform.{u} (band d) := by
  obtain ⟨p,hp,hs⟩ := success_probability isBrownianReal_gluedWienerProcess hd
    (by norm_num : (2:ℝ) < 12)
  let T := 26*d
  have ht : 0 < T := by unfold T; positivity
  let A := max T (8*T/p^2)
  have ha : T ≤ A := le_max_left ..
  have hwgt := weight_pos d
  refine ⟨p/(4*weight d),A,by positivity,ht.trans_le ha,?_⟩
  intro Ω m P hP W hw hc hm L hL
  have hL' : 0 < L := ht.trans_le (ha.trans hL)
  let n := ⌊L/T⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr ((le_div_iff₀ ht).mpr (by simpa using ha.trans hL))
  have hl : (n:ℝ)*T ≤ L := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity : 0 ≤ L/T))
  have hu : L ≤ 2*T*n := by
    have hx : L < ((n:ℝ)+1)*T := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one _)
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_right hn' ht.le]
  let E := fun j : Fin n => {ω | Success (path W ω) ((j:ℝ)*T) d 12}
  obtain ⟨hme,hi,_⟩ := block_tests (n := n) (A := 12) hw hc hm hd
  have hE (j : Fin n) : p ≤ P.real (E j) :=
    (hs _ (show 0 ≤ (j:ℝ)*T by positivity)).trans_eq (success_canonical hw hc hm hd _ _).symm
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((few_successes E hn hp hme hi hE).trans ?_)
  · intro ω hω
    by_contra h
    have hh : p*n/2 ≤ ((hits E ω).card:ℝ) := not_lt.mp h
    apply hω
    apply holds_band hd (path_continuous hc ω) hl (hits E ω) (fun _ hj => mem_hits.mp hj)
    rw [show weight d*(p/(4*weight d)*L) = p*L/4 by field_simp]
    change p*L/4 ≤ ((hits E ω).card:ℝ)*T
    linarith only [mul_le_mul_of_nonneg_right hh ht.le,mul_le_mul_of_nonneg_left hu hp.le]
  · refine le_trans ?_ (div_le_div_of_nonneg_right (show 8*T/p^2 ≤ A from le_max_right ..) hL'.le)
    field_simp
    linarith

theorem Uniform.subset {K U : Set ℝ} (h : Uniform.{u} U) (hK : K ⊆ U) : Uniform.{u} K := by
  obtain ⟨c,A,hc,ha,H⟩ := h
  refine ⟨c,A,hc,ha,?_⟩
  intro Ω m P hP W hw hct hm L hL
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (H W hw hct hm L hL)
  intro ω hω h'
  apply hω
  intro δ p B hd hp hb
  obtain ⟨h1,h2⟩ := h' δ p B hd hp hb
  exact ⟨fun z hz => h1 z (hK hz),fun h => h2 (hK h)⟩

theorem Uniform.union {K U : Set ℝ} (h : Uniform.{u} K) (h' : Uniform.{u} U) :
    Uniform.{u} (K ∪ U) := by
  obtain ⟨c,A,hc,ha,H⟩ := h
  obtain ⟨b,D,hb,hd,H'⟩ := h'
  refine ⟨min c b,A+D,lt_min hc hb,by positivity,?_⟩
  intro Ω m P hP W hw hct hm L hL
  have hL' : 0 ≤ L := by linarith
  rw [add_div]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (H W hw hct hm L (by linarith))
      (H' W hw hct hm L (by linarith))))
  intro ω hω
  by_contra hn
  simp only [mem_union,mem_ofPred_eq,not_or,not_not] at hn
  apply hω
  intro δ p B hδ hp hB
  obtain ⟨h1,h2⟩ := hn.1 δ p B hδ hp hB
  obtain ⟨h3,h4⟩ := hn.2 δ p B hδ hp hB
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left c b) hL'
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right c b) hL'
  exact ⟨fun z hz => hz.elim (fun v => h₁.trans (h1 z v)) (fun v => h₂.trans (h3 z v)),
    fun hz => hz.elim (fun v => h₁.trans (h2 v)) (fun v => h₂.trans (h4 v))⟩

/-- A finite-cover argument allows the mean width or the floor to be random. -/
theorem compact {K : Set ℝ} (hk : IsCompact K) (hpos : K ⊆ Ioi 0) : Uniform.{u} K := by
  have hcover : K ⊆ ⋃ d ∈ Ioi (0:ℝ), band d := by
    intro x hx
    have hp : 0 < x := hpos hx
    exact mem_iUnion₂.mpr ⟨x,hp,by constructor <;> linarith⟩
  obtain ⟨s,hs,hfin,hcov⟩ := hk.elim_finite_subcover_image (fun _ _ => isOpen_Ioo) hcover
  suffices h : Uniform.{u} (⋃ d ∈ s, band d) from h.subset hcov
  clear hcov
  induction s, hfin using Set.Finite.induction_on with
  | empty =>
    simp
    exact (uniform_band (by norm_num : (0:ℝ) < 1)).subset (empty_subset _)
  | @insert i s hi hfin ih =>
    rw [Set.biUnion_insert]
    exact (uniform_band (hs (mem_insert i s))).union
      (ih (fun _ h => hs (mem_insert_of_mem i h)))

end OracleCount.Knot.Free.Refit
