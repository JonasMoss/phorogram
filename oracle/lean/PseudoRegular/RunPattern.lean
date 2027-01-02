module

public import PseudoRegular.Chains
import Mathlib.Tactic

/-! # Pair and singleton counts on a knot set without four-term progressions

The accounting works on arbitrary bounded intervals and needs no assumptions
about the spacing between distinct runs. Two consecutive pairs may share a knot.
-/

noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

variable {Z : Set ℝ} {B D : Bins} {e : ℝ × ℝ}

/-- A set with no nonconstant four-term arithmetic progression. -/
def NoFour (Z : Set ℝ) : Prop :=
  ∀ x d : ℝ, 0 < d → x ∈ Z → x + d ∈ Z → x + 2*d ∈ Z → x + 3*d ∉ Z

/-- Every bin has positive width and both endpoints in Z. -/
def KnotsIn (B : Bins) (Z : Set ℝ) : Prop :=
  ∀ e ∈ B, e.1 < e.2 ∧ e.1 ∈ Z ∧ e.2 ∈ Z

/-- Right-hand bins of equally spaced triples. -/
def pairedEnds (B : Bins) : Bins := B.filter fun e => prev e ∈ B

/-- Bins having neither an equal predecessor nor an equal successor. -/
def singleBins (B : Bins) : Bins := runStarts B \ (pairedEnds B).image prev

theorem mem_pairedEnds : e ∈ pairedEnds B ↔ e ∈ B ∧ prev e ∈ B :=
  Finset.mem_filter

theorem mem_singleBins : e ∈ singleBins B ↔
    e ∈ B ∧ prev e ∉ B ∧ (e.2, 2*e.2-e.1) ∉ B := by
  rw [singleBins, Finset.mem_sdiff, mem_runStarts, Finset.mem_image]
  constructor
  · rintro ⟨⟨he,hp⟩,hn⟩
    have h : prev (e.2, 2*e.2-e.1) = e := by simp [prev]
    exact ⟨he,hp,fun hs => hn ⟨_,mem_pairedEnds.mpr ⟨hs,by rw [h]; exact he⟩,h⟩⟩
  · rintro ⟨he,hp,hn⟩
    refine ⟨⟨he,hp⟩,?_⟩
    rintro ⟨f,hf,rfl⟩
    apply hn
    simpa [prev] using (mem_pairedEnds.mp hf).1

/-- Each triple saves one charge, including in long runs. -/
theorem runs_add_pairedEnds (B : Bins) : runs B + (pairedEnds B).card = B.card := by
  rw [runs, runStarts, pairedEnds, add_comm]
  exact Finset.card_filter_add_card_filter_not _

/-- Two distinct triples cannot overlap on a bin. -/
theorem NoFour.pairs (hz : NoFour Z) (hb : KnotsIn B Z) :
    (pairedEnds B).image prev ⊆ runStarts B := by
  intro f hf
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨he,hp⟩ := mem_pairedEnds.mp he
  refine mem_runStarts.mpr ⟨hp,fun hpp => ?_⟩
  obtain ⟨h,h1,h2⟩ := hb e he
  have h3 := (hb _ hp).2.1
  have h4 := (hb _ hpp).2.1
  simp only [prev] at h3 h4
  apply hz _ (e.2-e.1) (sub_pos.mpr h) h4
  · convert h3 using 1; ring
  · convert h1 using 1; ring
  · convert h2 using 1; ring

/-- On such a set every run is either a singleton or a pair. -/
theorem NoFour.runs_eq (hz : NoFour Z) (hb : KnotsIn B Z) :
    2 * runs B = B.card + (singleBins B).card := by
  have hi : Function.Injective prev := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    simp only [prev,Prod.mk.injEq] at he
    exact Prod.ext he.2 (by dsimp; linarith [he.1,he.2])
  have h := Finset.card_sdiff_add_card_eq_card (hz.pairs hb)
  rw [Finset.card_image_of_injective _ hi] at h
  change (singleBins B).card + (pairedEnds B).card = runs B at h
  have := runs_add_pairedEnds B
  omega

/-! ### Infima over arbitrary families of competitors

Use unit price and a common nonnegative excess E (the difference of cube sums
divided by twelve in the thinning problem). Only near-minimizers need witnesses.
-/

variable {A : Set Bins} {E : Bins → ℝ} {m : ℕ}

/-- A family of at least m singleton runs contributes at least m/2 beyond half price. -/
theorem NoFour.forced (hz : NoFour Z) (hb : KnotsIn B Z) (he : 0 ≤ E B)
    (hm : m ≤ (singleBins B).card) :
    E B + B.card + m ≤ 2 * (E B + runs B) := by
  have h : (B.card : ℝ) + m ≤ 2 * runs B := by
    exact_mod_cast (Nat.add_le_add_left hm B.card).trans_eq (hz.runs_eq hb).symm
  linarith

/-- Simultaneous replacements producing m equal pairs may raise the common
excess by m/2 and still save at least m/2 overall. -/
theorem paired_saving (hc : D.card ≤ B.card) (hm : m ≤ (pairedEnds D).card)
    (he : E D ≤ E B + m/2) :
    E D + runs D + m/2 ≤ E B + B.card := by
  have h : (runs D : ℝ) + m ≤ B.card := by
    exact_mod_cast ((Nat.add_le_add_left hm (runs D)).trans_eq (runs_add_pairedEnds D)).trans hc
  linarith

/-- Infimum of excess plus the chosen integer charge. -/
def patternCost (A : Set Bins) (E : Bins → ℝ) (j : Bins → ℕ) : ℝ :=
  ⨅ B : A, E B.val + j B.val

theorem patternCost_le (he : ∀ B ∈ A, 0 ≤ E B) (j : Bins → ℕ) (hb : B ∈ A) :
    patternCost A E j ≤ E B + j B :=
  ciInf_le (f := fun B : A => E B.val + (j B.val : ℝ))
    ⟨0, Set.forall_mem_range.mpr fun B => add_nonneg (he _ B.property) (by positivity)⟩ ⟨B,hb⟩

theorem NoFour.forced_cost (hz : NoFour Z) (ha : ∀ B ∈ A, KnotsIn B Z)
    (he : ∀ B ∈ A, 0 ≤ E B)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ B ∈ A, E B + runs B ≤ patternCost A E runs + ε ∧
      m ≤ (singleBins B).card) :
    patternCost A E Finset.card / 2 + m/2 ≤ patternCost A E runs := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨B,hb,hb',hm⟩ := hf ε hε
  linarith [hz.forced (ha _ hb) (he _ hb) hm,patternCost_le he Finset.card hb]

theorem paired_saving_cost (he : ∀ B ∈ A, 0 ≤ E B)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ B ∈ A, E B + B.card ≤ patternCost A E Finset.card + ε ∧
      ∃ D ∈ A, D.card ≤ B.card ∧ m ≤ (pairedEnds D).card ∧ E D ≤ E B + m/2) :
    patternCost A E runs + m/2 ≤ patternCost A E Finset.card := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨B,_,hb,D,hd,hc,hm,hed⟩ := hs ε hε
  linarith [paired_saving hc hm hed,patternCost_le he runs hd]

/-- The weak comparison needs only the exclusion of four-term progressions. -/
theorem NoFour.pattern_bounds (hz : NoFour Z) (ha : ∀ B ∈ A, KnotsIn B Z)
    (he : ∀ B ∈ A, 0 ≤ E B) (hne : A.Nonempty) :
    patternCost A E Finset.card / 2 ≤ patternCost A E runs ∧
    patternCost A E runs ≤ patternCost A E Finset.card := by
  let : Nonempty A := hne.to_subtype
  constructor
  · refine le_ciInf fun B => ?_
    have hf := hz.forced (ha _ B.property) (he _ B.property) (Nat.zero_le _)
    push_cast at hf
    linarith [patternCost_le he Finset.card B.property]
  · refine le_ciInf fun B => (patternCost_le he runs B.property).trans ?_
    exact add_le_add_right (Nat.cast_le.mpr (runs_le_card _)) _

/-! ### Quantitative margins for the two local tests -/

/-- Skipping a window cannot be nearly optimal even with three extra run
charges. Distances three suffice for either test. -/
theorem pattern_insert (a b : ℝ) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    (a^3 + b^3) / 12 + 4 ≤ (a+b)^3 / 12 := by
  have hp : 9 ≤ a*b := by nlinarith
  have h : 54 ≤ a*b*(a+b) := by nlinarith
  linarith

/-- A long crossing between the second and third windows surrounded by
shorter bins is a singleton. -/
theorem pattern_single (he : e ∈ B) (hl : 5 ≤ e.2-e.1)
    (hn : ∀ f ∈ B, f.2 = e.1 ∨ f.1 = e.2 → f.2-f.1 < 5) :
    e ∈ singleBins B := by
  refine mem_singleBins.mpr ⟨he,fun h => ?_,fun h => ?_⟩
  · have h' := hn _ h (.inl rfl)
    simp only [prev] at h'
    linarith
  · have h' := hn _ h (.inr rfl)
    dsimp at h'
    linarith

/-- Four replacement widths of at most 4.002 and four original widths of
at least 3.998. This corresponds to window radius 0.001. -/
theorem pattern_cube_cost (a b : Fin 4 → ℝ) (ha : ∀ i, 3.998 ≤ a i)
    (hb : ∀ i, b i ≤ 4.002) :
    (∑ i, b i ^ 3) / 12 ≤ (∑ i, a i ^ 3) / 12 + 1/2 := by
  have h1 : ∑ i, b i ^ 3 ≤ ∑ _i : Fin 4, (4.002:ℝ)^3 :=
    Finset.sum_le_sum fun i _ => Odd.strictMono_pow (by decide : Odd 3) |>.monotone (hb i)
  have h2 : ∑ _i : Fin 4, (3.998:ℝ)^3 ≤ ∑ i, a i ^ 3 :=
    Finset.sum_le_sum fun i _ => Odd.strictMono_pow (by decide : Odd 3) |>.monotone (ha i)
  norm_num [Finset.sum_const] at h1 h2
  linarith

/-- Each marked triple yields a distinct saving if the right-hand bins
are distinct. The triples may share endpoints. -/
theorem pattern_triples {ι : Type*} (S : Finset ι) (a b c : ι → ℝ)
    (hab : ∀ i ∈ S, (a i,b i) ∈ B) (hbc : ∀ i ∈ S, (b i,c i) ∈ B)
    (heq : ∀ i ∈ S, b i-a i = c i-b i) (hi : Set.InjOn b S) :
    S.card ≤ (pairedEnds B).card := by
  refine Finset.card_le_card_of_injOn (fun i => (b i,c i)) ?_ ?_
  · intro i h
    refine mem_pairedEnds.mpr ⟨hbc _ h,?_⟩
    have h1 : prev (b i,c i) = (a i,b i) := by
      exact Prod.ext (by simp only [prev]; linarith [heq i h]) rfl
    rw [h1]
    exact hab _ h
  · intro i h j k hij
    exact hi h k (congrArg Prod.fst hij)

end OracleCount.PseudoRegular
