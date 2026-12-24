module
public import HaarRisk.OraclePerturb
public import HaarRisk.GaussianClock
import Mathlib.Tactic

/-! Optimal cost within a prescribed subinterval, and the two directions
of comparison for a fixed frontier of the recursive tree. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

def blockValue (D : ℝ → ℝ → Finset ℝ) (f B : ℝ → ℝ) (m l r : ℝ) :=
  ⨅ T : {T : Tree // T.Valid 0 l r ∧ T.Allowed D l r},
    T.val.fold (fun _ _ _ => 0) (treeCost f B m) l r

variable {T U : Tree} {D : ℝ → ℝ → Finset ℝ} {η l t r : ℝ}

theorem blockValue_nonneg (D : ℝ → ℝ → Finset ℝ) (f B : ℝ → ℝ) (m : ℝ) (hlr : l < r) :
    0 ≤ blockValue D f B m l r := by
  have : Nonempty {T : Tree // T.Valid 0 l r ∧ T.Allowed D l r} := ⟨⟨.leaf,hlr,trivial⟩⟩
  exact le_ciInf fun T => (div_nonneg (sq_nonneg _) (sub_nonneg.mpr hlr.le)).trans
    (increment_le_fold B T.property.1)

theorem blockValue_le (f B : ℝ → ℝ) (m : ℝ) (hv : T.Valid η l r) (ha : T.Allowed D l r) :
    blockValue D f B m l r ≤ T.fold (fun _ _ _ => 0) (treeCost f B m) l r := by
  unfold blockValue
  refine ciInf_le (f := fun U : {U : Tree // U.Valid 0 l r ∧ U.Allowed D l r} =>
    U.val.fold (fun _ _ _ => 0) (treeCost f B m) l r) ?_ ⟨T,hv.zero_balance,ha⟩
  exact ⟨0,forall_mem_range.mpr fun U =>
    (div_nonneg (sq_nonneg _) (sub_nonneg.mpr hv.lt.le)).trans (increment_le_fold B U.property.1)⟩

theorem blockValue_split (f B : ℝ → ℝ) (m : ℝ) (hl : l < t) (hr : t < r) (ht : t ∈ D l r) :
    blockValue D f B m l r ≤ blockValue D f B m l t + blockValue D f B m t r := by
  have : Nonempty {T : Tree // T.Valid 0 l t ∧ T.Allowed D l t} := ⟨⟨.leaf,hl,trivial⟩⟩
  have : Nonempty {T : Tree // T.Valid 0 t r ∧ T.Allowed D t r} := ⟨⟨.leaf,hr,trivial⟩⟩
  apply sub_le_iff_le_add.mp
  apply le_ciInf
  rintro ⟨L,hL,haL⟩
  rw [sub_le_comm]
  apply le_ciInf
  rintro ⟨R,hR,haR⟩
  rw [sub_le_iff_le_add']
  have hv : (Tree.split t L R).Valid 0 l r := ⟨hl,hr,by linarith,by linarith,hL,hR⟩
  have ha : (Tree.split t L R).Allowed D l r := ⟨ht,haL,haR⟩
  simpa only [Tree.fold,zero_add] using blockValue_le f B m hv ha

/-- Force the indicated initial splits and optimize independently on the leaves. -/
theorem blockValue_graft (f B : ℝ → ℝ) (m : ℝ) (hv : T.Valid η l r) (ha : T.Allowed D l r) :
    blockValue D f B m l r ≤ T.fold (fun _ _ _ => 0) (blockValue D f B m) l r := by
  induction T generalizing l r with
  | leaf => exact le_rfl
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    rw [Tree.Allowed] at ha
    obtain ⟨hl,hr,_,_,hL,hR⟩ := hv
    rw [Tree.fold,zero_add]
    exact (blockValue_split f B m hl hr ha.1).trans (add_le_add (ih hL ha.2.1) (jh hR ha.2.2))

/-- Every refinement of the indicated frontier pays at least the sum of
its separate block optima. -/
theorem blockValue_prunes (f B : ℝ → ℝ) (m : ℝ) (hp : Prunes T U)
    (hv : U.Valid η l r) (ha : U.Allowed D l r) :
    T.fold (fun _ _ _ => 0) (blockValue D f B m) l r ≤
      U.fold (fun _ _ _ => 0) (treeCost f B m) l r := by
  induction hp generalizing l r with
  | stop => exact blockValue_le f B m hv ha
  | keep t _ _ ih jh =>
    rw [Tree.Valid] at hv
    rw [Tree.Allowed] at ha
    rw [Tree.fold,Tree.fold,zero_add,zero_add]
    exact add_le_add (ih hv.2.2.2.2.1 ha.2.1) (jh hv.2.2.2.2.2 ha.2.2)

private theorem approximate_graft (f B : ℝ → ℝ) (m : ℝ) (hv : T.Valid η l r)
    (ha : T.Allowed D l r) {ε : ℝ} (he : 0 < ε) :
    ∃ U : Tree, Prunes T U ∧ U.Valid 0 l r ∧ U.Allowed D l r ∧
      U.fold (fun _ _ _ => 0) (treeCost f B m) l r <
        T.fold (fun _ _ _ => 0) (blockValue D f B m) l r + ε := by
  induction T generalizing l r ε with
  | leaf =>
    have : Nonempty {U : Tree // U.Valid 0 l r ∧ U.Allowed D l r} :=
      ⟨⟨.leaf,hv.lt,trivial⟩⟩
    obtain ⟨U,hu⟩ := exists_lt_of_ciInf_lt
      (show blockValue D f B m l r < _ from lt_add_of_pos_right _ he)
    exact ⟨U.val,.stop _,U.property.1,U.property.2,hu⟩
  | split t L R ih jh =>
    rw [Tree.Valid] at hv
    rw [Tree.Allowed] at ha
    obtain ⟨hl,hr,_,_,hL,hR⟩ := hv
    obtain ⟨U,hu,hv,hd,he₁⟩ := ih hL ha.2.1 (half_pos he)
    obtain ⟨V,hv',hw,hd',he₂⟩ := jh hR ha.2.2 (half_pos he)
    refine ⟨.split t U V,.keep t hu hv',⟨hl,hr,by linarith,by linarith,hv,hw⟩,
      ⟨ha.1,hd,hd'⟩,?_⟩
    rw [Tree.fold,Tree.fold,zero_add,zero_add]
    linarith only [he₁,he₂]

/-- Sum of block optima is exactly the infimum over legal continuations. -/
theorem blockValue_extensions (f B : ℝ → ℝ) (m : ℝ) (hv : T.Valid η l r)
    (ha : T.Allowed D l r) :
    T.fold (fun _ _ _ => 0) (blockValue D f B m) l r =
      ⨅ U : {U : Tree // Prunes T U ∧ U.Valid 0 l r ∧ U.Allowed D l r},
        U.val.fold (fun _ _ _ => 0) (treeCost f B m) l r := by
  let I := {U : Tree // Prunes T U ∧ U.Valid 0 l r ∧ U.Allowed D l r}
  obtain ⟨U,hu,hv',ha',_⟩ := approximate_graft f B m hv ha one_pos
  have : Nonempty I := ⟨⟨U,hu,hv',ha'⟩⟩
  have low (V : I) := blockValue_prunes f B m V.property.1 V.property.2.1 V.property.2.2
  refine le_antisymm (le_ciInf low) (le_of_forall_pos_lt_add fun ε he => ?_)
  obtain ⟨V,hp,hw,hd,hc⟩ := approximate_graft f B m hv ha he
  exact (ciInf_le (f := fun V : I => V.val.fold (fun _ _ _ => 0) (treeCost f B m) l r)
    ⟨_,forall_mem_range.mpr low⟩ ⟨V,hp,hw,hd⟩).trans_lt hc

/-- Every finite tree has some positive minimum leaf width. -/
theorem block_countable (D : ℝ → ℝ → Finset ℝ) (l r : ℝ) :
    Countable {T : Tree // T.Valid 0 l r ∧ T.Allowed D l r} := by
  have h : {T : Tree | T.Valid 0 l r ∧ T.Allowed D l r}.Countable := by
    refine (countable_iUnion fun k : ℕ =>
      (floorTrees_finite D 0 (by positivity : 0 < 1/((k:ℝ)+1)) l r).countable).mono ?_
    intro T ht
    obtain ⟨hv,ha⟩ := ht
    have hw : ∀ᶠ k : ℕ in Filter.atTop, ∀ e ∈ T.bins l r, 1/((k:ℝ)+1) ≤ e.2-e.1 := by
      rw [Filter.eventually_all_finset]
      intro e he
      exact tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const
        (sub_pos.mpr (hv.bins_part.proper e he).2.1)
    obtain ⟨k,hk⟩ := hw.exists
    apply mem_iUnion.mpr
    exact ⟨k,hv,ha,hk⟩
  exact h.to_subtype

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ} {A : ℝ → ℝ}

theorem blockValue_measurable (D : ℝ → ℝ → Finset ℝ) (f : ℝ → ℝ) (m l r : ℝ)
    (hx : ∀ t, Measurable (X t)) :
    Measurable (fun ω => blockValue D f (fun t => X t ω) m l r) := by
  have := block_countable D l r
  have h (V : Tree) (a b : ℝ) : Measurable (fun ω =>
      V.fold (fun _ _ _ => 0) (treeCost f (fun t => X t ω) m) a b) := by
    induction V generalizing a b with
    | leaf =>
      simp only [Tree.fold,treeCost]
      exact measurable_const.add ((((hx b).sub (hx a)).pow_const 2).div_const _)
    | split t L R ih jh =>
      simp only [Tree.fold,zero_add]
      exact (ih a t).add (jh t b)
  unfold blockValue
  exact Measurable.iInf fun T => h T.val l r

theorem blockValue_integrable (D : ℝ → ℝ → Finset ℝ) (f : ℝ → ℝ) (m : ℝ)
    (hlr : l < r) (hx : GaussianClock μ X A) :
    Integrable (fun ω => blockValue D f (fun t => X t ω) m l r) μ := by
  have := hx.gaussian.isProbabilityMeasure
  refine ((integrable_const (m^2 * SharpRisk.bias f l r)).add
    ((hx.integrable_sq l r).div_const (r-l))).mono'
    (blockValue_measurable D f m l r hx.measurable).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (blockValue_nonneg _ _ _ _ hlr)]
  exact blockValue_le f (fun t => X t ω) m (T:=.leaf) (η:=0) hlr trivial

end OracleCount.HaarRisk
