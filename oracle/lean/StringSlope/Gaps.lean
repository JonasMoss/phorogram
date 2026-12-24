module

public import StringSlope.Blocks

/-! # Permuting the gaps

y is a sorted sample, D y are its gaps, and the observations p, …, q are those in an interval I. A
permutation of the gaps between them preserves Lebesgue measure and the other observations. So if the
density is constant on I, the gaps are in random order, and `run_count` bounds the probability of a
run of length K (`run_region`). -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringSlope

variable {n K : ℕ}

/-- The gaps. The first one is y 0. -/
def gaps (y : Fin n → ℝ) (l : Fin n) : ℝ :=
  y l - if h : l.val = 0 then 0 else y ⟨l.val-1, by omega⟩

/-- The sums of the gaps. -/
def sums (d : Fin n → ℝ) (l : Fin n) : ℝ := ∑ r ∈ Finset.univ.filter (· ≤ l), d r

theorem sums_step (d : Fin n → ℝ) (l : Fin n) :
    sums d l = d l + if h : l.val = 0 then 0 else sums d ⟨l.val-1, by omega⟩ := by
  have : (Finset.univ.filter (· ≤ l) : Finset (Fin n)) =
      insert l (Finset.univ.filter (· < l)) := by
    ext r; simp [le_iff_eq_or_lt]
  rw [sums, this, Finset.sum_insert (by simp)]
  congr 1
  split_ifs with h
  · refine Finset.sum_eq_zero fun r hr => ?_
    have := (Finset.mem_filter.mp hr).2
    rw [Fin.lt_def] at this; omega
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]; omega

theorem gaps_sums (d : Fin n → ℝ) : gaps (sums d) = d := by
  funext l; rw [gaps, sums_step]; ring

theorem sums_gaps (y : Fin n → ℝ) : sums (gaps y) = y := by
  funext ⟨l, hl⟩
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    rw [sums_step, gaps]
    by_cases h : l = 0
    · simp [h]
    · simp only [h, dite_false]
      rw [ih (l-1) (by omega) (by omega)]; ring

/-- The sums as a linear equivalence. -/
def sumEquiv (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun := sums
  invFun := gaps
  left_inv := gaps_sums
  right_inv := sums_gaps
  map_add' x y := by funext l; simp [sums, Finset.sum_add_distrib]
  map_smul' c x := by funext l; simp [sums, Finset.mul_sum]

/-- Permute the gaps of y. -/
def shuffle (π : Equiv.Perm (Fin n)) (y : Fin n → ℝ) : Fin n → ℝ := sums (gaps y ∘ π)

theorem gaps_shuffle (π : Equiv.Perm (Fin n)) (y : Fin n → ℝ) :
    gaps (shuffle π y) = gaps y ∘ π := gaps_sums _

theorem gaps_measurable : Measurable (gaps (n := n)) :=
  (LinearMap.continuous_of_finiteDimensional (sumEquiv n).symm.toLinearMap).measurable

theorem sums_measurable : Measurable (sums (n := n)) :=
  (LinearMap.continuous_of_finiteDimensional (sumEquiv n).toLinearMap).measurable

theorem volume_measurePreserving_pi_perm (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun d : Fin n → ℝ => d ∘ π) := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) π.symm
  convert h using 1
  funext d l
  have := Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℝ) π.symm d (π l)
  rw [Equiv.symm_apply_apply] at this
  exact this.symm

theorem shuffle_pres (π : Equiv.Perm (Fin n)) : MeasurePreserving (shuffle π) := by
  have hp : MeasurePreserving (fun d : Fin n → ℝ => d ∘ π) :=
    volume_measurePreserving_pi_perm π
  have hS := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin n → ℝ))
    (sumEquiv n).isUnit_det'.ne_zero
  have hD := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin n → ℝ))
    (sumEquiv n).symm.isUnit_det'.ne_zero
  have hS' : Measure.map sums (volume : Measure (Fin n → ℝ)) = _ := hS
  have hD' : Measure.map gaps (volume : Measure (Fin n → ℝ)) = _ := hD
  refine ⟨sums_measurable.comp (hp.measurable.comp gaps_measurable), ?_⟩
  have e : shuffle π = sums ∘ (fun d : Fin n → ℝ => d ∘ π) ∘ gaps := rfl
  rw [e, ← Measure.map_map sums_measurable (hp.measurable.comp gaps_measurable),
    ← Measure.map_map hp.measurable gaps_measurable, hD', Measure.map_smul, hp.map_eq,
    Measure.map_smul, hS', smul_smul, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, ← mul_inv]
  have := LinearEquiv.det_symm_mul_det (sumEquiv n)
  · rw [this]; simp
  · exact sums_measurable.aemeasurable
  · exact hp.measurable.aemeasurable

/-! ### The observations p, …, q -/

/-- The labels of the gaps between the observations p, …, q. -/
def labels (n p q : ℕ) : List (Fin n) := (List.finRange n).filter fun r => p < r.val ∧ r.val ≤ q

theorem mem_labels {p q : ℕ} {r : Fin n} : r ∈ labels n p q ↔ p < r.val ∧ r.val ≤ q := by
  simp [labels]

theorem labels_nodup (n p q : ℕ) : (labels n p q).Nodup := (List.nodup_finRange n).filter _

theorem labels_length_le (n p q : ℕ) : (labels n p q).length ≤ n :=
  (List.length_filter_le _ _).trans (by simp)

/-- The sorted samples whose observations in I are p, …, q. -/
def region (n : ℕ) (I : Set ℝ) (p q : ℕ) : Set (Fin n → ℝ) :=
  {y | StrictMono y ∧ ∀ l : Fin n, y l ∈ I ↔ p ≤ l.val ∧ l.val ≤ q}

/-- A permutation that moves only the gaps between p and q. -/
def Inner (p q : ℕ) (π : Equiv.Perm (Fin n)) : Prop := ∀ r, r ∉ labels n p q → π r = r

theorem Inner.mem {p q : ℕ} {π : Equiv.Perm (Fin n)} (h : Inner p q π) {r : Fin n} :
    π r ∈ labels n p q ↔ r ∈ labels n p q := by
  by_contra! hc
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h r h2] at h1; exact h2 h1
  · have := π.injective (h _ h1); rw [this] at h1; exact h1 h2

theorem gaps_pos {y : Fin n → ℝ} : StrictMono y ↔ ∀ l : Fin n, l.val ≠ 0 → 0 < gaps y l := by
  constructor
  · intro h l hl
    simp only [gaps, hl, dite_false, sub_pos]
    exact h (Fin.lt_def.mpr (by simp only; omega))
  · intro h
    have key (k : ℕ) : ∀ i j : Fin n, i.val + k + 1 = j.val → y i < y j := by
      induction k with
      | zero =>
        intro i j hij
        have := h j (by omega)
        simp only [gaps, show j.val ≠ 0 by omega, dite_false, sub_pos] at this
        convert this using 2; ext; simp only; omega
      | succ k ih =>
        intro i j hij
        have h1 := ih i ⟨j.val-1, by omega⟩ (by simp only; omega)
        have := h j (by omega)
        simp only [gaps, show j.val ≠ 0 by omega, dite_false, sub_pos] at this
        exact h1.trans this
    intro i j hij
    exact key (j.val - i.val - 1) i j (by rw [Fin.lt_def] at hij; omega)

theorem shuffle_outside {p q : ℕ} {π : Equiv.Perm (Fin n)} (h : Inner p q π) (y : Fin n → ℝ)
    {l : Fin n} (hl : l.val ≤ p ∨ q ≤ l.val) : shuffle π y l = y l := by
  conv_rhs => rw [← sums_gaps y]
  rw [shuffle, sums, sums]
  refine Finset.sum_equiv π (fun r => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hr : r ∈ labels n p q
  · have h1 := mem_labels.mp hr
    have h2 := mem_labels.mp (h.mem.mpr hr)
    simp only [Fin.le_def]; omega
  · rw [h r hr]

theorem shuffle_region {u v : ℝ} {p q : ℕ} {π : Equiv.Perm (Fin n)} (h : Inner p q π)
    {y : Fin n → ℝ} (hy : y ∈ region n (Icc u v) p q) : shuffle π y ∈ region n (Icc u v) p q := by
  have hm : StrictMono (shuffle π y) := by
    refine gaps_pos.mpr fun l hl => ?_
    rw [gaps_shuffle]
    refine gaps_pos.mp hy.1 _ fun h0 => hl ?_
    have h1 : π l ∉ labels n p q := fun h2 => by have := mem_labels.mp h2; omega
    have h2 : l ∉ labels n p q := fun h2 => h1 (h.mem.mpr h2)
    rwa [h l h2] at h0
  refine ⟨hm, fun l => ?_⟩
  by_cases hl : l.val ≤ p ∨ q ≤ l.val
  · rw [shuffle_outside h y hl]; exact hy.2 l
  · push Not at hl
    refine iff_of_true ?_ ⟨hl.1.le, hl.2.le⟩
    by_cases hq : q < n
    · have h1 := (hy.2 ⟨p, by omega⟩).mpr ⟨le_rfl, by simp only; omega⟩
      have h2 := (hy.2 ⟨q, hq⟩).mpr ⟨by simp only; omega, le_rfl⟩
      have h3 := hm.monotone (show (⟨p, by omega⟩ : Fin n) ≤ l from Fin.le_def.mpr hl.1.le)
      have h4 := hm.monotone (show l ≤ (⟨q, hq⟩ : Fin n) from Fin.le_def.mpr hl.2.le)
      rw [shuffle_outside h y (l := ⟨p, by omega⟩) (.inl (le_refl p))] at h3
      rw [shuffle_outside h y (l := ⟨q, hq⟩) (.inr (le_refl q))] at h4
      exact ⟨h1.1.trans h3, h4.trans h2.2⟩
    · -- compare with the last observation
      have hn : 0 < n := by omega
      have h1 := (hy.2 ⟨p, by omega⟩).mpr ⟨le_rfl, by simp only; omega⟩
      have h2 := (hy.2 ⟨n-1, by omega⟩).mpr ⟨by simp only; omega, by simp only; omega⟩
      have h3 := hm.monotone (show (⟨p, by omega⟩ : Fin n) ≤ l from Fin.le_def.mpr hl.1.le)
      have h4 := hm.monotone (show l ≤ (⟨n-1, by omega⟩ : Fin n) from
        Fin.le_def.mpr (by simp only; omega))
      rw [shuffle_outside h y (l := ⟨p, by omega⟩) (.inl (le_refl p))] at h3
      have h5 : shuffle π y ⟨n-1, by omega⟩ = y ⟨n-1, by omega⟩ := by
        conv_rhs => rw [← sums_gaps y]
        have e : (Finset.univ.filter (· ≤ (⟨n-1, by omega⟩ : Fin n))) = Finset.univ := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
          omega
        rw [shuffle, sums, sums, e]
        exact Equiv.sum_comp π (gaps y)
      rw [h5] at h4
      exact ⟨h1.1.trans h3, h4.trans h2.2⟩

/-! ### Runs in a sorted sample -/

/-- The gaps between the observations p, …, q contain a run of length K, for the weights s·gap. -/
def HasRun (s : ℝ) (K p q : ℕ) (y : Fin n → ℝ) : Prop :=
  ∃ c ∈ runs (fun r => s * gaps y r) (labels n p q) K, c.all = labels n p q

theorem wt_gaps_measurable (s : ℝ) (b : List (Fin n)) :
    Measurable fun y : Fin n → ℝ => wt (fun r => s * gaps y r) b := by
  induction b with
  | nil => simp [wt]
  | cons a b ih =>
    simp only [wt, List.map_cons, List.sum_cons] at ih ⊢
    exact ((measurable_pi_apply a).comp gaps_measurable |>.const_mul s).add ih

theorem hasRun_measurable (s : ℝ) (K p q : ℕ) :
    MeasurableSet {y : Fin n → ℝ | HasRun s K p q y} := by
  have hw := wt_gaps_measurable (n := n) s
  have hmean (b : List (Fin n)) : Measurable fun y : Fin n → ℝ =>
      mean (fun r => s * gaps y r) b := (hw b).div_const _
  have e : {y : Fin n → ℝ | HasRun s K p q y} = ⋃ c : Cut (Fin n) K,
      {y | c.all = labels n p q ∧ (∀ j, c.2.1 j ≠ [] ∧ ∀ i ≤ (c.2.1 j).length,
        wt (fun r => s * gaps y r) ((c.2.1 j).take i) ≤ i * mean (fun r => s * gaps y r) (c.2.1 j)) ∧
        ∀ i j, i < j → mean (fun r => s * gaps y r) (c.2.1 j) <
          mean (fun r => s * gaps y r) (c.2.1 i)} := by
    ext y
    simp only [HasRun, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨c, ⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨c, h4, h2, fun i j hij => h3 hij⟩
    · rintro ⟨c, h4, h2, h3⟩
      exact ⟨c, ⟨⟨by rw [h4], h2⟩, fun i j hij => h3 i j hij⟩, h4⟩
  rw [e]
  refine MeasurableSet.iUnion fun c => ?_
  simp only [ofPred_and, ofPred_forall]
  refine (MeasurableSet.const _).inter (MeasurableSet.inter ?_ ?_)
  · exact MeasurableSet.iInter fun j => (MeasurableSet.iInter fun _ => MeasurableSet.const _).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        measurableSet_le (hw _) ((hmean _).const_mul _))
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (hmean _) (hmean _)

/-- Almost surely no two means are equal. -/
theorem generic_ae {s : ℝ} (hs : s ≠ 0) (U : List (Fin n)) :
    ∀ᵐ y : Fin n → ℝ, Generic (fun r => s * gaps y r) U := by
  simp only [Generic, ae_all_iff]
  intro A B hAB hA hB
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    ((B.card:ℝ) • ∑ x ∈ A, LinearMap.proj x - (A.card:ℝ) • ∑ x ∈ B, LinearMap.proj x) ∘ₗ
      (sumEquiv n).symm.toLinearMap
  have hφ (y : Fin n → ℝ) : φ y = B.card * ∑ x ∈ A, gaps y x - A.card * ∑ x ∈ B, gaps y x := by
    simp only [φ, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, LinearMap.proj_apply, smul_eq_mul]
    rfl
  obtain ⟨a, ha⟩ := hA
  have hne : LinearMap.ker φ ≠ ⊤ := by
    intro h
    have h1 : φ (sums (Pi.single a 1)) = 0 := by
      have : sums (Pi.single a 1) ∈ LinearMap.ker φ := by rw [h]; trivial
      exact this
    rw [hφ, gaps_sums, Finset.sum_pi_single', Finset.sum_pi_single', ite_eq_left ha,
      ite_eq_left (hAB.1 ha)] at h1
    have h2 := Finset.card_lt_card hAB
    have h3 : (A.card:ℝ) < B.card := by exact_mod_cast h2
    linarith
  have h0 := Measure.addHaar_submodule (volume : Measure (Fin n → ℝ)) _ hne
  refine measure_mono_null (fun y hy => ?_) h0
  simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hy
  change φ y = 0
  rw [hφ]
  simp only [← Finset.mul_sum] at hy
  have : s * (B.card * ∑ x ∈ A, gaps y x - A.card * ∑ x ∈ B, gaps y x) = 0 := by linear_combination hy
  exact (mul_eq_zero.mp this).resolve_left hs

/-- The bound for the probability of a run. -/
def runBound (n K : ℕ) : ℝ := (n+1) * harm n ^ K / K.factorial

theorem harm_nonneg (m : ℕ) : 0 ≤ harm m := Finset.sum_nonneg fun _ _ => by positivity

theorem harm_mono {m m' : ℕ} (h : m ≤ m') : harm m ≤ harm m' :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h) fun _ _ _ => by positivity

theorem runBound_nonneg (n K : ℕ) : 0 ≤ runBound n K := by
  have := harm_nonneg n; unfold runBound; positivity

open Classical in
/-- The share of the permutations of the inner gaps that give a run. -/
theorem shuffle_count {s : ℝ} {p q : ℕ} {y : Fin n → ℝ}
    (hg : Generic (fun r => s * gaps y r) (labels n p q)) :
    (((Finset.univ.filter fun π : Equiv.Perm (Fin n) => Inner p q π).filter
      fun π => HasRun s K p q (shuffle π y)).card : ℝ) ≤
      runBound n K * (Finset.univ.filter fun π : Equiv.Perm (Fin n) => Inner p q π).card := by
  set U := labels n p q
  have hU : U.Nodup := labels_nodup n p q
  set G := Finset.univ.filter fun π : Equiv.Perm (Fin n) => Inner p q π
  have hUm (π : Equiv.Perm (Fin n)) (hπ : Inner p q π) : (U.map π).Perm U := by
    refine (List.perm_ext_iff_of_nodup (hU.map π.injective) hU).mpr fun r => ?_
    rw [List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact hπ.mem.mpr ha
    · intro hr; exact ⟨π.symm r, hπ.mem.mp (by simpa using hr), by simp⟩
  have hinj : ∀ π ∈ G, ∀ π' ∈ G, U.map π = U.map π' → π = π' := by
    intro π h1 π' h2 e
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    ext1 r
    by_cases hr : r ∈ U
    · exact List.map_inj_left.mp e r hr
    · rw [h1' r hr, h2' r hr]
  -- the number of inner permutations
  have hcard : G.card = U.length.factorial := by
    have h1 : G.card = Fintype.card (Equiv.Perm {r // r ∈ U}) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ((Equiv.subtypeEquivRight fun π => ?_).trans
        (Equiv.Perm.subtypeEquivSubtypePerm fun r => r ∈ U).symm)
      simp only [G, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
    rw [h1, Fintype.card_perm]
    congr 1
    rw [Fintype.card_of_subtype U.toFinset (fun r => List.mem_toFinset),
      List.toFinset_card_of_nodup hU]
  have h1 : (G.filter fun π => HasRun s K p q (shuffle π y)).card ≤
      {l | l.Perm U ∧ ∃ c ∈ runs (fun r => s * gaps y r) U K, c.all = l}.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun π => U.map π) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at hπ
      obtain ⟨⟨-, h3⟩, c, hc, e⟩ := hπ
      refine ⟨hUm π h3, (c.1.map π, fun j => (c.2.1 j).map π, c.2.2.map π), ?_, ?_⟩
      · have hall : Cut.all (c.1.map π, fun j => (c.2.1 j).map π, c.2.2.map π) = c.all.map π := by
          simp only [Cut.all, List.map_append, List.map_flatten, List.map_ofFn]; rfl
        have hw (b : List (Fin n)) : wt (fun r => s * gaps y r) (b.map π) =
            wt (fun r => s * gaps (shuffle π y) r) b := by
          rw [gaps_shuffle]; simp [wt, Function.comp_def]
        have hm (b : List (Fin n)) : mean (fun r => s * gaps y r) (b.map π) =
            mean (fun r => s * gaps (shuffle π y) r) b := by rw [mean, hw, mean, List.length_map]
        refine ⟨⟨by rw [hall, e]; exact hUm π h3, fun j => ⟨by simpa using (hc.1.2 j).1, ?_⟩⟩, ?_⟩
        · intro i hi
          rw [← List.map_take, hw, hm]
          exact (hc.1.2 j).2 i (by simpa using hi)
        · intro i j hij; simp only [hm]; exact hc.2 hij
      · change _ = labels n p q at e
        change _ = List.map π (labels n p q)
        rw [← e]
        simp only [Cut.all, List.map_append, List.map_flatten, List.map_ofFn]; rfl
    · intro π h2 π' h3
      exact hinj π (Finset.mem_filter.mp h2).1 π' (Finset.mem_filter.mp h3).1
    · exact (U.permutations.toFinset.finite_toSet).subset fun l hl => by simpa using hl.1
  have h2 := run_count (K := K) hU hg
  rw [hcard]
  refine (Nat.cast_le.mpr h1).trans (h2.trans ?_)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hl : U.length ≤ n := labels_length_le n p q
  have := harm_nonneg U.length
  unfold runBound
  gcongr
  exact harm_mono hl

open Classical in
/-- **A run is rare in every region where the density is constant.** -/
theorem run_region {s u v : ℝ} (hs : s ≠ 0) {g : ℝ → ℝ≥0∞} (hgm : Measurable g) {c : ℝ≥0∞}
    (hc : ∀ x ∈ Icc u v, g x = c) (p q : ℕ) (hR : MeasurableSet (region n (Icc u v) p q)) :
    ∫⁻ y in region n (Icc u v) p q ∩ {y | HasRun s K p q y}, ∏ l, g (y l) ≤
      ENNReal.ofReal (runBound n K) * ∫⁻ y in region n (Icc u v) p q, ∏ l, g (y l) := by
  set R := region n (Icc u v) p q
  set A := {y : Fin n → ℝ | HasRun s K p q y}
  have hA : MeasurableSet A := hasRun_measurable s K p q
  set G := Finset.univ.filter fun π : Equiv.Perm (Fin n) => Inner p q π
  let w (y : Fin n → ℝ) : ℝ≥0∞ := ∏ l, g (y l)
  have hw : Measurable w := Finset.measurable_fun_prod _ fun l _ => hgm.comp (measurable_pi_apply l)
  have hwR (π : Equiv.Perm (Fin n)) (hπ : Inner p q π) (y) (hy : y ∈ R) : w (shuffle π y) = w y := by
    refine Finset.prod_congr rfl fun l _ => ?_
    by_cases hl : l.val ≤ p ∨ q ≤ l.val
    · rw [shuffle_outside hπ y hl]
    · push Not at hl
      have h1 : p ≤ l.val ∧ l.val ≤ q := ⟨hl.1.le, hl.2.le⟩
      rw [hc _ ((hy.2 l).mpr h1), hc _ (((shuffle_region hπ hy).2 l).mpr h1)]
  have hinv (π : Equiv.Perm (Fin n)) (hπ : Inner p q π) : Inner p q π.symm := fun r hr =>
    π.symm_apply_eq.mpr (hπ r hr).symm
  have hsh (π : Equiv.Perm (Fin n)) (y : Fin n → ℝ) : shuffle π.symm (shuffle π y) = y := by
    rw [shuffle, gaps_shuffle]
    conv_rhs => rw [← sums_gaps y]
    congr 1; funext r; simp
  have key (π) (hπ : π ∈ G) : ∫⁻ y in R ∩ A, w y = ∫⁻ y in R, (shuffle π ⁻¹' A).indicator w y := by
    have hπ' := (Finset.mem_filter.mp hπ).2
    rw [← lintegral_indicator (hR.inter hA), ← lintegral_indicator hR,
      ← (shuffle_pres π).lintegral_comp (hw.indicator (hR.inter hA))]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ R
    · rw [indicator_of_mem hy]
      by_cases hyA : shuffle π y ∈ A
      · rw [indicator_of_mem (show y ∈ shuffle π ⁻¹' A from hyA),
          indicator_of_mem (show shuffle π y ∈ R ∩ A from ⟨shuffle_region hπ' hy, hyA⟩), hwR π hπ' y hy]
      · rw [indicator_of_notMem (show y ∉ shuffle π ⁻¹' A from hyA),
          indicator_of_notMem (show shuffle π y ∉ R ∩ A from fun h => hyA h.2)]
    · rw [indicator_of_notMem hy, indicator_of_notMem]
      intro h
      have := shuffle_region (hinv π hπ') h.1
      rw [hsh] at this; exact hy this
  have hG0 : (G.card : ℝ≥0∞) ≠ 0 := by
    have : (1 : Equiv.Perm (Fin n)) ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
    exact_mod_cast (Finset.card_pos.mpr ⟨_, this⟩).ne'
  have hsum : (G.card : ℝ≥0∞) * ∫⁻ y in R ∩ A, w y ≤
      G.card * (ENNReal.ofReal (runBound n K) * ∫⁻ y in R, w y) := by
    calc (G.card : ℝ≥0∞) * ∫⁻ y in R ∩ A, w y
        = ∑ π ∈ G, ∫⁻ y in R, (shuffle π ⁻¹' A).indicator w y := by
          rw [← Finset.sum_congr rfl key, Finset.sum_const, nsmul_eq_mul]
      _ = ∫⁻ y in R, ∑ π ∈ G, (shuffle π ⁻¹' A).indicator w y :=
          (lintegral_finsetSum _ fun π _ => hw.indicator ((shuffle_pres π).measurable hA)).symm
      _ ≤ ∫⁻ y in R, (G.card * ENNReal.ofReal (runBound n K)) * w y := by
          refine lintegral_mono_ae (ae_restrict_of_ae ?_)
          filter_upwards [generic_ae hs (labels n p q)] with y hy
          have h1 := shuffle_count (K := K) hy
          have e : ∑ π ∈ G, (shuffle π ⁻¹' A).indicator w y =
              ((G.filter fun π => HasRun s K p q (shuffle π y)).card : ℝ≥0∞) * w y := by
            rw [← nsmul_eq_mul, ← Finset.sum_const,
              Finset.sum_filter (fun π => HasRun s K p q (shuffle π y))]
            refine Finset.sum_congr rfl fun π _ => ?_
            simp only [indicator_apply, mem_preimage, A, mem_ofPred_eq]
          rw [e]
          gcongr
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (G.card),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm (G.card:ℝ)]
          exact ENNReal.ofReal_le_ofReal h1
      _ = _ := by rw [lintegral_const_mul _ hw, mul_assoc]
  exact (ENNReal.mul_le_mul_iff_right hG0 (ENNReal.natCast_ne_top _)).mp hsum

end OracleCount.StringSlope
