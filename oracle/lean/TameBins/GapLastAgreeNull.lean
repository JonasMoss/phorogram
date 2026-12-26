module

public import TameBins.GapLastEmpty
import Mathlib.Tactic

/-!
# Null sets of samples

The loss of a list of knots is a sum of terms `L c (X i) (X j)` over the knots at observations, where
`c` are the contents between them. The indices `j` and the contents `c` are the *type* of the list. For
two types that differ in the first step the losses are equal only on a null set of samples.

* The two first steps end at different observations, or the contents have different sums (`null_jump`,
  `null_sum`): move the observation at the end of the first step. The difference of the losses is
  analytic in its place, and it is not bounded near the start.
* The contents are different, but with the same sum: then the losses of the first steps are equal, and
  this is a null set in the plane (`null_pair`).

Zeros of an analytic function are isolated. So a set of zeros does not meet its small translates in one
coordinate (`null_right`), and we need neither Fubini nor analytic functions of several variables.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Last.Types

variable {n : ℕ} {Z : Set ℝ} {L : List ℕ → ℝ → ℝ → ℝ} {X : Fin n → ℝ} {i o m : Fin n}
  {c c' d d' : List ℕ} {a b α β γ x₀ : ℝ} {k h : ℝ → ℝ}

/-! ### Moving one observation -/

/-- A set that does not contain small translates of its points to the right, in one coordinate. -/
theorem null_right {N : Set (Fin n → ℝ)} (hN : MeasurableSet N) (o : Fin n)
    (h : ∀ X ∈ N, ∀ᶠ x in 𝓝[>] (X o), Function.update X o x ∉ N) : volume N = 0 := by
  have e (X : Fin n → ℝ) (t : ℝ) : X + Pi.single o (1 * t) = Function.update X o (X o + t) := by
    funext j
    by_cases hj : j = o
    · subst hj; simp
    · simp [hj]
  let E (K : ℕ) : Set (Fin n → ℝ) :=
    N ∩ ⋂ t : ℚ, {X | 0 < t → t < 1 / (K + 1) → X + Pi.single o (1 * (t : ℝ)) ∉ N}
  have hE (K) : volume (E K) = 0 := by
    refine FreeCuts.null_of_shift (hN.inter (MeasurableSet.iInter fun t => ?_)) o 1 K
      fun X hX t h1 h2 h3 => mem_iInter.1 hX.2 t h1 h2 h3.1
    by_cases ht : 0 < t ∧ t < 1 / (K + 1)
    · simp only [ht.1, ht.2, forall_const]
      exact (hN.preimage (measurable_id.add_const _)).compl
    · have e : {X : Fin n → ℝ | 0 < t → t < 1 / (K + 1) → X + Pi.single o (1 * (t : ℝ)) ∉ N} = univ :=
        eq_univ_of_forall fun X h1 h2 => absurd ⟨h1, h2⟩ ht
      rw [e]; exact .univ
  refine measure_mono_null (fun X hX => ?_) (measure_iUnion_null hE)
  obtain ⟨u, hu, h1⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (h X hX)
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (sub_pos.2 hu)
  refine mem_iUnion.2 ⟨K, hX, mem_iInter.2 fun t h2 h3 => ?_⟩
  have h4 : (0 : ℝ) < t := by exact_mod_cast h2
  have h5 : (t : ℝ) < 1 / (K + 1) := by
    have := (Rat.cast_lt (K := ℝ)).2 h3
    push_cast at this; exact this
  rw [e]
  exact h1 ⟨by linarith, by linarith⟩

/-! ### Analytic functions of one variable -/

/-- A function that is not bounded near `α` has isolated zeros. -/
theorem blow (hk : AnalyticOnNhd ℝ k (Ioo α β)) (hh : AnalyticOnNhd ℝ h (Ico α β))
    (hl : Tendsto (fun x => (x - α) * k x) (𝓝[>] α) (𝓝 γ)) (hγ : γ ≠ 0) (hx : x₀ ∈ Ioo α β) :
    ∀ᶠ x in 𝓝[>] x₀, k x + h x ≠ 0 := by
  by_contra H
  have H : ∃ᶠ x in 𝓝[>] x₀, k x + h x = 0 := H
  have h1 := H.filter_mono (nhdsWithin_mono (t := {x₀}ᶜ) _ fun x hx => (ne_of_gt hx))
  have h2 := (hk.add (hh.mono Ioo_subset_Ico_self)).eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_Ioo hx h1
  have hαβ : α < β := hx.1.trans hx.2
  have h3 : Tendsto (fun x => (x - α) * h x) (𝓝[>] α) (𝓝 0) := by
    have : ContinuousAt (fun x => (x - α) * h x) α :=
      (continuousAt_id.sub continuousAt_const).mul (hh α (left_mem_Ico.2 hαβ)).continuousAt
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun x => (x - α) * k x + (x - α) * h x) (𝓝[>] α) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hαβ] with x hx
    have := h2 hx
    simp only [Pi.add_apply, Pi.zero_apply] at this
    rw [← mul_add, this, mul_zero]
  exact hγ (by simpa using tendsto_nhds_unique (hl.add h3) h4)

/-- What is used of the least losses. -/
structure Losses (Z : Set ℝ) (L : List ℕ → ℝ → ℝ → ℝ) (n : ℕ) : Prop where
  size : 0 < n
  isOpen : IsOpen Z
  ord : Z.OrdConnected
  anal : ∀ c, Full c → AnalyticOnNhd ℝ (fun z : ℝ × ℝ => L c z.1 z.2)
    {z | z.1 ∈ Z ∧ z.2 ∈ Z ∧ z.1 < z.2}
  lim : ∀ c, Full c → ∀ a ∈ Z, Tendsto (fun x => (x - a) * L c a x) (𝓝[>] a)
    (𝓝 ((c.sum : ℝ) ^ 2 / n ^ 2))
  diff : ∀ c c', Full c → Full c' → (∀ a ∈ Z, ∀ b ∈ Z, a < b → L c a b = L c' a b) → c = c'

theorem anal_left {G : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hG : AnalyticOnNhd ℝ G U) (b : ℝ) :
    AnalyticOnNhd ℝ (fun a => G (a, b)) {a | (a, b) ∈ U} := fun a ha =>
  (hG (a, b) ha).comp (f := fun a => (a, b)) (AnalyticAt.prod analyticAt_id analyticAt_const)

theorem anal_right {G : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hG : AnalyticOnNhd ℝ G U) (a : ℝ) :
    AnalyticOnNhd ℝ (fun b => G (a, b)) {b | (a, b) ∈ U} := fun b hb =>
  (hG (a, b) hb).comp (f := fun b => (a, b)) (AnalyticAt.prod analyticAt_const analyticAt_id)

/-! ### Two observations -/

theorem isOpen_pairs (hZ : IsOpen Z) : IsOpen {z : ℝ × ℝ | z.1 ∈ Z ∧ z.2 ∈ Z ∧ z.1 < z.2} :=
  (hZ.preimage continuous_fst).inter ((hZ.preimage continuous_snd).inter
    (isOpen_lt continuous_fst continuous_snd))

theorem zeros_meas {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {F : E → ℝ} {U : Set E} (hU : IsOpen U) (hF : ContinuousOn F U) :
    MeasurableSet {x | x ∈ U ∧ F x = 0} := by
  have h1 := hF.isOpen_inter_preimage hU (isOpen_compl_singleton (x := (0 : ℝ)))
  convert hU.measurableSet.diff h1.measurableSet using 1
  ext x
  simp only [mem_ofPred_eq, Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_compl_iff,
    mem_singleton_iff, not_and, not_not]
  exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 h.1⟩⟩

/-- **The zeros of an analytic function of two observations.** One variable at a time is enough. -/
theorem null_two {G : ℝ × ℝ → ℝ} (hZ : IsOpen Z) (hZ' : Z.OrdConnected)
    (hG : AnalyticOnNhd ℝ G {z | z.1 ∈ Z ∧ z.2 ∈ Z ∧ z.1 < z.2}) {a₁ b₁ : ℝ} (h1 : a₁ ∈ Z)
    (h2 : b₁ ∈ Z) (h12 : a₁ < b₁) (hne : G (a₁, b₁) ≠ 0) (hio : i ≠ o) :
    volume {X : Fin n → ℝ | (X i ∈ Z ∧ X o ∈ Z ∧ X i < X o) ∧ G (X i, X o) = 0} = 0 := by
  set U : Set (ℝ × ℝ) := {z | z.1 ∈ Z ∧ z.2 ∈ Z ∧ z.1 < z.2}
  have hU : IsOpen U := isOpen_pairs hZ
  set N : Set (Fin n → ℝ) := {X | (X i ∈ Z ∧ X o ∈ Z ∧ X i < X o) ∧ G (X i, X o) = 0}
  have hN : MeasurableSet N := (zeros_meas hU hG.continuousOn).preimage
    (f := fun X : Fin n → ℝ => (X i, X o)) ((measurable_pi_apply i).prodMk (measurable_pi_apply o))
  -- the zeros in one variable
  have zl {a₀ b : ℝ} (h0 : (a₀, b) ∈ U) (hf : ∃ᶠ x in 𝓝[≠] a₀, G (x, b) = 0) {a : ℝ}
      (ha : (a, b) ∈ U) : G (a, b) = 0 := by
    have hp : IsPreconnected {a | (a, b) ∈ U} := by
      have : {a | (a, b) ∈ U} = Z ∩ Iio b := by
        ext a; exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h0.2.1, h.2⟩⟩
      rw [this]; exact (hZ'.inter ordConnected_Iio).isPreconnected
    exact (anal_left hG b).eqOn_zero_of_preconnected_of_frequently_eq_zero hp h0 hf ha
  have zr {a b₀ : ℝ} (h0 : (a, b₀) ∈ U) (hf : ∃ᶠ x in 𝓝[≠] b₀, G (a, x) = 0) {b : ℝ}
      (hb : (a, b) ∈ U) : G (a, b) = 0 := by
    have hp : IsPreconnected {b | (a, b) ∈ U} := by
      have : {b | (a, b) ∈ U} = Z ∩ Ioi a := by
        ext b; exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨h0.1, h.1, h.2⟩⟩
      rw [this]; exact (hZ'.inter ordConnected_Ioi).isPreconnected
    exact (anal_right hG a).eqOn_zero_of_preconnected_of_frequently_eq_zero hp h0 hf hb
  let B : Set ℝ := {b | ∀ a, (a, b) ∈ U → G (a, b) = 0}
  have hB : MeasurableSet B := by
    have h3 := isOpenMap_snd _ (hG.continuousOn.isOpen_inter_preimage hU
      (isOpen_compl_singleton (x := (0 : ℝ))))
    convert h3.measurableSet.compl using 1
    ext b
    simp only [B, mem_ofPred_eq, mem_compl_iff, mem_image, mem_inter_iff, mem_preimage,
      mem_singleton_iff, Prod.exists, exists_eq_right, not_exists, not_and, not_not]
  have hoB : MeasurableSet {X : Fin n → ℝ | X o ∈ B} := hB.preimage (measurable_pi_apply o)
  have right {x₀ : ℝ} {P : ℝ → Prop} (h : ∃ᶠ x in 𝓝[>] x₀, P x) : ∃ᶠ x in 𝓝[≠] x₀, P x :=
    h.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
  have n1 : volume (N \ {X | X o ∈ B}) = 0 := by
    refine null_right (hN.diff hoB) i fun X hX => ?_
    by_contra H
    have H : ∃ᶠ x in 𝓝[>] (X i), Function.update X i x ∈ N \ {X | X o ∈ B} := H
    refine hX.2 fun a ha => zl hX.1.1 (right (H.mono fun x hx => ?_)) ha
    simpa [hio.symm] using hx.1.2
  have n2 : volume (N ∩ {X | X o ∈ B}) = 0 := by
    refine null_right (hN.inter hoB) o fun X hX => ?_
    by_contra H
    have H : ∃ᶠ x in 𝓝[>] (X o), Function.update X o x ∈ N ∩ {X | X o ∈ B} := H
    obtain ⟨⟨⟨x1, x2, x3⟩, -⟩, -⟩ := hX
    have left {a b : ℝ} (ha : a < X o) (hab : (a, b) ∈ U) : G (a, b) = 0 := by
      refine zr (b₀ := X o) ⟨hab.1, x2, ha⟩ (right ?_) hab
      refine (H.and_eventually self_mem_nhdsWithin).mono fun x hx => ?_
      obtain ⟨⟨h3, h4⟩, h5⟩ := hx
      have h6 : x ∈ B := by simpa using h4
      have h7 : x ∈ Z := by simpa using h3.1.2.1
      exact h6 a ⟨hab.1, h7, ha.trans h5⟩
    refine hne ?_
    by_cases h3 : a₁ < X o
    · exact left h3 ⟨h1, h2, h12⟩
    · have h4 : X i < b₁ := by linarith
      refine zl (a₀ := X i) ⟨x1, h2, h4⟩ (Eventually.frequently ?_) ⟨h1, h2, h12⟩
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [hZ.mem_nhds x1, Iio_mem_nhds x3, Iio_mem_nhds h4] with a h5 h6 h7
      exact left h6 ⟨h5, h2, h7⟩
  exact measure_mono_null (fun X hX => by
    by_cases h : X o ∈ B
    exacts [.inr ⟨hX, h⟩, .inl ⟨hX, h⟩]) (measure_union_null n1 n2)

theorem null_pair (hL : Losses Z L n) (hc : Full c) (hc' : Full c') (hne : c ≠ c') (hio : i ≠ o) :
    volume {X : Fin n → ℝ | (X i ∈ Z ∧ X o ∈ Z ∧ X i < X o) ∧
      L c (X i) (X o) - L c' (X i) (X o) = 0} = 0 := by
  obtain ⟨a, ha, b, hb, hab, h⟩ : ∃ a ∈ Z, ∃ b ∈ Z, a < b ∧ L c a b ≠ L c' a b := by
    by_contra! H
    exact hne (hL.diff c c' hc hc' H)
  exact null_two hL.isOpen hL.ord ((hL.anal c hc).sub (hL.anal c' hc')) ha hb hab (sub_ne_zero.2 h) hio

/-! ### Types of lists -/

/-- The loss of the lists of the type `t` that start at `X i`. -/
def val (L : List ℕ → ℝ → ℝ → ℝ) (X : Fin n → ℝ) : Fin n → List (List ℕ × Fin n) → ℝ
  | _, [] => 0
  | i, (c, o) :: t => L c (X i) (X o) + val L X o t

/-- The type `t` occurs in the sample `X`. -/
def Valid (Z : Set ℝ) (X : Fin n → ℝ) : Fin n → List (List ℕ × Fin n) → Prop
  | i, [] => X i ∈ Z
  | i, (c, o) :: t => X i ∈ Z ∧ X i < X o ∧ Full c ∧ Valid Z X o t

variable {t t' : List (List ℕ × Fin n)}

theorem Valid.mem : ∀ {t} {i : Fin n}, Valid Z X i t → X i ∈ Z
  | [], _, h => h
  | _ :: _, _, h => h.1

theorem Valid.lt : ∀ {t} {i : Fin n}, Valid Z X i t → ∀ s ∈ t, X i < X s.2
  | [], _, _ => by simp
  | (c, o) :: t, i, h => by
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    exacts [h.2.1, h.2.1.trans (Valid.lt h.2.2.2 s hs)]

theorem isOpen_valid (hZ : IsOpen Z) : ∀ (t) (i : Fin n), IsOpen {X | Valid Z X i t}
  | [], i => hZ.preimage (continuous_apply i)
  | (c, o) :: t, i => by
    by_cases hc : Full c
    · have := (hZ.preimage (continuous_apply (A := fun _ : Fin n => ℝ) i)).inter
        ((isOpen_lt (continuous_apply i) (continuous_apply o)).inter (isOpen_valid hZ t o))
      convert this using 1
      ext X
      simp only [Valid, hc, true_and]; rfl
    · have e : {X : Fin n → ℝ | Valid Z X i ((c, o) :: t)} = ∅ :=
        eq_empty_of_forall_notMem fun X hX => hc hX.2.2.1
      rw [e]; exact isOpen_empty

theorem continuousOn_val (hL : Losses Z L n) : ∀ (t) (i : Fin n),
    ContinuousOn (fun X => val L X i t) {X | Valid Z X i t}
  | [], _ => continuousOn_const
  | (c, o) :: t, i => by
    refine ContinuousOn.add ?_ ((continuousOn_val hL t o).mono fun X hX => hX.2.2.2)
    intro X hX
    refine (((hL.anal c hX.2.2.1).continuousOn.continuousAt ((isOpen_pairs hL.isOpen).mem_nhds
      (x := (X i, X o)) ⟨hX.1, hX.2.2.2.mem, hX.2.1⟩)).comp
      (f := fun X : Fin n → ℝ => (X i, X o)) ?_).continuousWithinAt
    exact ((continuous_apply i).prodMk (continuous_apply o)).continuousAt

theorem val_update {x : ℝ} : ∀ (t) (i : Fin n), i ≠ o → (∀ s ∈ t, s.2 ≠ o) →
    val L (Function.update X o x) i t = val L X i t
  | [], _, _, _ => rfl
  | (c, j) :: t, i, hi, h => by
    have hj : j ≠ o := h (c, j) (by simp)
    simp only [val, Function.update_of_ne hi, Function.update_of_ne hj]
    rw [val_update t j hj fun s hs => h s (List.mem_cons_of_mem _ hs)]

/-- The types with the same loss are a measurable set of samples. -/
theorem equal_meas (hL : Losses Z L n) (t t' : List (List ℕ × Fin n)) (i : Fin n)
    {W : Set (Fin n → ℝ)} (hW : IsOpen W) : MeasurableSet
      {X | X ∈ {X | Valid Z X i t} ∩ {X | Valid Z X i t'} ∩ W ∧ val L X i t - val L X i t' = 0} :=
  zeros_meas (((isOpen_valid hL.isOpen t i).inter (isOpen_valid hL.isOpen t' i)).inter hW)
    (((continuousOn_val hL t i).mono (inter_subset_left.trans inter_subset_left)).sub
      ((continuousOn_val hL t' i).mono (inter_subset_left.trans inter_subset_right)))

theorem anal_first (hL : Losses Z L n) (hc : Full c) {a b : ℝ} (ha : a ∈ Z) (hb : b ∈ Z) :
    AnalyticOnNhd ℝ (fun x => L c a x) (Ioo a b) :=
  (anal_right (hL.anal c hc) a).mono fun _ hx => ⟨ha, hL.ord.out ha hb ⟨hx.1.le, hx.2.le⟩, hx.1⟩

theorem anal_second (hL : Losses Z L n) (hc : Full c) {a b : ℝ} (ha : a ∈ Z) (hb : b ∈ Z) :
    AnalyticOnNhd ℝ (fun x => L c x b) (Ico a b) :=
  (anal_left (hL.anal c hc) b).mono fun _ hx => ⟨hL.ord.out ha hb ⟨hx.1, hx.2.le⟩, hb, hx.2⟩

/-- **The first steps end at different observations.** -/
theorem null_jump (hL : Losses Z L n) (i : Fin n) (c : List ℕ) (o : Fin n) (d : List ℕ) (m : Fin n)
    (t : List (List ℕ × Fin n)) (c' : List ℕ) (o' : Fin n) (t' : List (List ℕ × Fin n)) :
    volume {X : Fin n → ℝ | X ∈ {X | Valid Z X i ((c, o) :: (d, m) :: t)} ∩
      {X | Valid Z X i ((c', o') :: t')} ∩ {X | X o < X o'} ∧
        val L X i ((c, o) :: (d, m) :: t) - val L X i ((c', o') :: t') = 0} = 0 := by
  refine null_right (equal_meas hL _ _ i (isOpen_lt (continuous_apply o) (continuous_apply o'))) o
    fun X ⟨⟨⟨h, h'⟩, hoo⟩, _⟩ => ?_
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  have hoo : X o < X o' := hoo
  have ne {j : Fin n} (hj : X o < X j) : j ≠ o := fun e => by rw [e] at hj; exact lt_irrefl _ hj
  have hio : i ≠ o := fun e => by rw [e] at a2; exact lt_irrefl _ a2
  have hsum : ((c.sum : ℝ) ^ 2 / n ^ 2) ≠ 0 := by
    have : 0 < c.sum := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil c a3.1
      exact (a3.2 x hx).trans_le (List.single_le_sum (by simp) x hx)
    have := hL.size
    positivity
  have key := blow (β := X m) (x₀ := X o) (anal_first hL a3 a1 a7.mem)
    ((anal_second hL a6 a1 a7.mem).add (analyticOnNhd_const (v := val L X m t -
      val L X i ((c', o') :: t')))) (hL.lim c a3 _ a1) hsum ⟨a2, a5⟩
  filter_upwards [key] with x hx hX
  refine hx ?_
  have h1 := hX.2
  rw [val_update ((c', o') :: t') i hio fun s hs => ?_] at h1
  · simp only [val, Function.update_self, Function.update_of_ne hio,
      Function.update_of_ne (ne a5)] at h1 ⊢
    rw [val_update t m (ne a5) fun s hs => ne (a5.trans (a7.lt s hs))] at h1
    simp only [Pi.add_apply]
    linarith
  · rcases List.mem_cons.1 hs with rfl | hs
    exacts [ne hoo, ne (hoo.trans (h'.2.2.2.lt s hs))]

/-- **The contents of the first steps have different sums.** -/
theorem null_sum (hL : Losses Z L n) (i : Fin n) (c : List ℕ) (o : Fin n) (d : List ℕ) (m : Fin n)
    (t : List (List ℕ × Fin n)) (c' : List ℕ) (d' : List ℕ) (m' : Fin n)
    (t' : List (List ℕ × Fin n)) (hcc : c.sum ≠ c'.sum) :
    volume {X : Fin n → ℝ | X ∈ {X | Valid Z X i ((c, o) :: (d, m) :: t)} ∩
      {X | Valid Z X i ((c', o) :: (d', m') :: t')} ∩ univ ∧
        val L X i ((c, o) :: (d, m) :: t) - val L X i ((c', o) :: (d', m') :: t') = 0} = 0 := by
  refine null_right (equal_meas hL _ _ i isOpen_univ) o fun X ⟨⟨⟨h, h'⟩, _⟩, _⟩ => ?_
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h
  obtain ⟨-, -, b3, -, b5, b6, b7⟩ := h'
  have ne {j : Fin n} (hj : X o < X j) : j ≠ o := fun e => by rw [e] at hj; exact lt_irrefl _ hj
  have hio : i ≠ o := fun e => by rw [e] at a2; exact lt_irrefl _ a2
  have hsum : ((c.sum : ℝ) ^ 2 / n ^ 2) - ((c'.sum : ℝ) ^ 2 / n ^ 2) ≠ 0 := by
    have h1 : (n : ℝ) ^ 2 ≠ 0 := by have := hL.size; positivity
    rw [← sub_div]
    refine div_ne_zero (sub_ne_zero.2 fun e => hcc ?_) h1
    exact_mod_cast (sq_eq_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).1 e
  have s1 : Ioo (X i) (min (X m) (X m')) ⊆ Ioo (X i) (X m) :=
    Ioo_subset_Ioo_right (min_le_left _ _)
  have s2 : Ioo (X i) (min (X m) (X m')) ⊆ Ioo (X i) (X m') :=
    Ioo_subset_Ioo_right (min_le_right _ _)
  have s3 : Ico (X i) (min (X m) (X m')) ⊆ Ico (X i) (X m) :=
    Ico_subset_Ico_right (min_le_left _ _)
  have s4 : Ico (X i) (min (X m) (X m')) ⊆ Ico (X i) (X m') :=
    Ico_subset_Ico_right (min_le_right _ _)
  have hl : Tendsto (fun x => (x - X i) * (L c (X i) x - L c' (X i) x)) (𝓝[>] (X i))
      (𝓝 ((c.sum : ℝ) ^ 2 / n ^ 2 - (c'.sum : ℝ) ^ 2 / n ^ 2)) := by
    simpa only [mul_sub] using (hL.lim c a3 _ a1).sub (hL.lim c' b3 _ a1)
  have key := blow (β := min (X m) (X m')) (x₀ := X o)
    (((anal_first hL a3 a1 a7.mem).mono s1).sub ((anal_first hL b3 a1 b7.mem).mono s2))
    ((((anal_second hL a6 a1 a7.mem).mono s3).sub ((anal_second hL b6 a1 b7.mem).mono s4)).add
      (analyticOnNhd_const (v := val L X m t - val L X m' t'))) hl hsum ⟨a2, lt_min a5 b5⟩
  filter_upwards [key] with x hx hX
  refine hx ?_
  have h1 := hX.2
  simp only [val, Function.update_self, Function.update_of_ne hio, Function.update_of_ne (ne a5),
    Function.update_of_ne (ne b5)] at h1 ⊢
  rw [val_update t m (ne a5) fun s hs => ne (a5.trans (a7.lt s hs)),
    val_update t' m' (ne b5) fun s hs => ne (b5.trans (b7.lt s hs))] at h1
  simp only [Pi.add_apply, Pi.sub_apply]
  linarith

end TameBins.Last.Types
