module

public import OneCount.Interface
public import TameBins.FlatChord
public import LinearZero.RampForce

/-!
# Equal edges at a shared knot

Let two best cores have the same knot `z` with the same count, at a place inside of `D` where `f` is
continuous. Then almost surely the values of `edge` on the left of `z` are the same in both
(`equal_edges`). An infinite end bin has the value 0 here (`ledge`). The proof is the one of
`LinearZero/RampForce.lean`. If no observation is at `z`, the knot can move alone, and the two sides
have the same value. Else move `z` together with its observation (`least_move`). If the two best
cores have different slopes, the least loss is below a line with a rational slope on both sides
(`Tilt`), and this has probability zero.
-/

open MeasureTheory Set Filter Topology TameBins
noncomputable section
@[expose] public section
namespace OneCount
open FreeCuts (Knot below upto loss binLoss height mean shift)
open FreeCuts.Notch (Rel)
open Rigid (edge)
open Gap (IsBest IsCore low knots)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {z : Knot} {u v u' v' : List Knot}

/-- The value of `edge` on the left of `z`, if the knots `u` lie in front of `z`. -/
def ledge (f : ℝ → ℝ) (n : ℕ) (u : List Knot) (z : Knot) : ℝ :=
  (u.getLast?.map fun p => edge f n p z z.1).getD 0

/-- The value of `edge` on the right of `z`, if the knots `v` come after `z`. -/
def redge (f : ℝ → ℝ) (n : ℕ) (z : Knot) (v : List Knot) : ℝ :=
  (v.head?.map fun q => edge f n z q z.1).getD 0

@[simp] theorem ledge_nil : ledge f n [] z = 0 := rfl

@[simp] theorem ledge_append (w : List Knot) (p : Knot) :
    ledge f n (w ++ [p]) z = edge f n p z z.1 := by simp [ledge]

/-! ## The slope of the loss -/

/-- The derivative of the loss in the place of the knot `z`. -/
theorem hasDerivAt_loss (hf : Density f) (hn : 0 < n) (hc : ContinuousAt f z.1)
    (h : (u ++ z :: v).Pairwise Rel) :
    HasDerivAt (fun t => loss f n (u ++ (t, z.2) :: v)) (redge f n z v - ledge f n u z) z.1 := by
  have h1 := List.pairwise_append.1 h
  have a : HasDerivAt (fun t => loss f n (u ++ [(t, z.2)])) (-ledge f n u z) z.1 := by
    rcases List.eq_nil_or_concat u with rfl | ⟨w, p, rfl⟩
    · simpa [loss] using hasDerivAt_const z.1 (0 : ℝ)
    · have hp : p.1 < z.1 := (h1.2.2 p (by simp) z (by simp)).1
      simp only [List.concat_eq_append, List.append_assoc, List.singleton_append, ledge_append]
      have e (t : ℝ) : loss f n (w ++ [p, (t, z.2)]) =
          loss f n (w ++ [p]) + binLoss f n p (t, z.2) := by
        rw [FreeCuts.loss_append w p [(t, z.2)]]; simp [loss]
      simp only [e]
      exact (Gap.hasDerivAt_right hf hn hc hp).const_add _
  have b : HasDerivAt (fun t => loss f n ((t, z.2) :: v)) (redge f n z v) z.1 := by
    cases v with
    | nil => simpa [loss, redge] using hasDerivAt_const z.1 (0 : ℝ)
    | cons q v =>
      have hq : z.1 < q.1 := ((List.pairwise_cons.1 h1.2.1).1 q (by simp)).1
      simpa [loss, redge] using (Gap.hasDerivAt_left hf hn hc hq).add_const (loss f n (q :: v))
  have e (t : ℝ) : loss f n (u ++ (t, z.2) :: v) =
      loss f n (u ++ [(t, z.2)]) + loss f n ((t, z.2) :: v) := FreeCuts.loss_append ..
  simp only [e]
  exact (a.fun_add b).congr_deriv (by ring)

/-! ## Moving a knot -/

/-- A knot can move a little if the counts allow it. -/
theorem move_core (h : IsCore D X (u ++ z :: v)) (hz : z.1 ∈ interior D) :
    ∀ᶠ t in 𝓝 z.1, ∀ Y : Fin n → ℝ, (∀ a ∈ u ++ v, below Y a.1 ≤ a.2 ∧ a.2 ≤ upto Y a.1) →
      below Y t ≤ z.2 ∧ z.2 ≤ upto Y t → IsCore D Y (u ++ (t, z.2) :: v) := by
  obtain ⟨-, h1, h2, h3, h4⟩ := FlatPiece.core_iff.1 h
  have p := List.pairwise_append.1 h1
  have p' := List.pairwise_cons.1 p.2.1
  have a : ∀ᶠ t in 𝓝 z.1, ∀ x ∈ {x | x ∈ u}, x.1 < t :=
    (eventually_all_finite (List.finite_toSet u)).2 fun x hx =>
      lt_mem_nhds (p.2.2 x hx z (by simp)).1
  have b : ∀ᶠ t in 𝓝 z.1, ∀ x ∈ {x | x ∈ v}, t < x.1 :=
    (eventually_all_finite (List.finite_toSet v)).2 fun x hx => gt_mem_nhds (p'.1 x hx).1
  filter_upwards [a, b, mem_interior_iff_mem_nhds.1 hz] with t a b hD Y hY ht
  refine FlatPiece.core_iff.2 ⟨by simp, ?_, fun x hx => ?_, ?_, ?_⟩
  · refine List.pairwise_append.2 ⟨p.1, List.pairwise_cons.2
      ⟨fun x hx => ⟨b x hx, (p'.1 x hx).2⟩, p'.2⟩, fun x hx y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨a x hx, (p.2.2 x hx z (by simp)).2⟩
    · exact p.2.2 x hx y (by simp [hy])
  · simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact ⟨(h2 x (by simp [hx])).1, hY x (by simp [hx])⟩
    · exact ⟨hD, ht⟩
    · exact ⟨(h2 x (by simp [hx])).1, hY x (by simp [hx])⟩
  · cases u with
    | nil => simpa using h3
    | cons c u => simpa using h3
  · rcases List.eq_nil_or_concat v with rfl | ⟨w, c, rfl⟩
    · simpa using h4
    · simpa [List.getLast?_append, List.getLast?_cons] using h4

/-- Without an observation at `z` both sides have the same value. -/
theorem free_edge (hf : Density f) (hn : 0 < n) (h : IsBest f D X (u ++ z :: v))
    (hz : z.1 ∈ interior D) (hc : ContinuousAt f z.1) (hi : ∀ i, X i ≠ z.1) :
    redge f n z v = ledge f n u z := by
  have hd := hasDerivAt_loss hf hn hc (FlatPiece.core_iff.1 h.1).2.1
  have hk := h.1.count z (by simp)
  have hm : IsLocalMin (fun t => loss f n (u ++ (t, z.2) :: v)) z.1 := by
    filter_upwards [move_core h.1 hz, LinearZero.count_near hi] with t a b
    exact h.2 _ (a X (fun x hx => h.1.count x (by
      simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)) (by rw [b.1, b.2]; exact hk))
  linarith [hm.hasDerivAt_eq_zero hd]

theorem low_eq (hf : Density f) (hD : D.OrdConnected) (hX : Function.Injective X) {s : List Knot}
    (h : IsBest f D X s) : low f D X = loss f n s := le_antisymm (h.1.low_le hf hD hX) h.le_low

/-- The least loss after a small move of the observation at `z`, if `z` moves with it. -/
theorem least_move (hf : Density f) (hD : D.OrdConnected) (hX : Function.Injective X)
    (h : IsBest f D X (u ++ z :: v)) (hz : z.1 ∈ interior D) {i : Fin n} (hi : X i = z.1) :
    ∀ᶠ r in 𝓝 (0 : ℝ), low f D (shift X i r) ≤ loss f n (u ++ (z.1 + r, z.2) :: v) := by
  have hc : Tendsto (fun r => z.1 + r) (𝓝 0) (𝓝 z.1) := by
    have : Continuous fun r : ℝ => z.1 + r := by fun_prop
    simpa using this.tendsto 0
  have p := List.pairwise_append.1 (FlatPiece.core_iff.1 h.1).2.1
  have ne : ∀ a ∈ u ++ v, a.1 ≠ X i := by
    intro a ha
    rw [hi]
    rcases List.mem_append.1 ha with ha | ha
    · exact (p.2.2 a ha z (by simp)).1.ne
    · exact ((List.pairwise_cons.1 p.2.1).1 a ha).1.ne'
  have keep : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ a ∈ {a | a ∈ u ++ v},
      below (shift X i r) a.1 ≤ a.2 ∧ a.2 ≤ upto (shift X i r) a.1 := by
    refine (eventually_all_finite (List.finite_toSet (u ++ v))).2 fun a ha => ?_
    filter_upwards [Rigid.count_away (ne a ha)] with r hr
    rw [hr.1, hr.2]
    exact h.1.count a (by
      have : a ∈ u ++ v := ha
      simp only [List.mem_append, List.mem_cons] at this ⊢; tauto)
  filter_upwards [FreeCuts.injective_shift hX i, hc.eventually (move_core h.1 hz), keep,
    LinearZero.count_follow hX i] with r a b c d
  rw [hi] at d
  exact (b _ c (by rw [d.1, d.2]; exact h.1.count z (by simp))).low_le hf hD a

/-! ## The null set -/

/-- For small moves of observation `i`, the least loss lies below the line with slope `ρ`, on both
sides. -/
def Tilt (f : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) (i : Fin n) (ρ : ℝ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), low f D (shift X i r) < low f D X + (ρ * r : ℝ) ∧
    low f D (shift X i (-r)) < low f D X + (-(ρ * r) : ℝ)

theorem ae_not_tilt (f : ℝ → ℝ) (D : Set ℝ) (i : Fin n) (ρ : ℝ) :
    ∀ᵐ X ∂samples f n, ¬ Tilt f D X i ρ := by
  refine (FreeCuts.sampleLaw_ac f n).ae_le ?_
  let E (K : ℕ) : Set (Fin n → ℝ) := {X | ∀ t : ℚ, 0 < t → t < 1 / (K + 1) →
    low f D (shift X i t) < low f D X + (ρ * t : ℝ) ∧
      low f D (shift X i (-t)) < low f D X + (-(ρ * t) : ℝ)}
  have mshift (r : ℝ) : Measurable fun X : Fin n → ℝ => low f D (shift X i r) :=
    (Gap.measurable_low f D).comp (measurable_id.add_const _)
  have mline (c : ℝ) : Measurable fun X : Fin n → ℝ => low f D X + (c : EReal) :=
    (Gap.measurable_low f D).add_const _
  have mE (K : ℕ) : MeasurableSet (E K) := by
    simp only [E, ofPred_forall]
    exact .iInter fun t => .iInter fun _ => .iInter fun _ =>
      (measurableSet_lt (mshift _) (mline _)).inter (measurableSet_lt (mshift _) (mline _))
  have hE (K : ℕ) : volume (E K) = 0 := by
    refine FreeCuts.null_of_shift (mE K) i 1 K fun x hx t t0 t1 hx' => ?_
    rw [one_mul] at hx'
    have b := (hx' t t0 t1).2
    have e : shift (x + Pi.single i (t : ℝ)) i (-t) = x := by
      rw [shift, Pi.single_neg]; abel
    rw [e] at b
    exact LinearZero.not_below (hx t t0 t1).1 b
  have : ∀ᵐ X : Fin n → ℝ, ∀ K, X ∉ E K :=
    ae_all_iff.2 fun K => measure_eq_zero_iff_ae_notMem.1 (hE K)
  filter_upwards [this] with X hX hs
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hs
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ from hδ)
  refine hX K fun t t0 t1 => h ⟨by exact_mod_cast t0, lt_trans ?_ hK⟩
  have : (t : ℝ) < ((1 / (K + 1) : ℚ) : ℝ) := Rat.cast_lt.2 t1
  simpa using this

/-! ## The theorems of this file -/

/-- Two best cores with a common knot can exchange their parts. -/
theorem swap (h : IsBest f D X (u ++ z :: v)) (h' : IsBest f D X (u' ++ z :: v')) :
    IsBest f D X (u ++ z :: v') := by
  have cross {u v u' v' : List Knot} (h : IsCore D X (u ++ z :: v))
      (h' : IsCore D X (u' ++ z :: v')) : IsCore D X (u ++ z :: v') := by
    obtain ⟨-, a1, a2, a3, -⟩ := FlatPiece.core_iff.1 h
    obtain ⟨-, b1, b2, -, b4⟩ := FlatPiece.core_iff.1 h'
    refine FlatPiece.core_iff.2 ⟨by simp, FreeCuts.Notch.chain_iff.1 (List.isChain_split.2
      ⟨(List.isChain_split.1 (FreeCuts.Notch.chain_iff.2 a1)).1,
        (List.isChain_split.1 (FreeCuts.Notch.chain_iff.2 b1)).2⟩), fun x hx => ?_, ?_, ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact a2 x (by simp [hx])
      · exact b2 x (List.mem_append_right _ hx)
    · cases u <;> simpa using a3
    · simpa [List.getLast?_append, List.getLast?_cons] using b4
  refine ⟨cross h.1 h'.1, fun s hs => ?_⟩
  have a := h.2 _ hs
  have b := h'.2 _ (cross h'.1 h.1)
  rw [FreeCuts.loss_append u' z v', FreeCuts.loss_append u' z v] at b
  rw [FreeCuts.loss_append u z v] at a
  rw [FreeCuts.loss_append u z v']
  linarith

/-- At each shared knot inside of `D` the values on the left are the same. -/
def Edges (f : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) : Prop := ∀ u z v u' v', z.1 ∈ interior D →
  IsBest f D X (u ++ z :: v) → IsBest f D X (u' ++ z :: v') → ledge f n u z = ledge f n u' z

theorem equal_edges (hf : Density f) (hD : D.OrdConnected) (hc : ContinuousOn f D) (n : ℕ) :
    ∀ᵐ X ∂samples f n, Edges f D X := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e (u z) : ledge f 0 u z = 0 := by
      cases h : u.getLast? <;> simp [ledge, h, edge, height]
    exact .of_forall fun X u z v u' v' _ _ _ => by rw [e, e]
  filter_upwards [ae_injective f n, ae_all_iff.2 fun i => ae_all_iff.2 fun ρ : ℚ =>
    ae_not_tilt f D i ρ] with X hX ht
  -- the slopes of the two best cores
  have key : ∀ u z v u' v', z.1 ∈ interior D → IsBest f D X (u ++ z :: v) →
      IsBest f D X (u' ++ z :: v') →
      ¬ redge f n z v - ledge f n u z < redge f n z v' - ledge f n u' z := by
    intro u z v u' v' hz h h' hl
    have hcz := hc.continuousAt (mem_interior_iff_mem_nhds.1 hz)
    by_cases hi : ∃ i, X i = z.1
    · obtain ⟨i, hi⟩ := hi
      obtain ⟨ρ, l1, l2⟩ := exists_rat_btwn hl
      refine ht i ρ ?_
      have line : HasDerivAt (fun t : ℝ => (ρ : ℝ) * (t - z.1)) ρ z.1 := by
        simpa using ((hasDerivAt_id z.1).sub_const z.1).const_mul (ρ : ℝ)
      have d1 := (hasDerivAt_loss hf hn hcz (FlatPiece.core_iff.1 h.1).2.1).fun_sub line
      have d2 := (hasDerivAt_loss hf hn hcz (FlatPiece.core_iff.1 h'.1).2.1).fun_sub line
      have e1 := Rigid.lt_right d1 (by linarith)
      have e2 := Rigid.lt_left d2 (by linarith)
      have lim (σ : ℝ) : Tendsto (fun r : ℝ => z.1 + σ * r) (𝓝[>] 0) (𝓝 z.1) := by
        have : Continuous fun r : ℝ => z.1 + σ * r := by fun_prop
        exact (by simpa using this.tendsto 0 : Tendsto _ _ (𝓝 z.1)).mono_left nhdsWithin_le_nhds
      have lim1 : Tendsto (fun r : ℝ => z.1 + 1 * r) (𝓝[>] 0) (𝓝[>] z.1) := by
        refine tendsto_nhdsWithin_iff.2 ⟨lim 1, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with r hr
        have : 0 < r := hr
        simpa using this
      have lim2 : Tendsto (fun r : ℝ => z.1 + -1 * r) (𝓝[>] 0) (𝓝[<] z.1) := by
        refine tendsto_nhdsWithin_iff.2 ⟨lim (-1), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with r hr
        have : 0 < r := hr
        simpa using this
      simp only [one_mul, neg_one_mul] at lim1 lim2
      have k1 : low f D X = loss f n (u ++ (z.1, z.2) :: v) := low_eq hf hD hX h
      have k2 : low f D X = loss f n (u' ++ (z.1, z.2) :: v') := low_eq hf hD hX h'
      filter_upwards [lim1.eventually e1, lim2.eventually e2,
        (least_move hf hD hX h hz hi).filter_mono nhdsWithin_le_nhds,
        Rigid.tendsto_neg_right.eventually (least_move hf hD hX h' hz hi)] with r a b c d
      simp only [add_sub_cancel_left, sub_self, mul_zero, sub_zero] at a b
      refine ⟨c.trans_lt ?_, d.trans_lt ?_⟩
      · rw [k1]; exact_mod_cast (by linarith)
      · rw [k2]; exact_mod_cast (by linarith)
    · push Not at hi
      rw [free_edge hf hn h hz hcz hi, free_edge hf hn h' hz hcz hi] at hl
      simp at hl
  have eq : ∀ u z v u' v', z.1 ∈ interior D → IsBest f D X (u ++ z :: v) →
      IsBest f D X (u' ++ z :: v') →
      redge f n z v - ledge f n u z = redge f n z v' - ledge f n u' z :=
    fun u z v u' v' hz h h' => le_antisymm (not_lt.1 (key _ _ _ _ _ hz h' h))
      (not_lt.1 (key _ _ _ _ _ hz h h'))
  intro u z v u' v' hz h h'
  have a := eq _ _ _ _ _ hz h (swap h h')
  have b := eq _ _ _ _ _ hz (swap h h') h'
  linarith

end OneCount
