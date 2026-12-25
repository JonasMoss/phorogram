module

public import TameBins.CountInterface
import Mathlib.Tactic

/-!
# Sets that are covered by short monotone pieces

`Small f η T`: almost all of `T` is covered by a sequence of monotone pieces with a small sum. The
rules here are for subsets, single pieces, unions and changes of variable `x ↦ z ± x`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Exhaust

variable {f g : ℝ → ℝ} {T T' : Set ℝ} {η η' z σ : ℝ} {a b M : ℝ}

/-- On `T` the function is positive with a continuous derivative that has no zero. -/
structure Nice (f : ℝ → ℝ) (T : Set ℝ) : Prop where
  pos : ∀ x ∈ T, 0 < f x
  smooth : ContDiffOn ℝ 1 f T
  slope : ∀ x ∈ T, deriv f x ≠ 0

/-- A piece with the bound `M`. -/
def Piece (f : ℝ → ℝ) (p : ℝ × ℝ) (M : ℝ) : Prop :=
  p.1 ≤ p.2 ∧ MonoPiece f p.1 p.2 ∧ (∀ x ∈ Ioo p.1 p.2, f x ≤ M) ∧ 0 ≤ M

/-- The share of a piece in the sum. -/
def cost (p : ℝ × ℝ) (M : ℝ) : ℝ := ((p.2 - p.1) * M) ^ (2 / 3 : ℝ)

/-- A sequence of pieces with sum at most `η` covers almost all of `T`. -/
def Small (f : ℝ → ℝ) (η : ℝ) (T : Set ℝ) : Prop := ∃ (S : ℕ → ℝ × ℝ) (M : ℕ → ℝ),
  (∀ k, Piece f (S k) (M k)) ∧ (∀ A : Finset ℕ, ∑ k ∈ A, cost (S k) (M k) ≤ η) ∧
    ∀ᵐ x, x ∈ T → ∃ k, x ∈ Ioo (S k).1 (S k).2

theorem Piece.cost_nonneg {p : ℝ × ℝ} (h : Piece f p M) : 0 ≤ cost p M :=
  Real.rpow_nonneg (mul_nonneg (sub_nonneg.2 h.1) h.2.2.2) _

theorem Nice.mono (h : Nice f T) (hT : T' ⊆ T) : Nice f T' :=
  ⟨fun x hx => h.pos x (hT hx), h.smooth.mono hT, fun x hx => h.slope x (hT hx)⟩

theorem Nice.contDiffAt (h : Nice f T) (hT : IsOpen T) {x : ℝ} (hx : x ∈ T) : ContDiffAt ℝ 1 f x :=
  h.smooth.contDiffAt (hT.mem_nhds hx)

theorem Nice.differentiableAt (h : Nice f T) (hT : IsOpen T) {x : ℝ} (hx : x ∈ T) :
    DifferentiableAt ℝ f x := (h.contDiffAt hT hx).differentiableAt one_ne_zero

theorem Nice.continuousOn_deriv (h : Nice f T) (hT : IsOpen T) : ContinuousOn (deriv f) T :=
  h.smooth.continuousOn_deriv_of_isOpen hT le_rfl

/-- The slope has a constant sign. -/
theorem Nice.sign (h : Nice f T) (hT : IsOpen T) (hc : T.OrdConnected) :
    (∀ x ∈ T, 0 < deriv f x) ∨ ∀ x ∈ T, deriv f x < 0 := by
  by_contra! hn
  obtain ⟨⟨x, hx, h1⟩, y, hy, h2⟩ := hn
  obtain ⟨w, hw, h0⟩ := hc.isPreconnected.intermediate_value hx hy (h.continuousOn_deriv hT)
    ⟨h1, h2⟩
  exact h.slope w hw h0

theorem Nice.monotone (h : Nice f T) (hT : IsOpen T) (hc : T.OrdConnected) :
    MonotoneOn f T ∨ AntitoneOn f T := by
  have hi : interior T = T := hT.interior_eq
  have hd : DifferentiableOn ℝ f (interior T) := by
    rw [hi]; exact h.smooth.differentiableOn one_ne_zero
  refine (h.sign hT hc).imp (fun h1 => ?_) fun h1 => ?_
  · exact monotoneOn_of_deriv_nonneg hc.convex h.smooth.continuousOn hd fun x hx =>
      (h1 x (hi ▸ hx)).le
  · exact antitoneOn_of_deriv_nonpos hc.convex h.smooth.continuousOn hd fun x hx =>
      (h1 x (hi ▸ hx)).le

theorem Nice.piece (h : Nice f T) (hT : Ioo a b ⊆ T) (hab : a ≤ b) (hM : ∀ x ∈ Ioo a b, f x ≤ M)
    (h0 : 0 ≤ M) : Piece f (a, b) M :=
  have h' := h.mono hT
  ⟨hab, ⟨h'.pos, h'.smooth, h'.monotone isOpen_Ioo ordConnected_Ioo⟩, hM, h0⟩

/-! ## Rules -/

theorem Small.mono (h : Small f η T) (hT : T' ⊆ T) (hη : η ≤ η') : Small f η' T' := by
  obtain ⟨S, M, h1, h2, h3⟩ := h
  exact ⟨S, M, h1, fun A => (h2 A).trans hη, h3.mono fun x hx h => hx (hT h)⟩

theorem piece_empty (f : ℝ → ℝ) : Piece f (0, 0) 0 := by
  refine ⟨le_rfl, ⟨?_, ?_, ?_⟩, ?_, le_rfl⟩ <;> simp [MonotoneOn]

theorem cost_empty : cost (0, 0) 0 = 0 := by simp [cost]

theorem small_empty (f : ℝ → ℝ) : Small f 0 ∅ :=
  ⟨fun _ => (0, 0), fun _ => 0, fun _ => piece_empty f, fun A => by simp [cost_empty], by simp⟩

theorem small_one {p : ℝ × ℝ} (h : Piece f p M) : Small f (cost p M) (Ioo p.1 p.2) := by
  refine ⟨fun k => if k = 0 then p else (0, 0), fun k => if k = 0 then M else 0, fun k => ?_,
    fun A => ?_, .of_forall fun x hx => ⟨0, by simpa using hx⟩⟩
  · dsimp only; split_ifs
    exacts [h, piece_empty f]
  · have e (k : ℕ) : cost (if k = 0 then p else (0, 0)) (if k = 0 then M else 0) =
        if k = 0 then cost p M else 0 := by
      split_ifs
      exacts [rfl, cost_empty]
    simp only [e, Finset.sum_ite_eq']
    split_ifs
    exacts [le_rfl, h.cost_nonneg]

theorem Small.union (h : Small f η T) (h' : Small f η' T') : Small f (η + η') (T ∪ T') := by
  obtain ⟨S, M, h1, h2, h3⟩ := h
  obtain ⟨S', M', h1', h2', h3'⟩ := h'
  let e := Equiv.natSumNatEquivNat
  refine ⟨fun k => Sum.elim S S' (e.symm k), fun k => Sum.elim M M' (e.symm k), fun k => ?_,
    fun A => ?_, ?_⟩
  · dsimp only
    rcases e.symm k with i | i
    exacts [h1 i, h1' i]
  · have e1 : ∑ k ∈ A, cost (Sum.elim S S' (e.symm k)) (Sum.elim M M' (e.symm k)) =
        ∑ i ∈ A.map e.symm.toEmbedding, cost (Sum.elim S S' i) (Sum.elim M M' i) := by
      rw [Finset.sum_map]; rfl
    rw [e1, Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
    exact add_le_add (h2 _) (h2' _)
  · filter_upwards [h3, h3'] with x hx hx' hT
    rcases hT with hT | hT
    · obtain ⟨k, hk⟩ := hx hT
      exact ⟨e (.inl k), by simpa using hk⟩
    · obtain ⟨k, hk⟩ := hx' hT
      exact ⟨e (.inr k), by simpa using hk⟩

/-- A null set does not matter. -/
theorem Small.of_ae (h : Small f η T) (hT : ∀ᵐ x, x ∈ T' → x ∈ T) : Small f η T' := by
  obtain ⟨S, M, h1, h2, h3⟩ := h
  exact ⟨S, M, h1, h2, by filter_upwards [h3, hT] with x hx hx' h using hx (hx' h)⟩

/-! ## Change of variable -/

/-- The function seen from the point `z` in the direction `σ`. -/
def view (f : ℝ → ℝ) (z σ : ℝ) (t : ℝ) : ℝ := f (z + σ * t)

theorem deriv_view (f : ℝ → ℝ) (z σ t : ℝ) : deriv (view f z σ) t = σ * deriv f (z + σ * t) := by
  have h1 := deriv_comp_mul_left σ (fun x => f (z + x)) t
  rw [deriv_comp_const_add] at h1
  exact h1

theorem rate_view (f : ℝ → ℝ) (z t : ℝ) (hσ : |σ| = 1) :
    rate (view f z σ) t = rate f (z + σ * t) := by
  rw [rate, rate, deriv_view, abs_mul, hσ, one_mul, view]

theorem sq_of_abs (hσ : |σ| = 1) : σ * σ = 1 := by
  rcases (abs_eq zero_le_one).1 hσ with rfl | rfl <;> norm_num

theorem back (hσ : |σ| = 1) (x : ℝ) : z + σ * (σ * (x - z)) = x := by
  rw [← mul_assoc, sq_of_abs hσ]; ring

theorem Nice.view (h : Nice f T) (hσ : |σ| = 1) :
    Nice (view f z σ) {t | z + σ * t ∈ T} := by
  refine ⟨fun x hx => h.pos _ hx, ?_, fun x hx => ?_⟩
  · refine h.smooth.comp (t := T) (f := fun t => z + σ * t) ?_ fun x hx => hx
    exact (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
  · rw [deriv_view]
    exact mul_ne_zero (fun h0 => by simp [h0] at hσ) (h.slope _ hx)

/-- The image of a piece. -/
theorem Piece.view {p : ℝ × ℝ} (h : Piece (Exhaust.view f z σ) p M) (hσ : |σ| = 1) :
    ∃ q, Piece f q M ∧ cost q M = cost p M ∧ ∀ t ∈ Ioo p.1 p.2, z + σ * t ∈ Ioo q.1 q.2 := by
  obtain ⟨h1, ⟨h2, h3, h4⟩, h5, h6⟩ := h
  have key {q : ℝ × ℝ} (hq : ∀ x ∈ Ioo q.1 q.2, σ * (x - z) ∈ Ioo p.1 p.2) :
      (∀ x ∈ Ioo q.1 q.2, 0 < f x) ∧ ContDiffOn ℝ 1 f (Ioo q.1 q.2) ∧
        ∀ x ∈ Ioo q.1 q.2, f x ≤ M := by
    have e (x : ℝ) : f x = Exhaust.view f z σ (σ * (x - z)) := by rw [Exhaust.view, back hσ]
    refine ⟨fun x hx => e x ▸ h2 _ (hq x hx), ?_, fun x hx => e x ▸ h5 _ (hq x hx)⟩
    have h7 : ContDiffOn ℝ 1 (Exhaust.view f z σ ∘ fun x => σ * (x - z)) (Ioo q.1 q.2) :=
      h3.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)).contDiffOn hq
    exact h7.congr fun x _ => e x
  rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
  · have hq : ∀ x ∈ Ioo (z + p.1) (z + p.2), 1 * (x - z) ∈ Ioo p.1 p.2 := fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨k1, k2, k3⟩ := key (q := (z + p.1, z + p.2)) hq
    refine ⟨(z + p.1, z + p.2), ⟨by simpa using h1, ⟨k1, k2, ?_⟩, k3, h6⟩, ?_, ?_⟩
    · refine h4.imp (fun h x hx y hy hxy => ?_) fun h x hx y hy hxy => ?_ <;>
      · have := h (hq x hx) (hq y hy) (by linarith)
        simpa [Exhaust.view] using this
    · simp [cost]
    · exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · have hq : ∀ x ∈ Ioo (z - p.2) (z - p.1), -1 * (x - z) ∈ Ioo p.1 p.2 := fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    obtain ⟨k1, k2, k3⟩ := key (q := (z - p.2, z - p.1)) hq
    refine ⟨(z - p.2, z - p.1), ⟨sub_le_sub_left h1 z, ⟨k1, k2, ?_⟩, k3, h6⟩, ?_, ?_⟩
    · refine h4.symm.imp (fun h x hx y hy hxy => ?_) fun h x hx y hy hxy => ?_ <;>
      · have := h (hq y hy) (hq x hx) (by linarith)
        simpa [Exhaust.view] using this
    · simp [cost]
    · exact fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem Small.view (h : Small (Exhaust.view f z σ) η T) (hσ : |σ| = 1) :
    Small f η {x | σ * (x - z) ∈ T} := by
  obtain ⟨S, M, h1, h2, h3⟩ := h
  choose q hq using fun k => (h1 k).view hσ
  refine ⟨q, M, fun k => (hq k).1, fun A => ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun k _ => (hq k).2.1]; exact h2 A
  · have hm : QuasiMeasurePreserving (fun x => σ * (x - z)) volume volume := by
      have h4 := measurePreserving_sub_right (volume : Measure ℝ) z
      rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
      · simpa using h4.quasiMeasurePreserving
      · have h5 := ((Measure.measurePreserving_neg (volume : Measure ℝ)).comp
          h4).quasiMeasurePreserving
        have e : (fun x : ℝ => -1 * (x - z)) = Neg.neg ∘ fun x => x - z := by
          funext x; simp
        rwa [e]
    filter_upwards [hm.ae h3] with x hx hT
    obtain ⟨k, hk⟩ := hx hT
    exact ⟨k, by simpa only [back hσ] using (hq k).2.2 _ hk⟩

end TameBins.Exhaust
