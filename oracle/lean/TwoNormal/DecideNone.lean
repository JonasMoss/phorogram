module

public import TwoNormal.DecideFrame
public import TwoNormal.DecideFlow
import Mathlib.Tactic

/-!
# No knot in the zone, against a row in the zone

`none_chain`: if a best core has no knot in the zone `[zL,zR]`, all its knots between `P` and `Q`
are at places where `flow` has the value `F₀`, up to `P` and `Q`. So by Cauchy-Schwarz the sum of
`tau` is at least that of one bin from `P` to `Q`. The core is not worse than the chain through a
row `r` in the zone, which gives an inequality for the gain of `r`.
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace TwoNormal.Decide
open FreeCuts (Knot below upto)
open FreeCuts.Notch (Rel)
open TameBins.Gap (IsCore IsBest knots)
open TameBins.FlatPiece (core_iff dv)

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {c α β g δ F₀ Bm S E W A zL zR : ℝ}
  {s u v m : List Knot} {P Q p q : Knot}

theorem lev_step (hf : Integrable f) (n : ℕ) (c : ℝ) (p q : Knot) :
    lev n c q - lev n c p = dv f n p q + (flow f n c q.1 - flow f n c p.1) := by
  rw [flow_sub hf]; unfold lev dv; ring

/-- Two knots at different places in the right order. -/
theorem knots_rel (hp : p ∈ knots D X) (hq : q ∈ knots D X) (h : p.1 < q.1) : Rel p q :=
  ⟨h, TameBins.Gap.knots_mono D X p hp q hq h⟩

/-- A bin with a small change of `flow`. -/
theorem tau_far (hg : 0 < g) (h : g ≤ q.1 - p.1) (hW : |lev n c q - lev n c p| ≤ W)
    (hA : |flow f n c q.1 - flow f n c p.1| ≤ A) :
    tau f n c p q ≤ (lev n c q - lev n c p) ^ 2 / (q.1 - p.1) + 2 * W * (A / g) := by
  have d0 : 0 < q.1 - p.1 := hg.trans_le h
  have hW0 : 0 ≤ W := (abs_nonneg _).trans hW
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hA
  have h1 : |2 * (lev n c q - lev n c p) * (flow f n c q.1 - flow f n c p.1)| ≤ 2 * W * A := by
    rw [abs_mul, abs_mul, abs_two]
    gcongr
  have h2 := neg_abs_le (2 * (lev n c q - lev n c p) * (flow f n c q.1 - flow f n c p.1))
  have h3 : 2 * W * A / (q.1 - p.1) ≤ 2 * W * A / g := by gcongr
  unfold tau
  rw [sub_div, mul_div_assoc']
  have h4 : -(2 * W * A / (q.1 - p.1)) ≤
      2 * (lev n c q - lev n c p) * (flow f n c q.1 - flow f n c p.1) / (q.1 - p.1) := by
    rw [← neg_div]; gcongr; linarith
  linarith

/-- The knots of a frame between the two outer ones. -/
theorem Frame.pairwise (hF : Frame f n c α β g δ F₀ E s u P m Q v) (hs : IsCore D X s) :
    (P :: (m ++ [Q])).Pairwise Rel ∧ ∀ z ∈ P :: (m ++ [Q]), z ∈ knots D X := by
  obtain ⟨-, h1, h2, -⟩ := core_iff.1 hs
  rw [hF.eq] at h1 h2
  constructor
  · have := (List.pairwise_append.1 h1).2.1
    rw [show P :: (m ++ Q :: v) = (P :: (m ++ [Q])) ++ v by simp] at this
    exact (List.pairwise_append.1 this).1
  · intro z hz
    refine h2 z ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
    tauto

/-- **No knot in the zone.** The chain through the row `r` is not better. -/
theorem none_chain (hf : Integrable f) (hn : 0 < n) (hs : IsBest f D X s)
    (hF : Frame f n c α β g δ F₀ E s u P m Q v) (hg : 0 < g) (hE : 0 ≤ E) (hBm : 0 ≤ Bm)
    (hzL : α + 2 * g ≤ zL) (hzR : zR + 2 * g ≤ β) (hLR : zL ≤ zR)
    (hconst : ∀ t ∈ Icc α β, t ≤ zL ∨ zR ≤ t → flow f n c t = F₀)
    (hB : ∀ t ∈ Icc α β, |flow f n c t - F₀| ≤ Bm)
    (hS : ∀ z ∈ knots D X, ∀ z' ∈ knots D X, z.1 < z'.1 → |dv f n z z'| ≤ S)
    (hT : ∀ z ∈ m, z.1 ∉ Icc zL zR)
    {r rt rt' : List Knot} {r₀ r₁ : Knot} (h0 : r = r₀ :: rt) (h1 : r = rt' ++ [r₁])
    (hrR : r.Pairwise Rel) (hrK : ∀ z ∈ r, z ∈ knots D X ∧ z.1 ∈ Icc zL zR) :
    (lev n c Q - lev n c P) ^ 2 / (Q.1 - P.1) - 8 * (S + 2 * (E + Bm)) * (E / g) ≤
      (lev n c r₀ - lev n c P) ^ 2 / (r₀.1 - P.1) + (lev n c Q - lev n c r₁) ^ 2 / (Q.1 - r₁.1) +
        bins (tau f n c) r + 4 * (S + 2 * (E + Bm)) * ((E + Bm) / g) := by
  obtain ⟨hR, hK⟩ := hF.pairwise hs.1
  have hP := hF.P_hi
  have hQ := hF.Q_lo
  have Pk := hK P (by simp)
  have Qk := hK Q (by simp)
  have m0 : ∀ z ∈ m, flow f n c z.1 = F₀ := fun z hz => by
    obtain ⟨a1, a2⟩ := hF.mid z hz
    refine hconst _ ⟨by linarith, by linarith⟩ ?_
    by_contra h2
    obtain ⟨h3, h4⟩ := not_or.1 h2
    exact hT z hz ⟨(not_le.1 h3).le, (not_le.1 h4).le⟩
  have small {z : Knot} (hz : |flow f n c z.1 - F₀| ≤ E + Bm) {z' : Knot}
      (hz' : |flow f n c z'.1 - F₀| ≤ E + Bm) (k : z ∈ knots D X) (k' : z' ∈ knots D X)
      (h : z.1 < z'.1) : |lev n c z' - lev n c z| ≤ S + 2 * (E + Bm) := by
    rw [lev_step hf]
    have h3 := hS z k z' k' h
    rw [abs_le] at *
    constructor <;> linarith [hz.1, hz.2, hz'.1, hz'.2, h3.1, h3.2]
  have fl : ∀ z ∈ P :: (m ++ [Q]), |flow f n c z.1 - F₀| ≤ E + Bm := fun z hz => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | hz | rfl
    · linarith [hF.P_flow]
    · rw [m0 z hz, sub_self, abs_zero]; positivity
    · linarith [hF.Q_flow]
  have flr : ∀ z ∈ r, |flow f n c z.1 - F₀| ≤ E + Bm := fun z hz => by
    obtain ⟨-, a1, a2⟩ := hrK z hz
    linarith [hB z.1 ⟨by linarith, by linarith⟩]
  -- the lower bound
  have low := tau_chain (f := f) (n := n) (c := c) (F₀ := F₀) (W := S + 2 * (E + Bm))
    (φ := fun z => |flow f n c z.1 - F₀|) (d := fun _ => g) hR (fun _ => abs_nonneg _) (fun _ => hg)
    (fun z hz => ⟨le_rfl, fun hne z' hz' hzz => ?_⟩)
    fun z hz z' hz' h => small (fl z hz) (fl z' hz') (hK z hz) (hK z' hz') h
  swap
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz hz'
    rcases hz with rfl | hz | rfl
    · have h2 := hF.P_out hne
      rcases hz' with rfl | hz' | rfl
      · exact absurd rfl hzz
      · exact le_trans (by linarith [(hF.mid z' hz').1]) (le_abs_self _)
      · exact le_trans (by linarith) (le_abs_self _)
    · exact absurd (m0 z hz) hne
    · have h2 := hF.Q_out hne
      rw [abs_sub_comm]
      rcases hz' with rfl | hz' | rfl
      · exact le_trans (by linarith) (le_abs_self _)
      · exact le_trans (by linarith [(hF.mid z' hz').2]) (le_abs_self _)
      · exact absurd rfl hzz
  have hW0 : 0 ≤ S + 2 * (E + Bm) := (abs_nonneg _).trans
    (small (fl P (by simp)) (fl Q (by simp)) Pk Qk (by linarith))
  have sum : ((P :: (m ++ [Q])).map fun z => |flow f n c z.1 - F₀| / g).sum ≤ 2 * (E / g) := by
    have e : (m.map fun z => |flow f n c z.1 - F₀| / g).sum = 0 :=
      List.sum_eq_zero fun x hx => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
        rw [m0 z hz]; simp
    simp only [List.map_cons, List.map_append, List.map_nil, List.sum_cons, List.sum_append, e,
      List.sum_nil]
    have h2 := div_le_div_of_nonneg_right hF.P_flow hg.le
    have h3 := div_le_div_of_nonneg_right hF.Q_flow hg.le
    linarith
  have low' := mul_le_mul_of_nonneg_left sum (by positivity : 0 ≤ 4 * (S + 2 * (E + Bm)))
  -- the comparison
  have r0 := hrK r₀ (by simp [h0])
  have r1 := hrK r₁ (by simp [h1])
  have hR' : (P :: (r ++ [Q])).Pairwise Rel := by
    rw [List.pairwise_cons, List.pairwise_append]
    refine ⟨fun z hz => ?_, hrR, List.pairwise_singleton _ _, fun z hz z' hz' => ?_⟩
    · rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨k, a1, -⟩ := hrK z hz
        exact knots_rel Pk k (by linarith)
      · rw [List.mem_singleton.1 hz]
        exact knots_rel Pk Qk (by linarith)
    · rw [List.mem_singleton.1 hz']
      obtain ⟨k, -, a2⟩ := hrK z hz
      exact knots_rel k Qk (by linarith)
  have cmp := best_tau (c := c) hf hn (hF.eq ▸ hs) hR' fun z hz => (hrK z hz).1
  have e : bins (tau f n c) (P :: (r ++ [Q])) =
      tau f n c P r₀ + bins (tau f n c) r + tau f n c r₁ Q := by
    have e1 : bins (tau f n c) (P :: (r ++ [Q])) =
        tau f n c P r₀ + bins (tau f n c) (r ++ [Q]) := by
      rw [h0]; simp
    have e2 : bins (tau f n c) (r ++ [Q]) = bins (tau f n c) r + tau f n c r₁ Q := by
      rw [h1, List.append_assoc, List.singleton_append, bins_append]; simp
    rw [e1, e2]; ring
  have near {z z' : Knot} (hz : |flow f n c z.1 - F₀| ≤ E) (hz' : |flow f n c z'.1 - F₀| ≤ Bm) :
      |flow f n c z'.1 - flow f n c z.1| ≤ E + Bm := by
    rw [abs_le] at *
    constructor <;> linarith [hz.1, hz.2, hz'.1, hz'.2]
  have b0 := hB r₀.1 ⟨by linarith [r0.2.1], by linarith [r0.2.2]⟩
  have b1 := hB r₁.1 ⟨by linarith [r1.2.1], by linarith [r1.2.2]⟩
  have t0 := tau_far (f := f) (n := n) (c := c) hg (show g ≤ r₀.1 - P.1 by linarith [r0.2.1])
    (small (fl P (by simp)) (flr r₀ (by simp [h0])) Pk r0.1 (by linarith [r0.2.1]))
    (near hF.P_flow b0)
  have t1 := tau_far (f := f) (n := n) (c := c) hg (show g ≤ Q.1 - r₁.1 by linarith [r1.2.2])
    (small (flr r₁ (by simp [h1])) (fl Q (by simp)) r1.1 Qk (by linarith [r1.2.2]))
    ((abs_sub_comm _ _).trans_le (near hF.Q_flow b1))
  rw [e] at cmp
  beta_reduce at low
  linarith

end TwoNormal.Decide
