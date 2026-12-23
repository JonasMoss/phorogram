module

public import Budget.PriceEnds
import Mathlib.Tactic

/-! # Comparison of an arbitrary partition with mesh partitions, with a price

`SharpRisk.Compare` when every step of the chain has the extra cost θ. Each step between two knots
ends at its own knot of the partition. So the price adds at most θ times the number of knots in the
block, plus 3θ. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Budget
open GeneralPilot SharpRisk SharpRisk.Setting

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T k : ℕ} {z D U ε η ω R θ : ℝ}

section
variable (S : Setting f g X B T k z D U ε η ω R)
include S

/-- From a knot s, rounded down to the mesh, to the end of the block. -/
theorem from_knotP (hθ : 0 ≤ θ) (K : Finset ℝ)
    (hK : ∀ x, x ∈ K ↔ SharpRisk.IsKnot B x ∧ z+U ≤ x ∧ x ≤ z+T*U-U)
    (N : ℕ) : ∀ s i, s ∈ K → i < T*k → s ∈ Ico (pt z D i) (pt z D (i+1)) →
      (K.filter (s < ·)).card = N →
    SharpRisk.opt (cellP θ f X z D) (T*k) ≤ SharpRisk.opt (cellP θ f X z D) i +
      (1+3*ε)*(n*sqErr f X B s (z+T*U)) + 8*ω/(ε*η^2)*((z+T*U-s)/U) +
      2*η*n*U*(T*U)*en g (pt z D i) (z+T*U) +
      9*n*U^2*en g (z+T*U-3*U) (z+T*U) + R/2 + θ*(N+2) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro s i hs hi hsi hN
    obtain ⟨ks, hs1, hs2⟩ := (hK s).mp hs
    have hU := S.U_pos
    have hn := S.np
    have hηU := S.ηU_pos
    have hε := S.ε_pos
    have hη := S.η_pos
    have hω := S.ω_nonneg
    have r0 := S.left
    have r1 := S.right
    by_cases hex : (K.filter (s+η*U ≤ ·)).Nonempty
    · obtain ⟨t, htm, hmin⟩ := Finset.exists_min_image _ id hex
      obtain ⟨htK, hst⟩ := Finset.mem_filter.mp htm
      obtain ⟨kt, ht1, ht2⟩ := (hK t).mp htK
      obtain ⟨j, hj, htj⟩ := S.exists_cell (show z ≤ t by linarith) (show t < z+T*U by linarith)
      have hno : ∀ x ∈ Ioo (s+η*U) t, ¬ SharpRisk.IsKnot B x := fun x hx kx =>
        (hmin x (Finset.mem_filter.mpr ⟨(hK x).mpr ⟨kx, by linarith [hx.1], by linarith [hx.2]⟩,
          hx.1.le⟩)).not_gt hx.2
      obtain ⟨hij, h1⟩ := S.interior ks kt hst hno hi hj hsi htj
      have hcard : (K.filter (t < ·)).card < N := by
        rw [← hN]
        refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr
          ⟨t, Finset.mem_filter.mpr ⟨htK, by linarith⟩, by simp⟩)
        intro x hx
        obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hx1, by linarith⟩
      have h2 := ih _ hcard t j htK hj htj rfl
      have h7 : θ*(((K.filter (t < ·)).card:ℝ)+1) ≤ θ*N :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hθ
      have h3 := opt_leP θ f X z D hij
      have h4 := sqErr_add (X := X) S.dens.cont S.part (show 0 ≤ s by linarith)
        (show s ≤ t by linarith) (show t ≤ z+T*U by linarith) r1
      have h5 := en_add S.dens (pt z D i) (pt z D j) (z+T*U)
      have h6 : (z+T*U-s)/U = (t-s)/U + (z+T*U-t)/U := by ring
      rw [← h4, ← h5, h6]
      linarith
    · have hno : ∀ x ∈ Ioo (s+η*U) (z+T*U-U), ¬ SharpRisk.IsKnot B x := fun x hx kx =>
        hex ⟨x, Finset.mem_filter.mpr ⟨(hK x).mpr ⟨kx, by linarith [hx.1], hx.2.le⟩, hx.1.le⟩⟩
      have p3 : 0 ≤ θ*N := by positivity
      have h1 := right_endP S hθ hs1 hs2 hi hsi hno
      have p1 := mul_nonneg hε.le (mul_nonneg hn.le (sqErr_nonneg (f := f) (X := X) (B := B)
        (show s ≤ z+T*U by linarith)))
      have p2 : 0 ≤ 8*ω/(ε*η^2)*((z+T*U-s)/U) :=
        mul_nonneg (by positivity) (div_nonneg (by linarith) hU.le)
      linarith

/-- The block comparison in local coordinates. -/
theorem compareP (hθ : 0 ≤ θ) (K : Finset ℝ)
    (hK : ∀ x, x ∈ K ↔ SharpRisk.IsKnot B x ∧ z+U ≤ x ∧ x ≤ z+T*U-U) :
    SharpRisk.opt (cellP θ f X z D) (T*k) ≤ (1+3*ε)*(n*sqErr f X B z (z+T*U)) +
    8*T/(ε*η^2)*ω + R + 2*η*n*U*(T*U)*en g z (z+T*U) +
    9*n*U^2*(en g z (z+3*U) + en g (z+T*U-3*U) (z+T*U)) + θ*(K.card+3) := by
  classical
  have hU := S.U_pos
  have hn := S.np
  have hε := S.ε_pos
  have hη := S.η_pos
  have hω := S.ω_nonneg
  have r0 := S.left
  have r1 := S.right
  have hT : (0:ℝ) ≤ T := Nat.cast_nonneg _
  have hTU : 0 ≤ T*U := by positivity
  have w0 : 0 ≤ 2*η*n*U*(T*U) := by positivity
  by_cases hne : K.Nonempty
  · obtain ⟨t, htK, hmin⟩ := Finset.exists_min_image K id hne
    obtain ⟨kt, ht1, ht2⟩ := (hK t).mp htK
    obtain ⟨j, hj, htj⟩ := S.exists_cell (show z ≤ t by linarith) (show t < z+T*U by linarith)
    have h1 := left_endP S hθ ht1 ht2 hj htj fun x hx kx =>
      (hmin x ((hK x).mpr ⟨kx, hx.1.le, by linarith [hx.2]⟩)).not_gt hx.2
    have h2 := from_knotP S hθ K hK _ t j htK hj htj rfl
    have h3 : ((K.filter (t < ·)).card:ℝ) + 1 ≤ K.card := by
      have : (K.filter (t < ·)).card < K.card :=
        Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨t, htK, by simp⟩)
      exact_mod_cast this
    have h7 := mul_le_mul_of_nonneg_left h3 hθ
    have h4 := sqErr_add (X := X) S.dens.cont S.part r0 (show z ≤ t by linarith)
      (show t ≤ z+T*U by linarith) r1
    have p1 := mul_nonneg hε.le (mul_nonneg hn.le (sqErr_nonneg (f := f) (X := X) (B := B)
      (show z ≤ t by linarith)))
    have h5 := mul_le_mul_of_nonneg_left (en_mono S.dens (S.le_pt j) (S.pt_le_end hj.le)
      (le_refl (z+T*U))) w0
    have h6 : 8*ω/(ε*η^2)*((z+T*U-t)/U) ≤ 8*T/(ε*η^2)*ω := by
      have : (z+T*U-t)/U ≤ T := by rw [div_le_iff₀ hU]; linarith
      calc _ ≤ 8*ω/(ε*η^2)*T := by gcongr
        _ = _ := by ring
    rw [← h4]
    linarith
  · have h1 := no_knotsP (θ := θ) S fun x hx kx => hne ⟨x, (hK x).mpr ⟨kx, hx.1, hx.2⟩⟩
    have p1 := mul_nonneg hε.le (mul_nonneg hn.le (sqErr_nonneg (f := f) (X := X) (B := B)
      (show z ≤ z+T*U by linarith)))
    have p2 := mul_nonneg w0 (en_nonneg (g := g) (show z ≤ z+T*U by linarith))
    have p3 : 0 ≤ 8*T/(ε*η^2)*ω := by positivity
    have p4 : 0 ≤ θ*K.card := by positivity
    linarith

end
end OracleCount.Budget
