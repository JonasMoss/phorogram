module
public import Penalised.FastShapeMerge
import Mathlib.Tactic

/-! Exact cancellation over an arbitrary contiguous patch of bins. The
comparison with a new patch pays the global tolerance only once. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapePatch
open Real ShapeReplace ScanPower

variable {n : ℕ} {X : Fin n → ℝ} {D E F : Bins} {w δ α z v l r : ℝ}

section Telescoping
variable {allowed : ℝ → Prop}

/-- Remove the leftmost cell without choosing an enumeration. -/
theorem peel (hE : Patch allowed l r E) (hlr : l < r) :
    ∃ t, (l,t) ∈ E ∧ l < t ∧ t ≤ r ∧ Patch allowed t r (E.erase (l,t)) := by
  obtain ⟨⟨a,t⟩,ht,h⟩ := hE.covers l ⟨le_rfl,hlr⟩
  have ha : a = l := le_antisymm h.1 (hE.proper _ ht).1
  subst a
  have hlt : l < t := h.2
  refine ⟨t,ht,hlt,(hE.proper _ ht).2.2,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨hne,he'⟩ := Finset.mem_erase.mp he
    obtain ⟨ha,hb,hc⟩ := hE.proper _ he'
    exact ⟨((hE.sep e he' _ ht).resolve_left hne).resolve_left
      (ha.trans_lt hb).not_ge,hb,hc⟩
  · exact fun e he => hE.knots e (Finset.mem_of_mem_erase he)
  · exact fun e he f hf => hE.sep e (Finset.mem_of_mem_erase he) f (Finset.mem_of_mem_erase hf)
  intro x hx
  obtain ⟨e,he,hy⟩ := hE.covers x ⟨hlt.le.trans hx.1,hx.2⟩
  refine ⟨e,Finset.mem_erase.mpr ⟨?_,he⟩,hy⟩
  rintro rfl
  exact hy.2.not_ge hx.1

theorem sum_additive {A : Type*} [AddCommMonoid A] (hE : Patch allowed l r E) (hlr : l < r)
    (g : ℝ → ℝ → A) (hg : ∀ a t b, a < t → t < b → g a t + g t b = g a b) :
    ∑ e ∈ E, g e.1 e.2 = g l r := by
  induction E using Finset.strongInductionOn generalizing l with
  | _ E ih =>
    obtain ⟨t,ht,hlt,htr,hF⟩ := peel hE hlr
    rw [← Finset.add_sum_erase _ _ ht]
    rcases htr.eq_or_lt with rfl|htr
    · have he : E.erase (l,t) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_
        obtain ⟨ha,hb,hc⟩ := hF.proper _ he
        exact (ha.trans_lt hb).not_ge hc
      rw [he,Finset.sum_empty,add_zero]
    rw [ih _ (Finset.erase_ssubset ht) hF htr]
    exact hg l t r hlt htr

theorem sum_sub {A : Type*} [AddCommGroup A] (hE : Patch allowed l r E) (hlr : l < r)
    (g : ℝ → A) : ∑ e ∈ E, (g e.2 - g e.1) = g r - g l :=
  sum_additive hE hlr (fun a b => g b - g a) (by intros; abel)

theorem sum_length (hE : Patch allowed l r E) (hlr : l < r) :
    ∑ e ∈ E, (e.2 - e.1) = r-l :=
  sum_sub hE hlr id

theorem sum_mass (hE : Patch allowed l r E) (hlr : l < r) (X : Fin n → ℝ) :
    ∑ e ∈ E, sampleMass X e.1 e.2 = sampleMass X l r :=
  sum_additive hE hlr (sampleMass X) (fun _ _ _ h k => sampleMass_split X h.le k.le)

theorem sum_affine (hE : Patch allowed l r E) (hlr : l < r) (α z v : ℝ) (X : Fin n → ℝ) :
    ∑ e ∈ E, affine α z v X e.1 e.2 = affine α z v X l r :=
  sum_additive hE hlr (affine α z v X) (fun _ _ _ h k => affine_split α z v X h.le k.le)

end Telescoping

theorem criterion_eq (hE : Piece l r E) (hlr : l < r) (α z v : ℝ) (X : Fin n → ℝ) :
    criterion α z X E / v^α = affine α z v X l r +
      (∑ e ∈ E, ShapeMerge.cost α z v X e.1 e.2) - (E.card:ℝ)*z := by
  unfold ShapeMerge.cost
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,sum_actual,sum_affine hE hlr,
    Finset.sum_const,nsmul_eq_mul]
  ring

/-- Compare a fitted patch with an arbitrary feasible competitor of the
same span. No sign restriction on the price or the power is needed. -/
theorem replacement (hfit : NearMax w δ (criterion α z X) D) (hsub : E ⊆ D)
    (hE : Piece l r E) (hF : Feasible w l r F) (hv : 0 < v) :
    (∑ e ∈ F, ShapeMerge.cost α z v X e.1 e.2) + (E.card:ℝ)*z ≤
      (∑ e ∈ E, ShapeMerge.cost α z v X e.1 e.2) + (F.card:ℝ)*z + δ/v^α := by
  have hv' := rpow_pos_of_pos hv α
  by_cases hlr : l < r
  · have h := div_le_div_of_nonneg_right (local_bound hfit hsub hE hF) hv'.le
    rw [add_div,criterion_eq hF.1 hlr,criterion_eq hE hlr] at h
    linarith only [h]
  have empty {G : Bins} (h : Piece l r G) : G = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_
    obtain ⟨ha,hb,hc⟩ := h.proper _ he
    exact hlr (ha.trans_lt (hb.trans_le hc))
  have hδ : 0 ≤ δ := by linarith only [hfit.bound D hfit.valid]
  simpa [empty hE,empty hF.1] using div_nonneg hδ hv'.le

/-- Merge all cells of a fitted patch into a single interval. -/
theorem merge (hfit : NearMax w 1 (criterion α z X) D) (hsub : E ⊆ D)
    (hE : Piece l r E) (hw : 0 < w) (he : w ≤ r-l) (hv : 0 < v) :
    ShapeMerge.cost α z v X l r + (E.card:ℝ)*z ≤
      (∑ e ∈ E, ShapeMerge.cost α z v X e.1 e.2) + z + 1/v^α := by
  simpa only [Finset.sum_singleton,Finset.card_singleton,Nat.cast_one,one_mul] using
    replacement hfit hsub hE (Feasible.singleton hw he) hv

end OracleCount.Penalised.Extreme.Fast.ShapePatch
