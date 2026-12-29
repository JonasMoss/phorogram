module
public import GridCounts.StableBlockStep
import Mathlib.Tactic

/-! # A Gaussian comparison between consecutive contact counts

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Restrict the source event to simultaneous contacts of all optimizers.
This costs only a null set. The translated events are then disjoint,
even on observations with multiple optimal routes.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


namespace BlockSpec

variable {P : BlockSpec} {k i j r : ℕ} {z h d : ℝ} {W V : ℝ → ℝ} {x : ℕ → ℝ}

theorem contact_ae (P : BlockSpec) (k s : ℕ) (z : ℝ) :
    lineLaw.real (P.event k s P.H z) =
      lineLaw.real {p | P.witness k s P.H z (linePath p) ∧
        stripNearSite (latticeSites 0 P.u) 0 (P.u*k) z P.H (linePath p)} := by
  apply measureReal_congr
  have hc : (latticeSites 0 P.u).Countable := Set.countable_range _
  filter_upwards [uniqueFirst_ae hc 0] with p hf
  exact ⟨fun h => ⟨h,witness.near h hf⟩,fun h => h.1⟩

theorem shift_prob {D B : ℝ} (hH : 0 < P.H) (hn : 0 < P.n)
    (hD : 0 < D) (hB : 0 < B) (hsz : P.n*(3*P.H) ≤ D)
    (hsmall : 10*D*B + 20*D^2 ≤ P.u) (k r : ℕ) (z : ℝ) :
    lineLaw.real (P.event k (r+1) P.H z) ≤ exp 1 / P.n *
      (lineLaw.real {p | splitUsed (latticeSites 0 P.u) 0 (P.u*k) z (linePath p)} +
        lineLaw.real (P.event k r P.wide z)) + 32*P.u^2/B^4 := by
  rw [P.contact_ae]
  let S := latticeSites 0 P.u
  let E W := P.witness k (r+1) P.H z W ∧ stripNearSite S 0 (P.u*k) z P.H W
  let F W := splitUsed S 0 (P.u*k) z W ∨ P.witness k r P.wide z W
  have hf' : lineLaw.real {p | F (linePath p)} ≤
      lineLaw.real {p | splitUsed S 0 (P.u*k) z (linePath p)} +
      lineLaw.real (P.event k r P.wide z) :=
    measureReal_union_le (μ:=lineLaw) {p | splitUsed S 0 (P.u*k) z (linePath p)}
      (P.event k r P.wide z)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hf' (by positivity :
    0 ≤ exp 1 / P.n)) le_rfl)
  by_cases hz : z ∈ S ∩ Set.Ioo 0 (P.u*k)
  · obtain ⟨i,j,hij,hshift⟩ := jump_shift P.hu hz
    let U := fun v : Fin k → ℝ => readGrid (1/P.u) (gridPath v)
    have hs := sampleSites_finite 0 0 (P.u*k) P.hu
    have hm : ∀ a ∈ S ∩ Icc 0 (P.u*k), Measurable (fun v => U v a) :=
      fun a _ => (by unfold U readGrid; fun_prop)
    have he : MeasurableSet {v | E (U v)} := (P.witness_measurable k _ _ _ hm).inter
      (measurableSet_stripNearSite hs hm z P.H)
    have hf : MeasurableSet {v | F (U v)} := (measurableSet_splitUsed hs hm z).union
      (P.witness_measurable k _ _ _ hm)
    change lineLaw.real {p | E (linePath p)} ≤ _
    rw [stable_read P.hu E he (fun h =>
      and_congr (P.witness_congr _ _ _ _ h) (stripNearSite_congr h)),
      stable_read P.hu F hf (fun h =>
      or_congr (splitUsed_congr h) (P.witness_congr _ _ _ _ h))]
    refine stable_pack P.hu hD hB hn hij he hf (d:=3*P.H)
      (by rwa [abs_of_pos (by positivity : 0 < 3*P.H)]) ?_ hsmall
    intro v hv a ha han
    have hd : 2*P.H < (a:ℝ)*(3*P.H) :=
      (show 2*P.H < 3*P.H by linarith only [hH]).trans_le
        (le_mul_of_one_le_left (by positivity) (by exact_mod_cast ha))
    have hd' : P.H + a*(3*P.H) ≤ P.wide := by
      unfold wide
      push_cast
      linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr han) hH.le]
    let V := U (v + stableShift i j (a*(3*P.H)))
    have hV : ∀ w ∈ S ∩ Icc 0 (P.u*k), V w = raiseSite z (a*(3*P.H)) (U v) w :=
      hshift v _
    exact ⟨witness.step hv.1 hV hd hd',fun h =>
      stripNearSite.disjoint hs ⟨0,by simp⟩ ⟨k,by simp⟩ hv.2 hV hd h.2⟩
  · have h : {p | E (linePath p)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ hp => hz hp.2.1
    change lineLaw.real {p | E (linePath p)} ≤ _
    rw [h,measureReal_empty]
    positivity

end BlockSpec
end OracleCount.GridCone
