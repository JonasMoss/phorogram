module
public import GridCounts.StableEraseTail
import Mathlib.Tactic

/-! # Moving one near contact while retaining the original optimum

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
On the same realization take any optimal route and any interior
lattice contact outside a small exceptional set. All but a prescribed
fraction of the candidate shifts keep that route optimal and move
the contact out of the strip. The changes are tested one at a time.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {l r u z H d : ℝ} {W : ℝ → ℝ} {x : ℕ → ℝ} {i j : ℕ}

theorem stripNearSite_of_optimal (hf : uniqueFirst S (fee W id 0)) (hx : Route S l r x j)
    (hb : BestPath S (fee W id 0) x j) (hi : i < j) (hz : z ∈ S)
    (hl : x i < z) (hr : z < x (i+1))
    (hh : |W z - splitChord W z (x i) (x (i+1))| ≤ H) : stripNearSite S l r z H W := by
  let ρ := splitRadius z (x i) (x (i+1))
  have hp : 0 < ρ := div_pos (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr)) (by norm_num)
  have hH := (abs_nonneg _).trans hh
  have he : 1 + (H/ρ-1) = H/ρ := by ring
  have h := splitShell_of_optimal (D:=ρ) (η:=H/ρ-1) hf hx hb hi hz
    ⟨hl,hr,le_rfl,hb.split_exterior hi hz hl hr,by rwa [he,div_mul_cancel₀ _ hp.ne']⟩
  refine ⟨h.1,?_⟩
  intro y m hy ho
  obtain ⟨b,hb',h₁,h₂,h₃,_,h₄⟩ := h.2 hy ho
  rw [he] at h₄
  exact ⟨b,hb',h₁,h₂,h₄.trans ((mul_le_mul_of_nonneg_left h₃
    (div_nonneg hH hp.le)).trans_eq (div_mul_cancel₀ _ hp.ne'))⟩

theorem erase_keep (hx : Route S l r x j) (hb : BestPath S (fee W id 0) x j)
    (hi : i < j) (hl : x i < z) (hr : z < x (i+1))
    (hh : |W z - splitChord W z (x i) (x (i+1))| ≤ H) (hd : 2*H < d)
    (hs : ¬ splitUsed S l r z (raiseSite z d W)) :
    BestPath S (fee (raiseSite z d W) id 0) x j ∧
      H < |raiseSite z d W z - splitChord (raiseSite z d W) z (x i) (x (i+1))| := by
  unfold splitUsed at hs
  push Not at hs
  obtain ⟨y,m,hy,ho,hno⟩ := hs
  constructor
  · refine BestPath.transfer_skip ?_ hx hb (hx.skips_site hi hl hr) hy ho hno
    intro a _ ha
    simp [raiseSite,ha]
  simp only [splitChord,raiseSite,ite_true,ite_eq_right hl.ne,ite_eq_right hr.ne',add_zero]
  unfold splitChord at hh
  exact lt_abs.mpr (Or.inl (by linarith only [hd,(abs_le.mp hh).1]))

def eraseCover (k n : ℕ) (u H η : ℝ) (W : ℝ → ℝ) (N : Finset ℝ) : Prop :=
  ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route (latticeSites 0 u) 0 (u*k) x j →
    BestPath (latticeSites 0 u) (fee W id 0) x j →
    ∀ z ∈ latticeSites 0 u, z ∉ N → ∀ i < j, x i < z → z < x (i+1) →
    |W z - splitChord W z (x i) (x (i+1))| ≤ H →
    ∃ J : Finset (Fin n), (J.card:ℝ) ≤ η*n ∧ ∀ a ∉ J,
      let V := raiseSite z ((a.val+1:ℕ)*(3*H)) W
      BestPath (latticeSites 0 u) (fee V id 0) x j ∧
        H < |V z - splitChord V z (x i) (x (i+1))|

theorem stable_erase_cover {ε η q : ℝ} (hε : 0 < ε) (hη : 0 < η) (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, ∀ A > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u →
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∃ N : Finset ℝ,
          (N.card:ℝ) ≤ ε*((k:ℝ)*u)*t ∧ eraseCover k n u (A/t^4) η (linePath p) N := by
  filter_upwards [stable_erase_tail hε hη hq] with n hn A hA
  filter_upwards [hn A hA,self_mem_nhdsWithin] with u hu' hu k hk hl t
  change 0 < u at hu
  let H := A/t^4
  have ht : 0 < t := by unfold t; positivity
  have hH : 0 < H := by unfold H; positivity
  let N := activeSites k hu (hardSite k n u H η)
  let E := {p | ε*((k:ℝ)*u)*t < ((N p).card:ℝ)}
  let Z := {p | ¬ uniqueFirst (latticeSites 0 u) (fee (linePath p) id 0)}
  have hz : lineLaw.real Z = 0 := by
    have hc : (latticeSites 0 u).Countable := countable_range _
    rw [measureReal_def,show lineLaw Z = 0 from ae_iff.mp (uniqueFirst_ae hc 0),
      ENNReal.toReal_zero]
  refine ⟨E ∪ Z,(measureReal_union_le _ _).trans (by rw [hz,add_zero]; exact hu' hu k hk hl),?_⟩
  intro p hp
  have hf : p ∉ Z := fun h => hp (Or.inr h)
  change ¬¬ uniqueFirst (latticeSites 0 u) (fee (linePath p) id 0) at hf
  rw [not_not] at hf
  refine ⟨N p,le_of_not_gt (fun h => hp (Or.inl h)),?_⟩
  intro x j hx hb z hs hN i hi h₁ h₂ hh
  have he := stripNearSite_of_optimal hf hx hb hi hs h₁ h₂ hh
  have hz' : z ∈ stableGrid k hu := (sampleSites_finite 0 0 (u*k) hu).mem_toFinset.mpr
    ⟨hs,Ioo_subset_Icc_self he.1.2⟩
  refine ⟨failedShifts k n u H z p,le_of_not_gt (fun h => hN (Finset.mem_filter.mpr ⟨hz',h⟩)),?_⟩
  intro a ha
  have hd : 2*H < ((a.val+1:ℕ):ℝ)*(3*H) := by
    refine lt_of_lt_of_le (by linarith only [hH] : 2*H < 3*H)
      (le_mul_of_one_le_left (by positivity) ?_)
    exact_mod_cast Nat.succ_pos a.val
  exact erase_keep hx hb hi h₁ h₂ hh hd fun hu =>
    ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,hu⟩)

end OracleCount.GridCone
