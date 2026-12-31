module
public import GridCounts.StableTollSweepStat
import Mathlib.Tactic

/-! # Price selection at any assigned knot length

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The number of price levels does not depend on the assigned length.
A single event covers every zero-price reference and both signs.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u h t A B ε q R η : ℝ} {k j N K i b m : ℕ} {p : Path × Path}
    {x y : ℕ → ℝ}

theorem stable_toll_sweep_many {σ : ℝ} (hσ : 0 < σ) (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → (k:ℝ)*u ≤ R →
      ∀ K : ℕ, 0 < K → ∀ a : ℝ, 0 < a → a ≤ 1/8 → tollMany n σ fun f =>
      let h := a/2^f
      let S := latticeSites 0 u
      let v := linePrice u (2*h)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route S 0 (u*k) x j → BestPath S (fee (linePath p) id 0) x j →
        ∀ ⦃w : ℝ⦄, (w = -v ∨ w = v) →
          tollSweepBend S (linePath p) x j K w ≤ ε*h*(K*u) := by
  have hq' : 0 < q/2 := by positivity
  obtain ⟨B,hB,hg⟩ := stable_negative_count hR hq'
  let η := ε/4
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (2*B/(σ*(q/2*η/2)))
  refine ⟨n,Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hn.le),?_⟩
  filter_upwards [hg,self_mem_nhdsWithin]
    with u hg hu k hk hr K hK a ha ha'
  change 0 < u at hu
  let T := (K:ℝ)*u
  have hmany := toll_pick_many (ρ:=σ) (N:=n) (show 0 < 2*B by positivity) (show 0 < T by unfold T; positivity)
    hη hq' (show 0 < 4*a by positivity) (by
      have h' := (div_lt_iff₀ (by positivity)).mp hn
      exact h'.trans_eq (by ring))
    (tollSweepStat k u K)
    (fun z => ((measurable_tollSweepValue hu k z K).add (measurable_tollSweepValue hu k (-z) K)).div_const _)
    (fun z hz p => div_nonneg (add_nonneg (tollSweepValue_nonneg hu _ _ _ _)
      (tollSweepValue_nonneg hu _ _ _ _)) hz.le) (fun _ => tollSweepStat.mono hu hk hK)
  refine hmany.mono ?_
  intro f hf' h S v
  obtain ⟨E,hE,h₁⟩ := hf'
  obtain ⟨F,hF,h₂⟩ := hg k hk hr
  let Z := {p | ¬ uniqueFirst S (fee (linePath p) id 0)}
  have hz : lineLaw.real Z = 0 := by
    have hc : S.Countable := Set.countable_range _
    rw [measureReal_def,show lineLaw Z = 0 from ae_iff.mp (uniqueFirst_ae hc 0),ENNReal.toReal_zero]
  refine ⟨Z ∪ (E ∪ F),(measureReal_union_le _ _).trans ?_,?_⟩
  · rw [hz,zero_add]
    exact (measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (by ring))
  intro p hp x j hx ox w hw
  obtain ⟨hpZ,hp⟩ := not_or.mp hp
  obtain ⟨hpE,hpF⟩ := not_or.mp hp
  have ho : uniqueFirst S (fee (linePath p) id 0) := by
    by_contra hnz
    exact hpZ hnz
  have hh : 0 < 4*a/2^f := by positivity
  have hh' : 4*a/2^f < 1 := (div_le_self (by positivity)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans_lt (by linarith only [ha'])
  have hcount := h₂ p hpF
  have hd := h₁ p hpE (tollSweepStat.bound hu hk rfl hh hh' ho hx ox hcount K)
  have he := tollSweepStat.diff hh ho hx ox K
  have heq : 4*a/2^f/2 = 2*h := by unfold h; ring
  dsimp only at he
  rw [heq] at he hd
  have hle := he.le.trans (mul_le_mul_of_nonneg_left hd hh.le)
  rw [show 4*a/2^f*(η*T) = ε*h*(K*u) by unfold h η T; ring] at hle
  have hn (z) : 0 ≤ tollSweepBend S (linePath p) x j K z :=
    hx.toll_sweep_bend (sampleSites_finite 0 0 _ hu) ox hK z
  rcases hw with rfl|rfl
  · exact (le_add_of_nonneg_left (hn _)).trans hle
  exact (le_add_of_nonneg_right (hn _)).trans hle

theorem stable_toll_sweep (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → (k:ℝ)*u ≤ R →
      ∀ K : ℕ, 0 < K → ∀ a : ℝ, 0 < a → a ≤ 1/8 → ∃ f < n,
      let h := a/2^f
      let S := latticeSites 0 u
      let v := linePrice u (2*h)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route S 0 (u*k) x j → BestPath S (fee (linePath p) id 0) x j →
        ∀ ⦃w : ℝ⦄, (w = -v ∨ w = v) →
          tollSweepBend S (linePath p) x j K w ≤ ε*h*(K*u) := by
  obtain ⟨n,hn,hh⟩ := stable_toll_sweep_many one_pos hR hε hq
  refine ⟨n,hn,?_⟩
  filter_upwards [hh] with u hu k hk hr K hK a ha ha'
  exact (hu k hk hr K hK a ha ha').exists_lt

end OracleCount.GridCone
