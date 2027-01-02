module
public import GridCounts.StableTollStatisticPeak
import Mathlib.Tactic

/-! # One assigned price controls all maximizing endpoints

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose the dyadic price before observing the sample. The conclusion
holds for either sign and for every start and corresponding maximizer.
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

theorem stable_toll_bend (hR : 1 ≤ R) (hA : 0 < A) (hε : 0 < ε) (hq : 0 < q) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → (k:ℝ)*u ≤ R →
      ∀ a : ℝ, 0 < a → a ≤ 1/8 → ∃ f < n,
      let h := a/2^f
      let S := latticeSites 0 u
      let v := linePrice u (2*h)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route S 0 (u*k) x j → BestPath S (fee (linePath p) id 0) x j →
        ∀ ⦃w : ℝ⦄, (w = -v ∨ w = v) → ∀ ⦃i b : ℕ⦄,
          tollPeak (tollGain S 0 x (fee (linePath p) id w)) j (A*v/8) i b →
          tollBend S (linePath p) x w b ≤ ε*h*u := by
  let e := ε/2
  have he : 0 < e := by unfold e; positivity
  have hq' : 0 < q/2 := by positivity
  obtain ⟨B,hB,hg⟩ := stable_negative_count hR hq'
  let η := e/(4*(B*A/e+3))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (2*B/(q/2*η/2))
  refine ⟨n,Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hn.le),?_⟩
  filter_upwards [hg,stable_large_scale.eventually_ge_atTop (A/e),self_mem_nhdsWithin]
    with u hg ht hu k hk hr a ha ha'
  change 0 < u at hu
  let t := (1/u)^((1:ℝ)/5)
  let K := ⌈e*t/A⌉₊
  let N := ⌈B*t⌉₊ + K
  let T := ((N:ℝ)+1)*u
  obtain ⟨hK,hK',hη'⟩ := tollStatistic.lengths hB hA he ht
  obtain ⟨f,hf,hf'⟩ := toll_pick (show 0 < 2*B by positivity) (show 0 < T by unfold T; positivity)
    hη hq' (show 0 < 4*a by positivity) ((div_lt_iff₀ (by positivity)).mp hn)
    (tollStatistic k u N)
    (fun z => ((measurable_tollArea hu k z N).add (measurable_tollArea hu k (-z) N)).div_const _)
    (fun z hz p => div_nonneg (add_nonneg (tollArea_nonneg hu _ _ _ _)
      (tollArea_nonneg hu _ _ _ _)) hz.le) (fun _ => tollStatistic.mono hu hk N)
  refine ⟨f,hf,?_⟩
  intro h S v
  obtain ⟨E,hE,h₁⟩ := hf'
  obtain ⟨F,hF,h₂⟩ := hg k hk hr
  let Z := {p | ¬ uniqueFirst S (fee (linePath p) id 0)}
  have hz : lineLaw.real Z = 0 := by
    have hc : S.Countable := Set.countable_range _
    rw [measureReal_def,show lineLaw Z = 0 from ae_iff.mp (uniqueFirst_ae hc 0),ENNReal.toReal_zero]
  refine ⟨Z ∪ (E ∪ F),(measureReal_union_le _ _).trans ?_,?_⟩
  · rw [hz,zero_add]
    exact (measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (by ring))
  intro p hp x j hx ox w hw i b hpeak
  obtain ⟨hpZ,hp⟩ := not_or.mp hp
  obtain ⟨hpE,hpF⟩ := not_or.mp hp
  have ho : uniqueFirst S (fee (linePath p) id 0) := by
    by_contra hnz
    exact hpZ hnz
  have hh : 0 < 4*a/2^f := by positivity
  have hh' : 4*a/2^f < 1 := (div_le_self (by positivity)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans_lt (by linarith only [ha'])
  have hcount := h₂ p hpF
  have hd := h₁ p hpE (tollStatistic.bound hu hk rfl hh hh' ho hx ox hcount N)
  have hzero : BestPath S (fee (linePath p) id (linePrice u 0)) x j := by
    simpa only [linePrice,zero_mul] using ox
  have hj := (signed_cost hk hu rfl zero_lt_one (by simp : |(0:ℝ)| ≤ 0) hcount hx hzero).1
  have hN : j+K ≤ N := Nat.add_le_add_right (Nat.cast_le.mp (hj.trans (Nat.le_ceil _))) _
  have heq : 4*a/2^f/2 = 2*h := by unfold h; ring
  rw [show ε*h*u = e*(4*a/2^f/2)*u by rw [heq]; unfold e; ring]
  exact tollStatistic.peak hu hh hA rfl ho hx ox (by rw [heq]; exact hw)
    (i:=i) (b:=b) (w:=w) (by rw [heq]; exact hpeak) hK hK' hN hη' hd

end OracleCount.GridCone
