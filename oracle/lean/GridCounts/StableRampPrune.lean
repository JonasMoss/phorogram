module
public import GridCounts.StableRampRise
import Mathlib.Tactic

/-! # Pruning with time, height and slope control at the same rise

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Use the ramp bound at ten times the depth of the fine time test. All return spans allowed by the latter fit in the new test, which can therefore be applied to the same subsequence.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_ramp_prune {R A s ε q : ℝ} (hR : 1 ≤ R) (hA : 0 < A) (hs : 0 < s)
    (hε : 0 < ε) (hq : 0 < q) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        let S := latticeSites 0 u
        let D := (2:ℝ)^(8*(17*d))/t^2
        let F := (2:ℝ)^(8*(16*d))/t^2
        let b := 1/((2:ℝ)^(152*d)*t^2)
        let ρ := (64*(2+4*A^2/s)+2)/((2:ℝ)^(144*d)*t^2)
        let B := (2:ℝ)^(10*d)
        let δ := 1/(2:ℝ)^(200*d)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E,
          ∀ ⦃z : ℕ → ℝ⦄ ⦃n : ℕ⦄, turnNear S 0 (u*k) (δ*L*u) (linePath w) z n →
            ∃ y m, turnNear S 0 (u*k) (2*δ*L*u) (linePath w) y m ∧
              BestPath (y '' Iic m) (fee (linePath w) id 0) y m ∧
              (∀ i ≤ m, y i ∈ z '' Iic n) ∧ m ≤ n ∧ (n:ℝ)-m ≤ ε*L*t ∧
              ∀ M : ℕ, 0 < M → M ≤ slideSpan (17*d) →
                ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route S 0 (u*k) x j →
                  BestPath S (fee (linePath w) id 0) x j →
                  ((rampRiseBad (linePath w) D F b ρ (2^(2*d)/t^4) (A/t^4) (s/t^2)
                    (A/t^4+4096*(B^10/t^4)) (B^12/t^2) (1/(B*t^2))
                    (longSpan (17*d)) M x j y m).card:ℝ) ≤ ε*L*t := by
  have hm : Tendsto (fun d : ℕ => 10*d) atTop atTop :=
    tendsto_atTop_mono (fun d => show id d ≤ 10*d by unfold id; omega) tendsto_id
  have htend := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hm
  filter_upwards [stable_fine_prune hR hA hs (half_pos hε) (half_pos hq),
    hm.eventually (stable_ramp_return hR hA hs (half_pos hε) (half_pos hq)),
    fine_length,eventually_ge_atTop (1:ℕ),htend.eventually_ge_atTop 4,
    htend.eventually_ge_atTop (8*(A+4096)),htend.eventually_gt_atTop (32*(1+4*A^2/s))]
    with d hd hr hQ hd' hB hH hG
  filter_upwards [hd,hr,self_mem_nhdsWithin] with u hd hr hu k hk hl hR'
  change 0 < u at hu
  intro L t S D F b ρ B δ
  have ht : 0 < t := by unfold t; positivity
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hB' : 0 < B := by unfold B; positivity
  obtain ⟨hY,hU,_⟩ := ramp_match_scale hA hs ht hB hH hG
  have hF : B^12/t^2 ≤ F := by
    unfold F B
    rw [← pow_mul]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hN : slideSpan (17*d) ≤ 2^(7*(10*d)) := by
    have hQ' : (slideSpan (17*d):ℝ) ≤ 2^(69*d) := by
      linarith only [hQ,Nat.cast_nonneg (α:=ℝ) (slideSpan (17*d))]
    exact_mod_cast hQ'.trans (pow_le_pow_right₀ (by norm_num) (by omega : 69*d ≤ 7*(10*d)))
  have hδ : 2*δ ≤ 1/B^8 := by
    unfold δ B
    rw [← pow_mul,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul,← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨E,hE,he⟩ := hd k hk hl hR'
  obtain ⟨U,hU',hg⟩ := hr k hk hl hR'
  refine ⟨E ∪ U,(measureReal_union_le _ _).trans ((add_le_add hE hU').trans_eq (add_halves q)),?_⟩
  intro w hw z n hz
  obtain ⟨y,m,hy,ho,hsub,hm',hloss,hh⟩ := he w (fun h => hw (Or.inl h)) hz
  have hf := hg w (fun h => hw (Or.inr h)) (hy.mono (show 2*δ*L*u ≤ 1/B^8*L*u by gcongr))
  refine ⟨y,m,hy,ho,hsub,hm',hloss.trans (by gcongr; linarith),?_⟩
  intro M hM hM' x j hx hb
  have hh' := hh M hM hM' hx hb
  have hlt := rampRiseBad_le (D:=D) (b:=b) (ρ:=ρ) (H:=2^(2*d)/t^4) (A:=A/t^4) (s:=s/t^2)
    hx hb hy.1 (by positivity) hY hF hU (longSpan (17*d)) (hM'.trans hN)
  refine (Nat.cast_le.mpr hlt).trans ?_
  rw [Nat.cast_add]
  exact (add_le_add hh' hf).trans_eq (by ring)

end OracleCount.GridCone
