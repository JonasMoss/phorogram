module

public import SharpCount.ContentsCompleted
public import SharpCount.Deficit
public import SharpCount.LowerCount
import Mathlib.Tactic

/-! # Theorem A: the Borel law of the bin contents

The deficit is small, so the bins of a near fit have nearly the contents of the completed partition.
The number of occupied bins is at least of order n^{2/3}. So the shares converge for each size, and
then for all sizes at once, because the Borel masses sum to one. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk
variable {n k : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ} {B C : Bins}

/-! ### All sizes at once -/

/-- Agreement on finitely many atoms bounds the distance of two probability sequences. -/
theorem scheffe {p q : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k) (hps : HasSum p 1)
    (hqs : HasSum q 1) {K : ℕ} {ε : ℝ} (hK : 1 - ε ≤ ∑ k ∈ Finset.range K, p k)
    (h : ∑ k ∈ Finset.range K, |q k - p k| ≤ ε) :
    Summable (fun k => |q k - p k|) ∧ ∑' k, |q k - p k| ≤ 4*ε := by
  have hs : Summable fun k => |q k - p k| := (hqs.summable.sub hps.summable).abs
  refine ⟨hs, ?_⟩
  have h₁ := hps.summable.sum_add_tsum_nat_add K
  have h₂ := hqs.summable.sum_add_tsum_nat_add K
  rw [hps.tsum_eq] at h₁
  rw [hqs.tsum_eq] at h₂
  have hp' := (summable_nat_add_iff K).mpr hps.summable
  have hq' := (summable_nat_add_iff K).mpr hqs.summable
  have h₃ : ∑' k, |q (k+K) - p (k+K)| ≤ ∑' k, (q (k+K) + p (k+K)) := by
    refine ((summable_nat_add_iff K).mpr hs).tsum_le_tsum (fun k => ?_) (hq'.add hp')
    rw [abs_le]; constructor <;> linarith [hp (k+K), hq (k+K)]
  rw [hq'.tsum_add hp'] at h₃
  have h₄ : ∑ k ∈ Finset.range K, p k - ∑ k ∈ Finset.range K, q k ≤ ε := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun k _ => ?_).trans h
    rw [abs_sub_comm]; exact le_abs_self _
  rw [← hs.sum_add_tsum_nat_add K]
  linarith

/-- The shares of the occupied bins sum to one. -/
theorem hasSum_shares (hn : 0 < n) (X : Fin n → ℝ) (B : Bins) (hB : 0 < occupied X B) :
    HasSum (fun k : ℕ => (sizeCount X B (k+1) : ℝ) / occupied X B) 1 := by
  classical
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hcard (e : ℝ × ℝ) : ∃ m : ℕ, m ≤ n ∧ (n:ℝ) * sampleMass X e.1 e.2 = m := by
    refine ⟨(Finset.univ.filter fun i => X i ∈ Set.Ico e.1 e.2).card,
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n), ?_⟩
    rw [sampleMass_card, mul_div_cancel₀ _ hn'.ne']
  choose m hmn hm using hcard
  have hocc : occupied X B = (B.filter fun e => 1 ≤ m e).card := by
    unfold occupied
    congr 1
    refine Finset.filter_congr fun e _ => ?_
    rw [← mul_pos_iff_of_pos_left hn', hm, Nat.cast_pos]; rfl
  have hsize (k : ℕ) : sizeCount X B (k+1) =
      ((B.filter fun e => 1 ≤ m e).filter fun e => m e - 1 = k).card := by
    rw [sizeCount, Finset.filter_filter]
    congr 1
    refine Finset.filter_congr fun e _ => ?_
    rw [hm, Nat.cast_inj]; omega
  have hsum : ∑ k ∈ Finset.range n, sizeCount X B (k+1) = occupied X B := by
    rw [hocc, Finset.card_eq_sum_card_fiberwise (f := fun e => m e - 1) (t := Finset.range n)]
    · exact Finset.sum_congr rfl fun k _ => hsize k
    · intro e he
      have h₁ := (Finset.mem_filter.mp he).2
      have h₂ := hmn e
      simp only [Finset.coe_range, mem_Iio]; omega
  have hB' : (occupied X B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have e1 : ∑ k ∈ Finset.range n, (sizeCount X B (k+1) : ℝ) / occupied X B = 1 := by
    rw [← Finset.sum_div, div_eq_one_iff_eq hB']; exact_mod_cast hsum
  rw [← e1]
  refine hasSum_sum_of_ne_finset_zero fun k hk => ?_
  have h₃ : sizeCount X B (k+1) = 0 := by
    rw [hsize, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he
    have h₁ := (Finset.mem_filter.mp he).2
    have h₂ := hmn e
    simp only [Finset.mem_range, not_lt] at hk
    omega
  simp [h₃]

/-- Close counts for the first K sizes give close shares for all sizes. -/
theorem shares_close (hn : 0 < n) (hB : 0 < occupied X B) {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hK : 1 - ε/4 ≤ ∑ k ∈ Finset.range K, borelMass (k+1))
    (h : ∀ k < K, |(sizeCount X B (k+1) : ℝ) - borelMass (k+1) * occupied X B| ≤
      ε/(4*(K+1)) * occupied X B) :
    Summable (fun k : ℕ => |(sizeCount X B (k+1) : ℝ) / occupied X B - borelMass (k+1)|) ∧
      ∑' k : ℕ, |(sizeCount X B (k+1) : ℝ) / occupied X B - borelMass (k+1)| ≤ ε := by
  have hps : HasSum (fun k => borelMass (k+1)) 1 := by
    have := (hasSum_nat_add_iff' (f := borelMass) 1).mpr hasSum_borelMass
    simpa [borelMass_zero] using this
  have hB' : (0:ℝ) < occupied X B := by exact_mod_cast hB
  have h1 := scheffe (fun k => borelMass_nonneg (k+1)) (fun k => by positivity) hps
    (hasSum_shares hn X B hB) hK (by
      refine (Finset.sum_le_sum (g := fun _ => ε/(4*(K+1))) fun k hk => ?_).trans ?_
      · have h2 := h k (Finset.mem_range.mp hk)
        rw [div_sub' hB'.ne', abs_div, abs_of_pos hB', div_le_iff₀ hB', mul_comm (occupied X B : ℝ)]
        exact h2
      · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_div_assoc,
          div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith)
  exact ⟨h1.1, h1.2.trans_eq (by ring)⟩

/-! ### Theorem A -/

/-- **Theorem A.** For all near fits at once the shares of the bin contents are close to the Borel
masses in total variation. -/
theorem contents_law (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {g : ∀ n : ℕ, (Fin n → ℝ) → ℝ → ℝ} (hg : CloseP f g) (hs : SlopeClose f g)
    {τ : ℕ → ℝ} (h0 : ∀ n, 0 ≤ τ n)
    (hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * τ n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    WHP f fun n X => ∀ B, PilotNear (g n X) X B (τ n) → 0 < occupied X B ∧
      Summable (fun k : ℕ => |(sizeCount X B (k+1) : ℝ) / occupied X B - borelMass (k+1)|) ∧
      ∑' k : ℕ, |(sizeCount X B (k+1) : ℝ) / occupied X B - borelMass (k+1)| ≤ ε := by
  obtain ⟨c, hc, hlow⟩ := ups_lower h hne
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 1 - ε/4 ≤ ∑ k ∈ Finset.range K, borelMass (k+1) := by
    have hps : HasSum (fun k => borelMass (k+1)) 1 := by
      have := (hasSum_nat_add_iff' (f := borelMass) 1).mpr hasSum_borelMass
      simpa [borelMass_zero] using this
    exact (Tendsto.eventually_const_le (by linarith : 1 - ε/4 < 1) hps.tendsto_sum_nat).exists
  -- the error allowed for one size, in units of n^{2/3}
  let η := ε/(4*(K+1))*(c/2)/4
  have hη : 0 < η := by positivity
  let η' := min η (c/2)
  have hη' : 0 < η' := by positivity
  have hball := WHP.ball (Finset.range K) fun k _ => completed_borel (k := k+1) h (by omega) hη
  refine ((hball.and ((near_excess h hg h0 hτ one_pos).and (near_excess h hg h0 hτ hc))).and
    ((hlow.and (deficit h hg hs h0 hτ hη')).and (WHP.of_ae (sample_regular h)))).transfer ?_
  filter_upwards [eventually_gt_atTop 0] with n hn X ⟨⟨h1, h2, h3⟩, ⟨h4, h5⟩, hreg', _⟩ B hB
  have hT : 0 < (n:ℝ)^(2/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  set R := (n:ℝ)^(2/3:ℝ)
  have hS := h4 B (h3 B hB)
  have hm := h5 B hB
  have hm1 := mul_le_mul_of_nonneg_right (min_le_right η (c/2)) hT.le
  have hm2 := mul_le_mul_of_nonneg_right (min_le_left η (c/2)) hT.le
  have hm3 : c/2*R ≤ occupied X B := by
    change _ ≤ _ + min η (c/2) * R at hm
    linarith
  have hB0 : 0 < occupied X B := by
    have : 0 < c/2*R := by positivity
    exact_mod_cast this.trans_le hm3
  refine ⟨hB0, shares_close hn hB0 hε.le hK fun k hk => ?_⟩
  obtain ⟨C, hC, hh, hCo, -, hCs⟩ := exists_completion hB.1 (fun i => hreg'.mem i)
    (reg_injective hreg')
  have h6 := h1 k (Finset.mem_range.mpr hk) B C (h2 B hB) hC hh hCo
  have h7 := hCs (k+1) (by omega)
  have hd : (occupied X C : ℝ) - occupied X B ≤ η*R := by
    rw [hCo]
    change _ ≤ _ + min η (c/2) * R at hm
    linarith
  have hd0 : (occupied X B : ℝ) ≤ occupied X C := by
    have := (abs_nonneg _).trans h7
    linarith
  have hp0 := borelMass_nonneg (k+1)
  have hp1 := mul_le_mul_of_nonneg_right (borelMass_le_one (k := k+1) (by omega))
    (sub_nonneg.mpr hd0)
  have hp2 := mul_nonneg hp0 (sub_nonneg.mpr hd0)
  have h8 : 4*(η*R) ≤ ε/(4*(K+1)) * occupied X B := by
    calc 4*(η*R) = ε/(4*(K+1))*(c/2*R) := by simp only [η]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm3 (by positivity)
  refine le_trans ?_ h8
  rw [abs_le] at h6 h7 ⊢
  constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]

end OracleCount.SharpCount
