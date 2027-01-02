module

public import GridMiddle.ForceSwing
public import GridH1.EdgeOccupation

/-! Two successive Poisson increments, centered on a nonuniform clock. -/
open Set Real MeasureTheory Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridMiddle

def clockJump (τ : ℕ → ℝ) (n Q : ℕ) (H a : ℝ) (i : ℕ) : Set Batch :=
  let x := n*(τ (i+Q)-τ i) + a*H
  {w | x < (countIn (Ico (τ i) (τ (i+Q))) w:ℝ) ∧
    (countIn (Ico (τ i) (τ (i+Q))) w:ℝ) < x+2*H}

def clockSwing (τ : ℕ → ℝ) (n Q : ℕ) (H : ℝ) (i : ℕ) : Set Batch :=
  clockJump τ n Q H 20 i ∩ clockJump τ n Q H (-50) (i+Q)

variable {τ : ℕ → ℝ} {n G Q : ℕ} {H c₁ c₂ : ℝ}

private theorem jump_meas (τ : ℕ → ℝ) (n Q i : ℕ) (H a : ℝ) :
    MeasurableSet[regionField (Ico (τ i) (τ (i+Q)))] (clockJump τ n Q H a i) := by
  let x := n*(τ (i+Q)-τ i) + a*H
  exact region_count measurableSet_Ico measurableSet_Ico Subset.rfl
    (t := {k : ℕ | x < (k:ℝ) ∧ (k:ℝ) < x+2*H}) (Set.to_countable _).measurableSet

theorem clockSwing_meas (ht : Monotone τ) (n Q i : ℕ) (H : ℝ) :
    MeasurableSet[regionField (Ico (τ i) (τ (i+2*Q)))] (clockSwing τ n Q H i) := by
  let _ := regionField (Ico (τ i) (τ (i+2*Q)))
  refine MeasurableSet.inter ?_ ?_
  · exact region_mono measurableSet_Ico measurableSet_Ico
      (Ico_subset_Ico le_rfl (ht (by omega))) _ (jump_meas τ n Q i H 20)
  · exact region_mono measurableSet_Ico measurableSet_Ico
      (Ico_subset_Ico (ht (by omega)) (ht (by omega))) _ (jump_meas τ n Q (i+Q) H (-50))

theorem clockSwing_chance (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    ∃ q T : ℝ, 0 < q ∧ q ≤ 1 ∧ 1 ≤ T ∧
    ∀ {τ : ℕ → ℝ} {n G Q i : ℕ} {H : ℝ}, Clock τ n G c₁ c₂ →
      i+2*Q ≤ G → T ≤ H → H^2 = (n:ℝ)/G*Q →
      q ≤ (poissonSample uniformTime n).real (clockSwing τ n Q H i) := by
  obtain ⟨c,hc,atom⟩ := poisson_atom_lower (52/√c₁) (by positivity)
  refine ⟨min 1 (c/√c₂*(c/√c₂)),max 1 (52/c₁),by positivity,min_le_left _ _,le_max_left _ _,?_⟩
  intro τ n G Q i H clk hi hh he
  have hh1 := (le_max_left _ _).trans hh
  have hh0 : 0 < H := by linarith
  have hbig := (div_le_iff₀ h₁).mp ((le_max_right _ _).trans hh)
  have band (j : ℕ) (hj : j+Q ≤ G) (a : ℝ) (ha : -50 ≤ a) (ha' : a ≤ 20) :
      c/√c₂ ≤ (poissonSample uniformTime n).real (clockJump τ n Q H a j) := by
    have hj' := Nat.le_add_right j Q
    obtain ⟨r,hr,law⟩ := ico_law n (clk.mem j (hj'.trans hj)).1 (clk.mono hj') (clk.mem _ hj).2
    have lo := clk.low j _ hj' hj
    have up := clk.high j _ hj' hj
    rw [Nat.cast_add,add_sub_cancel_left,← he,← hr] at lo up
    have hr1 : 1 ≤ (r:ℝ) := by
      nlinarith only [lo,hh1,mul_le_mul_of_nonneg_right hbig hh0.le]
    have hl : √c₁*H ≤ √(r:ℝ) := by
      rw [← Real.sqrt_sq hh0.le,← sqrt_mul h₁.le]
      exact sqrt_le_sqrt lo
    have hu : √(r:ℝ) ≤ √c₂*H := by
      rw [← Real.sqrt_sq hh0.le,← sqrt_mul h₂.le]
      exact sqrt_le_sqrt up
    let x := n*(τ (j+Q)-τ j) + a*H
    have hx : 0 ≤ x := by
      unfold x
      rw [← hr]
      nlinarith only [lo,mul_le_mul_of_nonneg_right hbig hh0.le,
        mul_le_mul_of_nonneg_right ha hh0.le,hh0]
    have hpk (k : ℕ) (hk : x < k) (hk' : (k:ℝ) < x+2*H) :
        c/(√c₂*H) ≤ (poissonSample uniformTime n).real
          {w | countIn (Ico (τ j) (τ (j+Q))) w = k} := by
      rw [law]
      have hr0 : 0 < (r:ℝ) := by linarith
      refine (div_le_div_of_nonneg_left hc.le (by positivity) hu).trans (atom r hr1 k ?_)
      unfold x at hk hk'
      rw [← hr] at hk hk'
      refine le_trans (b := 52*H) ?_ ?_
      · apply abs_le.mpr
        constructor <;> linarith only [hk,hk',mul_le_mul_of_nonneg_right ha hh0.le,
          mul_le_mul_of_nonneg_right ha' hh0.le,hh0]
      · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
        linarith only [hl]
    refine le_trans ?_ (interval_lower measurableSet_Ico hx (by linarith : 2 ≤ 2*H)
      (by positivity) hpk)
    exact le_of_eq (by field_simp)
  unfold clockSwing
  rw [region_pair n measurableSet_Ico measurableSet_Ico
    (disjoint_left.mpr fun _ h₁ h₂ => h₁.2.not_ge h₂.1) (jump_meas _ _ _ _ _ _) (jump_meas _ _ _ _ _ _)]
  exact (min_le_right _ _).trans (mul_le_mul (band i (by omega) 20 (by norm_num) le_rfl)
    (band (i+Q) (by omega) (-50) le_rfl (by norm_num)) (by positivity) measureReal_nonneg)

end OracleCount.GridH1
