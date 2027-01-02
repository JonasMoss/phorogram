module
public import Penalised.FastRigidityArea
import Mathlib.Tactic

/-! Regular row sums control both the chain and its translations. All bounds are simultaneous in mesh start and chain size. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityTranslate
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid PressureGaussian SurvivalGrid RigidityRows RigidityUniform RigidityArea
open scoped Classical

variable {m n : ℕ} {G : Grid m} {x y h M : ℝ} {z : Vec m}
local notation "W" => RefreshPrune.noise G z

theorem average (G : Grid m) {b : ℕ} {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ i ∈ Finset.range b, |f i| ≤ C) :
    |G.step * ∑ i ∈ Finset.range b, f i| ≤ (b*G.step)*C := by
  rw [abs_mul,abs_of_pos G.pos]
  have hh := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ hf)
  rw [Finset.card_range,nsmul_eq_mul] at hh
  exact (mul_le_mul_of_nonneg_left hh G.pos.le).trans_eq (by ring)

theorem align_diff (hx : aligned G x) (hy : aligned G y) (he : x ≤ y) :
    aligned G (y-x) := by simpa using aligned_sub G hy hx (i := 1) (by simpa)

theorem integer (H : Good G z M) (hx : aligned G x) (hn : n ≤ m) :
    |W (x+n) - W x| ≤ M*√n := by
  simpa only [telescope,mul_one] using H.rows hx H.unit le_rfl hn

theorem short (H : Good G z M) (hx : aligned G x) (hy : aligned G y)
    (he : x ≤ y) (hs : y-x ≤ 1) : |W y - W x| ≤ M*√(y-x) := by
  have h := H.rows hx (align_diff hx hy he) hs G.size
  simpa [row] using h

theorem root (H : Good G z M) (hx : aligned G x) (hn : n ≤ m) :
    |chain G W x n| ≤ 3*M*√n := by
  obtain ⟨b,hb⟩ := H.unit
  have h₁ : |area G W (x+n)-area G W x-row W x n| ≤ M*√n := by
    rw [RigidityArea.regular G W hx H.unit n b hb.symm]
    have e : G.step * ∑ _ ∈ Finset.range b, row W x n = row W x n := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,mul_comm G.step,← hb,one_mul]
    conv_lhs => arg 1; rhs; rw [← e]
    rw [← mul_sub,← Finset.sum_sub_distrib]
    have ht (i : ℕ) (hi : i ∈ Finset.range b) :
        |row W (x+i*G.step) n - row W x n| ≤ M*√n := by
      have hw : (i:ℝ)*G.step ≤ 1 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hi).le) G.pos.le).trans_eq hb.symm
      exact (H.rows hx ⟨i,rfl⟩ hw hn).trans (mul_le_mul_of_nonneg_left
        (sqrt_le_sqrt (mul_le_of_le_one_right (Nat.cast_nonneg _) hw)) H.scale)
    simpa only [← hb,one_mul] using average G ht
  have h₂ := integer H hx hn
  rw [← telescope] at h₂
  unfold chain
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂])

theorem small_shift (H : Good G z M) (hx : aligned G x) (hh : aligned G h)
    (hs : h ≤ 1) (hn : n ≤ m) :
    |chain G W (x+h) n - chain G W x n| ≤ 4*M*√n*√h := by
  have h₀ : 0 ≤ h := by obtain ⟨b,rfl⟩ := hh; exact mul_nonneg (Nat.cast_nonneg _) G.pos.le
  have ht : |area G W (x+h+n)-area G W (x+h) -
      (area G W (x+n)-area G W x)| ≤ M*√n*√h := by
    obtain ⟨b,rfl⟩ := hh
    rw [add_right_comm x _ (n:ℝ),show ∀ a b c d : ℝ, a-b-(c-d)=a-c-(b-d) by intros; ring,
      rect G W hx H.unit]
    refine (average G fun i _ => integer H (aligned_add G hx ⟨1,by simp⟩ i) hn).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_sqrt h₀, sqrt_nonneg ((b:ℝ)*G.step)])
      (mul_nonneg H.scale (sqrt_nonneg _))
  have e := H.rows hx hh hs hn
  have e' := H.rows (RigidityArea.shift G hx H.unit 1) hh hs hn
  rw [sqrt_mul (Nat.cast_nonneg _)] at e e'
  rw [Nat.cast_one] at e'
  unfold chain
  rw [add_right_comm x h (1:ℝ)]
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp e,abs_le.mp e',abs_le.mp ht])


theorem translation (H : Good G z M) (hx : aligned G x) (hy : aligned G y) (hn : n ≤ m) :
    |chain G W y n - chain G W x n| ≤ 6*M*√((n:ℝ)*|y-x|) := by
  have hm := H.scale
  rw [sqrt_mul (Nat.cast_nonneg _)]
  by_cases h : |y-x| ≤ 1
  · have he : |chain G W y n - chain G W x n| ≤ 4*M*√n*√|y-x| := by
      rcases le_total x y with e|e
      · rw [abs_of_nonneg (sub_nonneg.mpr e)] at h ⊢
        simpa only [add_sub_cancel] using small_shift H hx (align_diff hx hy e) h hn
      rw [abs_sub_comm y,abs_of_nonneg (sub_nonneg.mpr e)] at h ⊢
      rw [abs_sub_comm]
      simpa only [add_sub_cancel] using small_shift H hy (align_diff hy hx e) h hn
    exact he.trans (by rw [← mul_assoc]; gcongr; norm_num)
  have hh : 1 ≤ √|y-x| := by simpa using sqrt_le_sqrt (le_of_not_ge h)
  refine (abs_sub _ _).trans ((add_le_add (root H hy hn) (root H hx hn)).trans ?_)
  rw [← mul_assoc]
  exact le_trans (le_of_eq (by ring : 3*M*√n+3*M*√n = 6*M*√n))
    (le_mul_of_one_le_right (by positivity) hh)

end OracleCount.Penalised.Extreme.Fast.RigidityTranslate
