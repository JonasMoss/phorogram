module
public import Penalised.FastRigidityTranslate
import Mathlib.Tactic

/-! Changing the length of a single reference bin. The primitive is centered at the reference endpoint on either side of the cut. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityLeaf
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid PressureGaussian SurvivalGrid RigidityRows RigidityUniform RigidityArea RigidityTranslate
open scoped Classical

variable {m : ℕ} {G : Grid m} {x y c M : ℝ} {z : Vec m}
local notation "W" => RefreshPrune.noise G z

theorem increment (H : Good G z M) (hx : aligned G x) (hy : aligned G y)
    (hs : |y-x| ≤ 1) : |W y - W x| ≤ M*√|y-x| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hs ⊢
    exact RigidityTranslate.short H hx hy h hs
  rw [abs_sub_comm y,abs_of_nonneg (sub_nonneg.mpr h)] at hs ⊢
  rw [abs_sub_comm]
  exact RigidityTranslate.short H hy hx h hs

theorem area_center (H : Good G z M) (hx : aligned G x) (hy : aligned G y)
    (hc : aligned G c) (he : x ≤ y) (hs : y-x ≤ 1) (hi : c ∈ Icc x y) :
    |area G W y - area G W x - (y-x)*W c| ≤ M*√(y-x) := by
  obtain ⟨b,hb⟩ := align_diff hx hy he
  have ha : area G W y - area G W x =
      G.step * ∑ i ∈ Finset.range b, W (x+i*G.step) := by
    simpa only [← hb,add_sub_cancel] using RigidityArea.add G W hx b
  have eq : (y-x)*W c = G.step * ∑ _ ∈ Finset.range b, W c := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,hb]; ring
  rw [ha,eq,← mul_sub,← Finset.sum_sub_distrib]
  have ht (i : ℕ) (hi' : i ∈ Finset.range b) :
      |W (x+i*G.step) - W c| ≤ M*√(y-x) := by
    have h₀ := mul_nonneg (Nat.cast_nonneg i) G.pos.le
    have h₁ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hi').le) G.pos.le
    have h : |x+i*G.step-c| ≤ y-x := abs_le.mpr (by constructor <;> linarith [hi.1,hi.2])
    exact (increment H hc (aligned_add G hx ⟨1,by simp⟩ i) (h.trans hs)).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) H.scale)
  exact (average G ht).trans (mul_le_of_le_one_left (mul_nonneg H.scale (sqrt_nonneg _))
    (hb.symm.trans_le hs))

theorem centered (H : Good G z M) (hx : aligned G x) (hy : aligned G y)
    (hs : |y-x| ≤ 1) :
    |area G W y - area G W x - (y-x)*W x| ≤ M*√|y-x| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hs ⊢
    exact area_center H hx hy hx h hs ⟨le_rfl,h⟩
  rw [abs_sub_comm y,abs_of_nonneg (sub_nonneg.mpr h)] at hs ⊢
  rw [← abs_neg,show -(area G W y - area G W x - (y-x)*W x) =
    area G W x - area G W y - (x-y)*W x by ring]
  exact area_center H hy hx hx h hs ⟨h,le_rfl⟩

theorem leaf (H : Good G z M) (hx : aligned G x) (hy : aligned G y)
    (hs : y-x ∈ Icc (1/2:ℝ) 2) :
    |RigidityArea.cross G W x y - chain G W x 1| ≤ 5*M*√|y-x-1| := by
  have ha : aligned G (x+1) := by simpa using RigidityArea.shift G hx H.unit 1
  have he : |y-(x+1)| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hs.1,hs.2])
  have hm := H.scale
  have h₁ := centered H ha hy he
  have h₂ := increment H ha hy he
  have h₃ : |W (x+1)-W x| ≤ M := by simpa using integer H hx G.size
  have h₄ : |(y-x)*(W y-W (x+1))| ≤ 2*(M*√|y-(x+1)|) := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith [hs.1],hs.2⟩) h₂ (abs_nonneg _) (by norm_num)
  have h₅ : |(y-(x+1))*(W (x+1)-W x)| ≤ M*√|y-(x+1)| := by
    rw [abs_mul,mul_comm]
    have h : |y-(x+1)| ≤ √|y-(x+1)| :=
      (le_sqrt (abs_nonneg _) (abs_nonneg _)).mpr (by nlinarith [abs_nonneg (y-(x+1))])
    exact mul_le_mul h₃ h (abs_nonneg _) hm
  rw [chain_one,show y-x-1 = y-(x+1) by ring]
  unfold RigidityArea.cross
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₄,abs_le.mp h₅])

end OracleCount.Penalised.Extreme.Fast.RigidityLeaf
