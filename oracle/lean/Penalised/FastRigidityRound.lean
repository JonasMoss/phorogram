module
public import Penalised.FastRigidityChain
import Mathlib.Tactic

/-! An aligned near-unit competitor with arbitrary allowed excess width. It fills the exact endpoints even when their difference is not integral. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityRound
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid SurvivalWindow SurvivalGrid SurvivalFeasible RigidityMass
open scoped Classical

variable {m k : ℕ} {G : Grid m} {x y u : ℝ} {D : Bins}

theorem tile (hu : u ∈ Icc (1:ℝ) 2) (h₁ : aligned G 1) (h₂ : aligned G u)
    (hx : SurvivalConfidence.vertex G x) (hy : SurvivalConfidence.vertex G y)
    (hl : (k:ℝ) ≤ y-x) (hr : y-x ≤ k*u) :
    ∃ D, piece G x y D ∧ ∀ e ∈ D, e.2-e.1 ∈ Icc 1 u := by
  induction k generalizing x with
  | zero =>
    have he : x = y := by push_cast at hl hr; linarith
    subst y
    exact ⟨∅,⟨⟨by simp,by simp,by simp,by simp⟩,by simp⟩,by simp⟩
  | succ k ih =>
    rw [Nat.cast_succ] at hl hr
    let b := min (x+u) (y-k)
    have hb : b-x ∈ Icc 1 u := by
      constructor
      · rw [le_sub_iff_add_le]
        exact le_min (by linarith [hu.1]) (by linarith)
      exact sub_le_iff_le_add.mpr ((min_le_left _ _).trans_eq (by ring))
    have hb' : (k:ℝ) ≤ y-b := by linarith [show b ≤ y-k from min_le_right ..]
    have hc : y-b ≤ k*u := by
      rcases min_choice (x+u) (y-k) with h|h <;> unfold b <;> rw [h]
      · linarith
      nlinarith [hu.1,Nat.cast_nonneg (α := ℝ) k]
    have hby : b ≤ y := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hv : SurvivalConfidence.vertex G b := by
      apply SurvivalConfidence.vertex_of_aligned _ (hby.trans (SurvivalSafe.endpoints hy).2)
      rcases min_choice (x+u) (y-k) with h|h <;> unfold b <;> rw [h]
      · simpa using aligned_add G (align hx) h₂ 1
      simpa using aligned_sub G (align hy) h₁ (i := k)
        (by linarith [(SurvivalSafe.endpoints hx).1])
    obtain ⟨D,hD,hE⟩ := ih hv hb' hc
    have hxb : x < b := by linarith [hb.1]
    have hw : ∀ e ∈ {(x,b)} ∪ D, e.2-e.1 ∈ Icc 1 u := by
      intro e he
      rcases Finset.mem_union.mp he with h|h
      · obtain rfl := Finset.mem_singleton.mp h; exact hb
      exact hE e h
    exact ⟨_,⟨(Patch.singleton hxb hx hv).append hD.1 hxb.le hby,
      fun e he => Icc_subset_Icc (by norm_num) hu.2 (hw e he)⟩,hw⟩

theorem counts (hd : piece G x y D) (hl : x < y) :
    D.card * (1/2:ℝ) ≤ y-x ∧ y-x ≤ D.card * (2:ℝ) := by
  rw [← ShapePatch.sum_length hd.1 hl]
  constructor
  · simpa using Finset.card_nsmul_le_sum D (fun e => e.2-e.1) (1/2:ℝ) (fun e he => (hd.2 e he).1)
  simpa using Finset.sum_le_card_nsmul D (fun e => e.2-e.1) (2:ℝ) (fun e he => (hd.2 e he).2)

theorem ceiling (hk : (5:ℝ) ≤ k) (hd : G.step ≤ 1/k) (h₁ : aligned G 1) :
    ∃ u, aligned G u ∧ 4/k ≤ u-1 ∧ u-1 ≤ 5/k ∧ u ∈ Icc (1:ℝ) 2 := by
  have hp : (0:ℝ) < k := by linarith
  have hs := G.pos
  let b := ⌈(4/(k:ℝ))/G.step⌉₊
  have h₀ : 4/k ≤ b*G.step := (div_le_iff₀ hs).mp (Nat.le_ceil _)
  have h₂ : (b:ℝ)*G.step ≤ 5/k := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
      (by positivity : 0 ≤ 4/(k:ℝ)/G.step)).le hs.le
    rw [add_mul,div_mul_cancel₀ _ hs.ne'] at h
    unfold b
    linarith [show (4:ℝ)/k + 1/k = 5/k by ring]
  refine ⟨1+b*G.step,aligned_add G h₁ ⟨1,by simp⟩ b,by linarith,by linarith,
    by linarith [show (0:ℝ) < 4/k by positivity],?_⟩
  linarith [(div_le_one hp).mpr hk]

theorem competitor (hk : (5:ℝ) ≤ k) (hd : G.step ≤ 1/k) (h₁ : aligned G 1)
    (hx : SurvivalConfidence.vertex G x) (hy : SurvivalConfidence.vertex G y)
    (hl : (k:ℝ)/2 ≤ y-x) :
    ∃ D, piece G x y D ∧ ∀ e ∈ D, e.2-e.1 ∈ Icc (1:ℝ) (1+5/(k:ℝ)) := by
  obtain ⟨u,ha,hb,hc,hu⟩ := ceiling hk hd h₁
  have hp : (0:ℝ) < k := by linarith
  have hf := Nat.lt_floor_add_one (y-x)
  have h : 1 ≤ (⌊y-x⌋₊:ℝ)*(u-1) := by
    have h' : (k:ℝ)/4 ≤ ⌊y-x⌋₊ := by linarith
    exact le_trans (le_of_eq (by field_simp : (1:ℝ) = (k:ℝ)/4*(4/k)))
      (mul_le_mul h' hb (by positivity) (by positivity))
  obtain ⟨E,hE,he⟩ := tile hu h₁ ha hx hy (Nat.floor_le (by linarith : 0 ≤ y-x)) (by linarith)
  exact ⟨E,hE,fun e h => Icc_subset_Icc le_rfl (show u ≤ 1+5/(k:ℝ) by linarith) (he e h)⟩

end OracleCount.Penalised.Extreme.Fast.RigidityRound
