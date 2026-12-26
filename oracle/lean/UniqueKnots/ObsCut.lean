module

public import Rigid.SharedKnots
import CountClt.BlockCut
import CountClt.ShapeProb
import Mathlib.Tactic

/-!
# Cuts at observations

The cut of a block in `CountClt.steep_cut_unif` is the mark of a shape, and this mark is an
observation. That theorem does not say so. Here it is stated with this addition for one density
(`exists_obs_cutter`), and for a row of blocks (`exists_obs_cuts`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace UniqueKnots
open OracleCount OracleCount.CLT OracleCount.AlmostSure OracleCount.GeneralPilot
open OracleCount.SharpRisk

variable {f : ℝ → ℝ} {n : ℕ}

/-- An observation in the block [c,d) is a cut. -/
def ObsCut (f : ℝ → ℝ) (n : ℕ) (c d : ℝ) (w : Batch) : Prop :=
  ∃ x, countIn {x} w = 1 ∧ Splits f n w c d x

/-- **A steep block has a cut at an observation**, with a probability bounded below, if the guards
hold. The event `G` uses the data in the block only. -/
theorem exists_obs_cutter {lo hi S β Λ B : ℝ} (hbd : Bounds f lo hi S) (hf : Continuous f)
    (hd : H1Density f) (hβ : 0 < β) (hΛ1 : 1 ≤ Λ) (hB : 0 ≤ B) :
    ∃ (b p : ℝ) (G : ℕ → ℝ → ℝ → Set Batch), 0 < b ∧ 0 < p ∧ ∀ᶠ n : ℕ in atTop,
      ∀ c d, IsBlock n b c d → MeasurableSet[countField (Ico c d)] (G n c d) ∧
        p ≤ (poissonSample (densLaw f) n).real (G n c d) ∧ (SteepOn Λ f c d →
        (∀ l r, 0 ≤ l → l < r → r ≤ 1 → (∃ p ∈ Ioo c d, l ≤ p ∧ p ≤ r) →
          β*(r-l)^3 ≤ bias f l r) →
        ∀ w ∈ G n c d, Guard f n B c d w → ObsCut f n c d w) := by
  have := hd.prob
  have : NullSingletonClass (densLaw f) := densLaw_null
  have hhi : 0 < hi := hbd.lo_pos.trans_le ((hbd.low 0 (by simp)).trans (hbd.high 0 (by simp)))
  have hΛ : 0 < Λ := by linarith
  let D := (Λ^2)^2
  have hD : 1 ≤ D := one_le_pow₀ (one_le_pow₀ hΛ1)
  let C₁ := 61*D
  let M := 5*D
  let ρ := 1/(22000*D)
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by unfold ρ; rw [div_le_one (by positivity)]; linarith
  have hC : 0 < C₁ := by positivity
  have hM : 0 < M := by positivity
  let K := C₁ + (M+1)/ρ + 1
  obtain ⟨J, hJ⟩ := exists_nat_ge (max 1 (2*S^2/β))
  have hJ1 : (1:ℝ) ≤ J := (le_max_left _ _).trans hJ
  let u := 8*rough Λ B K (ρ+Λ)^2*J^2/(Λ^2*β)
  have hu : 0 ≤ u := by positivity
  let m := u + 1
  have hm : 1 ≤ m := by unfold m; linarith
  let b := 4*(2+2*m)+4
  have hb : 0 < b := by positivity
  obtain ⟨q, hq, hsp⟩ := shape_prob (hbd.steady hf hd) hΛ hC hM hρ hρ1 hρ hb
  refine ⟨b, q, shapeEvent (lawTime (densLaw f)) Λ C₁ M ρ ρ b, hb, hq, ?_⟩
  have hTlim : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hsp, hTlim.eventually_ge_atTop 1] with n hsp hT1 c d hbl
  refine ⟨(hsp c d hbl).1, (hsp c d hbl).2.1, fun hs hlow w hw hG => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := (hsp c d hbl).2.2.2 w hw
  obtain ⟨hc, hd1, hb1, -⟩ := hbl
  set x := shapeMark (lawTime (densLaw f)) Λ C₁ M ρ ρ b n c d w
  have hn : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul n.cast_nonneg]; norm_num
  set T := (n:ℝ)^(1/3:ℝ) with hTdef
  have hT : 0 < T := by linarith
  have hR : (2+2*m)/T < (d-c)/4 := by rw [div_lt_iff₀ hT]; unfold b at hb1; linarith
  have hR0 : 0 < (2+2*m)/T := by positivity
  have hlong : Long f Λ S β (rough Λ B K (ρ+Λ)) m J c d :=
    { lip := hbd.lip, low := hlow, posJ := by exact_mod_cast one_pos.trans_le hJ1, one := hm
      parts := by
        have h1 := (le_max_right _ _).trans hJ
        rw [div_le_iff₀' hβ] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (by nlinarith) hβ.le)
      big := by
        have h1 : 8*rough Λ B K (ρ+Λ)^2*J^2 = Λ^2*β*u := by unfold u; field_simp
        rw [h1]
        exact mul_lt_mul_of_pos_left (by unfold m; nlinarith) (by positivity) }
  have hready : Ready f Λ B K (ρ+Λ) (target C₁ M ρ) n T c d x w :=
    { cont := hf, dens := hd, posΛ := hΛ, posB := hB, pose := by positivity
      oneT := hT1, size := hn, unit := hTdef, lo := hc, hi := hd1
      left := by linarith, right := by linarith, lip := target_lip hC hM hρ
      guard := hG
      close := fun σ z hz1 hz2 => by
        by_cases hzx : z = x
        · rw [hzx, height, sub_self, mul_zero, target_zero hM hρ, sub_zero]
          have h6 : Λ/T ≤ Λ := div_le_self hΛ.le hT1
          have h7 : 0 < Λ/T := by positivity
          split_ifs
          · rw [pathU_zero h3, abs_of_pos h7]; linarith
          · rw [pathL_zero, abs_zero]; positivity
        · have h6 : T*(z-x) ≠ 0 := mul_ne_zero hT.ne' (sub_ne_zero.mpr hzx)
          have h7 : x + T*(z-x)/T = z := by rw [mul_div_cancel_left₀ _ hT.ne']; ring
          obtain ⟨h8, h9⟩ := h5 _ h6 (by rw [h7]; exact hz1)
          rw [h7] at h8 h9
          have h10 : target C₁ M ρ (T*(z-x)) ≤ height (lawTime (densLaw f)) Λ n T w x σ z ∧
              height (lawTime (densLaw f)) Λ n T w x σ z ≤ target C₁ M ρ (T*(z-x)) + ρ := by
            unfold height
            split_ifs with hσ
            · exact h9 (hz2.resolve_right fun h => by simp [hσ] at h)
            · exact h8 (hz2.elim le_of_lt fun h => h.1.le)
          exact abs_le.mpr ⟨by linarith [h10.1], by linarith [h10.2]⟩ }
  refine ⟨x, h3, hready.splits hs hΛ1 hlong h3 rfl rfl hρ.le hρ (le_of_eq ?_)
    (h4 _ (by linarith) (by unfold b; linarith)) (by linarith) (by linarith)⟩
  change 1/(22000*D) + 1/(22000*D) = 1/(11000*D)
  have := (one_pos.trans_le hD).ne'
  field_simp
  norm_num

/-- **A row of k blocks in a steep interval has a cut at an observation**, up to a probability of
C exp(-c√k). -/
theorem exists_obs_cuts {lo hi S κ Λ u v : ℝ} (hbd : Bounds f lo hi S) (hf : Continuous f)
    (hd : H1Density f) (hκ : 0 < κ) (hΛ : 1 ≤ Λ) (hK : KinkedAt f κ Λ (Icc u v))
    (hs : SteepOn Λ f u v) [IsProbabilityMeasure (densLaw f)] :
    ∃ b C c : ℝ, 0 < b ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ (k : ℕ) (y : ℕ → ℝ),
      (∀ j < k, IsBlock n b (y j) (y (j+1))) → (∀ j < k, u ≤ y j ∧ y (j+1) ≤ v) →
      (poissonSample (densLaw f) n).real {w | ∀ j < k, ¬ ObsCut f n (y j) (y (j+1)) w} ≤
        C * Real.exp (-(c*√k)) := by
  have hΛ0 : 0 < Λ := by linarith
  have hhi : 0 < hi := hbd.lo_pos.trans_le ((hbd.low 0 (by simp)).trans (hbd.high 0 (by simp)))
  obtain ⟨B, hB, hrun⟩ := run_prob_two_unif hhi.le 0
  obtain ⟨b, p, G, hb, hp, hG⟩ := exists_obs_cutter hbd hf hd
    (show 0 < κ^3/(24*Λ^2) by positivity) hΛ hB
  obtain ⟨C, c, hC, hc, hr⟩ := hrun b p hb hp 0 le_rfl
  refine ⟨b, C, c, hb, hC, hc, ?_⟩
  filter_upwards [hG, eventually_gt_atTop 0] with n hG hn k y hy hyU
  have hid : HasCounts (poissonSample (densLaw f) n) id (densLaw f) n :=
    ⟨fun E hE => countField_le _ _ hE, fun E _ => rfl⟩
  have h2f : densLaw f ≤ 2 • densLaw f := by rw [two_smul]; exact Measure.le_add_right le_rfl
  refine le_trans (measureReal_mono ?_) (hr n hn f hd hbd.high G (fun c d h => (hG c d h).1) k y
    hy (densLaw f) h2f (fun x _ => by simp) (fun j hj => (hG _ _ (hy j hj)).2.1) (densLaw f) h2f
    (fun x _ => by simp) (poissonSample (densLaw f) n) id id hid hid fun _ _ _ _ => rfl)
  intro w hw j hj h
  obtain ⟨h1, h2⟩ := hyU j hj
  refine hw j hj ((hG _ _ (hy j hj)).2.2 (hs.sub h1 h2) (fun l r hl hlr hr ⟨z, hz, z1, z2⟩ => ?_)
    w h.1 h.2.1)
  exact hK.bias_low hf hκ hΛ0 hl hlr hr ⟨z, ⟨h1.trans hz.1.le, hz.2.le.trans h2⟩, z1, z2⟩

end UniqueKnots
