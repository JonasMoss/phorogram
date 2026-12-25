module

public import TameBins.ZoneInterface
public import CountClt.PiecesFill
import Mathlib.Tactic

/-!
# A density on the unit interval with a given steep start

`exists_fit`: a function on `[0,v]`, `v ≤ 1/64`, that is steep and has the value 1 at `v` is the
start of a density on `[0,1]`. The rest comes from one use of `exists_fill`, and it is steep too. So
the density is in one class with absolute constants.
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace TameBins.Zone.Map
open OracleCount (H1Density)
open OracleCount.CLT

variable {G : ℝ → ℝ} {v : ℝ}

/-- **The continuation** to a density on `[0,1]`. -/
theorem exists_fit (hG : Continuous G) (h0 : 0 < v) (h1 : v ≤ 1 / 64)
    (hb : ∀ x ∈ Icc 0 v, 1 / 4 ≤ G x ∧ G x ≤ 4) (hv : G v = 1) (hs : SteepOn 3072 G 0 v) :
    ∃ g : ℝ → ℝ, Continuous g ∧ Bounds g (1 / 4) 4 3072 ∧ H1Density g ∧
      KinkedAt g (1 / 8) 3072 univ ∧ ∀ x ∈ Icc 0 v, g x = G x := by
  have hI := hG.intervalIntegrable (μ := volume) 0 v
  have i1 : 0 ≤ ∫ x in (0 : ℝ)..v, G x := intervalIntegral.integral_nonneg h0.le fun x hx => by
    linarith [(hb x hx).1]
  have i2 : ∫ x in (0 : ℝ)..v, G x ≤ 4 * v := by
    refine (intervalIntegral.integral_mono_on h0.le hI intervalIntegrable_const
      fun x hx => (hb x hx).2).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hv1 : 0 < 1 - v := by linarith
  -- the mean of the rest
  set μ := (1 - ∫ x in (0 : ℝ)..v, G x) / (1 - v) with hμ
  have e1 : μ * (1 - v) = 1 - ∫ x in (0 : ℝ)..v, G x := div_mul_cancel₀ _ hv1.ne'
  have hm : |1 - μ| ≤ 1 / 4 / 4 := by
    rw [abs_le]; constructor <;> nlinarith
  obtain ⟨ψ, p1, p2, -, p4, p5, p6⟩ := exists_fill (by linarith : v < 1) (h := 1 / 4) (by norm_num)
    hm hm
  obtain ⟨p6, p7⟩ := p6 3072 (by rw [div_le_iff₀ hv1]; linarith) (by linarith)
  have e : G v = ψ v := by rw [hv, p2]
  set g := splice G ψ v
  have g1 : ∀ x ∈ Icc 0 v, g x = G x := fun x hx => splice_left hx.2
  have g2 : ∀ x ∈ Icc v 1, g x = ψ x := fun x hx => splice_right e hx.1
  have hg : Continuous g := splice_cont hG p1 e
  have hm' := abs_le.1 hm
  have B : Bounds g (1 / 4) 4 3072 := by
    refine ⟨by norm_num, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · rcases le_total x v with h | h
      · rw [g1 x ⟨hx.1, h⟩]; exact (hb x ⟨hx.1, h⟩).1
      · rw [g2 x ⟨h, hx.2⟩]; linarith [(abs_le.1 (p5 x ⟨h, hx.2⟩)).1]
    · rcases le_total x v with h | h
      · rw [g1 x ⟨hx.1, h⟩]; exact (hb x ⟨hx.1, h⟩).2
      · rw [g2 x ⟨h, hx.2⟩]; linarith [(abs_le.1 (p5 x ⟨h, hx.2⟩)).2]
    · exact LipOn.join (LipOn.congr (fun x y hx hxy hy => hs.lip (by norm_num) hx hxy hy) g1)
        (p6.congr g2)
  refine ⟨g, hg, B, ?_, fun l r hl hlr hr _ => ?_, g1⟩
  · obtain ⟨K, hK⟩ := lipOn_of ⟨3072, by norm_num, B.lip⟩
    refine h1_of_lip (fun x hx => B.lo_pos.trans_le (B.low x hx)) hK ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 v)
      (hg.intervalIntegrable v 1), intervalIntegral.integral_congr (g := G) fun x hx => g1 x (by
        rwa [uIcc_of_le h0.le] at hx), intervalIntegral.integral_congr (g := ψ) fun x hx => g2 x (by
        rwa [uIcc_of_le (by linarith)] at hx), p4, e1]
    ring
  · classical
    obtain ⟨p, q, q1, q2, q3, q4, q5⟩ :=
      OracleCount.CLT.exists_gap {v, v + (1 - v) / 3, v + 2 * ((1 - v) / 3)} hlr
    refine ⟨p, q, q1, q3, le_trans ?_ q4, ?_⟩
    · have h3 : (2 : ℝ) ^ ({v, v + (1 - v) / 3, v + 2 * ((1 - v) / 3)} : Finset ℝ).card ≤ 2 ^ 3 :=
        pow_le_pow_right₀ (by norm_num) Finset.card_le_three
      calc 1 / 8 * (r - l) = (r - l) / 2 ^ 3 := by ring
        _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.2 hlr.le) (by positivity) h3
    · rcases le_or_gt q v with h | h
      · exact (hs.sub (hl.trans q1) h).congr fun x hx =>
          g1 x ⟨(hl.trans q1).trans hx.1, hx.2.trans h⟩
      have h' : v ≤ p := by
        by_contra! h'
        exact q5 v (by simp) ⟨h', h⟩
      exact (p7 p q h' q2 (q3.trans hr) (q5 _ (by simp)) (q5 _ (by simp))).congr fun x hx =>
        g2 x ⟨h'.trans hx.1, hx.2.trans (q3.trans hr)⟩

end TameBins.Zone.Map
