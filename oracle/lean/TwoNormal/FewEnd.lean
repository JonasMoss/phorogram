module

public import TwoNormal.FewMain
import Mathlib.Tactic

/-!
# Few bins in the flat intervals, and fewer near the bumps

`flatFew : FlatFew`, from `around`. A flat interval has at most the mass 1, so the third moment is at
most a constant times `n^(3/2)`. The zone has the mass `2 θ^(1/4)`, so its third moment is of smaller
order, and Markov's inequality gives the second statement.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal.Few
open TameBins CantorBins
open Bump (Ready)
open Lines (half zone_eq tendsto_θ zone_small Likely exists_event)

variable {h : ℝ → ℝ} {K n : ℕ} {J : Fin K → Set ℝ} {k : Fin K}

theorem tendsto_nθ : Tendsto (fun n : ℕ => √(n * θ n)) atTop atTop := by
  refine Real.tendsto_sqrt_atTop.comp ?_
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    · filter_upwards [eventually_gt_atTop 1] with x hx
      exact div_pos (Real.log_pos hx) (by linarith)
  refine (h1.inv_tendsto_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp [θ, div_eq_mul_inv]

/-- The two bounds for each flat interval: for all of it, and for the zone. -/
theorem both (hh : Level h) (hJ : Flats h J) : ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ k,
    Bounds (bumped h J n) n (sInf (J k)) (sSup (J k)) (144 * (A * n) ^ (3 / 2 : ℝ) + 32) ∧
    Bounds (bumped h J n) n (zoneL (J k) n ((law h).real (J k)))
      (zoneR (J k) n ((law h).real (J k)))
      (144 * (A * n * θ n ^ (1 / 4 : ℝ)) ^ (3 / 2 : ℝ) + 32) := by
  obtain ⟨C, hC, H⟩ := part_all
  obtain ⟨B, hB, hL⟩ := bump_lip
  have hB0 : 0 < B := by linarith
  refine ⟨4 * (C * (1 + B)), by positivity, ?_⟩
  have h34 : ∀ᶠ n in atTop, θ n ^ (3 / 4 : ℝ) ≤ 1 / 2 := by
    have := tendsto_θ.rpow_const (p := 3 / 4) (.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at this
    exact this.eventually_le_const (by norm_num)
  have hz : ∀ᶠ n in atTop, ∀ k, half h J n k ≤ (sSup (J k) - sInf (J k)) / 2 :=
    eventually_all.2 fun k => (Lines.tendsto_half h J k).eventually_le_const
      (_root_.half_pos (sub_pos.2 (Bump.flat_level hh hJ k).1))
  filter_upwards [H, Bump.ready hh hJ, tendsto_nθ.eventually_ge_atTop (2 * B),
    tendsto_θ.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num), h34, hz] with
    n H hR hn hθ h34 hz k
  have hd := (hR.twin hh hJ).density
  have hc : 0 < h (mid (J k)) := by linarith [Bump.height hh hJ k]
  have := hh.shape.density.prob
  have hM : h (mid (J k)) * (sSup (J k) - sInf (J k)) ≤ 1 := by
    rw [← Bump.mass hh hJ k]; exact measureReal_le_one
  have hm : mid (J k) = (sInf (J k) + sSup (J k)) / 2 := rfl
  have ht := hR.θ_pos
  have hzk := hz k
  have hq : 0 ≤ θ n ^ (1 / 4 : ℝ) := by positivity
  have h2 : 2 * (θ n / h (mid (J k))) ≤ half h J n k := by
    have e : θ n = θ n ^ (3 / 4 : ℝ) * θ n ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add ht]; norm_num
    rw [half, mul_div_assoc']
    gcongr
    nlinarith
  have hw : 0 < θ n / h (mid (J k)) := by positivity
  obtain ⟨e1, e2⟩ := zone_eq hh hJ n k
  have P := H _ B _ hd hB0.le hc
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have W {a b D : ℝ} (g0 : 0 ≤ b - a) (g : h (mid (J k)) * (b - a) ≤ 2 * D)
      (hb : Bounds (bumped h J n) n a b (144 * (C * (1 + B) * (n * (2 * h (mid (J k))) * (b - a))) ^
        (3 / 2 : ℝ) + 32)) :
      Bounds (bumped h J n) n a b (144 * (4 * (C * (1 + B)) * n * D) ^ (3 / 2 : ℝ) + 32) := by
    obtain ⟨Y, y1, y2⟩ := hb
    refine ⟨Y, y1.mono ?_, y2⟩
    have : C * (1 + B) * (n * (2 * h (mid (J k))) * (b - a)) ≤ 4 * (C * (1 + B)) * n * D := by
      calc _ = 2 * (C * (1 + B)) * n * (h (mid (J k)) * (b - a)) := by ring
        _ ≤ 2 * (C * (1 + B)) * n * (2 * D) := by gcongr
        _ = _ := by ring
    gcongr
  constructor
  · have := W (D := 1) (by linarith) (by linarith) (around P hC hh hJ hR hB hL hn hθ le_rfl le_rfl
      (by linarith) (by linarith))
    rwa [mul_one] at this
  · rw [e1, e2]
    refine W (by linarith) (le_of_eq ?_) (around P hC hh hJ hR hB hL hn hθ (by linarith)
      (by linarith) (by linarith) (by linarith))
    unfold half; field_simp; ring

/-- **Few bins.** -/
theorem flatFew : FlatFew := by
  intro h K J hh hJ
  obtain ⟨A, hA, H⟩ := both hh hJ
  constructor
  · refine ⟨(K : ℝ) ^ 3 * (144 * A ^ (3 / 2 : ℝ) + 32), ?_⟩
    filter_upwards [H, Bump.ready hh hJ] with n H hR
    choose Y y1 y2 using fun k => (H k).1
    have T := Third.sum y1
    rw [Fintype.card_fin] at T
    have hn : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hR.one.le) (by norm_num)
    refine ⟨_, T.nonneg, T.mem, T.le.trans ?_, ?_⟩
    · rw [Real.mul_rpow hA.le n.cast_nonneg, mul_assoc]
      gcongr
      linarith
    · filter_upwards [ae_all_iff.2 y2] with X hX s hs k
      exact (hX k s hs).trans
        (Finset.single_le_sum (f := fun k => Y k X) (fun i _ => (y1 i).nonneg X) (Finset.mem_univ k))
  · intro η hη
    have hε : 0 < η / (K + 1) := by positivity
    have lim : Tendsto (fun n : ℕ => (144 * (A * θ n ^ (1 / 4 : ℝ)) ^ (3 / 2 : ℝ) +
        32 * ((√n)⁻¹) ^ 3) / η ^ 3) atTop (𝓝 0) := by
      have l1 := tendsto_θ.rpow_const (p := 1 / 4) (.inr (by norm_num))
      have l2 := (l1.const_mul A).rpow_const (p := 3 / 2) (.inr (by norm_num))
      have l3 := ((Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop (𝕜 := ℝ)).pow 3
      have := ((l2.const_mul 144).add (l3.const_mul 32)).div_const (η ^ 3)
      norm_num [Real.zero_rpow] at this
      norm_num
      exact this
    have L : Likely h J η fun n X => ∀ k, ∀ s, Gap.IsBest (bumped h J n) (Icc 0 1) X s →
        (Rest.inside (Icc (zoneL (J k) n ((law h).real (J k)))
          (zoneR (J k) n ((law h).real (J k)))) s : ℝ) ≤ η * √n := by
      refine Likely.all hη.le fun k => ?_
      filter_upwards [H, Bump.ready hh hJ, lim.eventually_le_const hε] with n H hR hl
      have := (hR.twin hh hJ).density.prob_samples n
      obtain ⟨Y, y1, y2⟩ := (H k).2
      have hn : (0 : ℝ) < n := by exact_mod_cast zero_lt_one.trans hR.one
      have hs := Real.sqrt_pos.2 hn
      refine exists_event (B := {X | η * √n ≤ Y X}) ((y1.tail (by positivity)).trans ?_) ?_
      · refine le_trans (le_of_eq ?_) hl
        have ht := hR.θ_pos
        have e : A * n * θ n ^ (1 / 4 : ℝ) = A * θ n ^ (1 / 4 : ℝ) * √n ^ 2 := by
          rw [Real.sq_sqrt hn.le]; ring
        have e2 : (√(n : ℝ) ^ 2) ^ (3 / 2 : ℝ) = √n ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_natCast]; norm_num
        rw [e, Real.mul_rpow (by positivity) (by positivity), e2]
        field_simp
      · filter_upwards [y2] with X hX hB s hs
        exact (hX s hs).trans (not_le.1 hB).le
    filter_upwards [L] with n ⟨S, s1, s2, s3⟩
    exact ⟨S, s1, s2, fun X hX s hs k => s3 X hX k s hs⟩

end TwoNormal.Few
