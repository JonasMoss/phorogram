module

public import TameBins.SureLoose
public import TameBins.SureGreedy
public import TameBins.SureInterface
public import TameBins.SparseMain
import Mathlib.Tactic

/-!
# One far region, off a rare event

`sure_frame` is `FrameGoal` with failure probabilities that have a finite sum.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open OracleCount
open TameBins.Sparse TameBins.Sparse.Prob

/-- The rates of `loose_rare`. -/
theorem loose_rates {e : ℝ} (he : 0 < e) {Y : ℕ → ℝ}
    (hY : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (9 / 10 : ℝ) ≤ Y n) : ∀ᶠ n : ℕ in atTop,
      (3 / 2 * reach n + 20 : ℝ) + √n * Real.log n *
        (2 * (2 * reach n + 6 + 1 : ℕ) * (3 / 2 * reach n + 20)) ≤ e * Y n := by
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hY, log_pow_le 3 (show (0 : ℝ) < 2 / 5 by norm_num)
    (show 0 < e / 15000 by positivity), hL.eventually_ge_atTop 1, eventually_ge_atTop 1]
    with n h1 h2 h3 h4
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h4
  have h3 : 1 ≤ Real.log n := h3
  have h5 := reach_le h4
  set L := Real.log n
  have hs : 1 ≤ √n := Real.one_le_sqrt.2 hn
  have a1 : (3 / 2 * reach n + 20 : ℝ) ≤ 82 * L := by linarith
  have a2 : ((2 * reach n + 6 + 1 : ℕ) : ℝ) ≤ 89 * L := by push_cast; linarith
  calc _ ≤ 82 * L + √n * L * (2 * (89 * L) * (82 * L)) := by gcongr
    _ ≤ √n * (82 * L ^ 3) + √n * (14596 * L ^ 3) := by
      refine add_le_add ?_ (le_of_eq (by ring))
      calc 82 * L ≤ 1 * (82 * L ^ 3) := by nlinarith [mul_self_nonneg L, sq_nonneg (L - 1)]
        _ ≤ _ := by gcongr
    _ ≤ √n * (15000 * L ^ 3) := by
      rw [← mul_add]; gcongr; nlinarith [pow_pos (zero_lt_one.trans_le h3) 3]
    _ ≤ √n * (15000 * (e / 15000 * (n : ℝ) ^ (2 / 5 : ℝ))) := by gcongr
    _ = e * (n : ℝ) ^ (9 / 10 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show (9 / 10 : ℝ) = 1 / 2 + 2 / 5 by norm_num,
        Real.rpow_add (by linarith)]; ring
    _ ≤ _ := by gcongr

/-- **The greedy bins of the sample**, off a rare event. -/
theorem greedy_rare {ν : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ν n)] {Y : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, Spread (ν n) n (Y n))
    (hY : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (9 / 10 : ℝ) ≤ Y n)
    (hYn : Tendsto (fun n => Y n / n) atTop (𝓝 0)) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hη : 0 < η) (k₀ : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      (sampleLaw n (ν n)).real {Z | ¬Greedy.Typical η k₀ ((1 - ε) * Y n)
        (pts (Y n) Z ∩ Ioc 0 ((1 - ε) * Y n))} ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨C, hC, hle⟩ := sample_le
  obtain ⟨C₁, c, hC₁, hc, h1⟩ := typical_rare hη k₀
  have hYT := tendsto_length hY
  have hT : Tendsto (fun n => (1 - ε) * Y n) atTop atTop := hYT.const_mul_atTop (by linarith)
  refine ⟨C.toReal * C₁, by positivity, ?_⟩
  filter_upwards [h, hYT.eventually_gt_atTop 0, eventually_gt_atTop 0,
    hYn.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)), hT.eventually h1, hY,
    exp_pow_le 2 (show (0 : ℝ) < 9 / 10 by norm_num) (show 0 < c * (1 - ε) from
      mul_pos hc (by linarith))] with n h3 h4 h5 h6 h7 h8 h9
  have hn : (0 : ℝ) < n := by exact_mod_cast h5
  rw [div_le_iff₀ hn] at h6
  have hT0 : 0 < (1 - ε) * Y n := mul_pos (by linarith) h4
  have hTY : (1 - ε) * Y n < Y n := by nlinarith
  have h10 := (hle n (ν n) (Y n) ⟨(1 - ε) * Y n, hT0.le⟩ h3 hT0 hTY
    (by change (1 - ε) * Y n ≤ _; linarith)
    fun X => ¬Greedy.Typical η k₀ ((1 - ε) * Y n) X).trans (mul_le_mul_right h7 C)
  have h11 : Real.exp (-(c * ((1 - ε) * Y n))) ≤ 1 / (n : ℝ) ^ 2 := by
    refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) h9
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 (by linarith)) hc.le
  rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h10
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h10).trans ?_
  calc _ ≤ C.toReal * (C₁ * (1 / (n : ℝ) ^ 2)) := by gcongr
    _ = _ := by ring

/-- **One far region**, off a rare event. -/
theorem sure_frame {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
    ∀ f D z (r₀ : ℕ → ℝ) (r₁ : ℕ → EReal) (Y : ℕ → ℝ),
      (∀ᶠ n in atTop, Frame f D n δ z (r₀ n) (r₁ n) (Y n)) →
      Tendsto (fun n => Y n / n) atTop (𝓝 0) → (∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (9 / 10 : ℝ) ≤ Y n) →
      AllBut f fun n X => ∃ τ : ℝ, 0 < τ ∧ ∀ P, NearD D f X τ P →
        ∑' k, |(lastIn (r₀ n) (r₁ n) X P (k + 1) : ℝ) -
          √(Real.exp 1) / 2 * sparse (k + 1) * Y n| ≤ ε * Y n := by
  set e := min (ε / 22) (1 / 50) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 50 := min_le_right _ _
  have he2 : 22 * e ≤ ε := by linarith [min_le_left (ε / 22) (1 / 50 : ℝ)]
  obtain ⟨B, M, T, K, μ₀, ν, μ, δ, hc⟩ := exists_constants he0 he1
  obtain ⟨hν, hμ⟩ := const_pos hc
  refine ⟨δ, hc.delta.1, hc.delta.2, fun f D z r₀ r₁ Y hF hYn hY => ?_⟩
  have hf : Density f := hF.exists.choose_spec.density
  have := hf.tail
  have hYT := tendsto_length hY
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, 1 - e ≤ ∑ k ∈ Finset.range k₀, sparse (k + 1) :=
    (Greedy.hasSum_sparse.tendsto_sum_nat.eventually
      (Ici_mem_nhds (show 1 - e < 1 by linarith))).exists
  set η := e / (2 * k₀ + 1)
  have hη : 0 < η := by positivity
  have hη1 : (2 * k₀ + 1) * η ≤ e := by simp only [η]; exact (by field_simp : _ = e).le
  have hp : ∀ n, IsProbabilityMeasure ((tailLaw f).map (place f n (r₀ n))) := fun n =>
    map_prob hf n (r₀ n)
  obtain ⟨C, hC, t1⟩ := greedy_rare (hF.mono fun n h => Prob.spread h) hY hYn he0
    (by linarith) hη k₀
  have t2 := border_tendsto hYT he0 T
  have t3 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
  refine AllBut.of_bound (summable_sq (12 + C)) ?_
  filter_upwards [hF, eventually_large hY he0 hc.delta.1 hμ hν, hYT.eventually_gt_atTop 0,
    t3 (4 * (B + 3 : ℝ) ^ 2), t1, t2.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)),
    loose_rates he0 hY, reach_top.eventually_ge_atTop (max 43 T),
    hYn.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)), t3 (8 * T), exp_log_sq 2,
    exp_pow_le 3 (show (0 : ℝ) < 1 / 3 by norm_num) two_pos, eventually_ge_atTop 1]
    with n g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13
  have hprob := hp n
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast g13
  set V := place f n (r₀ n)
  set Λ := sampleLaw n ((tailLaw f).map V)
  have hsp := hf.prob_samples n
  let S₁ : Set (Fin n → ℝ) :=
    {Z | 5 * e * Y n < num (pts (Y n) Z) (loose (pts (Y n) Z) e (Y n) B M T K μ₀)}
  let S₂ : Set (Fin n → ℝ) :=
    {Z | ¬Greedy.Typical η k₀ ((1 - e) * Y n) (pts (Y n) Z ∩ Ioc 0 ((1 - e) * Y n))}
  have b1 : (samples f n).real {X | (fun i => V (X i)) ∈ S₁} ≤ 8 / (n : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by linarith)] at g9
    refine (transfer_real hf n (r₀ n) S₁).trans ((loose_rare (t := √n * Real.log n) (R := reach n)
      (by omega) (Prob.spread g1) hc g4 g3 ((le_max_left _ _).trans g8) ((le_max_right _ _).trans g8)
      (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hn)) (by linarith)
      g7).trans ?_)
    have h1 : ((2 * n + 2 : ℕ) : ℝ) * (9 / 10) ^ reach n ≤ 4 * n ^ 2 * (1 / (n : ℝ) ^ 4) := by
      refine mul_le_mul ?_ (reach_pow g13) (by positivity) (by positivity)
      push_cast; nlinarith
    have h2 : 4 * (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 4) = 4 / (n : ℝ) ^ 2 := by field_simp
    rw [h2] at h1
    have h3 : 8 / (n : ℝ) ^ 2 = 4 / (n : ℝ) ^ 2 + 4 * (1 / (n : ℝ) ^ 2) := by ring
    rw [h3]; linarith
  have b2 : (samples f n).real {X | (fun i => V (X i)) ∈ S₂} ≤ C / (n : ℝ) ^ 2 :=
    (transfer_real hf n (r₀ n) S₂).trans g5
  have b3 : (samples f n).real {X | ¬∀ a b, a < b → |n * sampleMass X a b -
      (place f n (r₀ n) b - place f n (r₀ n) a)| ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ)} ≤
        4 / (n : ℝ) ^ 2 := by
    refine (err_fail hf (by omega) (r₀ n)).trans ?_
    have h1 : (n : ℝ) ^ (1 / 3 : ℝ) ≤ n := by
      calc (n : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
        _ = n := Real.rpow_one _
    rw [neg_mul]
    calc _ ≤ 2 * ((n : ℝ) + n) * (1 / (n : ℝ) ^ 3) := by gcongr
      _ = 4 / (n : ℝ) ^ 2 := by field_simp; ring
  have b4 : (samples f n).real {X | ¬Function.Injective X} = 0 := by
    rw [measureReal_def, show samples f n {X | ¬Function.Injective X} = 0 from
      ae_injective f n, ENNReal.toReal_zero]
  refine (measureReal_mono (h₂ := measure_ne_top _ _) (fun X hX => ?_)).trans
    ((measureReal_union_le _ _).trans ((add_le_add ((measureReal_union_le _ _).trans
      (add_le_add ((measureReal_union_le _ _).trans (add_le_add b1 b2)) b3)) b4.le).trans_eq
        (by ring)))
  by_contra hno
  simp only [mem_union, not_or, mem_ofPred_eq, not_not, S₁, S₂, not_lt] at hno
  obtain ⟨⟨⟨h1, l, h2, h3, h4⟩, h5⟩, h6⟩ := hno
  obtain ⟨τ, hτ, h7⟩ := det_goal f D n δ z (r₀ n) (r₁ n) (Y n) g1 e B M T K μ₀ ν μ hc _ g2 X h6 h5
  refine hX ⟨τ, hτ, fun P hP => ?_⟩
  have hm := marks_eq g1 X
  have h8 : Greedy.Upto (marks f (r₀ n) (r₁ n) X) ((1 - e) * Y n) l := by
    rw [hm]; exact h2.congr (by rw [inter_assoc, inter_self])
  have h9 := h7 P hP l h8
  rw [hm] at h9
  have h10 : ∑' k, |(lastIn (r₀ n) (r₁ n) X P (k + 1) : ℝ) - Greedy.sizeCount l (k + 1)| ≤
      10 * e * Y n := by
    refine h9.trans ?_
    change 2 * (num (pts (Y n) fun i => V (X i))
      (loose (pts (Y n) fun i => V (X i)) e (Y n) B M T K μ₀) : ℝ) ≤ _
    linarith
  obtain ⟨u, -, h11, -⟩ := h8
  have hl := hasSum_sizeCount (bins_pos h11)
  have h12 := combine (k₀ := k₀) (η := η) hl.summable (fun k => Nat.cast_nonneg _)
    hl (fun k => Greedy.sparse_nonneg _) Greedy.hasSum_sparse
    (by positivity) gamma_le g3 he0 (by linarith) rfl h3 (fun k hk => h4 (k + 1) (by omega) hk)
    hk₀ hη1 (by simpa using (by positivity : 0 ≤ 8 * e * Y n))
  have s1 : Summable fun k => (lastIn (r₀ n) (r₁ n) X P (k + 1) : ℝ) := by
    refine summable_of_ne_finset_zero (s := Finset.range n) fun k hk => ?_
    rw [lastIn_eq_zero _ _ _ _ (by have := Finset.mem_range.not.1 hk; omega), Nat.cast_zero]
  have s2 : Summable fun k => √(Real.exp 1) / 2 * sparse (k + 1) * Y n :=
    (Greedy.hasSum_sparse.summable.mul_left _).mul_right _
  have h13 := Summable.tsum_le_tsum (fun k => abs_sub_le (lastIn (r₀ n) (r₁ n) X P (k + 1) : ℝ)
    (Greedy.sizeCount l (k + 1)) (√(Real.exp 1) / 2 * sparse (k + 1) * Y n)) (s1.sub s2).abs
    ((s1.sub hl.summable).abs.add (hl.summable.sub s2).abs)
  rw [(s1.sub hl.summable).abs.tsum_add (hl.summable.sub s2).abs] at h13
  have h14 := mul_le_mul_of_nonneg_right he2 g3.le
  linarith

end TameBins.Sure
