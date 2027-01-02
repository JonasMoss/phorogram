import MenuOrder.NearSum
import MenuOrder.Part

/-! # The mean of the weighted squared noise of the moves

`move_mean`: the mean of `moveW` is at most a multiple of the mean of `weight` and the variation. The
weight of a knot depends on the sample only through the cells, so `part_mean` applies. -/

open MeasureTheory ProbabilityTheory Set
open scoped Classical
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral

variable {f f' : ℝ → ℝ} {σ : ℝ} {n N k c : ℕ} {A : ℝ} {ρ : ℕ → ℝ}

theorem in_cell (hN : 0 < N) {l : ℕ} {x : ℝ} (hx : x ∈ Ico (gp N c) (gp N (c+1))) :
    x ∈ Ico (gp N l) (gp N (l+1)) ↔ l = c := by
  constructor
  · intro h
    have h1 := (gp_lt hN).1 (h.1.trans_lt hx.2)
    have h2 := (gp_lt hN).1 (hx.1.trans_lt h.2)
    omega
  · rintro rfl; exact hx

/-- The noise of the cells does not see where in its cell an observation lies. -/
theorem noi_update (hn : 0 < n) (hN : 0 < N) (X : Fin n → ℝ) (i : Fin n) {x y : ℝ}
    (hx : x ∈ Ico (gp N c) (gp N (c+1))) (hy : y ∈ Ico (gp N c) (gp N (c+1))) :
    noi f (Function.update X i x) N = noi f (Function.update X i y) N := by
  funext l
  unfold noi
  rw [dev_eq hn, dev_eq hn]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h
    simp only [Function.update_self, indicator_apply, in_cell hN hx, in_cell hN hy]
  · simp only [Function.update_of_ne h]

theorem dev_bound (hD : Dens f f') (hn : 0 < n) {l r : ℝ} (h0 : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (X : Fin n → ℝ) : |dev f X l r| ≤ n := by
  have q1 : 0 ≤ prim f r - prim f l ∧ prim f r - prim f l ≤ 1 := ⟨sub_nonneg.2 (hD.mono hlr), by
    have a1 := hD.mono hr; have a2 := hD.mono h0
    rw [hD.prim_one] at a1; rw [prim_zero] at a2; linarith⟩
  rw [dev_eq hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp))
  rw [indicator_apply, abs_le]
  split_ifs <;> constructor <;> linarith

theorem cnt_dev (hn : 0 < n) (X : Fin n → ℝ) (N l : ℕ) : cnt X N l (l+1) =
    dev f X (gp N l) (gp N (l+1)) + n * (prim f (gp N (l+1)) - prim f (gp N l)) := by
  rw [dev_eq hn, Finset.sum_sub_distrib]
  simp [cnt]; ring

/-- One knot, with a part [a,b) of the cell c next to it. -/
theorem knot_part (hD : Dens f f') (hN : 0 < N) (hNn : (N:ℝ) ≤ wid σ * n) (hk : k ∈ Finset.Ico 1 N)
    (hc : c = k ∨ c + 1 = k) {a b : ℝ} (ha : gp N c ≤ a) (hab : a ≤ b) (hb : b ≤ gp N (c+1)) (A : ℝ) :
    Integrable (fun X => jump A (lev f n N) k N (noi f X N) * (dev f X a b / nu n N)^2) (iidLaw (densLaw f) n) ∧
    ∫ X, jump A (lev f n N) k N (noi f X N) * (dev f X a b / nu n N)^2 ∂iidLaw (densLaw f) n ≤
      (2 + 2*wid σ) * ∫ X, jump A (lev f n N) k N (noi f X N) * cell2 (noi f X N) k ∂iidLaw (densLaw f) n +
      2*(wid σ + top f') * ∫ X, jump A (lev f n N) k N (noi f X N) ∂iidLaw (densLaw f) n := by
  have hprob := hD.prob
  have hk' := Finset.mem_Ico.1 hk
  have hcN : c < N := by omega
  have hn : 0 < n := pos_of_wid hN hNn
  have hν := nu_pos hn hN
  have hν2 := nu_sq n N
  have hq := wid_ge σ
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hν1 : 1/nu n N ≤ wid σ := by
    have h1 := nu_wide hN hNn
    rw [div_le_iff₀ hν]
    refine (one_le_sq_iff₀ (by positivity)).1 ?_
    rw [mul_pow]
    calc 1 ≤ nu n N^2 * wid σ := h1
      _ ≤ nu n N^2 * wid σ * wid σ := le_mul_of_one_le_right (by positivity) hq
      _ = _ := by ring
  set Φ : (Fin n → ℝ) → ℝ := fun X => jump A (lev f n N) k N (noi f X N) with hΦ
  have hm : Measurable Φ := (jump_meas A (lev f n N) k N).comp (noi_meas f n N)
  have hΦ0 (X : Fin n → ℝ) : 0 ≤ Φ X := jump_nonneg _ _ _ _ _
  have hΦB (X : Fin n → ℝ) : Φ X ≤ 2*var (lev f n N) N := jump_le_var _ _ _ _ _
  have hV := var_nonneg (lev f n N) N
  have h0 : 0 ≤ a := (gp_nonneg N c).trans ha
  have h1 : b ≤ 1 := hb.trans ((gp_le_one hN).2 hcN)
  have key := part_mean (Φ := Φ) hD hn hcN ha hab hb hm hΦ0 hΦB fun X i x y hx hy => by
    simp only [hΦ]; rw [noi_update hn hN X i hx hy]
  have i0 : Integrable Φ (iidLaw (densLaw f) n) := Integrable.of_bound hm.aestronglyMeasurable
    (2*var (lev f n N) N) (ae_of_all _ fun X => by rw [Real.norm_of_nonneg (hΦ0 X)]; exact hΦB X)
  have bd {F : (Fin n → ℝ) → ℝ} (hF : Measurable F) {K : ℝ} (hK : ∀ X, |F X| ≤ K) :
      Integrable (fun X => Φ X * F X) (iidLaw (densLaw f) n) := by
    refine Integrable.of_bound (hm.mul hF).aestronglyMeasurable (2*var (lev f n N) N*K) (ae_of_all _ fun X => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΦ0 X)]
    exact mul_le_mul (hΦB X) (hK X) (abs_nonneg _) (by positivity)
  have dsq {l r : ℝ} (h0 : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) :
      Integrable (fun X => Φ X * dev f X l r^2) (iidLaw (densLaw f) n) :=
    bd ((dev_meas f n l r).pow_const 2) (K := (n:ℝ)^2) fun X => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (dev_bound hD hn h0 hlr hr X) 2
  have i1 := dsq h0 hab h1
  have i2 := dsq (gp_nonneg N c) (gp_mono N c.le_succ) ((gp_le_one hN).2 hcN)
  have i3 : Integrable (fun X => Φ X * cnt X N c (c+1)) (iidLaw (densLaw f) n) := by
    have : (fun X : Fin n → ℝ => Φ X * cnt X N c (c+1)) = fun X => Φ X * dev f X (gp N c) (gp N (c+1)) +
        Φ X * (n * (prim f (gp N (c+1)) - prim f (gp N c))) := by
      funext X; rw [cnt_dev (f := f) hn]; ring
    rw [this]
    exact (bd (dev_meas f n _ _) fun X => dev_bound hD hn (gp_nonneg N c) (gp_mono N c.le_succ)
      ((gp_le_one hN).2 hcN) X).add (i0.mul_const _)
  have i4 : Integrable (fun X => Φ X * cell2 (noi f X N) k) (iidLaw (densLaw f) n) := by
    have hc := cell2_int hD hn hk 1
    refine (hc.const_mul (2*var (lev f n N) N)).mono' ?_ (ae_of_all _ fun X => ?_)
    · refine (hm.mul ?_).aestronglyMeasurable
      exact (by unfold cell2; fun_prop : Measurable fun g : ℕ → ℝ => cell2 g k).comp (noi_meas f n N)
    · rw [Real.norm_of_nonneg (mul_nonneg (hΦ0 X) (cell2_nonneg _ _)), pow_one]
      exact mul_le_mul_of_nonneg_right (hΦB X) (cell2_nonneg _ _)
  have e : (fun X : Fin n → ℝ => Φ X * (dev f X a b/nu n N)^2) =
      fun X => (nu n N^2)⁻¹ * (Φ X * dev f X a b^2) := by
    funext X; rw [div_pow]; ring
  refine ⟨by change Integrable (fun X => Φ X * (dev f X a b/nu n N)^2) _; rw [e]; exact i1.const_mul _, ?_⟩
  change ∫ X, Φ X * (dev f X a b/nu n N)^2 ∂_ ≤ _
  rw [e, integral_const_mul]
  have hs (X : Fin n → ℝ) : (nu n N^2)⁻¹ * (2*(Φ X * dev f X (gp N c) (gp N (c+1))^2) +
      2*(Φ X * cnt X N c (c+1))) ≤ (2+2*wid σ)*(Φ X * cell2 (noi f X N) k) + 2*(wid σ + top f') * Φ X := by
    have e1 : dev f X (gp N c) (gp N (c+1)) = nu n N * noi f X N c := by unfold noi; field_simp
    have e2 : (nu n N^2)⁻¹ * cnt X N c (c+1) = noi f X N c * (1/nu n N) + mea f N c := by
      rw [cnt_dev (f := f) hn, e1]; unfold mea; rw [mul_add]
      congr 1
      · field_simp
      · rw [hν2]; field_simp
    have h2 : noi f X N c^2 ≤ cell2 (noi f X N) k := by
      unfold cell2
      rcases hc with rfl | rfl
      · nlinarith [sq_nonneg (noi f X N (c-1))]
      · rw [Nat.add_sub_cancel]; nlinarith [sq_nonneg (noi f X N (c+1))]
    have h3 : noi f X N c * (1/nu n N) ≤ (1 + cell2 (noi f X N) k) * wid σ := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_pos (show 0 < 1/nu n N by positivity)]
      have h4 : |noi f X N c| ≤ 1 + cell2 (noi f X N) k := by
        have : |noi f X N c| ≤ 1 + noi f X N c^2 := by
          rw [← sq_abs]; nlinarith [sq_nonneg (|noi f X N c| - 1), abs_nonneg (noi f X N c)]
        linarith
      exact mul_le_mul h4 hν1 (by positivity) ((abs_nonneg _).trans h4)
    have h5 := mea_le hD hcN
    have h6 : (nu n N^2)⁻¹ * (2*(Φ X * dev f X (gp N c) (gp N (c+1))^2) + 2*(Φ X * cnt X N c (c+1))) =
        Φ X * (2*noi f X N c^2 + 2*((nu n N^2)⁻¹ * cnt X N c (c+1))) := by rw [e1]; field_simp
    rw [h6, e2]
    have h7 := mul_le_mul_of_nonneg_left (show 2*noi f X N c^2 + 2*(noi f X N c * (1/nu n N) + mea f N c) ≤
      (2+2*wid σ)*cell2 (noi f X N) k + 2*(wid σ + top f') by linarith) (hΦ0 X)
    refine h7.trans (le_of_eq ?_); ring
  have h8 := integral_mono (((i2.const_mul 2).add (i3.const_mul 2)).const_mul (nu n N^2)⁻¹)
    ((i4.const_mul (2+2*wid σ)).add (i0.const_mul (2*(wid σ + top f')))) hs
  rw [integral_const_mul, integral_add' (i2.const_mul 2) (i3.const_mul 2),
    integral_add' (i4.const_mul _) (i0.const_mul _)] at h8
  simp only [integral_const_mul] at h8
  exact (mul_le_mul_of_nonneg_left key (by positivity)).trans h8

/-- **The mean of the weighted squared noise of the moves.** -/
theorem move_mean (hD : Dens f f') (hN : 0 < N) (hNn : (N:ℝ) ≤ wid σ * n) (hρ : ∀ k ≤ N, |ρ k - k| ≤ 1/4)
    (A : ℝ) (iw : Integrable (fun X => weight A (lev f n N) (noi f X N) N) (iidLaw (densLaw f) n)) :
    Integrable (fun X => moveW A f X N ρ) (iidLaw (densLaw f) n) ∧
    ∫ X, moveW A f X N ρ ∂iidLaw (densLaw f) n ≤
      (2 + 2*wid σ) * ∫ X, weight A (lev f n N) (noi f X N) N ∂iidLaw (densLaw f) n +
      4*(wid σ + top f') * var (lev f n N) N := by
  have hprob := hD.prob
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hn : 0 < n := pos_of_wid hN hNn
  have hq := wid_ge σ
  have ht := top_ge f'
  set α := lev f n N with hα
  have hV := var_nonneg α N
  have split (y : ℕ → ℝ) (g : ℕ → ℝ) : knotSum (taxed A α g) (fun i k j => (osc α i k + osc α k j) * y k) N =
      ∑ k ∈ Finset.Ico 1 N, jump A α k N g * y k := by
    rw [← knot_sums]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [jump, mul_comm, ← knotSum_mul]
    refine knotSum_congr fun i q j _ _ _ => ?_
    split_ifs with h
    · rw [h]; ring
    · rw [mul_zero]
  have e1 (X : Fin n → ℝ) : moveW A f X N ρ = ∑ k ∈ Finset.Ico 1 N, jump A α k N (noi f X N) * mov f X N ρ k^2 :=
    split _ _
  have e2 (X : Fin n → ℝ) : weight A α (noi f X N) N =
      ∑ k ∈ Finset.Ico 1 N, jump A α k N (noi f X N) * cell2 (noi f X N) k := split _ _
  have e3 (g : ℕ → ℝ) : ∑ k ∈ Finset.Ico 1 N, jump A α k N g ≤ 2*var α N := by
    have := split (fun _ => 1) g
    simp only [mul_one] at this
    rw [← this]; exact jumps_le _ _ _
  -- one knot
  have one (k : ℕ) (hk : k ∈ Finset.Ico 1 N) :
      Integrable (fun X => jump A α k N (noi f X N) * mov f X N ρ k^2) (iidLaw (densLaw f) n) ∧
      ∫ X, jump A α k N (noi f X N) * mov f X N ρ k^2 ∂iidLaw (densLaw f) n ≤
        (2 + 2*wid σ) * ∫ X, jump A α k N (noi f X N) * cell2 (noi f X N) k ∂iidLaw (densLaw f) n +
        2*(wid σ + top f') * ∫ X, jump A α k N (noi f X N) ∂iidLaw (densLaw f) n := by
    have hk' := Finset.mem_Ico.1 hk
    have hb := abs_le.1 (hρ k hk'.2.le)
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk'.1
    rcases le_total (k:ℝ) (ρ k) with h | h
    · have e (X : Fin n → ℝ) : mov f X N ρ k = dev f X (gp N k) (ρ k/N) / nu n N :=
        noiAt_sub h (Nat.cast_nonneg k) X N
      simp only [e]
      refine knot_part hD hN hNn hk (Or.inl rfl) le_rfl (by unfold gp; gcongr) ?_ A
      unfold gp; push_cast; gcongr; linarith
    · have e (X : Fin n → ℝ) : mov f X N ρ k^2 = (dev f X (ρ k/N) (gp N k) / nu n N)^2 := by
        have := noiAt_sub (f := f) h (by linarith) X N
        change noiAt f X N k - noiAt f X N (ρ k) = dev f X (ρ k/N) (gp N k) / nu n N at this
        rw [← this]; unfold mov; ring
      simp only [e]
      have hc : k-1+1 = k := by omega
      refine knot_part (c := k-1) hD hN hNn hk (Or.inr hc) ?_ (by unfold gp; gcongr) (by rw [hc]) A
      have : ((k-1:ℕ):ℝ) = k - 1 := by rw [Nat.cast_sub hk'.1]; simp
      unfold gp; rw [this]; gcongr; linarith
  have iJ (k : ℕ) : Integrable (fun X => jump A α k N (noi f X N)) (iidLaw (densLaw f) n) :=
    Integrable.of_bound ((jump_meas A α k N).comp (noi_meas f n N)).aestronglyMeasurable (2*var α N)
      (ae_of_all _ fun X => by rw [Real.norm_of_nonneg (jump_nonneg _ _ _ _ _)]; exact jump_le_var _ _ _ _ _)
  have iC (k : ℕ) (hk : k ∈ Finset.Ico 1 N) :
      Integrable (fun X => jump A α k N (noi f X N) * cell2 (noi f X N) k) (iidLaw (densLaw f) n) := by
    refine iw.mono' ?_ (ae_of_all _ fun X => ?_)
    · refine Measurable.aestronglyMeasurable (Measurable.mul ((jump_meas A α k N).comp (noi_meas f n N)) ?_)
      exact (by unfold cell2; fun_prop : Measurable fun g : ℕ → ℝ => cell2 g k).comp (noi_meas f n N)
    · rw [Real.norm_of_nonneg (mul_nonneg (jump_nonneg _ _ _ _ _) (cell2_nonneg _ _)), e2]
      exact Finset.single_le_sum (f := fun k => jump A α k N (noi f X N) * cell2 (noi f X N) k)
        (fun q _ => mul_nonneg (jump_nonneg _ _ _ _ _) (cell2_nonneg _ _)) hk
  simp only [e1, e2]
  refine ⟨integrable_finsetSum _ fun k hk => (one k hk).1, ?_⟩
  rw [integral_finsetSum _ fun k hk => (one k hk).1, integral_finsetSum _ iC]
  refine (Finset.sum_le_sum fun k hk => (one k hk).2).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← integral_finsetSum _ fun k _ => iJ k]
  have h1 : ∫ X, ∑ k ∈ Finset.Ico 1 N, jump A α k N (noi f X N) ∂iidLaw (densLaw f) n ≤ 2*var α N := by
    have := integral_mono (integrable_finsetSum (Finset.Ico 1 N) fun k _ => iJ k)
      (integrable_const (μ := iidLaw (densLaw f) n) (2*var α N)) fun X => e3 (noi f X N)
    simpa using this
  have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*(wid σ + top f') by linarith)
  linarith

end OracleCount.MenuOrder
