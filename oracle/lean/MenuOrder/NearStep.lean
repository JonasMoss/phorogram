import MenuOrder.Step
import MenuOrder.MoveMean
import SampleMenu.Random

/-! # Allowed knots near every grid point: the mean loss

`near_step`: if every interior point of the grid with N cells has an allowed knot within a quarter of a
cell, the allowed knots lose at most C (nN)^(-1/2) against the grid. Here N is between a multiple of
n^(1/3) and a multiple of n. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess GridGeneral GridH1

variable {f f' : ℝ → ℝ} {σ : ℝ} {n N : ℕ} {S : Set ℝ}

theorem twoE_sum (hD : Dens f f') (h1 : ∀ x, 1 < x → f' x = 0) (N : ℕ) :
    ∑ k ∈ Finset.Ico 1 N, twoE f' N k ≤ 2 * top f' := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h2 := two_cells N hD.sq (fun x => sq_nonneg _) fun x hx => by rw [h1 x hx]; norm_num
  have h3 : ∑ i ∈ Finset.range (N-1), twoE f' N (1+i) ≤
      ∑ l ∈ Finset.range N, ∫ x in gp N l..gp N (l+2), f' x ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => le_of_eq ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.sub_le N 1)) fun l _ _ => intervalIntegral.integral_nonneg
        (gp_mono N (by omega)) fun _ _ => sq_nonneg _)
    unfold twoE
    rw [show 1+i-1 = i by omega, show 1+i+1 = i+2 by omega]
  unfold top; linarith

/-- The choice of the allowed knots. The points 0 and N stay. -/
theorem exists_moves (hN : 0 < N) (h0 : (0:ℝ) ∈ S) (h1 : (1:ℝ) ∈ S)
    (hS : ∀ k : ℕ, 0 < k → k < N → ∃ p : ℝ, |p - k| ≤ 1/4 ∧ p/N ∈ S) :
    ∃ ρ : ℕ → ℝ, ρ 0 = 0 ∧ ρ N = N ∧ (∀ k ≤ N, |ρ k - k| ≤ 1/4) ∧ ∀ k ≤ N, ρ k/N ∈ S := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hex : ∀ k : ℕ, ∃ p : ℝ, k ≤ N → |p - k| ≤ 1/4 ∧ p/N ∈ S ∧ (k = 0 → p = 0) ∧ (k = N → p = N) := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, fun _ => ⟨by norm_num, by simpa using h0, fun _ => rfl, fun h => by rw [← h]; simp⟩⟩
    · rcases lt_trichotomy k N with h | rfl | h
      · obtain ⟨p, a, b⟩ := hS k hk h
        exact ⟨p, fun _ => ⟨a, b, fun h => by omega, fun h => by omega⟩⟩
      · exact ⟨k, fun _ => ⟨by norm_num, by rwa [div_self hN'.ne'], fun h => by omega, fun _ => rfl⟩⟩
      · exact ⟨0, fun h => by omega⟩
  choose ρ hρ using hex
  exact ⟨ρ, (hρ 0 hN.le).2.2.1 rfl, (hρ N le_rfl).2.2.2 rfl, fun k hk => (hρ k hk).1, fun k hk => (hρ k hk).2.1⟩

/-- **Allowed knots near every grid point.** -/
theorem near_step (hD : Dens f f') (h1 : ∀ x, 1 < x → f' x = 0) (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n N : ℕ) (T : ℝ) (S : Set ℝ), 0 < N → (N:ℝ) ≤ wid σ * n → 1 ≤ T → (n:ℝ) = T^3 →
      2^16 * T ≤ N → (0:ℝ) ∈ S → (1:ℝ) ∈ S →
      (∀ k : ℕ, 0 < k → k < N → ∃ p : ℝ, |p - k| ≤ 1/4 ∧ p/N ∈ S) →
      n * ∫ X, knotLoss f X S ∂iidLaw (densLaw f) n - n * ∫ X, gridLoss f X N ∂iidLaw (densLaw f) n ≤
        C * nu n N := by
  have hprob := hD.prob
  have ht := top_ge f'
  have hq := wid_ge σ
  set A := 400 * (wid σ * top f') with hA
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hc2 := cmo_pos f' σ 2
  have hc3 := cmo_pos f' σ 3
  have hcb := cbd_pos f' σ
  have hcl := clv_pos f' σ hA0
  set Bw := (4*A^2 + 48*cmo f' σ 2 * wid σ + clv f' σ A) * (2 * top f') + 1184 * top f' + 2^16 * cbd f' σ with hBw
  have hBw0 : 0 < Bw := by positivity
  set Bv := (1 + 8*(cmo f' σ 3 * top f')) * (2 * top f') with hBv
  have hBv0 : 0 < Bv := by positivity
  refine ⟨19*(2*top f') + wid σ + 4*top f' + 14*((2+2*wid σ)*Bw + 4*(wid σ + top f')*(2*top f')) +
    18*(1184*top f') + 25*Bv + 2*(33*top f'*wid σ), by positivity, fun n N T S hN hmn hT hn hκ h0 hS1 hS => ?_⟩
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0 < n := pos_of_wid hN hmn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  obtain ⟨ρ, ρ0, ρN, hρ, hρS⟩ := exists_moves hN h0 hS1 hS
  obtain ⟨hν1, hV, -, ic, b7, b3, iw, b5, iv, b6⟩ := fine_means hD h1 hN hmn hT hn hκ hA
  obtain ⟨im, b8⟩ := move_mean (ρ := ρ) hD hN hmn hρ A iw
  have ir := ranges_int (n := n) (f := f) A (lev f n N) N
  have iF := (integrable_gridLoss hD hn0 hN).const_mul (n:ℝ)
  have hν0 := nu_pos hn0 hN
  have hν2 := nu_sq n N
  have hνN : nu n N ≤ N := by
    refine (sq_le_sq₀ hν0.le hN'.le).1 ?_
    rw [hν2, div_le_iff₀ hN', hn]
    have : T ≤ N := by linarith
    calc T^3 ≤ (N:ℝ)^3 := by gcongr
      _ = _ := by ring
  set ν := nu n N with hν
  set α := lev f n N with hα
  have hen : 2*(ν^2/N) * ∑ k ∈ Finset.Ico 1 N, twoE f' N k ≤ 4*top f'*ν := by
    have a1 := twoE_sum hD h1 N
    have a2 : ν^2/N ≤ ν := by rw [div_le_iff₀ hN']; nlinarith
    calc _ ≤ 2*ν*(2*top f') := by
          refine mul_le_mul (by linarith) a1 (Finset.sum_nonneg fun k _ => twoE_nonneg _ _ _) (by positivity)
      _ = _ := by ring
  set P := iidLaw (densLaw f) n
  set K := 19*var α N + (1/(N:ℝ) + 4*top f'*ν) with hK
  have hs (X : Fin n → ℝ) : n * knotLoss f X S ≤ n * gridLoss f X N + (K + (14 * moveW A f X N ρ +
      (18 * ranges A α (noi f X N) N + (25 * wvar α (far (noi f X N) N) N +
        2 * (chainBase A α (noi f X N) N / (N:ℝ)^2))))) := by
    have e1 := grid_opt hD.cont hn0 hN X
    have e2 := near_sum (A := A) (S := S) hD hn0 hN (far_dom (noi f X N) N) (far_nonneg _ _)
      ρ0 ρN hρ hρS
    have e3 := chain_le A α (noi f X N) hN
    rw [hK]; linarith
  have i4 := (iv.const_mul 25).add ((ic.div_const ((N:ℝ)^2)).const_mul 2)
  have i3 := (ir.const_mul 18).add i4
  have i2 := (im.const_mul 14).add i3
  have i1 := (integrable_const (μ := P) K).add i2
  have h2 := integral_mono_of_nonneg (μ := P) (ae_of_all _ fun X => mul_nonneg hn'.le (SampleMenu.knotLoss_nonneg f X S))
    (iF.add i1) (ae_of_all _ hs)
  rw [integral_add' iF i1, integral_add' (integrable_const _) i2, integral_add' (im.const_mul 14) i3,
    integral_add' (ir.const_mul 18) i4, integral_add' (iv.const_mul 25) ((ic.div_const ((N:ℝ)^2)).const_mul 2)] at h2
  simp only [integral_const_mul, integral_div, integral_const, probReal_univ, one_smul] at h2
  have hN2 : 1/(N:ℝ) ≤ wid σ * ν := (by rw [div_le_one hN']; exact hN1 : 1/(N:ℝ) ≤ 1).trans hν1
  have b5' : ∫ X, weight A α (noi f X N) N ∂P ≤ Bw*ν := b5.trans (le_of_eq (by rw [hBw]; ring))
  have b6' : ∫ X, wvar α (far (noi f X N) N) N ∂P ≤ Bv*ν := b6.trans (le_of_eq (by rw [hBv]; ring))
  have b8' : ∫ X, moveW A f X N ρ ∂P ≤ ((2+2*wid σ)*Bw + 4*(wid σ + top f')*(2*top f'))*ν := by
    refine b8.trans ?_
    have c1 := mul_le_mul_of_nonneg_left b5' (show 0 ≤ 2+2*wid σ by positivity)
    have c2 := mul_le_mul_of_nonneg_left hV (show 0 ≤ 4*(wid σ + top f') by positivity)
    linarith
  have b7' : (∫ X, chainBase A α (noi f X N) N ∂P)/(N:ℝ)^2 ≤ 33*top f'*wid σ*ν := b7.trans (le_of_eq (by ring))
  have hK' : K ≤ (19*(2*top f') + wid σ + 4*top f')*ν := by rw [hK]; linarith
  change _ ≤ _ + (_ + (14*(∫ X, moveW A f X N ρ ∂P) + (18*(∫ X, ranges A α (noi f X N) N ∂P) +
    (25*(∫ X, wvar α (far (noi f X N) N) N ∂P) + 2*((∫ X, chainBase A α (noi f X N) N ∂P)/(N:ℝ)^2))))) at h2
  linarith

end OracleCount.MenuOrder
