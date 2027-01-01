module

public import MenuSharp.WindowU
public import MenuSharp.ErrMean
import Mathlib.Tactic

/-! # The mean over the path and over the shifts of the menu

`shift_mean_one` is the mean of `path_sum` for one shift. `shift_mean_all` adds the shifts of a
periodic menu and uses `window_u`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite
open SharpCount.Mesh (best tot cst)

variable {d e ρ s s' U Y h x x' η η₁ Λ w T A Λ' Kw : ℝ} {k N M m H R z J₁ L n : ℕ}
  {B : ℤ → Prop}

theorem sgn_measurable (b : Bool) : Measurable (sgn b) := by
  cases b
  · exact measurable_neg
  · exact measurable_id

/-- The gain of one window, for one shift, in the mean. -/
def winMean' (d e ρ s U Y T : ℝ) (k N M J : ℕ) (B : ℤ → Prop) (σ : ℤ) (c : ℕ) : ℝ≥0∞ :=
  ∫⁻ f, passVol (k*d) e ρ s U Y ∅ N M c (groupSum k f) *
    winLoss k J T B σ (c*N) N (groupSum k f) (noise k f) ∂gaussLaw

theorem pass_loss_measurable (hd : 0 < k*d) (he : 0 < e) (J : ℕ) (σ : ℤ) (c : ℕ) :
    Measurable fun f => passVol (k*d) e ρ s U Y ∅ N M c (groupSum k f) *
      winLoss k J T B σ (c*N) N (groupSum k f) (noise k f) := by
  have h1 := (passVol_measurable hd he ρ s U Y ∅ N M c).comp (groupSum_measurable k)
  have h2 : Measurable fun f : ℕ → ℝ => (groupSum k f, noise k f) :=
    (groupSum_measurable k).prodMk (noise_measurable k)
  have h3 := (winLoss_measurable k J T B σ (c*N) N).comp h2
  exact h1.mul h3

/-- **One shift.** -/
theorem shift_mean_one {K : (ℕ → ℝ) → Finset ℕ} {σ : ℤ} {E : ℝ≥0∞}
    (S : Sizes d e ρ Y x' η η₁ Λ w T A Λ' s' k N H R z J₁ L n) (hKw : 0 ≤ Kw) (hM : M = N*m)
    (hM0 : 0 < M) (hx0 : 0 ≤ x) (hx1 : x < 1) (hs : 0 ≤ s) (hh : 0 ≤ h) (hs' : s' ≤ (1-x)*s) (hN : 0 < N)
    (hKp : ∀ f, Part (K f) (k*M)) (hKB : ∀ f, ∀ q ∈ K f, q = 0 ∨ k*M ≤ q ∨ B (σ+q))
    (hKi : Integrable (fun f => tot (cst d (SharpCount.Mesh.path d f)) (K f) 0 (k*M)) gaussLaw)
    (hK : ∀ g, ∀ c < m, Quiet (k*d) Y (c*N) g → LevelKnot (k*d) e ρ s U Y h x ∅ (c*N) N M g ∧
      LevelUnder (k*d) e ρ s U Y h Kw w ∅ (c*N) N M g)
    (hE : ∫⁻ f, ∑ y ∈ Finset.range m ×ˢ (Finset.univ : Finset Bool),
        winErr d e ρ s U Y h η η₁ Λ T A Kw k N M H R J₁ L n (K f) y.1 (sgn y.2 f) ∂gaussLaw ≤ E) :
    ENNReal.ofReal (∫ f, best (cst d (SharpCount.Mesh.path d f)) 0 (k*M) ∂gaussLaw) +
      ENNReal.ofReal (2*(1-x)*√(k*d)) * (2*∑ c ∈ Finset.range m,
        winMean' d e ρ s U Y T k N M (2*J₁+6) B σ c) ≤
    ENNReal.ofReal (∫ f, tot (cst d (SharpCount.Mesh.path d f)) (K f) 0 (k*M) ∂gaussLaw) +
      ENNReal.ofReal (2*√(k*d)) * E +
      ENNReal.ofReal ((2*x'*√(k*d)*T + Λ'*((2*J₁+6:ℕ)*(k*d)))*(2*(k*d*M/ρ))) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast S.hk
  have hδ : 0 < k*d := mul_pos hk0 S.hd
  have b0 (f : ℕ → ℝ) := SharpCount.Mesh.best_nonneg S.hd (SharpCount.Mesh.path d f) 0 (k*M)
  have t0 (f : ℕ → ℝ) := SharpCount.Mesh.tot_cst_nonneg (W := SharpCount.Mesh.path d f) S.hd (K f) 0 (k*M)
  have ib := best_integrable S.hd (k*M)
  have hone : ∀ᵐ f ∂gaussLaw, ∀ b, ∀ c < m, OnePeak (c*N) N (groupSum k (sgn b f)) := by
    rw [ae_all_iff]; intro b
    rw [ae_all_iff]; intro c
    have h1 := one_ae (c*N) N
    rw [← gaussLaw_group S.hk] at h1
    have h2 := ae_of_ae_map (groupSum_measurable k).aemeasurable h1
    have h3 : gaussLaw.map (sgn b) = gaussLaw := by
      cases b
      · exact SharpCount.gaussLaw_neg
      · exact Measure.map_id
    rw [← h3] at h2
    filter_upwards [ae_of_ae_map (sgn_measurable b).aemeasurable h2] with f hf _ using hf
  have mP (y : ℕ × Bool) : Measurable fun f => passVol (k*d) e ρ s U Y ∅ N M y.1 (groupSum k (sgn y.2 f)) *
      winLoss k (2*J₁+6) T B σ (y.1*N) N (groupSum k (sgn y.2 f)) (noise k (sgn y.2 f)) := by
    have h2 := (pass_loss_measurable (ρ := ρ) (s := s) (U := U) (Y := Y) (N := N) (M := M) (T := T)
      (B := B) hδ S.he (2*J₁+6) σ y.1).comp (sgn_measurable y.2)
    exact h2
  have eP (y : ℕ × Bool) : ∫⁻ f, passVol (k*d) e ρ s U Y ∅ N M y.1 (groupSum k (sgn y.2 f)) *
      winLoss k (2*J₁+6) T B σ (y.1*N) N (groupSum k (sgn y.2 f)) (noise k (sgn y.2 f)) ∂gaussLaw =
        winMean' d e ρ s U Y T k N M (2*J₁+6) B σ y.1 :=
    lint_sgn y.2 fun f => passVol (k*d) e ρ s U Y ∅ N M y.1 (groupSum k f) *
      winLoss k (2*J₁+6) T B σ (y.1*N) N (groupSum k f) (noise k f)
  have key := lintegral_mono_ae (hone.mono fun f hf =>
    path_sum (U := U) S hKw hM hM0 hx0 hx1 hs hh hs' hN (hKp f) (hKB f) hf
      (fun b c hc hq => hK _ c hc hq) (b0 f))
  have mb : Measurable fun f => ENNReal.ofReal (best (cst d (SharpCount.Mesh.path d f)) 0 (k*M)) :=
    ((SharpCount.Mesh.best_cst_continuous d 0 (k*M)).comp (SharpCount.Mesh.path_cont d)).measurable.ennreal_ofReal
  have mt := hKi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [lintegral_add_left mb, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ fun y _ => mP y, lintegral_add_right _ measurable_const,
    lintegral_add_left' mt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const,
    measure_univ, mul_one, ← ofReal_integral_eq_lintegral_ofReal ib (ae_of_all _ b0),
    ← ofReal_integral_eq_lintegral_ofReal hKi (ae_of_all _ t0)] at key
  simp only [eP] at key
  rw [Finset.sum_product_right] at key
  simp only [Fintype.sum_bool, ← two_mul] at key
  exact key.trans (add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl hE)) le_rfl)

/-- **All shifts of a periodic menu.** -/
theorem shift_mean_all {P G Nb K₀ m₀ : ℕ} {ε y E : ℝ≥0∞} (hB : Pattern k P G Nb B) (hd : 0 < d)
    (he : 0 < e) (hs : 0 ≤ s) (hN : 0 < N) (hN2 : Even N) (hM : M = N*m) {J : ℕ} (hKJ : J+1 ≤ K₀)
    (hLow : Lower K₀ m₀ T ε)
    (hEnd : ∀ c < m, ∀ u ∈ Ioo s U, gaussLaw {g | lev (k*d) e ρ Y ∅ (c*N) N M u g < high (c*N) N g ∧
      stepsFrom (c*N) g ∈ Ends (N-1) (K₀+m₀)} ≤ y)
    {b r : ℝ≥0∞} {t : ℕ → ℝ≥0∞} (hone : ∀ σ ∈ Finset.range (k*P), b + r*(2*∑ c ∈ Finset.range m,
      winMean' d e ρ s U Y T k N M J B σ c) ≤ t σ + E) :
    let V := ∑ c ∈ Finset.range m, ∫⁻ g, passVol (k*d) e ρ s U Y ∅ N M c g ∂gaussLaw
    (k*P : ℕ)*b + r*(2*((∑ t ∈ Finset.range (k*P), peakMean k J K₀ T B (t:ℤ))*V)) ≤
      ∑ σ ∈ Finset.range (k*P), t σ + (k*P : ℕ)*E +
        r*(2*((k*P : ℕ)*(2*ε*V + m*(ENNReal.ofReal T*(y*ENNReal.ofReal U))))) := by
  intro V
  have hk0 : (0:ℝ) < k := by exact_mod_cast hB.k_pos
  have hδ : 0 < k*d := mul_pos hk0 hd
  have h1 := Finset.sum_le_sum hone
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_comm] at h1
  have h2 : (∑ t ∈ Finset.range (k*P), peakMean k J K₀ T B (t:ℤ))*V ≤
      ∑ c ∈ Finset.range m, ∑ σ ∈ Finset.range (k*P), winMean' d e ρ s U Y T k N M J B σ c +
        (k*P : ℕ)*(2*ε*V + m*(ENNReal.ofReal T*(y*ENNReal.ofReal U))) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun c hc => window_u (ε := ε) (y := y) (U := U) (ρ := ρ) (Y := Y) (M := M)
      hB hKJ hLow hδ he hs hN hN2 (hM ▸ hN2.mul_right m) ?_ (hEnd c (Finset.mem_range.1 hc))).trans
        (le_of_eq ?_)
    · rw [hM, mul_comm N m]; exact Nat.mul_le_mul_right N (Finset.mem_range.1 hc)
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rfl
  calc _ ≤ (k*P : ℕ)*b + r*(2*(∑ c ∈ Finset.range m, ∑ σ ∈ Finset.range (k*P),
        winMean' d e ρ s U Y T k N M J B σ c +
          (k*P : ℕ)*(2*ε*V + m*(ENNReal.ofReal T*(y*ENNReal.ofReal U))))) := by gcongr
    _ = ((k*P : ℕ)*b + r*(2*∑ c ∈ Finset.range m, ∑ σ ∈ Finset.range (k*P),
        winMean' d e ρ s U Y T k N M J B σ c)) +
          r*(2*((k*P : ℕ)*(2*ε*V + m*(ENNReal.ofReal T*(y*ENNReal.ofReal U))))) := by ring
    _ ≤ _ := add_le_add h1 le_rfl

end OracleCount.MenuSharp
