module
public import RegularSecond.AIC.Fine

/-! # The finite search suffices for unrestricted squared-error tilts
See oracle/notes/regular-ranking.md section 15.3. -/
open MeasureTheory Filter Real
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC

variable {f f' : ℝ → ℝ} {S : Contrast}

def finiteTilt (f f' : ℝ → ℝ) (S : Contrast) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → ∀ η : ℝ, 0 < η →
    ∀ᶠ n : ℕ in atTop, ∃ D : (Fin n → ℝ) → ℝ, Integrable D (sampleLaw f n) ∧
      (∀ᵐ X ∂sampleLaw f n, ∃ k : ℕ, 0 < k ∧ k ≤ n^4 ∧ ∀ m : ℕ, 0 < m → m ≤ n^4 →
        S k X - S m X + t * (lossAt f m X - unitRisk f n) ≤ D X) ∧
      (∫ X, D X ∂sampleLaw f n) ≤
        (√((deviation f f')^2 + 2*t + t^2) - deviation f f' + η) * unitGain f n

theorem negligible (hf : UnitDensity f f') {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C / (n:ℝ)^4 ≤ ε * unitGain f n := by
  filter_upwards [small_scale hf.toUnitH1 C (half_pos he),
    (hindsight_unit f f' hf).2.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1),
    unitScale_pos hf.toUnitH1, (tendsto_bestCount hf.nonuniform).eventually_ge_atTop 1,
    eventually_ge_atTop 1] with n h g s m hn
  have a : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have b := (lt_div_iff₀ s).mp g
  calc
    _ ≤ C / n := by gcongr; exact le_self_pow₀ a (by decide)
    _ ≤ C * (√(bestCount f' n) / n) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hc (one_le_sqrt.mpr m))
        (Nat.cast_nonneg _)
    _ ≤ _ := h.trans (by nlinarith)

theorem extend_tilt (hf : UnitDensity f f') (hs : EitherScore f S)
    (h : finiteTilt f f' S) : squareTilt f f' S := by
  obtain ⟨δ,hd,b⟩ := h
  obtain ⟨C,hc,hD⟩ := fine_envelope hf.toUnitH1
  refine ⟨min δ (1/10),by positivity,fun t ht η he => ?_⟩
  obtain ⟨ht1,ht2⟩ := lt_min_iff.mp ht
  filter_upwards [b t ht1 (η/2) (half_pos he), fine_comparison hf.toUnitH1 hs,
    negligible hf hc (show 0 < η/4 by positivity), eventually_ge_atTop 1]
    with n hb comp small hn
  obtain ⟨D,i,p,a,e⟩ := hD n hn
  obtain ⟨Y,j,w,g⟩ := hb
  refine ⟨fun X => Y X + 2 * D X,j.add (i.const_mul _),?_,?_⟩
  · filter_upwards [a,w,hf.toUnitH1.ae_mem n] with X hx hw hin
    obtain ⟨k,hk,_,bound⟩ := hw
    refine ⟨k,hk,fun m hm => ?_⟩
    rcases le_or_gt m (n^4) with h|h
    · exact (bound m hm h).trans (le_add_of_nonneg_right (by have := p X; positivity))
    have one := bound 1 one_pos (one_le_pow₀ hn)
    obtain ⟨u,v⟩ := comp m h X hin t ht2.le
    by_cases hc' : X ∈ crowded 8 m n
    · linarith [hx m h hc']
    · linarith [v hc',p X]
  · rw [integral_add j (i.const_mul _), integral_const_mul]
    linarith

end OracleCount.RegularSecond.AIC
