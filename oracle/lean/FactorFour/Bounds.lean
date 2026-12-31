module
public import FactorFour.Compare
import Mathlib.Tactic

/-! Pointwise upper and lower bounds for the training gain by Gaussian values. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot HistogramAIC.Linear
variable {k n : ℕ} {w η m : ℝ} {s : Fin (k+1) → ℝ} {f : ℝ → ℝ}

theorem net_zero (hw : 0 < w) (hη : Room k w s η) (m b : ℝ) (y : ℝ → ℝ) :
    net f hw hη m b (sampleField s η m y) (zeroLoc hη.pos.le) = 0 := by
  have h (j : Fin (k+1)) : sampleField s η m y (spot hw hη (zeroLoc hη.pos.le) j) = 0 := by
    unfold sampleField spot zeroLoc
    simp
  simp [net,h,excess_self]

/-- Every feasible real cut vector gains at most the best Gaussian value in the window. -/
theorem upper (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) (hη : Room k w s η)
    {c : ℝ} (hc : Coercive f k w s c) {q e : ℝ} (hq : |q| ≤ 1/2) (he : 0 < e) (he' : e ≤ 1/8) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ (n : ℕ) (X : Fin n → ℝ) (y : ℝ → ℝ) (m δ C Z θ : ℝ), 0 < m → 0 < θ →
      Coupled f m X y δ C Z →
      (∀ h, net f hw hη m (1+q-2*e) (sampleField s η m y) h ≤
        top f hw hη m (1+q-2*e) (sampleField s η m y)) →
      ∀ t ∈ Cuts k w, m^2 * (gain f s X t - q * risk f s X t) ≤
        top f hw hη m (1+q-2*e) (sampleField s η m y) +
          rest K₁ K₂ (∑ j, |coef f s j|) θ m δ C Z := by
  obtain ⟨K,hK,hp⟩ := profit_bounds hf hw hs hc he
  obtain ⟨K₂,hK₂,hn⟩ := noise_near hf hw hs hη hc he
  obtain ⟨M,hM,hl⟩ := F_lip hf
  let S := ∑ j, |coef f s j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hq' := abs_le.mp hq
  let β := 1+q-e
  have hβ : 3/8 ≤ β := by unfold β; linarith
  have hβ' : β ≤ 3/2 := by unfold β; linarith
  let μ := c*η^2/4
  have hμ : 0 < μ := by have := hc.1; have := hη.pos; positivity
  refine ⟨K + (2*S)^2/(4*μ),K₂,by positivity,hK₂,fun n X y m δ C Z θ hm hθ hC hT t ht => ?_⟩
  let V := sampleField s η m y
  let U := top f hw hη m (1+q-2*e) V
  have hU : 0 ≤ U := by
    have := hT (zeroLoc hη.pos.le)
    rwa [net_zero] at this
  let R := 2*S*(C^2/θ + θ) + K₂*(Z^2/m)
  have hR : 0 ≤ R := by positivity
  let φ := fun t => noise f s X t - β * excess f s t
  have h1 := (abs_le.mp (hp n X δ q hq hC.ks t ht)).2
  have h2 : m^2*φ t ≤ U + R + (2*S)^2/(4*μ)*(m^2*δ^2) := by
    rcases lt_or_ge ‖t-s‖ η with hd | hd
    · have : m^2*φ t ≤ U + R := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        let ε₁ := ε/(m^2*(S*M+2))
        have hε₁ : 0 < ε₁ := by positivity
        obtain ⟨ρ,hρ,hcont⟩ := Metric.continuousOn_iff.mp (excess_cont hf hw hs) t ht ε₁ hε₁
        obtain ⟨h,h3,h4⟩ := round (s := s) X (moves_sub hs ht) hd
          (lt_min hε₁ (half_pos hρ))
        have hmem : s + disp h ∈ Cuts k w := hη.mem _ h.2.1 h.2.2
        have h5 : |excess f s (s + disp h) - excess f s t| < ε₁ := by
          have := hcont (s + disp h) hmem (by
            rw [dist_eq_norm,show s + disp h - t = disp h - (t-s) by abel]
            linarith [h3.trans (min_le_right _ _)])
          rwa [Real.dist_eq] at this
        have h6 : |noise f s X t - noise f s X (s + disp h)| ≤ S*M*ε₁ := by
          rw [noise,noise,← Finset.sum_sub_distrib,mul_assoc,Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          have h7 := h4 j
          rw [Pi.sub_apply,add_sub_cancel] at h7
          have h8 : 2 * jump (height f s) j * (G f X (t j) - G f X (s j)) -
              2 * jump (height f s) j * (G f X ((s + disp h) j) - G f X (s j)) =
              coef f s j * (F f (s j + disp h j) - F f (t j)) := by
            unfold G coef; rw [Pi.add_apply,h7]; ring
          rw [h8,abs_mul]
          refine mul_le_mul_of_nonneg_left ((hl _ _).trans (mul_le_mul_of_nonneg_left ?_ hM.le))
            (abs_nonneg _)
          have := norm_le_pi_norm (disp h - (t-s)) j
          rw [Real.norm_eq_abs] at this
          rw [show s j + disp h j - t j = (disp h - (t-s)) j by simp only [Pi.sub_apply]; ring]
          exact this.trans (h3.trans (min_le_left _ _))
        have h5' := abs_lt.mp h5
        have h6' := abs_le.mp h6
        have h9 : φ t ≤ φ (s + disp h) + (S*M+2)*ε₁ := by
          unfold φ
          have : β*(excess f s (s + disp h) - excess f s t) ≤ 2*ε₁ := by nlinarith [h5'.1,h5'.2]
          linarith [h6'.2]
        have h10 : m^2*((S*M+2)*ε₁) = ε := by unfold ε₁; field_simp
        have h11 := (abs_le.mp (hn n X y m δ C Z θ hm hθ hC h)).2
        have h12 := hT h
        have h13 := mul_le_mul_of_nonneg_left h9 (sq_nonneg m)
        have h14 : m^2*φ (s + disp h) ≤ U + R := by
          unfold φ β
          unfold net at h12
          change _ ≤ U at h12
          change _ ≤ e * _ + 2*S*(C^2/θ + θ) + _ at h11
          unfold R
          linarith
        linarith
      have h0 : 0 ≤ (2*S)^2/(4*μ)*(m^2*δ^2) := by positivity
      linarith
    · have h3 : noise f s X t ≤ 2*S*δ := by
        have : 2*S*δ = ∑ j, |coef f s j| * (2*δ) := by rw [← Finset.sum_mul]; unfold S; ring
        rw [this]
        refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have a := abs_le.mp (hC.ks _ (mem01 hw.le ht j))
        have b := abs_le.mp (hC.ks _ (mem01 hw.le hs j))
        rw [abs_le]; constructor <;> linarith [a.1,a.2,b.1,b.2]
      have h4 : μ ≤ β*excess f s t := by
        have a := hc.2 t ht
        have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.pos.le hd 2) hc.1.le
        have d : 0 ≤ excess f s t := le_trans (by have := hc.1; positivity) a
        have g : c*η^2 ≤ excess f s t := b.trans a
        have := mul_le_mul_of_nonneg_right hβ d
        unfold μ; linarith
      have h5 : φ t ≤ (2*S)^2/(4*μ)*δ^2 := by
        have : (2*S)^2/(4*μ)*δ^2 + μ - 2*S*δ = (2*S*δ-2*μ)^2/(4*μ) := by field_simp; ring
        have h0 : 0 ≤ (2*S*δ-2*μ)^2/(4*μ) := by positivity
        change noise f s X t - β * excess f s t ≤ _
        linarith
      have := mul_le_mul_of_nonneg_left h5 (sq_nonneg m)
      linarith
  have h3 : gain f s X t - q * risk f s X t ≤ φ t + K*δ^2 := by unfold φ β; linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg m)
  change _ ≤ U + ((K + (2*S)^2/(4*μ))*(m^2*δ^2) + 2*S*(C^2/θ + θ) + K₂*(Z^2/m))
  unfold R at h2
  linarith

/-- A fit that is nearly best gains at least the best Gaussian value in the window. -/
theorem lower (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) (hη : Room k w s η)
    {c : ℝ} (hc : Coercive f k w s c) {e : ℝ} (he : 0 < e) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ (n : ℕ) (X : Fin n → ℝ) (y : ℝ → ℝ) (m δ C Z θ : ℝ), 0 < m → 0 < θ →
      Coupled f m X y δ C Z → ∀ (t : Fin (k+1) → ℝ) (o : ℝ),
      (∀ u ∈ Cuts k w, score X (fitted X t) ≤ score X (fitted X u) + o) →
      top f hw hη m (1+2*e) (sampleField s η m y) ≤ m^2 * gain f s X t + m^2*o +
          rest K₁ K₂ (∑ j, |coef f s j|) θ m δ C Z := by
  obtain ⟨K,hK,hp⟩ := profit_bounds hf hw hs hc he
  obtain ⟨K₂,hK₂,hn⟩ := noise_near hf hw hs hη hc he
  refine ⟨K,K₂,hK,hK₂,fun n X y m δ C Z θ hm hθ hC t o hT => ?_⟩
  have : Nonempty (Loc k η) := ⟨zeroLoc hη.pos.le⟩
  refine ciSup_le fun h => ?_
  have hmem : s + disp h ∈ Cuts k w := hη.mem _ h.2.1 h.2.2
  have h1 := (abs_le.mp (hp n X δ 0 (by norm_num) hC.ks _ hmem)).1
  have h2 := (abs_le.mp (hn n X y m δ C Z θ hm hθ hC h)).1
  have h3 : gain f s X (s + disp h) ≤ gain f s X t + o := by
    unfold gain; linarith [hT _ hmem]
  change -(e*excess f s (s + disp h) + K*δ^2) ≤ gain f s X (s + disp h) - 0*_ - _ at h1
  have h4 : noise f s X (s + disp h) - (1+e)*excess f s (s + disp h) - K*δ^2 ≤
      gain f s X t + o := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg m)
  unfold net rest
  linarith

end OracleCount.FactorFour
