module
public import FactorFour.Top
import Mathlib.Tactic

/-! On the coupled space the training gain is close to the Gaussian value, for every feasible
real cut vector at once. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot HistogramAIC.Linear HaarRisk Information Penalised
variable {k n : ℕ} {w η m : ℝ} {s : Fin (k+1) → ℝ} {f : ℝ → ℝ}

/-- A strict-left count does not change on a short interval to the left. -/
theorem left_const (X : Fin n → ℝ) (x : ℝ) : ∀ᶠ y in 𝓝[≤] x, leftCDF X y = leftCDF X x := by
  have h : ∀ᶠ y in 𝓝[≤] x, ∀ i, (X i < y ↔ X i < x) := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : X i < x
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hi)] with y hy
      exact ⟨fun _ => hi,fun _ => hy⟩
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact ⟨fun h => absurd (h.trans_le hy) hi,fun h => absurd h hi⟩
  filter_upwards [h] with y hy
  simp only [leftCDF,hy]

/-- Real cuts can be replaced by rational displacements with the same counts. -/
theorem round (X : Fin n → ℝ) {v : Fin (k+1) → ℝ} (hv : Moves v) (hn : ‖v‖ < η)
    {τ : ℝ} (hτ : 0 < τ) : ∃ h : Loc k η, ‖disp h - v‖ ≤ τ ∧
      ∀ j, leftCDF X (s j + disp h j) = leftCDF X (s j + v j) := by
  let τ' := min τ (η - ‖v‖)
  have hτ' : 0 < τ' := lt_min hτ (by linarith)
  have hq (j : Fin (k+1)) : ∃ q : ℚ, (j = 0 ∨ j = Fin.last k → q = 0) ∧ |(q:ℝ) - v j| ≤ τ' ∧
      leftCDF X (s j + q) = leftCDF X (s j + v j) := by
    by_cases hj : j = 0 ∨ j = Fin.last k
    · have hz : v j = 0 := by rcases hj with rfl | rfl; exacts [hv.1,hv.2]
      exact ⟨0,fun _ => rfl,by simpa [hz] using hτ'.le,by simp [hz]⟩
    · obtain ⟨l,hl,hs⟩ := (mem_nhdsLE_iff_exists_Ioc_subset (a := s j + v j)).mp
        (left_const X (s j + v j))
      have hl' : l < s j + v j := hl
      obtain ⟨q,h1,h2⟩ := exists_rat_btwn (show max (l - s j) (v j - τ') < v j from
        max_lt (by linarith) (by linarith))
      have h3 := (le_max_left _ _).trans_lt h1
      have h4 := (le_max_right _ _).trans_lt h1
      exact ⟨q,fun h => absurd h hj,by rw [abs_le]; constructor <;> linarith,
        hs ⟨by linarith,by linarith⟩⟩
  choose q h1 h2 h3 using hq
  have hd : ‖(fun j => (q j:ℝ)) - v‖ ≤ τ' := (pi_norm_le_iff_of_nonneg hτ'.le).mpr h2
  have hb : ‖fun j => (q j:ℝ)‖ ≤ η := by
    have := norm_le_norm_add_norm_sub' (fun j => (q j:ℝ)) v
    linarith [min_le_right τ (η - ‖v‖)]
  exact ⟨⟨q,⟨by simp [h1 0 (Or.inl rfl)],by simp [h1 _ (Or.inr rfl)]⟩,hb⟩,
    hd.trans (min_le_left _ _),h3⟩

/-- The error terms: the empirical process, the coupling error C and the bridge end point Z. -/
def rest (K₁ K₂ S θ m δ C Z : ℝ) : ℝ :=
  K₁ * (m^2*δ^2) + 2*S*(C^2/θ + θ) + K₂*(Z^2/m)

/-- The hypotheses on one outcome of the coupling. -/
structure Coupled (f : ℝ → ℝ) (m : ℝ) (X : Fin n → ℝ) (y : ℝ → ℝ) (δ C Z : ℝ) : Prop where
  ks : ∀ x ∈ Icc (0:ℝ) 1, |G f X x| ≤ δ
  near : ∀ x ∈ Icc (0:ℝ) 1, |m * (m * G f X x - (y x - Z / √m * F f x))| ≤ C

private theorem amgm {a x y : ℝ} (ha : 0 < a) : x*y ≤ a*x^2 + y^2/(4*a) := by
  have : a*x^2 + y^2/(4*a) - x*y = (2*a*x-y)^2/(4*a) := by field_simp; ring
  have h : 0 ≤ (2*a*x-y)^2/(4*a) := by positivity
  linarith

/-- On the window the empirical noise is close to the Gaussian noise. -/
theorem noise_near (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) (hη : Room k w s η)
    {c : ℝ} (hc : Coercive f k w s c) {e : ℝ} (he : 0 < e) :
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ (n : ℕ) (X : Fin n → ℝ) (y : ℝ → ℝ) (m δ C Z θ : ℝ), 0 < m → 0 < θ →
      Coupled f m X y δ C Z → ∀ h : Loc k η,
      |m^2 * noise f s X (s + disp h) - ∑ j, coef f s j * sampleField s η m y (spot hw hη h j)| ≤
        e * (m^2 * excess f s (s + disp h)) + 2*(∑ j, |coef f s j|)*(C^2/θ + θ) + K₂*(Z^2/m) := by
  obtain ⟨M,hM,hl⟩ := F_lip hf
  let S := ∑ j, |coef f s j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(S*M)^2/(4*(e*c)),by have := hc.1; positivity,
    fun n X y m δ C Z θ hm hθ hC h => ?_⟩
  have hv : s + disp h ∈ Cuts k w := hη.mem _ h.2.1 h.2.2
  have hr : 0 < √m := Real.sqrt_pos.mpr hm
  have hC' : C ≤ C^2/θ + θ := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hθ]; nlinarith [sq_nonneg (C-θ)]
  have hj (j : Fin (k+1)) : |m^2 * (G f X (s j + disp h j) - G f X (s j)) -
      sampleField s η m y (spot hw hη h j)| ≤ 2*(C^2/θ+θ) + √m*|Z| *(M*‖disp h‖) := by
    have h1 := abs_le.mp (hC.near _ (mem01 hw.le hv j))
    have h2 := abs_le.mp (hC.near _ (mem01 hw.le hs j))
    have h3 : |√m*Z*(F f (s j + disp h j) - F f (s j))| ≤ √m*|Z| *(M*‖disp h‖) := by
      rw [abs_mul,abs_mul,abs_of_pos hr]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := hl (s j + disp h j) (s j)
      rw [add_sub_cancel_left] at this
      exact this.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (disp h) j) hM.le)
    have h4 := abs_le.mp h3
    have hq : m*(Z/√m) = √m*Z := by
      field_simp
      rw [Real.sq_sqrt hm.le,mul_comm]
    change |_ - m*(y (s j + disp h j) - y (s j))| ≤ _
    have e1 : m * (m * G f X ((s + disp h) j) - (y ((s + disp h) j) - Z / √m * F f ((s + disp h) j)))
        = m^2*G f X (s j + disp h j) - m*y (s j + disp h j) + √m*Z*F f (s j + disp h j) := by
      rw [← hq]; simp only [Pi.add_apply]; ring
    have e2 : m * (m * G f X (s j) - (y (s j) - Z / √m * F f (s j)))
        = m^2*G f X (s j) - m*y (s j) + √m*Z*F f (s j) := by
      rw [← hq]; ring
    rw [e1] at h1
    rw [e2] at h2
    rw [abs_le]
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h4.1,h4.2]
  have h5 : m^2 * noise f s X (s + disp h) - ∑ j, coef f s j * sampleField s η m y (spot hw hη h j)
      = ∑ j, coef f s j * (m^2 * (G f X (s j + disp h j) - G f X (s j)) -
        sampleField s η m y (spot hw hη h j)) := by
    rw [noise,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold coef
    simp only [Pi.add_apply]
    ring
  rw [h5]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h6 : ∑ j, |coef f s j * (m^2 * (G f X (s j + disp h j) - G f X (s j)) -
        sampleField s η m y (spot hw hη h j))| ≤ S*(2*(C^2/θ+θ) + √m*|Z| *(M*‖disp h‖)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hj j) (abs_nonneg _)
  refine h6.trans ?_
  have h7 := amgm (a := e*c) (x := m*‖disp h‖) (y := S*M*(|Z|/√m)) (mul_pos he hc.1)
  have h8 : m*‖disp h‖*(S*M*(|Z|/√m)) = S*(√m*|Z| *(M*‖disp h‖)) := by
    field_simp
    rw [Real.sq_sqrt hm.le]
    ring
  have h9 : (S*M*(|Z|/√m))^2/(4*(e*c)) = (S*M)^2/(4*(e*c))*(Z^2/m) := by
    rw [mul_pow,div_pow,sq_abs,Real.sq_sqrt hm.le]; ring
  rw [h8,h9] at h7
  have h10 := hc.2 _ hv
  rw [add_sub_cancel_left] at h10
  have h11 := mul_le_mul_of_nonneg_left h10 (show 0 ≤ e*m^2 by positivity)
  change _ ≤ e * (m^2 * excess f s (s + disp h)) + 2*S*(C^2/θ + θ) + _
  linarith

end OracleCount.FactorFour
