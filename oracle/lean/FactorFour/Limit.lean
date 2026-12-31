module
public import FactorFour.Window
import Mathlib.Tactic

/-! The supremum over the window converges, almost surely and in mean. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot HistogramAIC.Linear
variable {k : ℕ} {w η a : ℝ} {s : Fin (k+1) → ℝ} {f : ℝ → ℝ} {Q : (Fin (k+1) → ℝ) → ℝ}

/-- Q is the second order term of the excess loss. -/
def Approx (f : ℝ → ℝ) (s : Fin (k+1) → ℝ) (Q : (Fin (k+1) → ℝ) → ℝ) : Prop :=
  (∀ (r : ℝ) h, Q (r • h) = r^2 * Q h) ∧
  ∀ e > 0, ∃ ρ > 0, ∀ h, Moves h → ‖h‖ < ρ → |excess f s (s+h) - Q h| ≤ e*‖h‖^2

private theorem noise_unif (hf : Density f) (p : Paths k) (j : Fin (k+1)) {K e : ℝ} (hK : 0 ≤ K)
    (he : 0 < e) : ∀ᶠ a : ℝ in atTop, ∀ u : Fin (k+1) → ℝ, ‖u‖ ≤ K →
      |B (p j) (a * (F f (s j + a⁻¹ * u j) - F f (s j))) - B (p j) (ext f (s j) * u j)| ≤ e := by
  let g := ext f (s j)
  let R := (|g|+1)*(K+1)
  obtain ⟨δ,hδ,hc⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (B_cont (p j)).continuousOn (s := Icc (-R) R)) e he
  let δ' := min 1 (δ/(K+1))
  have hδ' : 0 < δ' := lt_min one_pos (by positivity)
  have hd := (hasDerivAt_iff_isLittleO_nhds_zero.mp (F_deriv hf (s j))).def hδ'
  obtain ⟨ρ,hρ,hb⟩ := Metric.eventually_nhds_iff.mp hd
  filter_upwards [eventually_gt_atTop (K/ρ),eventually_gt_atTop 0] with a ha ha0 u hu
  have huj : |u j| ≤ K := (norm_le_pi_norm u j).trans hu
  have hsm : |a⁻¹ * u j| < ρ := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr ha0),inv_mul_eq_div,div_lt_iff₀ ha0]
    rw [div_lt_iff₀ hρ] at ha; linarith
  have h1 := hb (y := a⁻¹ * u j) (by simpa using hsm)
  rw [smul_eq_mul,Real.norm_eq_abs,Real.norm_eq_abs] at h1
  have h2 : |a * (F f (s j + a⁻¹ * u j) - F f (s j)) - g * u j| ≤ δ' * K := by
    have : a * (F f (s j + a⁻¹ * u j) - F f (s j)) - g * u j =
        a * (F f (s j + a⁻¹ * u j) - F f (s j) - a⁻¹ * u j * g) := by field_simp
    rw [this,abs_mul,abs_of_pos ha0]
    refine (mul_le_mul_of_nonneg_left h1 ha0.le).trans ?_
    rw [abs_mul,abs_of_pos (inv_pos.mpr ha0)]
    have : a * (δ' * (a⁻¹ * |u j|)) = δ' * |u j| := by field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left huj hδ'.le
  have h3 : δ'*K ≤ δ := by
    have := mul_le_mul_of_nonneg_right (min_le_right 1 (δ/(K+1))) hK
    refine this.trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  have h4 : δ'*K ≤ K := mul_le_of_le_one_left hK (min_le_left _ _)
  have h5 : |g * u j| ≤ |g| * K := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left huj (abs_nonneg _)
  have h6 : R = |g| * K + |g| + K + 1 := by unfold R; ring
  have h2' := abs_le.mp h2
  have h5' := abs_le.mp h5
  have hg := abs_nonneg g
  have := hc (a * (F f (s j + a⁻¹ * u j) - F f (s j))) (by constructor <;> linarith [h2'.1,h2'.2,h5'.1,h5'.2])
    (g * u j) (by constructor <;> linarith [h5'.1,h5'.2]) (by rw [Real.dist_eq]; exact h2.trans h3)
  rwa [Real.dist_eq] at this

/-- On bounded sets the rescaled payoff converges uniformly. -/
theorem payoff_unif (hf : Density f) (hQ : Approx f s Q) (p : Paths k) {K e : ℝ} (hK : 0 ≤ K)
    (he : 0 < e) : ∀ᶠ a : ℝ in atTop, ∀ u, Moves u → ‖u‖ ≤ K →
      |payoff f s a p (a⁻¹ • u) - limitValue f s Q p u| ≤ e := by
  let S := ∑ j, |coef f s j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨ρ,hρ,hq⟩ := hQ.2 (e/(2*(K^2+1))) (by positivity)
  have hn := eventually_all.mpr fun j => noise_unif (s := s) hf p j hK
    (show 0 < e/(2*(S+1)) by positivity)
  filter_upwards [hn,eventually_gt_atTop (K/ρ),eventually_gt_atTop 0] with a h1 ha ha0 u hu huK
  have hnorm : ‖a⁻¹ • u‖ = a⁻¹ * ‖u‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha0)]
  have h2 := hq (a⁻¹ • u) (hu.smul _) (by
    rw [hnorm,inv_mul_eq_div,div_lt_iff₀ ha0]
    rw [div_lt_iff₀ hρ] at ha; linarith)
  rw [hnorm,hQ.1] at h2
  have h3 : |a^2 * excess f s (s + a⁻¹ • u) - Q u| ≤ e/2 := by
    have : a^2 * excess f s (s + a⁻¹ • u) - Q u =
        a^2 * (excess f s (s + a⁻¹ • u) - a⁻¹^2 * Q u) := by field_simp
    rw [this,abs_mul,abs_of_pos (by positivity : 0 < a^2)]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    have h4 : a^2 * (e/(2*(K^2+1))*(a⁻¹*‖u‖)^2) = e/2*(‖u‖^2/(K^2+1)) := by field_simp
    rw [h4]
    refine mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr ?_)
    linarith [pow_le_pow_left₀ (norm_nonneg _) huK 2]
  have h5 : |∑ j, coef f s j * B (p j) (a * (F f (s j + (a⁻¹ • u) j) - F f (s j))) -
      ∑ j, coef f s j * B (p j) (ext f (s j) * u j)| ≤ e/2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∑ j, |coef f s j| * (e/(2*(S+1))) ≤ e/2 := by
      rw [← Finset.sum_mul]
      change S * _ ≤ _
      have : S * (e/(2*(S+1))) = e/2*(S/(S+1)) := by field_simp
      rw [this]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
    refine (Finset.sum_le_sum fun j _ => ?_).trans this
    rw [← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left (h1 j u huK) (abs_nonneg _)
  unfold payoff limitValue
  rw [abs_le] at *
  constructor <;> linarith [h3.1,h3.2,h5.1,h5.2]

theorem limit_le (hf : Density f) (hQ : Approx f s Q) (hη : 0 < η) {d D : ℝ} {p : Paths k}
    (ht : Tame f s η d D p) (hd : 0 < d) {u : Fin (k+1) → ℝ} (hu : Moves u) :
    limitValue f s Q p u ≤ D := by
  refine le_of_forall_pos_le_add fun e he => ?_
  obtain ⟨a,h1,h2,h3⟩ := ((payoff_unif hf hQ p (norm_nonneg u) he).and
    ((eventually_gt_atTop (‖u‖/η)).and (eventually_gt_atTop 0))).exists
  have h4 := (abs_le.mp (h1 u hu le_rfl)).1
  have h5 := ht.2 a (a⁻¹ • u) (hu.smul _) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h3),inv_mul_eq_div,div_le_iff₀ h3]
    rw [div_lt_iff₀ hη] at h2; linarith)
  have : 0 ≤ d * (a * ‖a⁻¹ • u‖)^2 := by positivity
  linarith

theorem peak_ge (hf : Density f) (hQ : Approx f s Q) (hη : 0 < η) {d D : ℝ} {p : Paths k}
    (ht : Tame f s η d D p) (hd : 0 < d) {u : Fin (k+1) → ℝ} (hu : Moves u) :
    limitValue f s Q p u ≤ peak f s Q p :=
  le_ciSup (f := fun u : {u : Fin (k+1) → ℝ // Moves u} => limitValue f s Q p u.val)
    ⟨D,by rintro _ ⟨v,rfl⟩; exact limit_le hf hQ hη ht hd v.2⟩ ⟨u,hu⟩

theorem peak_nonneg (hf : Density f) (hQ : Approx f s Q) (hη : 0 < η) {d D : ℝ} {p : Paths k}
    (ht : Tame f s η d D p) (hd : 0 < d) : 0 ≤ peak f s Q p := by
  have h0 : Q 0 = 0 := by simpa using hQ.1 0 0
  have := peak_ge hf hQ hη ht hd (u := 0) ⟨rfl,rfl⟩
  simpa [limitValue,h0] using this

theorem window_limit (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) (hη : Room k w s η)
    (hQ : Approx f s Q) {d D : ℝ} {p : Paths k} (ht : Tame f s η d D p) (hd : 0 < d) :
    Tendsto (fun a => window f s η a p) atTop (𝓝 (peak f s Q p)) := by
  have : Nonempty (Loc k η) := ⟨zeroLoc hη.pos.le⟩
  have : Nonempty {u : Fin (k+1) → ℝ // Moves u} := ⟨⟨0,rfl,rfl⟩⟩
  refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy => ?_⟩
  · obtain ⟨⟨u,hu⟩,hlt⟩ := exists_lt_of_lt_ciSup hy
    dsimp only at hlt
    filter_upwards [payoff_unif hf hQ p (norm_nonneg u) (half_pos (sub_pos.mpr hlt)),
      eventually_gt_atTop (‖u‖/η),eventually_gt_atTop 0] with a h1 h2 h3
    have h4 := (abs_le.mp (h1 u hu le_rfl)).1
    have h5 := window_ge hf hw hs hη ht hd a (hu.smul a⁻¹) (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h3),inv_mul_eq_div,div_lt_iff₀ h3]
      rw [div_lt_iff₀ hη.pos] at h2; linarith)
    linarith
  · let K := √(D/d)
    filter_upwards [payoff_unif hf hQ p (Real.sqrt_nonneg (D/d)) (half_pos (sub_pos.mpr hy)),
      eventually_gt_atTop 0] with a h1 h3
    refine lt_of_le_of_lt (ciSup_le fun x => ?_) (show (y + peak f s Q p)/2 < y by linarith)
    rcases le_total (payoff f s a p (disp x)) 0 with h0 | h0
    · linarith [peak_nonneg hf hQ hη.pos ht hd]
    have hx : Moves (a • disp x) := Moves.smul x.2.1 a
    have h4 := ht.2 a _ x.2.1 x.2.2
    have h5 : ‖a • disp x‖ ≤ K := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos h3]
      refine Real.le_sqrt_of_sq_le ((le_div_iff₀ hd).mpr ?_)
      change (a*‖disp x‖)^2*d ≤ D
      change _ ≤ D - d*(a*‖disp x‖)^2 at h4
      change 0 ≤ payoff f s a p (fun j => (x.val j:ℝ)) at h0
      linarith
    have h6 := (abs_le.mp (h1 _ hx h5)).2
    rw [inv_smul_smul₀ h3.ne'] at h6
    linarith [peak_ge hf hQ hη.pos ht hd hx]

/-- The limit constant. -/
def constant (f : ℝ → ℝ) (s : Fin (k+1) → ℝ) (Q : (Fin (k+1) → ℝ) → ℝ) : ℝ :=
  ∫ p, peak f s Q p ∂paths k

theorem window_int {d : ℝ} {D : Paths k → ℝ} (hd : 0 < d) (hD : Integrable D (paths k))
    (ht : ∀ᵐ p ∂paths k, Tame f s η d (D p) p) (hη : 0 < η) (a : ℝ) :
    Integrable (window f s η a) (paths k) :=
  hD.mono' (window_meas a).aestronglyMeasurable (ht.mono fun p h => by
    rw [Real.norm_eq_abs,abs_of_nonneg (window_nonneg h hd hη.le a)]
    exact window_le h hd hη.le a)

theorem window_mean (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) (hη : Room k w s η)
    (hQ : Approx f s Q) {d : ℝ} {D : Paths k → ℝ} (hd : 0 < d) (hD : Integrable D (paths k))
    (ht : ∀ᵐ p ∂paths k, Tame f s η d (D p) p) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => ∫ p, window f s η (a n) p ∂paths k) atTop (𝓝 (constant f s Q)) :=
  tendsto_integral_of_dominated_convergence D
    (fun _ => (window_meas _).aestronglyMeasurable) hD
    (fun n => ht.mono fun p h => by
      rw [Real.norm_eq_abs,abs_of_nonneg (window_nonneg h hd hη.pos.le _)]
      exact window_le h hd hη.pos.le _)
    (ht.mono fun _ h => (window_limit hf hw hs hη hQ h hd).comp ha)

end OracleCount.FactorFour
