module

public import PseudoRegular.MenuComparison
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real


open Finset SharpRisk

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem mean_square (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (x : ι → E) : ‖∑ i, p i • x i‖^2 ≤ ∑ i, p i * ‖x i‖^2 := by
  have h := norm_sum_le univ (fun i => p i • x i)
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp _)] at h
  let a := ∑ i, p i * ‖x i‖
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  have ht : ∑ i, p i * (2*a*‖x i‖ - a^2) ≤ ∑ i, p i * ‖x i‖^2 :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a-‖x i‖)]) (hp i)
  simp_rw [mul_sub,mul_left_comm (p _) (2*a),sum_sub_distrib,← mul_sum,← sum_mul,hs] at ht
  change a^2 ≤ _
  change 2*a*a - 1*a^2 ≤ _ at ht
  linarith

/-- Pointwise bound for the derivative term in the second Gaussian integration
by parts. Here x i = P i g and y i j = P i (P j g). -/
theorem menu_cross_error (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (x : ι → E) (y : ι → ι → E) (hy : ∀ i j, ‖y i j‖ ≤ ‖x j‖) :
    ∑ i, p i * ∑ j, p j * (-inner ℝ
      (x i + x j - (2:ℝ) • (∑ k, p k • x k)) (y i j)) ≤
      4 * ∑ i, p i * ‖x i‖^2 := by
  let u := ∑ k, p k • x k
  have h (i j : ι) : -inner ℝ (x i + x j - (2:ℝ) • u) (y i j) ≤
      ‖x i‖^2/2 + ‖u‖^2 + 5/2*‖x j‖^2 := by
    refine (neg_le_abs _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_inner_le_norm _ _).trans ?_
    have hh := norm_sub_le (x i + x j) ((2:ℝ) • u)
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hh
    refine (mul_le_mul (hh.trans (add_le_add (norm_add_le _ _) le_rfl))
      (hy i j) (norm_nonneg _) (by positivity)).trans ?_
    nlinarith [sq_nonneg (‖x i‖-‖x j‖),sq_nonneg (‖u‖-‖x j‖)]
  refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h i j) (hp j)) (hp i))).trans ?_
  simp_rw [mul_add,mul_left_comm (p _) (5/2),sum_add_distrib,← sum_mul,hs,one_mul,
    ← mul_sum]
  have hm : ‖u‖^2 ≤ _ := mean_square p hp hs x
  simp_rw [mul_add,sum_add_distrib,← sum_mul,hs,← mul_div_assoc,← sum_div]
  linarith


/-- Consequence of the two integrations by parts at a fixed angle.
M is the mean weighted gain, R the mean weighted energy, B the mean
squared barycenter, A the mean rank and T the mean weighted overlap.
L is the expected off-diagonal mass. -/
theorem menu_gain_bound {t Q M R B A T D L : ℝ} (ht : 0 ≤ t)
    (hM : M = 2*t*(R-B)) (hR : R = A-M) (ha : A ≤ Q)
    (hb : 0 ≤ B) (hv : B ≤ R) (hc : B ≤ T + 8*t*R)
    (hd : D*L ≤ 2*(A-T)) : t*D*L - 20*t^2*Q ≤ M := by
  have hm : 0 ≤ M := hM.symm ▸ mul_nonneg (by positivity) (sub_nonneg.mpr hv)
  have hr : R ≤ Q := by linarith
  have hu : M ≤ 2*t*Q := hM.le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have he : D*L - 20*t*Q ≤ 2*(R-B) := by
    linarith [mul_le_mul_of_nonneg_left hr ht]
  linarith [mul_le_mul_of_nonneg_left he ht]

/-- Differential identities required along cos θ X + sin θ Y. -/
def MenuDerivative (F : ℝ → ℝ) (β Q D θ : ℝ) : Prop :=
  ∃ M R B A T L : ℝ,
    HasDerivAt F (-sin θ*M + cos θ*(β*sin θ*D*L)) θ ∧
    M = 2*(β*cos θ)*(R-B) ∧ R = A-M ∧ A ≤ Q ∧ 0 ≤ B ∧ B ≤ R ∧
    B ≤ T + 8*(β*cos θ)*R ∧ D*L ≤ 2*(A-T)

theorem menu_interpolate {F : ℝ → ℝ} {β Q D : ℝ} (hb : 0 < β) (hq : 0 ≤ Q)
    (hf : ContinuousOn F (Icc 0 (π/2)))
    (hd : ∀ θ ∈ Ioo 0 (π/2), MenuDerivative F β Q D θ) :
    F (π/2) - F 0 ≤ 40*β^2*Q := by
  have hp : 0 < π/2 := by positivity
  have hi : DifferentiableOn ℝ F (Ioo 0 (π/2)) := by
    intro θ hθ
    obtain ⟨_,_,_,_,_,_,hh,_⟩ := hd θ hθ
    exact hh.differentiableAt.differentiableWithinAt
  obtain ⟨θ,hθ,he⟩ := exists_deriv_eq_slope F hp hf hi
  obtain ⟨M,R,B,A,T,L,hf',hm,hr,ha,hb',hv,hc,hg⟩ := hd θ hθ
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2])
  have ht := cos_nonneg_of_mem_Icc (show θ ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [hθ.1],hθ.2.le⟩)
  have hx := menu_gain_bound (mul_nonneg hb.le ht) hm hr ha hb' hv hc hg
  have hu : deriv F θ ≤ 20*β^2*Q := by
    rw [hf'.deriv]
    calc
      _ ≤ sin θ * (20*(β*cos θ)^2*Q) := by linarith [mul_le_mul_of_nonneg_left hx hs]
      _ ≤ 1 * (20*(β*1)^2*Q) := by gcongr; exact sin_le_one _; exact cos_le_one _
      _ = _ := by ring
  rw [he,sub_zero,div_le_iff₀ hp] at hu
  exact hu.trans ((mul_le_mul_of_nonneg_left (show π/2 ≤ 2 by linarith [pi_le_four])
    (by positivity)).trans_eq (by ring))


theorem menu_smoothing {n Q : ℕ} (hn : 0 < n) (hq : n ≤ Q) :
    ∃ β : ℝ, 0 < β ∧ 40*β^2*Q + log n / β ≤ 44*√Q := by
  have h : 0 < (Q:ℝ) := by exact_mod_cast hn.trans_le hq
  let s := √(√Q)
  have hs : 0 < s := by unfold s; positivity
  have he : s^2 = √Q := Real.sq_sqrt (by positivity)
  have hl : log n ≤ 4*s := by
    have hl' := log_le_sub_one_of_pos hs
    unfold s at hl' ⊢
    rw [log_sqrt (by positivity),log_sqrt h.le] at hl'
    linarith [Real.log_le_log (by positivity : 0 < (n:ℝ)) (show (n:ℝ) ≤ Q by exact_mod_cast hq)]
  refine ⟨s⁻¹,by positivity,?_⟩
  have he' : (s⁻¹)^2*Q = √Q := by
    rw [inv_pow,he,inv_mul_eq_div,div_eq_iff (by positivity),← sq,Real.sq_sqrt h.le]
  rw [mul_assoc,he',div_inv_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right hl hs.le]

/-- Analytic input left for the finite menu. F is the expected smooth
maximum and Y is the maximum of the grid gains. -/
def MenuIBP : Prop :=
  ∀ (n m Q : ℕ) (q w : Fin n → ℕ) (D : ℝ),
    0 < n → n ≤ Q → 0 < D → StrictMono q →
    (∀ i, 0 < q i ∧ q i ≤ Q ∧ 0 < w i ∧ q i*w i = m) →
    (∀ i j, i < j → D ≤ (q i:ℝ)+q j-2*countOverlap (q i) (q j)) →
    ∀ β : ℝ, 0 < β → ∃ (F : ℝ → ℝ) (Y : (ℕ → ℝ) → ℝ),
      Integrable Y gaussLaw ∧ (∀ᵐ g ∂gaussLaw, ∃ i, Y g ≤ countGain g (w i) (q i)) ∧
      F 0 ≤ (∫ g, Y g ∂gaussLaw) + log n / β ∧
      (∀ Z : (ℕ → ℝ) → ℝ, Integrable Z gaussLaw → (∀ g, ∃ i : Fin n, Z g ≤ g i) →
        √D * (∫ g, Z g ∂gaussLaw) ≤ F (π/2)) ∧
      ContinuousOn F (Icc 0 (π/2)) ∧ ∀ θ ∈ Ioo 0 (π/2), MenuDerivative F β Q D θ

theorem MenuIBP.comparison (h : MenuIBP) : MenuComparison := by
  refine ⟨44, by norm_num, ?_⟩
  intro n m Q q w D hn hQ hd hs hq hg Z hZ hz
  obtain ⟨β,hb,he⟩ := menu_smoothing hn hQ
  obtain ⟨F,Y,hY,hy,h0,h1,hf,hi⟩ := h n m Q q w D hn hQ hd hs hq hg β hb
  exact ⟨Y,hY,by linarith [menu_interpolate hb (Nat.cast_nonneg Q) hf hi,h1 Z hZ hz],hy⟩

end OracleCount.PseudoRegular
