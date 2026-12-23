module

public import PhiFinite.FirmPath
public import PhiFinite.KnotMean
public import PhiFinite.MatchBound
import Mathlib.Tactic

/-! # The price of penalty and tax

Lemma 1 of `oracle/notes/phi-law-finite.md`, the price, and (2.2).

* `cost_price`: a larger factor e costs little. `price_base`: the same against e = 0.
* `cost_mono_e`, `cost_mono`: the cost increases with e and with the forbidden points.
* `cost_integrable`: the mean cost is at most 4δM.

The factor e is halved again and again, as in `MeshExcess.pen_price`. Here the site costs stay. -/

open MeasureTheory Set Filter
open scoped Topology
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
variable {δ e e' η w : ℝ} {b g : ℕ → ℝ} {S S' : Set ℕ} {i j k m M : ℕ}

/-- Base cost with the penalty a for each bin, and with site costs. -/
def penSite (η a : ℝ) (b g : ℕ → ℝ) (i j : ℕ) : ℝ :=
  baseCost η g i j + a * (1 / ((j:ℝ) - i)) + b j

theorem site_knot (hη : 0 < η) (hw : 0 < w) (hb : 0 ≤ b k) (g : ℕ → ℝ) (h1 : i < k) (h2 : k < j)
    (h : penSite η (w^2) b g i k + penSite η (w^2) b g k j ≤ penSite η (w^2) b g i j) :
    1 / ((k:ℝ) - i) + 1 / ((j:ℝ) - k) ≤ 2/3 * (η / w) * ((j:ℝ) - i) := by
  have ha := len_pos h1
  have hB := len_pos h2
  unfold penSite baseCost at h
  have e1 : (j:ℝ) - i = ((k:ℝ) - i) + ((j:ℝ) - k) := by ring
  have e2 : psum g j - psum g i = (psum g k - psum g i) + (psum g j - psum g k) := by ring
  rw [e1, e2] at h
  rw [e1]
  set a := (k:ℝ) - i
  set c := (j:ℝ) - k
  set A := psum g k - psum g i
  set B := psum g j - psum g k
  have h3 := knot_core (η := η) (e := w^2) (τ := 0) (A := A) (B := B)
    (by positivity) ha hB (by linarith)
  have hac : 0 < a*c := by positivity
  have hs : 0 ≤ a*c * ((B/c - A/a) / (a+c))^2 := by positivity
  have h4 : w^2 * (3/4) ≤ (η^2 * (a*c) / 4) * (a*c) := by
    rw [← div_le_iff₀ hac, mul_div_assoc]; linarith
  have h5 : 3/2*w ≤ η * (a*c) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg w]
  have h6 : 1/a + 1/c = (a+c)/(a*c) := by field_simp; ring
  have h7 : 0 < a + c := by positivity
  rw [h6, div_le_iff₀ hac]
  calc a + c = 2/3 * (1/w) * (a+c) * (3/2*w) := by field_simp
    _ ≤ 2/3 * (1/w) * (a+c) * (η*(a*c)) := by gcongr
    _ = _ := by ring

theorem site_step (hη : 0 < η) (hw : 0 < w) (hb : ∀ k, 0 ≤ b k) (g : ℕ → ℝ) (hm : 0 < m) :
    opt (penSite η (4*w^2) b g) m ≤
      opt (penSite η (w^2) b g) m + 3*w^2 * (1/(m:ℝ)) + 4*w*(η*m) := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.2 hm
  set c := penSite η (w^2) b g with hc
  have h1 := opt_le_binSum c (penSite η (4*w^2) b g) m
  have e : penSite η (4*w^2) b g = fun i j => c i j + 3*w^2 * (1 / ((j:ℝ) - i)) := by
    funext i j; simp only [hc, penSite]; ring
  have h2 : binSum c (fun i j => 1 / ((j:ℝ) - i)) m ≤ 2/3 * (η/w) * (2*m) + 1/(m:ℝ) := by
    refine (binSum_le_knotSum hm fun i j h _ => (one_div_pos.2 (len_pos h)).le).trans
      (add_le_add ?_ ?_)
    · refine (MeshExcess.knotSum_mono' (h' := fun i _ j => 2/3 * (η/w) * ((j:ℝ) - i))
        fun i k j h1 h2 _ h => site_knot hη hw (hb k) g h1 h2 h).trans ?_
      rw [MeshExcess.knotSum_mul]
      exact mul_le_mul_of_nonneg_left (knotSum_length c m) (by positivity)
    · split_ifs
      · simp
      · positivity
  rw [e, binSum_add, binSum_mul, binSum_self] at h1
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3*w^2 by positivity)
  have h4 : 3*w^2 * (2/3 * (η/w) * (2*m) + 1/(m:ℝ)) = 4*w*(η*m) + 3*w^2 * (1/(m:ℝ)) := by
    field_simp; ring
  rw [e]
  linarith

theorem site_steps (hη : 0 < η) (hw : 0 < w) (hb : ∀ k, 0 ≤ b k) (g : ℕ → ℝ) (hm : 0 < m)
    (J : ℕ) : opt (penSite η (w^2) b g) m ≤
      opt (penSite η ((w*(1/2)^J)^2) b g) m + w^2 * (1/(m:ℝ)) + 4*w*(η*m) := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.2 hm
  have h1 : opt (penSite η (w^2) b g) m ≤ opt (penSite η ((w*(1/2)^J)^2) b g) m +
      (w^2 - (w*(1/2:ℝ)^J)^2) * (1/(m:ℝ)) + 4*(w - w*(1/2:ℝ)^J)*(η*m) := by
    induction J with
    | zero => simp
    | succ J ih =>
      have h2 := site_step hη (w := w*(1/2:ℝ)^(J+1)) (by positivity) hb g hm
      have e2 : w*(1/2:ℝ)^J = 2*(w*(1/2:ℝ)^(J+1)) := by rw [pow_succ]; ring
      refine ih.trans ?_
      set v := w*(1/2:ℝ)^(J+1)
      rw [e2, show (2*v)^2 = 4*v^2 by ring]
      linarith
  have h2 : 0 ≤ (w*(1/2:ℝ)^J)^2 * (1/(m:ℝ)) := by positivity
  have h3 : 0 ≤ w*(1/2:ℝ)^J * (η*m) := by positivity
  linarith

/-- The tax costs at most 2√e η per cell. -/
theorem tax_site (hδ : 0 < δ) (_he : 0 < e) (b g : ℕ → ℝ) (M : ℕ) :
    opt (finCost δ e b g) M ≤ opt (penSite (δ*√δ) e b g) M + 2*√e*(δ*√δ*M) := by
  have h1 := opt_linear (penSite (δ*√δ) e b g) (2*√e*(δ*√δ)) M
  refine (opt_mono fun i j h _ => ?_).trans (h1.trans_eq (by ring))
  have hn := len_pos h
  have h2 : √e * (δ * √δ) * ((j:ℝ) - i) * (flagF g i + flagF g j) ≤
      √e * (δ * √δ) * ((j:ℝ) - i) * 2 :=
    mul_le_mul_of_nonneg_left (by linarith [flagF_le_one g i, flagF_le_one g j]) (by positivity)
  unfold finCost penSite
  rw [mul_one_div]
  linarith

theorem price_steps (hδ : 0 < δ) (he : 0 < e) (hb : ∀ k, 0 ≤ b k) (g : ℕ → ℝ) (hM : 0 < M)
    (J : ℕ) : opt (finCost δ e b g) M ≤
      opt (penSite (δ*√δ) (e*(1/4)^J) b g) M + 6*√(e*δ)*(δ*M) + e/M := by
  have h1 := tax_site hδ he b g M
  have h2 := site_steps (unit_pos hδ) (Real.sqrt_pos.2 he) hb g hM J
  rw [mul_pow, Real.sq_sqrt he.le, ← pow_mul, mul_comm J 2, pow_mul,
    show (1/2:ℝ)^2 = 1/4 by norm_num, mul_one_div] at h2
  rw [Real.sqrt_mul he.le]
  linarith

theorem pow_small {x : ℝ} (hx : 0 < x) (e : ℝ) (he : 0 < e) : ∃ J : ℕ, e*(1/4:ℝ)^J ≤ x := by
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (div_pos hx he) (show (1/4:ℝ) < 1 by norm_num)
  refine ⟨J, ?_⟩
  rw [lt_div_iff₀ he] at hJ
  linarith

/-- The price against the cost without penalty and tax. -/
theorem price_base (hδ : 0 < δ) (he : 0 < e) (hb : ∀ k, 0 ≤ b k) (g : ℕ → ℝ) (hM : 0 < M) :
    opt (finCost δ e b g) M ≤
      opt (fun i j => baseCost (δ*√δ) g i j + b j) M + 6*√(e*δ)*(δ*M) + e/M := by
  refine le_of_forall_pos_le_add fun x hx => ?_
  have hM' : (0:ℝ) < M := Nat.cast_pos.2 hM
  obtain ⟨J, hJ⟩ := pow_small (div_pos hx hM') e he
  rw [le_div_iff₀ hM'] at hJ
  have h1 := price_steps hδ he hb g hM J
  have h2 : opt (penSite (δ*√δ) (e*(1/4)^J) b g) M ≤
      opt (fun i j => baseCost (δ*√δ) g i j + b j) M + e*(1/4)^J * M := by
    refine (opt_mono fun i j h _ => ?_).trans (opt_linear _ (e*(1/4)^J) M)
    have h3 := one_le_len h
    have h4 : 1 / ((j:ℝ) - i) ≤ (j:ℝ) - i := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ e*(1/4:ℝ)^J by positivity)
    unfold penSite
    linarith
  linarith

/-- **The price.** A larger factor e costs little, for the same forbidden points. -/
theorem cost_price {δ e e' : ℝ} (hδ : 0 < δ) (he' : 0 < e') (h : e' ≤ e) (he : e ≤ 1) {S : Set ℕ}
    (hS : ∀ k ∈ S, Odd k) {M : ℕ} (hM : Even M) (hM0 : 0 < M) (g : ℕ → ℝ) :
    cost δ e S M g ≤ cost δ e' S M g + 6 * √(e*δ) * (δ*M) + e/M := by
  have _ := he
  have he0 : 0 < e := he'.trans_le h
  obtain ⟨J, hJ⟩ := pow_small he' e he0
  have h1 := price_steps hδ he0 (wall_nonneg (S := S) (M := M) hδ he0 g) g hM0 J
  have hP := chain_part δ e' S hM0 g
  have h2 := opt_le_nextSum (penSite (δ*√δ) (e*(1/4)^J) (wall δ e S M g) g) _ hP.1 M hP.2.1 hP.2.2
  have h3 : nextSum (penSite (δ*√δ) (e*(1/4)^J) (wall δ e S M g) g) (chain δ e' S M g) ≤
      cost δ e' S M g := by
    rw [← chain_cost hδ he' hS hM g, chainCost_eq]
    classical
    unfold nextSum
    refine Finset.sum_le_sum fun y hy => ?_
    have hy := (Finset.mem_filter.1 hy).2
    have hn := len_pos hy.2.2.1
    have f1 := flagF_nonneg g y.1
    have f2 := flagF_nonneg g y.2
    have h4 : 0 ≤ √e' * (δ * √δ) * ((y.2:ℝ) - y.1) * (flagF g y.1 + flagF g y.2) := by positivity
    have h5 := mul_le_mul_of_nonneg_right hJ (one_div_pos.2 hn).le
    unfold penSite finCost
    rw [wall_zero δ e M g (wall_avoid hδ he' hS hM g _ hy.2.1), Pi.zero_apply]
    rw [mul_one_div e'] at h5
    linarith
  unfold cost at h3 ⊢
  linarith

theorem cost_mono_e {δ e e' : ℝ} (hδ : 0 < δ) (he' : 0 < e') (h : e' ≤ e) (he : e ≤ 1) {S : Set ℕ}
    (hS : ∀ k ∈ S, Odd k) {M : ℕ} (hM : Even M) (hM0 : 0 < M) (g : ℕ → ℝ) :
    cost δ e' S M g ≤ cost δ e S M g := by
  have _ := he
  have he0 : 0 < e := he'.trans_le h
  refine (cost_le_chain g (chain_part δ e S hM0 g) (wall_avoid hδ he0 hS hM g)).trans ?_
  rw [← chain_cost hδ he0 hS hM g, chainCost_eq, chainCost_eq]
  classical
  unfold nextSum
  refine Finset.sum_le_sum fun y hy => ?_
  have hn := len_pos (Finset.mem_filter.1 hy).2.2.2.1
  have f1 := flagF_nonneg g y.1
  have f2 := flagF_nonneg g y.2
  have h1 := Real.sqrt_le_sqrt h
  unfold finCost
  gcongr

/-- More forbidden points cost more. -/
theorem cost_mono {δ e : ℝ} (hδ : 0 < δ) (he : 0 < e) {S S' : Set ℕ} (h : S ⊆ S')
    (hS : ∀ k ∈ S', Odd k) {M : ℕ} (hM : Even M) (g : ℕ → ℝ) :
    cost δ e S M g ≤ cost δ e S' M g := by
  rcases Nat.eq_zero_or_pos M with rfl | hM0
  · simp [cost, opt_zero]
  rw [← chain_cost hδ he hS hM g]
  exact cost_le_chain g (chain_part δ e S' hM0 g) fun k hk hk' =>
    wall_avoid hδ he hS hM g k hk (h hk')

theorem cost_nonneg (hδ : 0 < δ) (he : 0 < e) (S : Set ℕ) (M : ℕ) (g : ℕ → ℝ) :
    0 ≤ cost δ e S M g :=
  opt_nonneg (fun _ j h => finCost_nonneg hδ he (wall_nonneg hδ he g j) g h) M

/-- (2.2), with integrability. -/
theorem cost_integrable {δ e : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/8) (he : 0 < e) (he1 : e ≤ 1)
    {S : Set ℕ} (hS : ∀ k ∈ S, Odd k) {M : ℕ} (hM : Even M) (hl : 1 ≤ δ*M) :
    Integrable (cost δ e S M) gaussLaw ∧ meanCost δ e S M ≤ 4*(δ*M) := by
  have h1 : Integrable (cost δ e S M) gaussLaw := chain_integrable δ e hδ he S M
  refine ⟨h1, ?_⟩
  have h2 := mean_price hδ hδ1 he he1 hM hl fun g => wall_site hδ he hS M g
  have h3 := ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ (cost_nonneg hδ he S M))
  unfold cost at h3
  rw [← h3] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2

end OracleCount.PhiFinite
