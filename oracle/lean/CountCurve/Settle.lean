import CountCurve.Good
import CountCurve.Critical

/-! # The gaps settle when n^(1/3) w has a positive limit -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace OracleCount.CountCurve
open Penalised Penalised.Local GeneralPilot SharpRisk BinNumber FrequencyRule

/-- Loss and score from lower bounds at three weights and one upper bound. -/
theorem pin {m j : ℕ} {a u v p : ℕ → ℝ} {z S D E₁ E₂ E₃ η e : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (h0 : ∀ t ≤ m, a t - p t*z - E₁ ≤ S)
    (hu : ∀ t ≤ m, u t - p t*z - E₁ ≤ S + (η+4*η^2)*D)
    (hv : ∀ t ≤ m, v t - p t*z - E₁ ≤ S + (-η+4*η^2)*D)
    (hS : ∃ t ≤ m, S ≤ a t - p t*z + E₂) (ht : ∀ t ≤ m, 2*a t - u t - v t ≤ e*η)
    (hE : E₁ + E₂ + E₃ ≤ e*η) (hE1 : 0 ≤ E₁) (hE2 : 0 ≤ E₂) (hE3 : 0 ≤ E₃) (hD : 4*η*D ≤ e)
    (hj : j ≤ m) (hmax : ∀ t ≤ m, a t - p t*z ≤ a j - p j*z + E₃) :
    |D - (u j - a j)/η| ≤ 3*e ∧ |S - (a j - p j*z)| ≤ e := by
  obtain ⟨t, htm, hS⟩ := hS
  have s1 := h0 j hj
  have s2 := hS.trans (add_le_add_left (hmax t htm) E₂)
  have s3 := hu j hj
  have s4 := hv j hj
  have s5 := ht j hj
  have he : e*η ≤ e := by
    have : 0 ≤ e := by
      by_contra hneg
      nlinarith [not_le.mp hneg]
    nlinarith
  have h5 : 4*η^2*D ≤ e*η := by
    have := mul_le_mul_of_nonneg_right hD hη.le
    calc _ = 4*η*D*η := by ring
      _ ≤ _ := this
  have d1 : (u j - a j)/η ≤ D + 2*e := by
    rw [div_le_iff₀ hη]; nlinarith
  have d2 : D - 3*e ≤ (u j - a j)/η := by
    rw [le_div_iff₀ hη]; nlinarith
  have he0 : 0 ≤ e := by
    by_contra hneg
    nlinarith [not_le.mp hneg]
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- The losses of all fits with many bins are bounded, with high probability. -/
theorem loss_likely {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {c : ℝ} (hc : 0 < c) {w : ℕ → ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) {δ ζ : ℝ} (hδ : 0 < δ)
    (hζ : 0 < ζ) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ (τ : ℝ)
      (d : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ d →
      n*w n*τ ≤ 1 → (sampleLaw f n).real {X | ∃ k : Numbers (w n), δ ≤ k*w n ∧
        K < n*w n*histLoss f X (cutBins (d k X))} ≤ ζ := by
  obtain ⟨C, a, w₀, hC, ha, hw₀, hctl⟩ := control h hne
  let Λ := c^3+1
  have hΛ : 0 < Λ := by positivity
  let s := √(C/ζ)
  have hs : 0 < s := by positivity
  have hs2 : s^2 = C/ζ := Real.sq_sqrt (by positivity)
  refine ⟨C*(1 + s + Λ/δ^2), by positivity, ?_⟩
  filter_upwards [width_window hc hw₀ hw, (cube_limit hw).eventually
    (gt_mem_nhds (show c^3 < Λ by simp only [Λ]; linarith))] with n hn hcub τ d hd hτ
  obtain ⟨n2, hpos, hle, hone, -⟩ := hn
  obtain ⟨R, Z, H⟩ := hctl n n2 (w n) hpos hle hone
  have := sampleLaw_prob h.h1 n
  have hs0 : 0 < n*w n := zero_lt_one.trans_le hone
  have hmark := (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => sq_nonneg (Z X)) H.int
    ((s/(n*w n))^2)).trans H.mean
  have hb : (sampleLaw f n).real {X | (s/(n*w n))^2 ≤ Z X^2} ≤ ζ := by
    refine le_of_mul_le_mul_left (hmark.trans (le_of_eq ?_))
      (show 0 < (s/(n*w n))^2 by positivity)
    rw [div_pow, hs2]
    have := (pow_pos hs0 2).ne'
    generalize ((n:ℝ)*w n)^2 = y at this ⊢
    field_simp
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hb
  filter_upwards [H.all] with X hX hbad
  obtain ⟨k, hk, hlt⟩ := hbad
  by_contra hno
  have hZ : Z X < s/(n*w n) := lt_of_pow_lt_pow_left₀ 2 (by positivity) (not_le.mp hno)
  rw [lt_div_iff₀ hs0] at hZ
  have h1 := (hX k (d k X) τ k.2.1 k.2.2 (hd.near k X)).2.2
  have hk0 : (0:ℝ) < (k:ℕ) := by exact_mod_cast k.2.1
  have h3 : n*w n*(1/((k:ℕ):ℝ)^2) ≤ Λ/δ^2 := by
    have h4 : 1/((k:ℕ):ℝ)^2 ≤ w n^2/δ^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc δ^2 ≤ (k*w n)^2 := pow_le_pow_left₀ hδ.le hk 2
        _ = _ := by ring
    calc _ ≤ n*w n*(w n^2/δ^2) := by gcongr
      _ = n*(w n)^3/δ^2 := by ring
      _ ≤ _ := by gcongr
  have h5 := mul_le_mul_of_nonneg_left h1 hs0.le
  have h6 : n*w n*(C*(τ + Z X + 1/((k:ℕ):ℝ)^2)) ≤ C*(1 + s + Λ/δ^2) := by
    calc _ = C*(n*w n*τ + Z X*(n*w n) + n*w n*(1/((k:ℕ):ℝ)^2)) := by ring
      _ ≤ _ := by gcongr
  linarith

/-- All fits with at least δ/w bins have loss near D and score near S, up to one common term r.
The functions D and S may be taken at any point z close to k w. -/
def Near {n : ℕ} {w : ℝ} (f : ℝ → ℝ) (X : Fin n → ℝ) (d : ∀ k : Numbers w, Fin (k + 1) → ℝ)
    (D S : ℝ → ℝ) (r δ ρ ε : ℝ) : Prop := ∀ k : Numbers w, δ ≤ k*w → ∀ z, |z - k*w| ≤ ρ →
  |n*w*histLoss f X (cutBins (d k)) - D z| ≤ ε ∧ |n*w*score X (cutBins (d k)) + r - S z| ≤ ε

section
variable {θ F : ℝ → ℝ} {m M Θ q : ℝ} (P : Profile θ F m M Θ)
include P

theorem Profile.curveAt_price (p s : ℝ) (hq : |q| ≤ 1/2) {J : ℕ} (hJ : 0 < J) :
    curveAt θ F p q J ≤ curveAt θ F s q J + |p-s| := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((P.mean_cont p hq J).intervalIntegrable 0 1)
    (((P.mean_cont s hq J).intervalIntegrable 0 1).add (intervalIntegrable_const (c := |p-s|)))
    fun y _ => by
      have hF := P.F_pos y
      have h1 := div_le_div_of_nonneg_right (mean_price_le (θ y) (p/F y) (s/F y) hq J) hJ'.le
      have h2 : F y * |p/F y - s/F y| = |p-s| := by
        rw [← sub_div, abs_div, abs_of_pos hF]; field_simp
      have h3 := mul_le_mul_of_nonneg_left h1 hF.le
      rw [add_div, mul_div_cancel_right₀ _ hJ'.ne', mul_add, h2] at h3
      exact h3
  rw [intervalIntegral.integral_add ((P.mean_cont s hq J).intervalIntegrable 0 1)
    intervalIntegrable_const] at h
  simpa [curveAt] using h

/-- A price between -P₀ and A is close to one of the prices A, A - r, ..., A - m r = -P₀. -/
theorem Profile.ladder_top {J m : ℕ} {A P₀ r σ z s x ε : ℝ} (hJ : 0 < J) (hr : 0 ≤ r) (hrσ : r ≤ σ)
    (hlast : A - m*r = -P₀) (hz : |z| ≤ 1) (s2 : -P₀ ≤ s) (s1 : s ≤ A)
    (hmax : ∀ t ≤ m, curveAt θ F (A-(t:ℝ)*r) 0 J - (A-t*r)*z ≤ x) (hε : 2*σ ≤ ε) :
    curveAt θ F s 0 J - s*z ≤ x + ε := by
  obtain ⟨t, ht, t1, t2⟩ : ∃ t ≤ m, (t:ℝ)*r ≤ A-s ∧ A-s ≤ (t+1)*r := by
    rcases hr.eq_or_lt with h0 | hr0
    · subst h0
      exact ⟨0, Nat.zero_le _, by simp; linarith, by simp at hlast ⊢; linarith⟩
    have t0 : 0 ≤ (A-s)/r := div_nonneg (by linarith) hr
    have t1 : (⌊(A-s)/r⌋₊:ℝ)*r ≤ A-s := by
      rw [← le_div_iff₀ hr0]; exact Nat.floor_le t0
    refine ⟨⌊(A-s)/r⌋₊, ?_, t1, ?_⟩
    · have : (⌊(A-s)/r⌋₊:ℝ)*r ≤ m*r := by linarith
      exact_mod_cast le_of_mul_le_mul_right this hr0
    · rw [← div_le_iff₀ hr0]; exact (Nat.lt_floor_add_one _).le
  have t4 : |s-(A-t*r)| ≤ σ := by rw [abs_le]; constructor <;> linarith
  have u1 := P.curveAt_price (q := 0) s (A-t*r) (by norm_num) hJ
  have u3 : (A-t*r-s)*z ≤ σ := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm]
    calc _ ≤ σ*1 := mul_le_mul t4 hz (abs_nonneg _) (hr.trans hrσ)
      _ = σ := mul_one _
  linarith [hmax t ht]

/-- The price in `Profile.top_price` can be taken as large as wanted. -/
theorem Profile.top_large {δ : ℝ} (hδ : 0 < δ) (p₀ : ℝ) :
    ∃ A, 0 < A ∧ p₀ ≤ A ∧ curve θ F A 0 - curve θ F 0 0 + 3 ≤ A*δ := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2/δ)
  have hk0 : (0:ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1/(k:ℝ) ≤ δ/2 := by
    rw [div_le_iff₀ hk0]; rw [div_lt_iff₀ hδ] at hk; linarith
  let C := |M*(Θ^2*k^2 + 1800*V)| + |curve θ F 0 0| + 3 + |p₀| *(δ/2)
  have hC : 0 < C := by positivity
  have h1 := P.curve_up (k := k) (by exact_mod_cast hk0) (C/(δ/2))
  have h2 : C/(δ/2)/k ≤ C := by
    rw [← mul_one_div]
    calc _ ≤ C/(δ/2)*(δ/2) := by gcongr
      _ = C := by field_simp
  have h3 : C/(δ/2)*δ = 2*C := by field_simp
  have h4 : 0 ≤ |p₀| *(δ/2) := by positivity
  refine ⟨C/(δ/2), by positivity, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    have h5 := mul_le_mul_of_nonneg_right (le_abs_self p₀) (show 0 ≤ δ/2 by positivity)
    have : 0 ≤ |M*(Θ^2*k^2 + 1800*V)| + |curve θ F 0 0| + 3 := by positivity
    simp only [C]; linarith
  · rw [h3]
    have := le_abs_self (M*(Θ^2*k^2 + 1800*V))
    have := neg_abs_le (curve θ F 0 0)
    simp only [C] at *
    linarith

end

/-- What D and S are. For z in [-1,1] there is a price p at which S is the value of the block curve
less p z, up to ε q, against all prices between p and p₀, and D is the slope of the curve there in the
weight of the loss, over [0,q]. The blocks can have a length J divisible by L. The last part compares the
block curve with its limit `curve`, up to ε q. There S is as good as every price up to p₀. -/
def Dual (θ F : ℝ → ℝ) (D S : ℝ → ℝ) (L : ℕ) (p₀ ε : ℝ) : Prop := ∃ J : ℕ, 0 < J ∧ L ∣ J ∧
  ∀ z, |z| ≤ 1 → ∃ p q, 0 < q ∧ q ≤ 1/8 ∧ S z = curveAt θ F p 0 J - p*z ∧
    D z = (curveAt θ F p q J - curveAt θ F p 0 J)/q ∧
    (∀ s ∈ uIcc p p₀, curveAt θ F s 0 J - s*z ≤ S z + ε*q) ∧
    q ≤ ε ∧ (∀ s, |s| ≤ p₀ → curve θ F s 0 - s*z ≤ S z + ε*q) ∧
    curveAt θ F p 0 J ≤ curve θ F p 0 + ε*q ∧ curveAt θ F p q J ≤ curve θ F p q + ε*q ∧
    2*curve θ F p 0 - curve θ F p q - curve θ F p (-q) ≤ ε*q

theorem Dual.mono {θ F D S : ℝ → ℝ} {L : ℕ} {p₀ ε ε' : ℝ} (H : Dual θ F D S L p₀ ε) (h : ε ≤ ε') :
    Dual θ F D S L p₀ ε' := by
  obtain ⟨J, hJ, hL, H⟩ := H
  refine ⟨J, hJ, hL, fun z hz => ?_⟩
  obtain ⟨p, q, q0, q1, a1, a2, a3, a4, a5, a6, a7, a8⟩ := H z hz
  have e : ε*q ≤ ε'*q := by gcongr
  exact ⟨p, q, q0, q1, a1, a2, fun s hs => (a3 s hs).trans (by linarith), a4.trans h,
    fun s hs => (a5 s hs).trans (by linarith), a6.trans (by linarith), a7.trans (by linarith),
    a8.trans e⟩

set_option maxHeartbeats 400000 in
/-- **Loss and score settle.** The functions D and S are the same for finitely many sequences of
least widths with the same limit of n^(1/3) w, and they are read off a block curve. -/
theorem settle_dual {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {c : ℝ} (hc : 0 < c) {ι : Type} [Finite ι] {w : ι → ℕ → ℝ}
    (hw : ∀ i, Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w i n) atTop (𝓝 c)) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) {L : ℕ} (hL : 0 < L) {p₀ : ℝ} (hp₀ : 0 ≤ p₀) :
    ∃ (D S : ℝ → ℝ) (κ ρ : ℝ), 0 < κ ∧ 0 < ρ ∧
      (∃ B, ∀ z, |z| ≤ 2 → |S z| ≤ B) ∧ Dual (sl f c) (ext f) D S L p₀ ε ∧ ∀ i, ∀ᶠ n in atTop, ∀ (τ : ℝ)
      (d : ∀ k : Numbers (w i n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w i n) τ d → 0 ≤ τ →
      n*w i n*τ ≤ κ → ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (_ : IsProbabilityMeasure μ) (X : Ω → Fin n → ℝ) (r : Ω → ℝ),
        MeasurePreserving X μ (iidLaw (densLaw f) n) ∧
        μ.real {ω | ¬Near f (X ω) (fun k => d k (X ω)) D S (r ω) δ ρ ε} ≤ ε := by
  have H := h.h1
  obtain ⟨m₀, M₀, Θ, P⟩ := exists_profile h c
  choose K' hK' hloss' using fun i => loss_likely h hne hc (hw i) hδ (half_pos hε)
  obtain ⟨K₀, hK₀⟩ := (Set.finite_range K').bddAbove
  let K := max K₀ 1
  have hK : 0 < K := lt_max_of_lt_right one_pos
  have hKK : ∀ i, K' i ≤ K := fun i => (hK₀ (mem_range_self i)).trans (le_max_left _ _)
  let e := ε/8
  have he : 0 < e := by positivity
  obtain ⟨A, hA, hAp, htop⟩ := P.top_large (half_pos hδ) p₀
  obtain ⟨η, η0, η1, η2, htilt⟩ := P.tilt_all A (show 0 < min (e/2) (e/(4*K)) by positivity)
  have η3 : 4*η*K ≤ e := by
    have := η1.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  let σ := min 1 (e*η/40)
  have hσ : 0 < σ := by positivity
  have σ1 : σ ≤ 1 := min_le_left _ _
  have σ2 : 40*σ ≤ e*η := by
    have : σ ≤ e*η/40 := min_le_right _ _
    linarith
  have h00 : |(0:ℝ)| ≤ 1/2 := by norm_num
  have hη' : |η| ≤ 1/2 := by rw [abs_of_pos η0]; linarith
  have hη'' : |-η| ≤ 1/2 := by rwa [abs_neg]
  obtain ⟨P₁, hP1, hpack⟩ := P.curve_packed h00 hσ
  let P₀ := max P₁ p₀
  have hP0 : 0 ≤ P₀ := hP1.trans (le_max_left _ _)
  -- the prices A, A - r, ..., -P₀
  obtain ⟨m, hm⟩ := exists_nat_gt ((A+P₀)/σ)
  have hm0 : (0:ℝ) < m := lt_of_le_of_lt (by positivity) hm
  let r := (A+P₀)/m
  have hr : 0 ≤ r := by positivity
  have hrσ : r ≤ σ := by
    rw [div_lt_iff₀ hσ] at hm
    simp only [r]; rw [div_le_iff₀ hm0]; linarith
  have hlast : A - m*r = -P₀ := by simp only [r]; field_simp; ring
  let B := A+P₀+1
  have hB1 : 1 ≤ B := by simp only [B]; linarith
  have hB : ∀ t : ℕ, t ≤ m → |A-t*r| ≤ B := fun t ht => by
    have h1 : (t:ℝ)*r ≤ m*r := by gcongr
    have h2 : 0 ≤ (t:ℝ)*r := by positivity
    simp only [B]
    rw [abs_le]; constructor <;> linarith
  let Q : Finset (ℝ × ℝ) := insert (0,0) ((Finset.range (m+1)).image (fun t : ℕ => (A-t*r,(0:ℝ))) ∪
    (Finset.range (m+1)).image (fun t : ℕ => (A-t*r,η)) ∪
    (Finset.range (m+1)).image (fun t : ℕ => (A-t*r,-η)))
  have hQ : ∀ x ∈ Q, |x.2| ≤ 1/2 := by
    intro x hx
    simp only [Q, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) | ⟨t, -, rfl⟩ <;> assumption
  have q0 : ((0:ℝ),(0:ℝ)) ∈ Q := by simp [Q]
  have qa : ∀ t ≤ m, (A-(t:ℝ)*r,(0:ℝ)) ∈ Q := fun t ht => by
    simp only [Q, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inr (Or.inl (Or.inl ⟨t, by omega, rfl⟩))
  have qu : ∀ t ≤ m, (A-(t:ℝ)*r,η) ∈ Q := fun t ht => by
    simp only [Q, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inr (Or.inl (Or.inr ⟨t, by omega, rfl⟩))
  have qv : ∀ t ≤ m, (A-(t:ℝ)*r,-η) ∈ Q := fun t ht => by
    simp only [Q, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inr (Or.inr ⟨t, by omega, rfl⟩)
  -- the length of the blocks
  choose J₁ hgood using fun i => good_likely h hc (hw i) hσ (half_pos hε)
  obtain ⟨J₀, hJ₀⟩ := (Set.finite_range J₁).bddAbove
  have hlim : ∀ᶠ J : ℕ in atTop, ∀ t ∈ Finset.range (m+1),
      curveAt (sl f c) (ext f) (A-t*r) 0 J ≤ curve (sl f c) (ext f) (A-t*r) 0 + σ :=
    (Finset.eventually_all _).mpr fun t _ => ((P.curveAt_tendsto (A-t*r) h00).eventually
      (gt_mem_nhds (show _ < curve (sl f c) (ext f) (A-t*r) 0 + σ by linarith))).mono
        fun J hJ => hJ.le
  have hlim' : ∀ᶠ J : ℕ in atTop, ∀ t ∈ Finset.range (m+1),
      curveAt (sl f c) (ext f) (A-t*r) η J ≤ curve (sl f c) (ext f) (A-t*r) η + σ :=
    (Finset.eventually_all _).mpr fun t _ => ((P.curveAt_tendsto (A-t*r) hη').eventually
      (gt_mem_nhds (show _ < curve (sl f c) (ext f) (A-t*r) η + σ by linarith))).mono
        fun J hJ => hJ.le
  obtain ⟨N, hN⟩ := exists_nat_ge (7*B/σ)
  obtain ⟨T, hT⟩ := ((hlim.and hlim').and ((eventually_ge_atTop J₀).and
    (eventually_ge_atTop (N+1)))).exists_forall_of_atTop
  have hTL : T ≤ L*(T+1) := by nlinarith
  obtain ⟨J, hJT, hLJ⟩ : ∃ J, T ≤ J ∧ L ∣ J := ⟨L*(T+1), hTL, Dvd.intro _ rfl⟩
  obtain ⟨⟨hJl, hJl'⟩, hJ0, hJN⟩ := hT J hJT
  have hJp : 0 < J := by omega
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJp
  have hJB : 7*B/J ≤ σ := by
    have : 7*B/σ ≤ J := hN.trans (by exact_mod_cast (show N ≤ J by omega))
    rw [div_le_iff₀ hσ] at this
    rw [div_le_iff₀ hJ']; linarith
  -- the functions D and S
  let a := fun t : ℕ => curveAt (sl f c) (ext f) (A-t*r) 0 J
  let u := fun t : ℕ => curveAt (sl f c) (ext f) (A-t*r) η J
  let v := fun t : ℕ => curveAt (sl f c) (ext f) (A-t*r) (-η) J
  have hmax : ∀ z : ℝ, ∃ j ≤ m, ∀ t ≤ m, a t - (A-t*r)*z ≤ a j - (A-j*r)*z := fun z => by
    obtain ⟨j, hj, hj'⟩ := Finset.exists_max_image (Finset.range (m+1))
      (fun t : ℕ => a t - (A-t*r)*z) ⟨0, by simp⟩
    exact ⟨j, by have := Finset.mem_range.mp hj; omega,
      fun t ht => hj' t (Finset.mem_range.mpr (by omega))⟩
  choose j hj hjmax using hmax
  have σε : 2*σ ≤ ε*η := by
    have : e*η ≤ ε*η := by gcongr; simp only [e]; linarith
    linarith [mul_pos he η0]
  have ηε : η ≤ ε := by
    have := η1.trans (min_le_left _ _)
    simp only [e] at this; linarith
  have top : ∀ z : ℝ, |z| ≤ 1 → ∀ s, -P₀ ≤ s → s ≤ A →
      curveAt (sl f c) (ext f) s 0 J - s*z ≤ a (j z) - (A-(j z)*r)*z + ε*η :=
    fun z hz s s2 s1 => P.ladder_top hJp hr hrσ hlast hz s2 s1 (hjmax z) (by linarith)
  refine ⟨fun z => (u (j z) - a (j z))/η, fun z => a (j z) - (A-(j z)*r)*z, σ, σ/B, hσ,
    by positivity, ?_, ⟨J, hJp, hLJ, fun z hz => ⟨A-(j z)*r, η, η0, η2, rfl, rfl, fun s hs => ?_,
      ηε, fun s hs => ?_, ?_, ?_, ?_⟩⟩, fun i => ?_⟩
  · refine ⟨∑ t ∈ Finset.range (m+1), |a t| + B*2, fun z hz => ?_⟩
    have h1 : |a (j z)| ≤ ∑ t ∈ Finset.range (m+1), |a t| :=
      Finset.single_le_sum (f := fun t => |a t|) (fun t _ => abs_nonneg _)
        (Finset.mem_range.mpr (by have := hj z; omega))
    refine (abs_sub _ _).trans (add_le_add h1 ?_)
    rw [abs_mul]
    exact mul_le_mul (hB _ (hj z)) hz (abs_nonneg _) (by linarith)
  · have q1 : A-(j z)*r ≤ A := by have : 0 ≤ ((j z:ℕ):ℝ)*r := by positivity
                                  linarith
    have q2 : -P₀ ≤ A-(j z)*r := by
      have : ((j z:ℕ):ℝ)*r ≤ m*r := by have := hj z; gcongr
      linarith
    exact top z hz s ((le_min q2 (by linarith)).trans hs.1) (hs.2.trans (max_le q1 hAp))
  · have hs' := abs_le.mp hs
    refine (sub_le_sub_right (P.curve_le_at s h00 hJp) _).trans
      (top z hz s ?_ (hs'.2.trans hAp))
    linarith [le_max_right P₁ p₀]
  · exact (hJl _ (Finset.mem_range.mpr (by have := hj z; omega))).trans (by linarith)
  · exact (hJl' _ (Finset.mem_range.mpr (by have := hj z; omega))).trans (by linarith)
  · have t1 := htilt (A-(j z)*r) (by have : 0 ≤ ((j z:ℕ):ℝ)*r := by positivity
                                     linarith)
    have t5 : min (e/2) (e/(4*K))*η ≤ ε*η := by
      gcongr; exact (min_le_left _ _).trans (by simp only [e]; linarith)
    exact t1.trans t5
  filter_upwards [hloss' i, hgood i J ((hJ₀ (mem_range_self i)).trans hJ0) Q hQ,
    width_window hc (show 0 < min (δ/2) (σ/(2*B*J)) by positivity) (hw i)] with n hK₂ hg hn τ d hd hτ0 hτ
  obtain ⟨hn2, hpos, hwle, hone, -⟩ := hn
  generalize w i n = w at *
  obtain ⟨w1, w2⟩ := le_min_iff.mp hwle
  have hwB : 2*B*(w*J) ≤ σ := by
    rw [le_div_iff₀ (by positivity)] at w2; linarith
  have hK₂ := hK₂ τ d hd (hτ.trans σ1)
  obtain ⟨Ω, mΩ, μ, hμ, X, W, hX, hbad⟩ := hg
  have := sampleLaw_prob H n
  let S₁ := {X : Fin n → ℝ | ∃ k : Numbers w, δ ≤ k*w ∧
        K' i < n*w*histLoss f X (cutBins (d k X))}
  have pull : ∀ S : Set (Fin n → ℝ), μ.real (X ⁻¹' S) ≤ (sampleLaw f n).real S := fun S => by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    change μ (X ⁻¹' S) ≤ (iidLaw (densLaw f) n) S
    rw [← hX.map_eq]; exact Measure.le_map_apply hX.measurable.aemeasurable S
  refine ⟨Ω, mΩ, μ, hμ, X, fun ω => refAll f (X ω) w J (blocks w J) fun i => W i ω, hX, ?_⟩
  have hsub : {ω | ¬Near f (X ω) (fun k => d k (X ω)) (fun z => (u (j z) - a (j z))/η)
      (fun z => a (j z) - (A-(j z)*r)*z) (refAll f (X ω) w J (blocks w J) fun i => W i ω)
      δ (σ/B) ε} ⊆
      X ⁻¹' S₁ ∪ {ω | ¬Good f (X ω) w c J (fun i => W i ω) Q σ} := by
    intro ω hω
    by_contra hno
    obtain ⟨g1, g2⟩ := not_or.mp hno
    have G : Good f (X ω) w c J (fun i => W i ω) Q σ := not_not.mp g2
    have hL : ∀ k : Numbers w, δ ≤ k*w → n*w*histLoss f (X ω) (cutBins (d k (X ω))) ≤ K :=
      fun k hk => by
        by_contra hlt
        exact g1 ⟨k, hk, (hKK i).trans_lt (not_le.mp hlt)⟩
    let ref := refAll f (X ω) w J (blocks w J) fun i => W i ω
    have hd0 : 0 < w*J := by positivity
    have hroom := G.frame.room
    have hnode : ∀ i : Fin (blocks w J), 0 < f (node w J i) := fun i => by
      refine h.pos _ ⟨by unfold node; positivity, ?_⟩
      have := node_le (J := J) hpos i.2.le
      linarith
    have hgJ : w*(blocks w J) ≤ 1/J := by
      rw [le_div_iff₀ hJ']; unfold node at hroom; linarith
    apply hω
    intro k hk z hz
    set c' := d k (X ω)
    have near := hd.near k (X ω)
    -- the lower bounds
    have low : ∀ (t : ℕ), t ≤ m → ∀ q : ℝ, |q| ≤ 1/4 → (A-(t:ℝ)*r, q) ∈ Q →
        curveAt (sl f c) (ext f) (A-t*r) q J - (A-t*r)*(k*w) - 6*σ ≤
        n*w*score (X ω) (cutBins c') + ref + (q+4*q^2)*(n*w*histLoss f (X ω) (cutBins c')) := by
      intro t ht q hq hmem
      have l1 := G.frame.low H hnode G.insert hq (A-t*r) near.wide
      have l2 := (abs_le.mp (G.values _ hmem)).1
      have l3 : |A-t*r| *(w*(7*(blocks w J)+2*J)) ≤ 2*σ := by
        calc _ ≤ B*(w*(7*(blocks w J)+2*J)) := by gcongr; exact hB t ht
          _ = 7*B*(w*(blocks w J)) + 2*B*(w*J) := by ring
          _ ≤ 7*B*(1/J) + σ := by gcongr
          _ = 7*B/J + σ := by ring
          _ ≤ 2*σ := by linarith
      simp only at l2
      linarith
    -- the upper bound
    have hk1 : (1:ℕ) ≤ (k:ℕ) := k.2.1
    have high : ∃ t ≤ m, n*w*score (X ω) (cutBins c') + ref ≤ a t - (A-t*r)*(k*w) + 11*σ := by
      have v0 := (abs_le.mp (G.values _ q0)).1
      have vA := (abs_le.mp (G.values _ (qa 0 (Nat.zero_le _)))).2
      have vP := (abs_le.mp (G.values _ (qa m le_rfl))).1
      have vO := (abs_le.mp G.ones).2
      simp only [Nat.cast_zero, zero_mul, sub_zero] at v0 vA vP
      rw [hlast] at vP
      have c0 := P.curve_le_at 0 h00 hJp
      have cP := P.curve_le_at (-P₀) h00 hJp
      have cA := hJl 0 (by simp)
      simp only [Nat.cast_zero, zero_mul, sub_zero] at cA
      have hp := hpack P₀ (le_max_left _ _)
      obtain ⟨t, ht, hhigh⟩ := G.frame.high (A := A) (r := r) (ε' := 5*σ) (B := B) (τ := τ) (k := k)
        (m := m) hnode H hr (by positivity) hA hk1 k.2.2 hB (by
          have : A*(δ/2) ≤ A*(w*((k:ℕ)-1)) := by
            refine mul_le_mul_of_nonneg_left ?_ hA.le
            linarith
          linarith) (by
          rw [hlast]
          have e1 : w*(blocks w J*J) = node w J (blocks w J) := by unfold node; ring
          have e2 := G.frame.short
          have e3 : P₀*(1 - node w J (blocks w J)) ≤ σ := by
            calc _ ≤ B*(2*(w*J)) := by
                  refine mul_le_mul (by simp only [B]; linarith) e2 (by linarith) (by linarith)
              _ ≤ σ := by linarith
          rw [e1]
          linarith) near
      refine ⟨t, ht, ?_⟩
      have l2 := (abs_le.mp (G.values _ (qa t ht))).2
      simp only at l2
      change _ ≤ curveAt (sl f c) (ext f) (A-t*r) 0 J - _ + _
      linarith
    have L0 := histLoss_nonneg f (X ω) (cutBins c')
    have hpz : ∀ t ≤ m, |(A-t*r)*z - (A-t*r)*(k*w)| ≤ σ := fun t ht => by
      rw [← mul_sub, abs_mul]
      calc _ ≤ B*(σ/B) := mul_le_mul (hB t ht) hz (abs_nonneg _) (by linarith)
        _ = σ := by field_simp
    obtain ⟨res, res'⟩ := pin (m := m) (j := j z) (a := a) (u := u) (v := v) (p := fun t => A-t*r)
      (z := k*w) (S := n*w*score (X ω) (cutBins c') + ref)
      (D := n*w*histLoss f (X ω) (cutBins c')) (E₁ := 6*σ) (E₂ := 11*σ) (E₃ := 2*σ) (e := e) η0
      (by linarith)
      (fun t ht => by have := low t ht 0 (by norm_num) (qa t ht); simpa using this)
      (fun t ht => low t ht η (by rw [abs_of_pos η0]; linarith) (qu t ht))
      (fun t ht => by
        have := low t ht (-η) (by rw [abs_neg, abs_of_pos η0]; linarith) (qv t ht)
        rwa [neg_sq] at this)
      high
      (fun t ht => by
        have t1 := htilt (A-t*r) (by have : 0 ≤ (t:ℝ)*r := by positivity
                                     linarith)
        have t2 := hJl t (Finset.mem_range.mpr (by omega))
        have t3 := P.curve_le_at (A-t*r) hη' hJp
        have t4 := P.curve_le_at (A-t*r) hη'' hJp
        have t5 : min (e/2) (e/(4*K))*η ≤ e/2*η := by gcongr; exact min_le_left _ _
        simp only [a, u, v]
        linarith)
      (by linarith) (by positivity) (by positivity) (by positivity)
      (by have := hL k hk
          calc 4*η*(n*w*histLoss f (X ω) (cutBins c')) ≤ 4*η*K := by gcongr
            _ ≤ e := η3)
      (hj _) (fun t ht => by
        have b1 := abs_le.mp (hpz t ht)
        have b2 := abs_le.mp (hpz _ (hj z))
        have b3 := hjmax z t ht
        linarith [b1.1, b1.2, b2.1, b2.2])
    have he8 : e = ε/8 := rfl
    refine ⟨res.trans (by linarith), ?_⟩
    have b2 := abs_le.mp (hpz _ (hj z))
    have b4 : σ ≤ e := by nlinarith
    rw [abs_le] at res' ⊢
    constructor <;> linarith [b2.1, b2.2, res'.1, res'.2]
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith [(pull S₁).trans hK₂]

theorem settle_near {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {c : ℝ} (hc : 0 < c) {ι : Type} [Finite ι] {w : ι → ℕ → ℝ}
    (hw : ∀ i, Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w i n) atTop (𝓝 c)) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) : ∃ (D S : ℝ → ℝ) (κ ρ : ℝ), 0 < κ ∧ 0 < ρ ∧
      (∃ B, ∀ z, |z| ≤ 2 → |S z| ≤ B) ∧ ∀ i, ∀ᶠ n in atTop, ∀ (τ : ℝ)
      (d : ∀ k : Numbers (w i n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w i n) τ d → 0 ≤ τ →
      n*w i n*τ ≤ κ → ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (_ : IsProbabilityMeasure μ) (X : Ω → Fin n → ℝ) (r : Ω → ℝ),
        MeasurePreserving X μ (iidLaw (densLaw f) n) ∧
        μ.real {ω | ¬Near f (X ω) (fun k => d k (X ω)) D S (r ω) δ ρ ε} ≤ ε := by
  obtain ⟨D, S, κ, ρ, hκ, hρ, hB, -, H⟩ := settle_dual h hne hc hw hδ hε one_pos le_rfl
  exact ⟨D, S, κ, ρ, hκ, hρ, hB, H⟩

/-- Fits of losses near D, and gaps that settle at D - S, read off at any numbers g k near k w. -/
theorem settle_family {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {c : ℝ} (hc : 0 < c) {ι : Type} [Finite ι] {w : ι → ℕ → ℝ}
    (hw : ∀ i, Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w i n) atTop (𝓝 c)) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) : ∃ (G : ℝ → ℝ) (κ ρ : ℝ), 0 < κ ∧ 0 < ρ ∧ ∀ i, ∀ᶠ n in atTop, ∀ (τ : ℝ)
      (d : ∀ k : Numbers (w i n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w i n) τ d → 0 ≤ τ →
      n*w i n*τ ≤ κ → ∀ g : Numbers (w i n) → ℝ, (∀ k, |g k - k*w i n| ≤ ρ) →
        (sampleLaw f n).real (unsettled f d (fun k => G (g k)) δ ε) ≤ ε := by
  obtain ⟨D, S, κ, ρ, hκ, hρ, -, H⟩ := settle_near h hne hc hw hδ (show 0 < ε/4 by positivity)
  refine ⟨fun z => D z - S z, κ, ρ, hκ, hρ, fun i => ?_⟩
  filter_upwards [H i, width_window hc one_pos (hw i)] with n hn hn' τ d hd hτ0 hτ g hg
  obtain ⟨Ω, mΩ, μ, hμ, X, r, hX, hbad⟩ := hn τ d hd hτ0 hτ
  have hmeas := unsettled_meas h.h1 hn'.2.1 hd (fun k => D (g k) - S (g k)) δ ε
  have hpre : (sampleLaw f n).real (unsettled f d (fun k => D (g k) - S (g k)) δ ε) =
      μ.real (X ⁻¹' unsettled f d (fun k => D (g k) - S (g k)) δ ε) := by
    change (iidLaw (densLaw f) n).real _ = _
    unfold Measure.real
    rw [hX.measure_preimage hmeas.nullMeasurableSet]
  rw [hpre]
  refine (measureReal_mono ?_).trans (hbad.trans (by linarith))
  intro ω hω hN
  obtain ⟨k, l, hk, hl, hlt⟩ := hω
  obtain ⟨a1, a2⟩ := hN k hk _ (hg k)
  obtain ⟨b1, b2⟩ := hN l hl _ (hg l)
  refine absurd hlt (not_lt.mpr ?_)
  unfold gapOf
  rw [abs_le] at a1 a2 b1 b2 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2]

/-- **The gaps settle.** -/
theorem settle {f : ℝ → ℝ} (h : FactorFour.Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1)
    {c : ℝ} (hc : 0 < c) {w : ℕ → ℝ}
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) : ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ n in atTop, ∀ (τ : ℝ)
      (d : ∀ k : Numbers (w n), (Fin n → ℝ) → Fin (k + 1) → ℝ), Fits (w n) τ d → 0 ≤ τ →
      n*w n*τ ≤ κ → Settled f d δ ε := by
  obtain ⟨G, κ, ρ, hκ, hρ, H⟩ := settle_family h hne hc (ι := Unit) (fun _ => hw) hδ hε
  refine ⟨κ, hκ, (H ()).mono fun n hn τ d hd hτ0 hτ => ⟨_, hn τ d hd hτ0 hτ (fun k => k*w n) fun k => ?_⟩⟩
  rw [sub_self, abs_zero]; exact hρ.le

end OracleCount.CountCurve
