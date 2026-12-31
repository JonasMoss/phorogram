module
public import WidthLog.Cells
import Mathlib.Tactic

/-! Two bounds that hold for all tilings of a long interval: the noise above a price, and the
cross term of a small slope. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.WidthLog
open Penalised Penalised.Local HistogramAIC.Linear

variable {W : Path} {θ p a b O : ℝ}

theorem cross_le (hθ : 0 ≤ θ) (hab : a ≤ b) (hO : ∀ t ∈ Icc a b, |W t-W a| ≤ O) :
    |cross W θ (a,b)| ≤ θ*((b-a)*(3/2*O)) := by
  have e : (b-a)*(W a+W b)/2-∫ x in a..b, W x = ∫ x in a..b, ((W a+W b)/2-W x) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (W.continuous.intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul]; ring
  unfold cross
  rw [abs_mul,abs_of_nonneg hθ]
  simp only
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ hθ
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 3/2*O)
    (f := fun x => (W a+W b)/2-W x) fun x hx => by
      rw [uIoc_of_le hab] at hx
      have h1 := abs_le.mp (hO x ⟨hx.1.le,hx.2⟩)
      have h2 := abs_le.mp (hO b ⟨hab,le_rfl⟩)
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hab),Real.norm_eq_abs] at h
  linarith

theorem noise_le (hab : a < b) (hO : ∀ t ∈ Icc a b, |W t-W a| ≤ O) :
    noise W (a,b) ≤ O^2/(b-a) := by
  have h := hO b ⟨hab.le,le_rfl⟩
  have h0 := (abs_nonneg _).trans h
  unfold noise
  refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hab.le)
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem total_neg (F : Bin → ℝ) (l : List Bin) : total (fun e => -F e) l = -total F l := by
  unfold total; induction l with
  | nil => simp
  | cons e l ih => simp only [List.map_cons,List.sum_cons] at ih ⊢; rw [ih]; ring

theorem half_sum (n : ℕ) : ∑ k ∈ Finset.range n, (1/2:ℝ)^k ≤ 2 := by
  have h : ∑ k ∈ Finset.range n, (1/2:ℝ)^k = 2-2*(1/2)^n := by
    rw [geom_sum_eq (by norm_num)]; ring
  have : (0:ℝ) ≤ (1/2)^n := by positivity
  linarith

/-- At a price p the best total score of noise is exponentially small per unit of length. -/
theorem tilted_low : ∃ d K : ℝ, 0 < d ∧ 0 < K ∧ ∀ θ p : ℝ, 0 ≤ θ → ∀ n : ℕ,
    -(K*Real.exp (-d*p)*n) ≤ mean θ p (-1/2) n := by
  obtain ⟨a₀,K₀,ha,hK,hex⟩ := excess_small
  refine ⟨a₀/888,4*888*K₀,by positivity,by positivity,fun θ p hθ n => ?_⟩
  obtain ⟨Y,hY,hm,henv⟩ := envelope n (Φ := fun _ x => 888*max (x^2-p/888) 0)
    (fun _ _ => by positivity) (fun _ => (excess_int _).const_mul _)
  have hl (W : Path) : -Y W ≤ value θ p (-1/2) n W := by
    obtain ⟨l,hl,he⟩ := attained θ p (-1/2) n W
    have h := henv W (fun e => -cost W θ p (-1/2) e) l ?_ hl
    · rw [total_neg,← he] at h; linarith
    intro a b x k h0 hx h1 h2 hO
    have h3 : (0:ℝ) < 2^k := by positivity
    have hL : 0 < b-a := by linarith
    set O := 4*√((2:ℝ)^k)*x
    have g1 := cross_le hθ (by linarith) hO
    have g2 := noise_le (by linarith) hO
    have g3 : O^2/(b-a) ≤ 16*x^2 := by
      rw [div_le_iff₀ hL]
      have : O^2 = 16*x^2*2^k := by unfold O; rw [mul_pow,mul_pow,Real.sq_sqrt h3.le]; ring
      rw [this]; gcongr
    have g4 : 3*θ*(b-a)*O ≤ θ^2*(b-a)^3/24+54*(O^2/(b-a)) := by
      have : θ^2*(b-a)^3/24+54*(O^2/(b-a))-3*θ*(b-a)*O = (θ*(b-a)^2-36*O)^2/(24*(b-a)) := by
        field_simp; ring
      have : 0 ≤ (θ*(b-a)^2-36*O)^2/(24*(b-a)) := by positivity
      linarith
    have g5 := (abs_le.mp g1).1
    have g6 := le_max_left (x^2-p/888) 0
    change -cost W θ p (-1/2) (a,b) ≤ 888*max (x^2-p/888) 0
    unfold cost bias
    simp only
    linarith
  have h := integral_mono hY.neg (value_int_signed θ p (by norm_num) n) hl
  simp only [Pi.neg_apply] at h
  rw [integral_neg] at h
  simp_rw [integral_const_mul,← Finset.sum_mul] at hm
  have h1 := hex (p/888)
  have h2 : 0 ≤ ∫ W, max (osc W^2-p/888) 0 ∂wiener := integral_nonneg fun _ => le_max_right _ _
  have h3 : 2*(n:ℝ)*((∑ k ∈ Finset.range (n+1), (1/2:ℝ)^k)*
      (888*∫ W, max (osc W^2-p/888) 0 ∂wiener)) ≤
      2*n*(2*(888*(K₀*Real.exp (-a₀*(p/888))))) := by
    gcongr; exact half_sum _
  have e : -a₀*(p/888) = -(a₀/888)*p := by ring
  rw [e] at h3
  unfold mean
  linarith

/-- A dyadic sum with a Gaussian cut-off. -/
theorem cutoff_sum {β σ : ℝ} (hβ : 0 ≤ β) (hσ : 0 < σ) (n : ℕ) :
    ∑ k ∈ Finset.range n, max (β*√(2^k)-σ*2^k) 0 ≤ 3*(β^2/σ) := by
  let h := fun k : ℕ => min (√(2^k)*β) (β^2/σ)
  have hr : 0 ≤ β^2/σ := by positivity
  have h14 : (7/5:ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have step (k : ℕ) : max (β*√(2^k)-σ*2^k) 0 ≤ 3*(h (k+1)-h k) := by
    set s := √((2:ℝ)^k)
    have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs2 : (2:ℝ)^k = s^2 := (Real.sq_sqrt (by positivity)).symm
    have e : √((2:ℝ)^(k+1)) = √2*s := by rw [pow_succ,mul_comm,Real.sqrt_mul zero_le_two]
    simp only [h,e]
    change max (β*s-σ*2^k) 0 ≤ 3*(min (√2*s*β) (β^2/σ)-min (s*β) (β^2/σ))
    rw [hs2]
    have hsb : 0 ≤ s*β := by positivity
    have h1 : 7/5*(s*β) ≤ √2*s*β := by nlinarith
    have g2 : 2*(β*s)-σ*s^2 ≤ β^2/σ := by
      rw [le_div_iff₀ hσ]; nlinarith [sq_nonneg (β-σ*s)]
    refine max_le ?_ ?_
    · have g3 : 0 ≤ σ*s^2 := by positivity
      rcases le_total (√2*s*β) (β^2/σ) with g|g
      · rw [min_eq_left g,min_eq_left (by linarith)]
        linarith
      · rw [min_eq_right g]
        rcases le_total (s*β) (β^2/σ) with g'|g'
        · rw [min_eq_left g']; linarith
        · rw [min_eq_right g']; linarith
    · have : min (s*β) (β^2/σ) ≤ min (√2*s*β) (β^2/σ) := min_le_min_right _ (by linarith)
      linarith
  refine (Finset.sum_le_sum fun k _ => step k).trans ?_
  rw [← Finset.mul_sum,Finset.sum_range_sub]
  have h1 : h n ≤ β^2/σ := min_le_right _ _
  have h2 : 0 ≤ h 0 := le_min (by positivity) hr
  linarith

/-- The cross term of every tiling, against the sum of the squared lengths. -/
theorem cross_env : ∃ K : ℝ, 0 < K ∧ ∀ (θ σ : ℝ), 0 ≤ θ → 0 < σ → ∀ n : ℕ, ∃ Y : Path → ℝ,
    Integrable Y wiener ∧ (∫ W, Y W ∂wiener) ≤ K*(θ/σ)*n ∧ ∀ (W : Path) (l : List Bin),
      Tiles 0 n l → total (fun e => 2*|cross W θ e|-θ*σ*(e.2-e.1)^2) l ≤ Y W := by
  refine ⟨2*3*24^2*V+1,by have := V_nonneg; positivity,fun θ σ hθ hσ n => ?_⟩
  have hi (k : ℕ) : Integrable (fun W => max (24*osc W*√(2^k)-σ*2^k) 0) wiener := by
    have h1 : Integrable osc wiener := by simpa using osc_pow_int 1
    exact (((h1.const_mul 24).mul_const _).sub (integrable_const _)).sup (integrable_const 0)
  obtain ⟨Y,hY,hm,henv⟩ := envelope n (Φ := fun k x => θ*2^k*max (24*x*√(2^k)-σ*2^k) 0)
    (fun _ _ => by positivity) (fun k => (hi k).const_mul _)
  refine ⟨Y,hY,hm.trans ?_,fun W l hl => henv W _ l ?_ hl⟩
  · have e (k : ℕ) : (1/2:ℝ)^k*∫ W, θ*2^k*max (24*osc W*√(2^k)-σ*2^k) 0 ∂wiener =
        θ*∫ W, max (24*osc W*√(2^k)-σ*2^k) 0 ∂wiener := by
      rw [integral_const_mul,one_div,inv_pow]
      generalize (∫ W, max (24*osc W*√(2^k)-σ*2^k) 0 ∂wiener) = I
      field_simp
    simp_rw [e]
    rw [← Finset.mul_sum,← integral_finsetSum _ fun k _ => hi k]
    have h := integral_mono (integrable_finsetSum (Finset.range (n+1)) fun k _ => hi k)
      (sq_integrable.const_mul (3*24^2/σ)) fun W => by
        refine (cutoff_sum (mul_nonneg (by norm_num) (osc_nonneg W)) hσ (n+1)).trans_eq ?_
        ring
    rw [integral_const_mul] at h
    change _ ≤ 3*24^2/σ*V at h
    have h1 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*n*θ)
    have h2 : 0 ≤ θ/σ*n := by positivity
    have e2 : 2*n*θ*(3*24^2/σ*V) = 2*3*24^2*V*(θ/σ)*n := by field_simp
    rw [e2] at h1
    linarith
  · intro a b x k h0 hx h1 h2 hO
    have h3 : (0:ℝ) < 2^k := by positivity
    have g1 := cross_le hθ (by linarith) hO
    rw [pow_succ] at h2
    set s := √((2:ℝ)^k)
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have g2 : θ*((b-a)*(3/2*(4*s*x))) ≤ θ*((2^k*2)*(3/2*(4*s*x))) := by gcongr
    have g3 : θ*σ*(2^k*2^k) ≤ θ*σ*(b-a)^2 := by
      have : (2:ℝ)^k*2^k ≤ (b-a)*(b-a) := mul_self_le_mul_self h3.le h1
      rw [pow_two]; gcongr
    have g4 := mul_le_mul_of_nonneg_left (le_max_left (24*x*s-σ*2^k) 0) (by positivity : 0 ≤ θ*2^k)
    change 2*|cross W θ (a,b)|-θ*σ*(b-a)^2 ≤ θ*2^k*max (24*x*s-σ*2^k) 0
    linarith

end OracleCount.WidthLog
