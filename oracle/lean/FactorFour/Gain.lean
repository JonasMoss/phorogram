module
public import FactorFour.Formula
public import Count.Mixture
import Mathlib.Tactic

/-! The training gain of a cut vector is noise minus the excess population loss, up to a
square of the empirical process. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot
variable {k n : ℕ} {w : ℝ} {s t : Fin (k+1) → ℝ} {f : ℝ → ℝ}

/-- The distribution function of f. -/
def F (f : ℝ → ℝ) : ℝ → ℝ := prim (ext f)
/-- The empirical process. -/
def G (f : ℝ → ℝ) (X : Fin n → ℝ) (x : ℝ) := leftCDF X x - F f x
def height (f : ℝ → ℝ) (t : Fin (k+1) → ℝ) (i : Fin k) := mass f t i / width t i
/-- Error of the bin frequency. -/
def dev (f : ℝ → ℝ) (X : Fin n → ℝ) (t : Fin (k+1) → ℝ) (i : Fin k) :=
  G f X (t i.succ) - G f X (t i.castSucc)
/-- What the limit theorem needs to know about a way of fitting: the density f, the best cuts s,
the population loss D of a cut vector, and the coefficient of the empirical process at each cut. -/
structure Problem (k : ℕ) where
  f : ℝ → ℝ
  s : Fin (k+1) → ℝ
  D : (Fin (k+1) → ℝ) → ℝ
  coef : Fin (k+1) → ℝ
/-- Excess population loss over the best cuts. -/
def excess (P : Problem k) (t : Fin (k+1) → ℝ) := P.D t - P.D P.s
/-- The leading noise term. -/
def noise (P : Problem k) (X : Fin n → ℝ) (t : Fin (k+1) → ℝ) :=
  ∑ j, P.coef j * (G P.f X (t j) - G P.f X (P.s j))
/-- The excess loss dominates the squared distance from the best cuts. -/
def Coercive (P : Problem k) (w c : ℝ) : Prop :=
  0 < c ∧ ∀ t ∈ Cuts k w, c * ‖t - P.s‖^2 ≤ excess P t
def risk (f : ℝ → ℝ) (s : Fin (k+1) → ℝ) (X : Fin n → ℝ) (t : Fin (k+1) → ℝ) :=
  loss f (fitted X t) - loss f (average f s)
def gain (f : ℝ → ℝ) (s : Fin (k+1) → ℝ) (X : Fin n → ℝ) (t : Fin (k+1) → ℝ) :=
  score X (average f s) - score X (fitted X t)

/-- The jump of the heights c at each cut, with zero outside [0,1]. -/
def jump (c : Fin k → ℝ) (j : Fin (k+1)) : ℝ :=
  (Fin.cons 0 c : Fin (k+1) → ℝ) j - (Fin.snoc c 0 : Fin (k+1) → ℝ) j

/-- Least squares: twice the jump of the best histogram at each cut. -/
def squares (f : ℝ → ℝ) (s : Fin (k+1) → ℝ) : Problem k where
  f := f
  s := s
  D t := loss f (average f t)
  coef j := 2 * jump (height f s) j

theorem mass_eq (hf : Density f) (hw : 0 ≤ w) (ht : t ∈ Cuts k w) (i : Fin k) :
    mass f t i = F f (t i.succ) - F f (t i.castSucc) := by
  rw [F,prim_sub hf.h1.dens.cont]
  refine intervalIntegral.integral_congr fun x hx => (ext_eq ?_).symm
  rw [uIcc_of_le (mono hw ht (Fin.castSucc_le_succ i))] at hx
  exact ⟨(mem01 hw ht _).1.trans hx.1,hx.2.trans (mem01 hw ht _).2⟩

theorem freq_eq (hf : Density f) (hw : 0 ≤ w) (ht : t ∈ Cuts k w) (X : Fin n → ℝ) (i : Fin k) :
    freq X t i = mass f t i + dev f X t i := by
  rw [freq,sampleMass_eq X (mono hw ht (Fin.castSucc_le_succ i)),mass_eq hf hw ht,dev,G,G]
  ring

theorem average_loss (hf : Density f) (hw : 0 < w) (ht : t ∈ Cuts k w) :
    loss f (average f t) = (∫ x in (0:ℝ)..1, f x^2) - ∑ i, mass f t i^2 / width t i := by
  rw [average,loss_step hf,test_step hw.le ht hf,add_comm,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have := width_pos hw ht i
  change (mass f t i / width t i)^2 * width t i - 2 * (mass f t i / width t i * mass f t i) = _
  field_simp
  ring

theorem fitted_loss (hf : Density f) (hw : 0 < w) (ht : t ∈ Cuts k w) (X : Fin n → ℝ) :
    loss f (fitted X t) = loss f (average f t) + ∑ i, dev f X t i^2 / width t i := by
  rw [average_loss hf hw ht,fitted,loss_step hf,test_step hw.le ht hf,add_comm,sub_add,
    ← Finset.sum_sub_distrib,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have := width_pos hw ht i
  change (freq X t i / width t i)^2 * width t i - 2 * (freq X t i / width t i * mass f t i) = _
  rw [freq_eq hf hw.le ht]
  field_simp
  ring

theorem gain_eq (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) (ht : t ∈ Cuts k w)
    (X : Fin n → ℝ) :
    gain f s X t = 2 * ∑ i, height f s i * (dev f X t i - dev f X s i) - excess (squares f s) t +
      2 * ∑ i, (height f t i - height f s i) * dev f X t i + ∑ i, dev f X t i^2 / width t i := by
  simp only [excess,squares]
  rw [average_loss hf hw ht,average_loss hf hw hs,gain,average,score_step hw.le hs,fitted,
    score_step hw.le ht,sub_sub_sub_cancel_left,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := width_pos hw ht i
  have h2 := width_pos hw hs i
  change (mass f s i / width s i)^2 * width s i - 2 * (mass f s i / width s i * freq X s i) -
    ((freq X t i / width t i)^2 * width t i - 2 * (freq X t i / width t i * freq X t i)) = _
  rw [freq_eq hf hw.le ht,freq_eq hf hw.le hs,height,height]
  field_simp
  ring

/-- Summation by parts. -/
theorem sum_jump (c : Fin k → ℝ) (x : Fin (k+1) → ℝ) :
    ∑ i, c i * (x i.succ - x i.castSucc) = ∑ j, jump c j * x j := by
  simp only [jump,sub_mul,mul_sub,Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ (fun j => (Fin.cons 0 c : Fin (k+1) → ℝ) j * x j),
    Fin.sum_univ_castSucc (fun j => (Fin.snoc c 0 : Fin (k+1) → ℝ) j * x j)]
  simp

theorem noise_eq (X : Fin n → ℝ) :
    2 * ∑ i, height f s i * (dev f X t i - dev f X s i) = noise (squares f s) X t := by
  have h := sum_jump (height f s) fun j => G f X (t j) - G f X (s j)
  simp only [noise,squares,mul_assoc]
  rw [← Finset.mul_sum,← h]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by unfold dev; ring

theorem F_mem (hf : Density f) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : F f x ∈ Icc (0:ℝ) 1 := by
  have h (a b : ℝ) (hab : a ≤ b) : F f a ≤ F f b := by
    have := prim_sub hf.h1.dens.cont a b
    have h2 : 0 ≤ ∫ t in a..b, ext f t :=
      intervalIntegral.integral_nonneg hab fun u _ => hf.h1.dens.nonneg u
    unfold F; linarith
  have h0 : F f 0 = 0 := prim_zero
  have h1 : F f 1 = 1 := hf.h1.dens.prim_one
  exact ⟨h0.symm.trans_le (h _ _ hx.1),(h _ _ hx.2).trans_eq h1⟩

theorem F_lip (hf : Density f) : ∃ M : ℝ, 0 < M ∧ ∀ x y, |F f x - F f y| ≤ M * |x - y| := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.smooth.continuousOn
  refine ⟨|M|+1,by positivity,fun x y => ?_⟩
  rw [F,prim_sub hf.h1.dens.cont]
  refine intervalIntegral.norm_integral_le_of_norm_le_const (f := ext f) (a := y) (b := x)
    fun z _ => ?_
  exact ((hM _ (clip_mem z)).trans (le_abs_self M)).trans (by linarith)

theorem dist_le (t s : Fin (k+1) → ℝ) (j : Fin (k+1)) : |t j - s j| ≤ ‖t - s‖ := norm_le_pi_norm (t-s) j

theorem height_lip (hf : Density f) (hw : 0 < w) : ∃ L : ℝ, 0 < L ∧
    ∀ s ∈ Cuts k w, ∀ t ∈ Cuts k w, ∀ i, |height f t i - height f s i| ≤ L * ‖t - s‖ := by
  obtain ⟨M,hM,hl⟩ := F_lip hf
  refine ⟨(2*M+2)/w^2,by positivity,fun s hs t ht i => ?_⟩
  have h1 := width_pos hw ht i
  have h2 := width_pos hw hs i
  have hr := norm_nonneg (t-s)
  have hd : |width t i - width s i| ≤ 2*‖t-s‖ := by
    have a := abs_le.mp (dist_le t s i.succ)
    have b := abs_le.mp (dist_le t s i.castSucc)
    unfold width
    rw [abs_le]; constructor <;> linarith [a.1,a.2,b.1,b.2]
  have hp : |mass f t i - mass f s i| ≤ 2*M*‖t-s‖ := by
    rw [mass_eq hf hw.le ht,mass_eq hf hw.le hs]
    have a := abs_le.mp ((hl _ _).trans (mul_le_mul_of_nonneg_left (dist_le t s i.succ) hM.le))
    have b := abs_le.mp ((hl _ _).trans (mul_le_mul_of_nonneg_left (dist_le t s i.castSucc) hM.le))
    rw [abs_le]; constructor <;> linarith [a.1,a.2,b.1,b.2]
  have hw1 : width s i ≤ 1 := by
    unfold width; linarith [(mem01 hw.le hs i.succ).2,(mem01 hw.le hs i.castSucc).1]
  have hm : |mass f s i| ≤ 1 := by
    have a := F_mem hf (mem01 hw.le hs i.succ)
    have b := F_mem hf (mem01 hw.le hs i.castSucc)
    rw [mass_eq hf hw.le hs,abs_le]; constructor <;> linarith [a.1,a.2,b.1,b.2]
  have he : height f t i - height f s i =
      ((mass f t i - mass f s i) * width s i - mass f s i * (width t i - width s i)) /
        (width t i * width s i) := by unfold height; field_simp; ring
  rw [he,abs_div,abs_of_pos (mul_pos h1 h2),div_mul_eq_mul_div]
  apply div_le_div₀ (by positivity) _ (by positivity)
    (by rw [sq]; exact mul_le_mul (ht.2.2 i) (hs.2.2 i) hw.le h1.le)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos h2]
  have a : |mass f t i - mass f s i| * width s i ≤ 2*M*‖t-s‖*1 :=
    mul_le_mul hp hw1 h2.le (by positivity)
  have b : |mass f s i| * |width t i - width s i| ≤ 1*(2*‖t-s‖) :=
    mul_le_mul hm hd (abs_nonneg _) zero_le_one
  linarith

theorem profit_bounds (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) {c : ℝ}
    (hc : Coercive (squares f s) w c) {e : ℝ} (he : 0 < e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (X : Fin n → ℝ) (δ q : ℝ), |q| ≤ 1/2 →
      (∀ x ∈ Icc (0:ℝ) 1, |G f X x| ≤ δ) → ∀ t ∈ Cuts k w,
      |gain f s X t - q * risk f s X t - (noise (squares f s) X t - (1+q) * excess (squares f s) t)| ≤
        e * excess (squares f s) t + K * δ^2 := by
  obtain ⟨L,hL,hl⟩ := height_lip (k := k) hf hw
  let K₁ := 4*(k:ℝ)*L
  refine ⟨K₁^2/(4*(e*c)) + 2*(k*(4/w)),by have := hc.1; positivity,fun n X δ q hq hG t ht => ?_⟩
  have hr := norm_nonneg (t-s)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hG 0 (by simp))
  have hd (i : Fin k) : |dev f X t i| ≤ 2*δ := by
    have a := abs_le.mp (hG _ (mem01 hw.le ht i.succ))
    have b := abs_le.mp (hG _ (mem01 hw.le ht i.castSucc))
    unfold dev; rw [abs_le]; constructor <;> linarith [a.1,a.2,b.1,b.2]
  have h1 : |2 * ∑ i, (height f t i - height f s i) * dev f X t i| ≤ K₁*‖t-s‖*δ := by
    rw [abs_mul,abs_two]
    have := (Finset.abs_sum_le_sum_abs (fun i => (height f t i - height f s i) * dev f X t i)
      Finset.univ).trans (Finset.sum_le_card_nsmul _ _ (L*‖t-s‖*(2*δ)) fun i _ => by
        rw [abs_mul]; exact mul_le_mul (hl s hs t ht i) (hd i) (abs_nonneg _) (by positivity))
    rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at this
    unfold K₁; linarith
  have h2 : K₁*‖t-s‖*δ ≤ e*(c*‖t-s‖^2) + K₁^2/(4*(e*c))*δ^2 := by
    have hp : 0 < e*c := mul_pos he hc.1
    have h : e*(c*‖t-s‖^2) + K₁^2/(4*(e*c))*δ^2 - K₁*‖t-s‖*δ =
        (2*(e*c)*‖t-s‖-K₁*δ)^2/(4*(e*c)) := by have := hc.1.ne'; field_simp; ring
    have : 0 ≤ (2*(e*c)*‖t-s‖-K₁*δ)^2/(4*(e*c)) := by positivity
    linarith
  have h3 : e*(c*‖t-s‖^2) ≤ _ := mul_le_mul_of_nonneg_left (hc.2 t ht) he.le
  have h4 : 0 ≤ ∑ i, dev f X t i^2 / width t i := Finset.sum_nonneg fun i _ =>
    div_nonneg (sq_nonneg _) (width_pos hw ht i).le
  have h5 : ∑ i, dev f X t i^2 / width t i ≤ k*(4/w)*δ^2 := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun i => dev f X t i^2 / width t i) (4*δ^2/w)
      fun i _ => div_le_div₀ (by positivity) (by
        have := pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
        rw [sq_abs] at this; linarith) hw (ht.2.2 i)
    rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at this
    convert this using 1; ring
  have hq' := abs_le.mp hq
  have he : gain f s X t - q * risk f s X t - (noise (squares f s) X t - (1+q) * excess (squares f s) t) =
      2 * ∑ i, (height f t i - height f s i) * dev f X t i +
        (1-q) * ∑ i, dev f X t i^2 / width t i := by
    rw [gain_eq hf hw hs ht,noise_eq,risk,fitted_loss hf hw ht]; simp only [excess,squares]; ring
  have h6 : (1-q) * ∑ i, dev f X t i^2 / width t i ≤ 2*(k*(4/w)*δ^2) :=
    mul_le_mul (by linarith) h5 h4 (by norm_num)
  have h7 : 0 ≤ (1-q) * ∑ i, dev f X t i^2 / width t i := mul_nonneg (by linarith) h4
  have h1' := abs_le.mp h1
  rw [he,abs_le]
  constructor <;> nlinarith [h1'.1,h1'.2]

end OracleCount.FactorFour
