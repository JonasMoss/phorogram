module
public import Penalised.FastBias
public import SharpRisk.Squares
import Mathlib.Tactic

/-! Local slope and curvature certificates for population histogram bias. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.Bias
open MeasureTheory Set

variable {f φ ψ m : ℝ → ℝ} {e : Cell} {k s V C α : ℝ} {Z : Finset ℝ}

def avg (f : ℝ → ℝ) (e : Cell) := (prim f e.2 - prim f e.1)/(e.2-e.1)
def gap (f φ : ℝ → ℝ) (e : Cell) :=
  (∫ x in e.1..e.2, φ (f x)) - (e.2-e.1)*φ (avg f e)
def residual (φ ψ : ℝ → ℝ) (y c : ℝ) := φ y - φ c - ψ c*(y-c)

theorem avg_attained (hf : Continuous f) (he : Inside e) :
    ∃ x ∈ Ioo e.1 e.2, f x = avg f e :=
  exists_hasDerivAt_eq_slope (prim f) f he.2.1
    (prim_cont hf).continuousOn fun x _ => prim_deriv hf x

theorem decomposition (hf : Continuous f) (hp : Continuous (φ ∘ f)) (he : Inside e)
    (ψ : ℝ → ℝ) (c : ℝ) :
    (∫ x in e.1..e.2, residual φ ψ (f x) c) =
      gap f φ e + (e.2-e.1)*residual φ ψ (avg f e) c := by
  have hi : IntervalIntegrable (fun x => φ (f x)) volume e.1 e.2 :=
    hp.intervalIntegrable _ _
  have hj := (hf.intervalIntegrable (μ := volume) e.1 e.2).sub
    (intervalIntegrable_const (c := c))
  unfold residual gap
  rw [intervalIntegral.integral_sub (hi.sub intervalIntegrable_const) (hj.const_mul _),
    intervalIntegral.integral_sub hi intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (hf.intervalIntegrable _ _) intervalIntegrable_const,intervalIntegral.integral_const,
    intervalIntegral.integral_const, smul_eq_mul,← prim_sub hf]
  have ha : (e.2-e.1)*avg f e = prim f e.2 - prim f e.1 :=
    mul_div_cancel₀ _ (sub_pos.mpr he.2.1).ne'
  linear_combination ψ c * ha

theorem centered (hf : Continuous f) (hp : Continuous (φ ∘ f)) (he : Inside e)
    (ψ : ℝ → ℝ) :
    (∫ x in e.1..e.2, residual φ ψ (f x) (avg f e)) = gap f φ e := by
  rw [decomposition hf hp he]
  simp [residual]

private theorem cont_res (hf : Continuous f) (hp : Continuous (φ ∘ f)) (ψ : ℝ → ℝ) (c : ℝ) :
    Continuous fun x => residual φ ψ (f x) c :=
  (hp.sub continuous_const).sub (continuous_const.mul (hf.sub continuous_const))

theorem square_floor (hf : Continuous f) (he : Inside e)
    (hs : ∀ x ∈ Icc e.1 e.2, ∀ y ∈ Icc e.1 e.2,
      s^2*(x-y)^2 ≤ (f x-f y)^2) :
    s^2*(e.2-e.1)^3/12 ≤ SharpRisk.bias f e.1 e.2 := by
  obtain ⟨y,hy,ha⟩ := avg_attained hf he
  change _ ≤ ∫ x in e.1..e.2, (f x-avg f e)^2
  rw [← ha]
  have hi : Continuous fun x : ℝ => s^2*(x-y)^2 := by fun_prop
  have hj : Continuous fun x => (f x-f y)^2 := by fun_prop
  refine le_trans ?_ (intervalIntegral.integral_mono_on he.2.1.le
    (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _)
    fun x hx => hs x hx y (Ioo_subset_Icc_self hy))
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun z => z^2),integral_pow]
  push_cast
  linarith only [mul_nonneg (sq_nonneg s) (mul_nonneg (sub_nonneg.mpr he.2.1.le)
    (sq_nonneg (y-(e.1+e.2)/2)))]

theorem gap_floor (hf : Continuous f) (hp : Continuous (φ ∘ f)) (he : Inside e)
    (hk : 0 ≤ k) (hc : ∀ x ∈ Icc e.1 e.2,
      k*(f x-avg f e)^2 ≤ residual φ ψ (f x) (avg f e))
    (hs : ∀ x ∈ Icc e.1 e.2, ∀ y ∈ Icc e.1 e.2,
      s^2*(x-y)^2 ≤ (f x-f y)^2) :
    k*(s^2*(e.2-e.1)^3/12) ≤ gap f φ e := by
  refine (mul_le_mul_of_nonneg_left (square_floor hf he hs) hk).trans ?_
  rw [← centered hf hp he ψ,SharpRisk.bias,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on he.2.1.le
    ((continuous_const.mul ((hf.sub continuous_const).pow 2)).intervalIntegrable _ _)
    ((cont_res hf hp ψ _).intervalIntegrable _ _) hc

def Supports (f φ ψ : ℝ → ℝ) :=
  ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, 0 ≤ residual φ ψ (f x) (f y)

private theorem unit_mem (he : Inside e) {x : ℝ} (hx : x ∈ Icc e.1 e.2) :
    x ∈ Icc (0:ℝ) 1 := ⟨he.1.trans hx.1,hx.2.trans he.2.2⟩

theorem gap_split (hf : Continuous f) (hp : Continuous (φ ∘ f)) (h : Supports f φ ψ)
    (l x r : ℝ) (he : Inside (l,r)) (hl : l < x) (hr : x < r) :
    gap f φ (l,x) + gap f φ (x,r) ≤ gap f φ (l,r) := by
  let c := avg f (l,r)
  have best (a b : ℝ) (hab : Inside (a,b)) :
      gap f φ (a,b) ≤ ∫ t in a..b, residual φ ψ (f t) c := by
    have hnn : 0 ≤ residual φ ψ (avg f (a,b)) c := by
      obtain ⟨u,hu,hu'⟩ := avg_attained hf hab
      obtain ⟨v,hv,hv'⟩ := avg_attained hf he
      unfold c
      rw [← hu',← hv']
      exact h _ (unit_mem hab (Ioo_subset_Icc_self hu)) _ (unit_mem he (Ioo_subset_Icc_self hv))
    exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab.2.1.le) hnn)).trans_eq
      (decomposition hf hp hab ψ c).symm
  have hi := cont_res hf hp ψ c
  refine (add_le_add (best l x ⟨he.1,hl,hr.le.trans he.2.2⟩)
    (best x r ⟨he.1.trans hl.le,hr,he.2.2⟩)).trans_eq ?_
  rw [intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable _ _)
    (hi.intervalIntegrable _ _)]
  exact centered hf hp he ψ

theorem certificate (hf : Continuous f) (hp : Continuous (φ ∘ f)) (h : Supports f φ ψ)
    (hw : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x ^ α ∧ f x ^ α ≤ V)
    (hm : IntervalIntegrable m volume 0 1)
    (hm' : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ m x ∧ m x ≤ C)
    (hl : ∀ e : Cell, Inside e → (∀ z ∈ Z, e.2 ≤ z ∨ z ≤ e.1) →
      ∃ k s q : ℝ, 0 ≤ k ∧
        (∀ x ∈ Icc e.1 e.2, k*(f x-avg f e)^2 ≤ residual φ ψ (f x) (avg f e)) ∧
        (∀ x ∈ Icc e.1 e.2, ∀ y ∈ Icc e.1 e.2, s^2*(x-y)^2 ≤ (f x-f y)^2) ∧
        (∀ x ∈ Ioo e.1 e.2, m x ≤ q) ∧ q^3 ≤ (powerWeight f α e)^2*k*s^2) :
    Certificate Z (gap f φ) (powerWeight f α) m V C := by
  refine ⟨?_,?_,gap_split hf hp h,hm,?_⟩
  · intro e he
    obtain ⟨x,hx,hx'⟩ := avg_attained hf he
    change 0 < avg f e ^ α ∧ avg f e ^ α ≤ V
    rw [← hx']
    exact hw _ (unit_mem he (Ioo_subset_Icc_self hx))
  · intro e he
    rw [← centered hf hp he ψ]
    obtain ⟨y,hy,hy'⟩ := avg_attained hf he
    rw [← hy']
    exact intervalIntegral.integral_nonneg he.2.1.le fun x hx =>
      h _ (unit_mem he hx) _ (unit_mem he (Ioo_subset_Icc_self hy))
  intro e he hz
  obtain ⟨k,s,q,hk,hc,hs,hq,hb⟩ := hl e he hz
  have hi := hm.mono_set (show uIcc e.1 e.2 ⊆ uIcc (0:ℝ) 1 by
    rw [uIcc_of_le he.2.1.le,uIcc_of_le zero_le_one]
    exact fun _ hx => unit_mem he hx)
  have hn : 0 ≤ ∫ x in e.1..e.2, m x :=
    intervalIntegral.integral_nonneg he.2.1.le fun x hx => (hm' _ (unit_mem he hx)).1
  have cap (b : ℝ) (hb' : ∀ x ∈ Ioo e.1 e.2, m x ≤ b) :
      (∫ x in e.1..e.2, m x) ≤ b*(e.2-e.1) := by
    simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_comm b] using
      intervalIntegral.integral_mono_on_of_le_Ioo he.2.1.le hi intervalIntegrable_const hb'
  refine ⟨hn,cap C (fun x hx => (hm' _ (unit_mem he (Ioo_subset_Icc_self hx))).2),?_⟩
  refine (pow_le_pow_left₀ hn (cap q hq) 3).trans ?_
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_right hb (pow_nonneg (sub_nonneg.mpr he.2.1.le) 3),
    mul_le_mul_of_nonneg_left (gap_floor hf hp he hk hc hs) (sq_nonneg (powerWeight f α e))]

theorem square_gap (hf : Continuous f) (he : Inside e) :
    gap f (fun y => y^2-y) e = SharpRisk.bias f e.1 e.2 := by
  have hp : Continuous ((fun y => y^2-y) ∘ f) := (hf.pow 2).sub hf
  rw [← centered hf hp he (fun y => 2*y-1)]
  have eq (y c : ℝ) : residual (fun z => z^2-z) (fun z => 2*z-1) y c = (y-c)^2 := by
    unfold residual
    ring
  simp_rw [eq]
  rfl

theorem secants (hf : Continuous f)
    (hs : ∀ x ∈ Ioo e.1 e.2, ∃ a : ℝ, HasDerivAt f a x ∧ s^2 ≤ a^2)
    (x) (hx : x ∈ Icc e.1 e.2) (y) (hy : y ∈ Icc e.1 e.2) :
    s^2*(x-y)^2 ≤ (f x-f y)^2 := by
  have aux (l r : ℝ) (hl : e.1 ≤ l) (hr : r ≤ e.2) (hlt : l < r) :
      s^2*(r-l)^2 ≤ (f r-f l)^2 := by
    have hd (z) (hz : z ∈ Ioo l r) : ∃ a : ℝ, HasDerivAt f a z ∧ s^2 ≤ a^2 :=
      hs z ⟨hl.trans_lt hz.1,hz.2.trans_le hr⟩
    obtain ⟨z,hz,ha⟩ := exists_hasDerivAt_eq_slope f (deriv f) hlt hf.continuousOn
      fun z hz => (hd z hz).choose_spec.1.differentiableAt.hasDerivAt
    have h := (hd z hz).choose_spec.2
    rw [← (hd z hz).choose_spec.1.deriv,ha] at h
    have hp := sub_pos.mpr hlt
    field_simp at h
    exact h
  rcases lt_trichotomy x y with h|h|h
  · rw [sub_sq_comm x y,sub_sq_comm (f x) (f y)]
    exact aux _ _ hx.1 hy.2 h
  · simp [h]
  exact aux _ _ hy.1 hx.2 h

theorem square_certificate (hf : Continuous f)
    (hw : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x ∧ f x ≤ V)
    (hm : IntervalIntegrable m volume 0 1)
    (hm' : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ m x ∧ m x ≤ C)
    (hl : ∀ e : Cell, Inside e → (∀ z ∈ Z, e.2 ≤ z ∨ z ≤ e.1) →
      ∃ s q : ℝ, (∀ x ∈ Ioo e.1 e.2, ∃ a : ℝ, HasDerivAt f a x ∧ s^2 ≤ a^2) ∧
        (∀ x ∈ Ioo e.1 e.2, m x ≤ q) ∧ q^3 ≤ (avg f e)^2*s^2) :
    Certificate Z (fun e => SharpRisk.bias f e.1 e.2) (powerWeight f 1) m V C := by
  have eq (y c : ℝ) : residual (fun z => z^2-z) (fun z => 2*z-1) y c = (y-c)^2 := by
    unfold residual
    ring
  have h : Supports f (fun z => z^2-z) (fun z => 2*z-1) := by
    intro x _ y _
    rw [eq]
    exact sq_nonneg _
  have hc : Certificate Z (gap f (fun z => z^2-z)) (powerWeight f 1) m V C := by
    have hp : Continuous ((fun y => y^2-y) ∘ f) := (hf.pow 2).sub hf
    apply certificate (α := 1) hf hp h (by simpa using hw) hm hm'
    intro e he hz
    obtain ⟨s,q,hs,hq,hb⟩ := hl e he hz
    refine ⟨1,s,q,zero_le_one,fun x _ => by rw [eq,one_mul],secants hf hs,hq,?_⟩
    simpa [powerWeight,avg] using hb
  refine ⟨hc.weights,?_,?_,hm,?_⟩
  · exact fun _ he => SharpRisk.bias_nonneg he.2.1.le
  · intro l x r he hl hr
    have ha := hc.split l x r he hl hr
    rw [square_gap hf he,square_gap hf (e := (l,x)) ⟨he.1,hl,hr.le.trans he.2.2⟩,
      square_gap hf (e := (x,r)) ⟨he.1.trans hl.le,hr,he.2.2⟩] at ha
    exact ha
  intro e he hz
  rw [← square_gap hf he]
  exact hc.mass _ he hz

end OracleCount.Penalised.Extreme.Fast.Bias
