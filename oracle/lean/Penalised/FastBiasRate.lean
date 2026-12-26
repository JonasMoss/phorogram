module
public import Penalised.FastProfile
import Mathlib.Tactic

/-! Uniform finite and asymptotic versions of the power bias bound. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.Bias
open Real Set MeasureTheory Filter Topology

variable {f g : ℝ → ℝ} {a V C K L d M t : ℝ} {Z : Finset ℝ} {D : Bins}

def budget (M C K : ℝ) := 2*M+C*(K+1)
def remainder (M C K V t : ℝ) := t^2*budget M C K/4 + t^3*V/3

def priceCount (f : ℝ → ℝ) (a L d : ℝ) (D : Bins) :=
  total (longs D (splitAt d L)) (powerWeight f a)/d

def scaledBias (f : ℝ → ℝ) (a d : ℝ) (D : Bins) :=
  d^2 * total D (gap f (phi a))

theorem finite_bound (h : Regular f g a V C) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hV : 0 ≤ V) (hK : 0 ≤ K) (hl : 1 ≤ L) (hd : 0 < d)
    (hm : M = ∫ x in (0:ℝ)..1, profile f g a x) (hm' : 0 < M)
    (hp : Pieces f g a (1-1/L) Z) (hz : (Z.card:ℝ)*L ≤ d)
    (hb : FreePartition D) (hn : (D.card:ℝ) ≤ K*d)
    (ht : 0 < t) (he : budget M C K/L ≤ M/2) (hj : 2*V/L ≤ M/2/t/2)
    (hbias : 12*scaledBias f a d D ≤ t^2*(M/2)) :
    M/2/t/2 ≤ priceCount f a L d D ∧
    M^3/(12*(priceCount f a L d D)^2) - remainder M C K V (4*t)/L ≤ scaledBias f a d D := by
  have hl' : 0 < L := by linarith
  have hr : 0 ≤ 1-1/L := sub_nonneg.mpr ((div_le_iff₀ hl').mpr (by linarith))
  have hc := h.approx ha hr (by linarith [show 0 ≤ 1/L by positivity]) hp
  have hu : 0 ≤ splitAt d L := by unfold splitAt; positivity
  have hz' : (Z.card:ℝ) ≤ d := by nlinarith [Nat.cast_nonneg (α := ℝ) Z.card]
  have hcost : C*splitAt d L*(D.card+(Z.card:ℝ)) ≤ C*(K+1)/L := by
    unfold splitAt
    field_simp
    have hpow : L ≤ L^6 := le_self_pow₀ hl (by decide)
    have h₁ : (D.card+(Z.card:ℝ)) ≤ (K+1)*d := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ C*L by positivity),
      mul_le_mul_of_nonneg_left hpow (show 0 ≤ C*(K+1)*d by positivity),
      mul_le_mul_of_nonneg_left (one_le_pow₀ hl (n := 5)) (show 0 ≤ C*(K+1)*d by positivity),
      mul_le_mul_of_nonneg_left h₁ hC]
  have hmass : M ≤ (∫ x in (0:ℝ)..1, (1-1/L)^2*profile f g a x) + 2*M/L := by
    rw [intervalIntegral.integral_const_mul,← hm]
    field_simp
    nlinarith
  have loss : 2*M/L + C*splitAt d L*(D.card+(Z.card:ℝ)) ≤ budget M C K/L := by
    unfold budget
    rw [add_div]
    exact add_le_add le_rfl hcost
  have count := count_floor hc hb hd hu hC hV ht (M := M/2) (by linarith) (by simpa only [scaledBias,mul_assoc] using hbias)
  have cut : V*Z.card/d ≤ V/L := by
    field_simp
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hz hV
  rw [add_div,mul_assoc 2 V, mul_div_assoc] at count
  have low : M/2/t/2 ≤ priceCount f a L d D := by
    unfold priceCount
    rw [mul_div_assoc] at hj
    linarith only [count,cut,hj]
  refine ⟨low,?_⟩
  let U := priceCount f a L d D
  have hU : 0 < U := lt_of_lt_of_le (by positivity) low
  have rat : M/U ≤ 4*t := by
    rw [div_le_iff₀ hU]
    change M/2/t/2 ≤ U at low
    field_simp at low
    linarith
  have base := lower_error hc hb hd hu hC hV hm'.le hU hmass le_rfl
  refine le_trans (sub_le_sub_left ?_ _) base
  unfold remainder
  rw [add_div]
  have h₁ := mul_le_mul (pow_le_pow_left₀ (by positivity) rat 2) loss
    (by positivity) (sq_nonneg _)
  have h₂ := mul_le_mul (pow_le_pow_left₀ (by positivity) rat 3) cut
    (by positivity) (by positivity)
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

open scoped Classical Asymptotics

/-- An inverse modulus on each smooth component, measured in the three
factors of the cubed profile. Only open intervals matter for the slope. -/
def Modulus (f g : ℝ → ℝ) (a : ℝ) (Z : Finset ℝ) (p : ℕ) :=
  ∀ᶠ L : ℝ in atTop, ∀ e : Cell, Inside e → (∀ z ∈ Z, e.2 ≤ z ∨ z ≤ e.1) →
    e.2-e.1 ≤ 1/L^p →
    (∀ x ∈ Ioo e.1 e.2, HasDerivAt f (g x) x) ∧
    Varies (1-1/L) (Icc e.1 e.2) (fun x => (f x ^ a)^2) ∧
    Varies (1-1/L) (Icc e.1 e.2) (fun x => f x ^ (a-1)) ∧
    Varies (1-1/L) (Ioo e.1 e.2) (fun x => g x ^ 2)

private def grid (T : ℝ) := (Finset.range ⌈T⌉₊).image (fun i : ℕ => (i:ℝ)/T)

private theorem small {T : ℝ} (ht : 0 < T) {e : Cell} (he : Inside e)
    (hz : ∀ z ∈ grid T, e.2 ≤ z ∨ z ≤ e.1) : e.2-e.1 ≤ 1/T := by
  by_contra! h
  let i := ⌊e.1*T⌋₊+1
  have hl : e.1*T < (i:ℝ) := by simpa [i] using Nat.lt_floor_add_one (e.1*T)
  have hr : (i:ℝ) < e.2*T := by
    unfold i
    push_cast
    linarith [Nat.floor_le (mul_nonneg he.1 ht.le),(div_lt_iff₀ ht).mp h]
  have hi : (i:ℝ) < ⌈T⌉₊ := hr.trans_le
    ((mul_le_of_le_one_left ht.le he.2.2).trans (Nat.le_ceil T))
  have hi' : i < ⌈T⌉₊ := by exact_mod_cast hi
  exact (hz _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi',rfl⟩)).elim
    (not_le.mpr ((div_lt_iff₀ ht).mpr hr)) (not_le.mpr ((lt_div_iff₀ ht).mpr hl))

variable {w : ℕ → ℝ} {p : ℕ}
local notation "Λ" => Fast.gap w
local notation "δ" => countScale (Fast.gap w)

theorem count_power (h : Dense w) (p : ℕ) : ∀ᶠ n in atTop, (Λ n)^p ≤ δ n := by
  let q := p*3+1
  have hex := (Real.tendsto_exp_div_pow_atTop q).comp
    (h.gap_top.atTop_div_const (by norm_num : (0:ℝ)<2))
  filter_upwards [h.gap_le,h.gap_top.eventually (eventually_gt_atTop 0),
    hex.eventually (eventually_ge_atTop (2^q)),eventually_ge_atTop 1] with n hl hp he hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  change 2^q ≤ exp (Λ n/2)/(Λ n/2)^q at he
  have h1 : (Λ n)^q ≤ (n:ℝ) := by
    have h2 : exp (Λ n/2) ≤ n :=
      (exp_le_exp.mpr (by linarith : Λ n/2 ≤ log (n:ℝ))).trans_eq (exp_log hn0)
    have h3 := (le_div_iff₀ (by positivity : 0 < (Λ n/2)^q)).mp he
    rw [← mul_pow,show 2*(Λ n/2) = Λ n by ring] at h3
    exact h3.trans h2
  have h3 : ((Λ n)^p)^3 ≤ (n:ℝ)/Λ n := by
    rw [le_div_iff₀ hp,← pow_mul,← pow_succ]
    exact h1
  refine le_trans ?_ (rpow_le_rpow (by positivity) h3 (by norm_num : (0:ℝ) ≤ 1/3))
  rw [← rpow_natCast ((Λ n)^p) 3,← rpow_mul (by positivity : 0 ≤ (Λ n)^p)]
  norm_num

theorem cut_sets (h : Dense w) (hm : Modulus f g a Z p) :
    ∀ᶠ n in atTop, ∃ Y : Finset ℝ, Pieces f g a (1-1/Λ n) Y ∧ (Y.card:ℝ)*Λ n ≤ δ n := by
  filter_upwards [h.gap_top.eventually hm,h.gap_top.eventually
    (eventually_ge_atTop ((Z.card:ℝ)+2)),count_power h (p+2)] with n hn hl hd
  have hl' : 1 ≤ Λ n := by linarith [Nat.cast_nonneg (α := ℝ) Z.card]
  have ht : 0 < (Λ n)^p := pow_pos (by linarith) _
  refine ⟨Z ∪ grid ((Λ n)^p),⟨fun e he hz => hn e he
    (fun z hz' => hz z (Finset.mem_union_left _ hz')) (small ht he
      (fun z hz' => hz z (Finset.mem_union_right _ hz')))⟩,?_⟩
  have hc : (grid ((Λ n)^p)).card ≤ ⌈(Λ n)^p⌉₊ :=
    Finset.card_image_le.trans_eq (Finset.card_range _)
  have hu := (Finset.card_union_le Z (grid ((Λ n)^p))).trans (Nat.add_le_add_left hc _)
  have hcast : ((Z ∪ grid ((Λ n)^p)).card:ℝ) ≤ (Z.card:ℝ)+⌈(Λ n)^p⌉₊ := by exact_mod_cast hu
  have hsize : ((Z ∪ grid ((Λ n)^p)).card:ℝ) ≤ (Λ n)^p*Λ n := by
    nlinarith [Nat.ceil_lt_add_one ht.le,one_le_pow₀ hl' (n := p)]
  rw [pow_succ,pow_succ] at hd
  exact (mul_le_mul_of_nonneg_right hsize (by linarith)).trans hd

def draftRate (w : ℕ → ℝ) (n : ℕ) :=
  √(log (Fast.gap w n)/Fast.gap w n) + relativeRate w n

theorem little (hw : Dense w) (A : ℝ) :
    (fun n => A/Λ n) =o[atTop] draftRate w := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hw.gap_top.eventually (eventually_gt_atTop 0),
    (Real.tendsto_log_atTop.comp hw.gap_top).eventually
      (eventually_ge_atTop (|A|/c))] with n hn hl
  change |A|/c ≤ log (Λ n) at hl
  have hratio : 0 ≤ log (Λ n)/Λ n :=
    div_nonneg ((by positivity : 0 ≤ |A|/c).trans hl) hn.le
  have hu : log (Λ n)/Λ n ≤ 1 := (div_le_one hn).mpr (by linarith [log_le_sub_one_of_pos hn])
  have hs : log (Λ n)/Λ n ≤ √(log (Λ n)/Λ n) := by
    nlinarith [sq_sqrt hratio,sqrt_nonneg (log (Λ n)/Λ n)]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_of_pos hn]
  calc
    _ ≤ c*(log (Λ n)/Λ n) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith [(div_le_iff₀ hc).mp hl]) hn.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.trans ((le_add_of_nonneg_right
      (sqrt_nonneg _)).trans (le_abs_self (draftRate w n)))) hc.le

/-- Equation (3), simultaneously for all partitions under the count and bias caps. -/
theorem uniform (hw : Dense w) (h : Regular f g a V C) (ha : 0 ≤ a)
    (hC : 0 ≤ C) (hV : 0 ≤ V) (hK : 0 ≤ K) (ht : 0 < t)
    (hm : M = ∫ x in (0:ℝ)..1, profile f g a x) (hm' : 0 < M)
    (hp : Modulus f g a Z p) :
    ∃ ε : ℕ → ℝ, ε =o[atTop] draftRate w ∧ ∀ᶠ n in atTop,
      ∀ D, FreePartition D → (D.card:ℝ) ≤ K*δ n →
      12*scaledBias f a (δ n) D ≤ t^2*(M/2) →
      M/2/t/2 ≤ priceCount f a (Λ n) (δ n) D ∧
      M^3/(12*(priceCount f a (Λ n) (δ n) D)^2) - ε n ≤ scaledBias f a (δ n) D := by
  refine ⟨_,little hw (remainder M C K V (4*t)),?_⟩
  filter_upwards [cut_sets hw hp,hw.gap_top.eventually (eventually_ge_atTop 1),
    hw.scales.count_top.eventually (eventually_gt_atTop 0),
    ((tendsto_const_nhds (x := budget M C K)).div_atTop hw.gap_top).eventually
      (gt_mem_nhds (by positivity : (0:ℝ) < M/2)),
    ((tendsto_const_nhds (x := 2*V)).div_atTop hw.gap_top).eventually
      (gt_mem_nhds (by positivity : (0:ℝ) < M/2/t/2))] with n hy hl hd he hj
  obtain ⟨Y,hp',hz⟩ := hy
  intro D hb hn hbias
  exact finite_bound h ha hC hV hK hl hd hm hm' hp' hz hb hn ht he.le hj.le hbias

/-- Either identically zero or bounded below with an absolute Hölder
bound of exponent 1/k. The oscillation is measured over the cell. -/
def Oscillation (F : ℝ → ℝ) (S : Set ℝ) (b H width : ℝ) (k : ℕ) :=
  (∀ x ∈ S, F x = 0) ∨
    (∀ x ∈ S, b ≤ F x) ∧ (∀ x ∈ S, ∀ y ∈ S, |F x-F y|^k ≤ H*width)

private theorem varies_of_oscillation {F : ℝ → ℝ} {S : Set ℝ} {b H width : ℝ} {k : ℕ}
    (hb : 0 < b) (hh : 0 ≤ H) (hk : 0 < k) (hl : 0 < L) (hbig : H/b^k ≤ L)
    (hw : width ≤ 1/L^(k+1)) (h : Oscillation F S b H width k) :
    Varies (1-1/L) S F := by
  intro x hx y hy
  rcases h with h|⟨hf,ho⟩
  · simp [h x hx,h y hy]
  have h1 : |F x-F y|^k ≤ (b/L)^k := by
    refine (ho x hx y hy).trans ((mul_le_mul_of_nonneg_left hw hh).trans ?_)
    rw [pow_succ,div_pow]
    field_simp
    linarith [(div_le_iff₀ (by positivity : 0 < b^k)).mp hbig]
  have h2 : |F x-F y| ≤ b/L := by
    by_contra! hlt
    exact h1.not_gt (pow_lt_pow_left₀ hlt (by positivity) hk.ne')
  have h3 := ((le_abs_self _).trans h2).trans (div_le_div_of_nonneg_right (hf x hx) hl.le)
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
  linarith

theorem modulus_of_holder {b H : ℝ} {k : ℕ}
    (hb : 0 < b) (hh : 0 ≤ H) (hk : 0 < k)
    (ho : ∀ e : Cell, Inside e → (∀ z ∈ Z, e.2 ≤ z ∨ z ≤ e.1) →
      (∀ x ∈ Ioo e.1 e.2, HasDerivAt f (g x) x) ∧
      Oscillation (fun x => (f x ^ a)^2) (Icc e.1 e.2) b H (e.2-e.1) k ∧
      Oscillation (fun x => f x ^ (a-1)) (Icc e.1 e.2) b H (e.2-e.1) k ∧
      Oscillation (fun x => g x ^ 2) (Ioo e.1 e.2) b H (e.2-e.1) k) :
    Modulus f g a Z (k+1) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (H/b^k)] with L hl hbig
  intro e he hz hw
  obtain ⟨hd,hv,hc,hg⟩ := ho e he hz
  exact ⟨hd,varies_of_oscillation hb hh hk hl hbig hw hv,
    varies_of_oscillation hb hh hk hl hbig hw hc,varies_of_oscillation hb hh hk hl hbig hw hg⟩

end OracleCount.Penalised.Extreme.Fast.Bias
