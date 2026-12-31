import CountCurve.Gap
import BinNumber.Exists

/-! # The loss of a near-best k-bin histogram is between multiples of 1/k² and 1/k² + Z -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.CountCurve
open BinNumber FrequencyRule SharpRisk

variable {k m n : ℕ} {w h L τ s A B : ℝ} {c : Fin (k+1) → ℝ} {f : ℝ → ℝ} {X : Fin n → ℝ} {M : ℕ → ℝ}

/-- f changes at rate at least s between A and B. -/
structure Moves (f : ℝ → ℝ) (A B s : ℝ) : Prop where
  left : 0 ≤ A
  lt : A < B
  right : B ≤ 1
  pos : 0 < s
  rate : ∀ x ∈ Icc A B, ∀ y ∈ Icc A B, s*|x-y| ≤ |f x - f y|

theorem cube_le (hf : Continuous f) (hs : Moves f A B s) {a b : ℝ} (ha : A ≤ a) (hab : a ≤ b)
    (hb : b ≤ B) (r : ℝ) : s^2/16*(b-a)^3 ≤ ∫ x in a..b, (r - f x)^2 := by
  set e := (b-a)/2 with he
  have he0 : 0 ≤ e := by simp only [he]; linarith
  have hi : ∀ a b, IntervalIntegrable (fun x => (r - f x)^2) volume a b :=
    fun a b => Continuous.intervalIntegrable (by fun_prop) _ _
  have h1 : ∫ x in a..b, (r - f x)^2 =
      ∫ x in a..a+e, ((r - f x)^2 + (r - f (x+e))^2) := by
    rw [intervalIntegral.integral_add (hi _ _) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_comp_add_right (fun x => (r - f x)^2),
      show a+e+e = b by rw [he]; ring,
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  have h2 : ∫ _ in a..a+e, (s*e)^2/2 ≤ ∫ x in a..a+e, ((r - f x)^2 + (r - f (x+e))^2) := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (by apply Continuous.intervalIntegrable; fun_prop) fun x hx => ?_
    have h3 := hs.rate (x+e) ⟨by linarith [hx.1], by simp only [he] at hx ⊢; linarith [hx.2]⟩ x
      ⟨by linarith [hx.1], by simp only [he] at hx; linarith [hx.2]⟩
    rw [add_sub_cancel_left, abs_of_nonneg he0] at h3
    have h4 := pow_le_pow_left₀ (mul_nonneg hs.pos.le he0) h3 2
    rw [sq_abs] at h4
    nlinarith [sq_nonneg ((r - f x) + (r - f (x+e)))]
  rw [intervalIntegral.integral_const, smul_eq_mul, ← h1] at h2
  refine le_trans (le_of_eq ?_) h2
  simp only [he]; ring

/-- Any histogram with k bins has loss at least a fixed multiple of 1/k². -/
theorem loss_lower (hf : Continuous f) (hs : Moves f A B s) (hc : BinNumber.Cuts c)
    (X : Fin n → ℝ) : s^2*(B-A)^3/16/k^2 ≤ histLoss f X (cutBins c) := by
  have hA : A ∈ Icc (0:ℝ) 1 := ⟨hs.left, hs.lt.le.trans hs.right⟩
  have hB : B ∈ Icc (0:ℝ) 1 := ⟨hs.left.trans hs.lt.le, hs.right⟩
  rw [histLoss_step hc hf]
  let v := fun i : Fin k => clamp (c i.castSucc) (c i.succ) B
  let u := fun i : Fin k => clamp (c i.castSucc) (c i.succ) A
  have huv : ∀ i, 0 ≤ v i - u i := fun i => sub_nonneg.mpr (clamp_mono _ _ hs.lt.le)
  have h1 : ∑ i, (v i - u i) = B - A := sum_clamp hc (fun x => x) hA hB
  have h3 := pow_sum_div_card_le_sum_pow (s := Finset.univ) (f := fun i => v i - u i)
    (fun i _ => huv i) 2
  rw [h1, Finset.card_univ, Fintype.card_fin] at h3
  have hi : ∀ r a b, IntervalIntegrable (fun x => (r - f x)^2) volume a b :=
    fun r a b => Continuous.intervalIntegrable (by fun_prop) _ _
  calc _ = s^2/16*((B-A)^(2+1)/k^2) := by ring
    _ ≤ s^2/16*∑ i, (v i - u i)^(2+1) := by gcongr
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨u1,u2⟩ := clamp_mem (hc.lt i).le A
      obtain ⟨v1,v2⟩ := clamp_mem (hc.lt i).le B
      have hsub : ∫ x in u i..v i, (fit X c i - f x)^2 ≤
          ∫ x in c i.castSucc..c i.succ, (fit X c i - f x)^2 :=
        intervalIntegral.integral_mono_interval u1 (sub_nonneg.mp (huv i)) v2
          (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hi _ _ _)
      refine le_trans ?_ hsub
      rcases (sub_nonneg.mp (huv i)).eq_or_lt with e | e
      · rw [e]; simp
      refine cube_le hf hs ?_ e.le ?_ _
      · by_contra hlt
        have h4 : c i.succ ≤ A := by
          by_contra h5
          exact hlt (le_max_of_le_right (le_min (not_le.mp h5).le le_rfl))
        have h5 : u i = c i.succ := clamp_right (hc.lt i).le h4
        have h6 : v i = c i.succ := clamp_right (hc.lt i).le (h4.trans hs.lt.le)
        linarith
      · by_contra hlt
        have h4 : B ≤ c i.castSucc := by
          by_contra h5
          exact hlt (max_le (not_le.mp h5).le (min_le_right _ _))
        have h5 : u i = c i.castSucc := clamp_left (hs.lt.le.trans h4)
        have h6 : v i = c i.castSucc := clamp_left h4
        linarith

/-- The cuts j/k. -/
def evenCuts (k : ℕ) (j : Fin (k+1)) : ℝ := j/k

theorem evenCuts_wide (hk : 0 < k) (hkw : k*w ≤ 1) : WideCuts w (evenCuts k) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨by simp [evenCuts], by simp [evenCuts, hk'.ne'], fun j => ?_⟩
  have : evenCuts k j.succ - evenCuts k j.castSucc = 1/k := by
    simp [evenCuts]; ring
  rw [this, le_div_iff₀ hk']; linarith

theorem even_bias (hk : 0 < k) (hf : Continuous f) (hL0 : 0 ≤ L)
    (hL : ∀ x y, |f x - f y| ≤ L*|x-y|) :
    stepLoss f (evenCuts k) (avg f (evenCuts k)) ≤ L^2/k^2 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hw : ∀ i : Fin k, evenCuts k i.succ - evenCuts k i.castSucc = 1/k := fun i => by
    simp [evenCuts]; ring
  have one : ∀ i : Fin k, ∫ x in evenCuts k i.castSucc..evenCuts k i.succ,
      (avg f (evenCuts k) i - f x)^2 ≤ (L/k)^2*(1/k) := by
    intro i
    have hl : evenCuts k i.castSucc < evenCuts k i.succ := by
      have := hw i; have : (0:ℝ) < 1/k := by positivity
      linarith [hw i]
    set a := evenCuts k i.castSucc
    set b := evenCuts k i.succ
    have h2 : ∀ x ∈ Icc a b, |avg f (evenCuts k) i - f x| ≤ L/k := by
      intro x hx
      have e : avg f (evenCuts k) i - f x = (∫ y in a..b, (f y - f x))/(b-a) := by
        rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
          ← prim_sub hf, intervalIntegral.integral_const, smul_eq_mul,
          show avg f (evenCuts k) i = (prim f b - prim f a)/(b-a) from rfl]
        have := (sub_pos.mpr hl).ne'
        field_simp
      rw [e, abs_div, abs_of_pos (sub_pos.mpr hl), div_le_iff₀ (sub_pos.mpr hl), ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := L/k) fun y hy => ?_).trans_eq
        (by rw [abs_of_pos (sub_pos.mpr hl)])
      rw [uIoc_of_le hl.le] at hy
      refine (hL y x).trans ?_
      rw [div_eq_mul_one_div, ← hw i]
      refine mul_le_mul_of_nonneg_left ?_ hL0
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    rw [← hw i, mul_comm]
    have h3 := intervalIntegral.integral_mono_on (μ := volume) hl.le
      (f := fun x => (avg f (evenCuts k) i - f x)^2) (g := fun _ => (L/k)^2)
      (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const fun x hx => by
        have := h2 x hx
        exact sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
    simpa [intervalIntegral.integral_const] using h3
  refine (Finset.sum_le_sum fun i _ => one i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The loss of a near-best histogram, by comparison with k equal bins. -/
theorem near_le (hw : 0 < w) (hwh : w ≤ h) (hh2 : h ≤ 2*w) (hm : m * h = 1) (hk : 0 < k)
    (hkw : k*w ≤ 1)
    (hc : NearBest w τ X c) (hf : Continuous f) (hL0 : 0 ≤ L) (hL : ∀ x y, |f x - f y| ≤ L*|x-y|)
    (hM : CellBound f X m h M) :
    histLoss f X (cutBins c) ≤ 2*τ + 576*((∑ j ∈ Finset.range m, M j ^ 2)/w) + 136*L^2/k^2 := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have he := evenCuts_wide hk hkw
  have h1 := excess_le hw hwh hh2 hm hc.wide hf hL0 hL hM
  have h2 := excess_le hw hwh hh2 hm he hf hL0 hL hM
  have h3 := noise_le hw hwh hh2 hm he hf hL0 hL hM
  have h4 := even_bias hk hf hL0 hL
  have h5 := hc.best _ he
  have h6 : (L*w)^2 ≤ L^2/k^2 := by
    rw [← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [le_div_iff₀ hk']; nlinarith
  rw [abs_le] at h1 h2
  unfold excess at h1 h2
  rw [show 136*L^2/(k:ℝ)^2 = 136*(L^2/k^2) by ring]
  linarith [h1.1, h1.2, h2.1, h2.2, sq_nonneg (L*w)]

end OracleCount.CountCurve
