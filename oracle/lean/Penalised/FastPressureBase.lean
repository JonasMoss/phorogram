module
public import Penalised.FastPressureClock
import Mathlib.Tactic

/-! The unperturbed part of the long-cost increment has slope one third. The reference bracket may approach one half at an arbitrarily slow rate. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.PressureBase
open Real MeasureTheory Set Filter Topology MarkedBase PressureSlope PressureClock
open scoped Classical

variable {F j : ℝ → ℝ} {L p r q x : ℕ → ℝ} {u K : ℝ}

def root (x : ℝ) := x ^ (1/3:ℝ)
def pref (L p : ℝ) := (root (p/L))^2
def bracket (F j : ℝ → ℝ) (p q : ℝ) := F (pos p)/3 - j q * pos p/2
def center (F j : ℝ → ℝ) (L r : ℝ) := L * pref L r * bracket F j r r

theorem cube {x : ℝ} (hx : 0 < x) : root x ^ 3 = x := by
  rw [root,← rpow_mul_natCast hx.le]
  norm_num

theorem tend_root {x : ℕ → ℝ} (ht : Tendsto x atTop (𝓝 1)) :
    Tendsto (fun i => root (x i)) atTop (𝓝 1) := by
  simpa only [root,one_rpow] using ht.rpow_const
    (Or.inl one_ne_zero : (1:ℝ) ≠ 0 ∨ 0 ≤ (1/3:ℝ))

theorem tend_pref (hp : Near L p) :
    Tendsto (fun i => pref (L i) (p i)) atTop (𝓝 1) := by
  simpa only [pref,one_pow] using (tend_root hp.ratio).pow 2

theorem half (H : Shape F j) (hp : Near L p) (hq : Near L q) :
    Tendsto (fun i => bracket F j (p i) (q i)) atTop (𝓝 (1/2)) := by
  obtain ⟨M,_,hm⟩ := H.bounded
  have ht := zero_bounded (small hp) (v := fun i => j (q i)) (hq.one.mono fun i hi => hm _ hi)
  have hf := (H.cont.tendsto 0).comp (small hp)
  have hh := (hf.div_const 3).sub (ht.div_const 2)
  rw [H.origin,show (3/2:ℝ)/3-0/2 = 1/2 by norm_num] at hh
  exact hh.congr fun i => by simp only [Function.comp_apply,bracket,mul_comm]

def quotient (a b : ℝ) := (a+b)/(a^2+a*b+b^2)

theorem pref_diff {L p r : ℝ} (hl : 0 < L) (hp : 0 < p) (hr : 0 < r) :
    L*(pref L p - pref L r) = (p-r)*quotient (root (p/L)) (root (r/L)) := by
  let a := root (p/L)
  let b := root (r/L)
  have ha : 0 < a := by unfold a root; positivity
  have hb : 0 < b := by unfold b root; positivity
  have he : L*(a^3-b^3) = p-r := by
    rw [cube (div_pos hp hl),cube (div_pos hr hl)]
    field_simp
  change L*(a^2-b^2) = (p-r)*quotient a b
  rw [← he,quotient]
  field_simp
  ring

theorem drift (H : Shape F j) (hp : Near L p) (hr : Near L r) (hq : Near L q)
    (hb : ∀ᶠ i in atTop, |q i-p i| ≤ K) :
    Tendsto (fun i => (L i * pref (L i) (p i) * bracket F j (p i) (q i) -
      center F j (L i) (r i) - (p i-r i)/3) / span (p i) (r i)) atTop (𝓝 0) := by
  have h₁ := ((moving_cost H hp hr).div_const 3).sub
    ((moving_linear H hp hr hq hb).div_const 2)
  have h₂ := (tend_pref hp).mul h₁
  have a := tend_root hp.ratio
  have b := tend_root hr.ratio
  have ht := ((a.add b).div (((a.pow 2).add (a.mul b)).add (b.pow 2))
    (by norm_num)).mul (half H hr hr)
  have h₃ := ht.sub_const (1/3:ℝ)
  norm_num only [one_pow,one_mul,show ((1:ℝ)+1)/(1+1+1)*(1/2)-1/3=0 by norm_num] at h₃
  have h₄ := h₂.add (zero_bounded h₃ (v := fun i => (p i-r i)/span (p i) (r i))
    (Eventually.of_forall fun i => fraction _ _))
  norm_num only [zero_div,sub_zero,one_mul,zero_add] at h₄
  refine h₄.congr' ?_
  filter_upwards [hp.top.eventually (eventually_gt_atTop 0),hp.one,hr.one] with i hl a' b'
  have he := pref_diff hl (zero_lt_one.trans_le a') (zero_lt_one.trans_le b')
  unfold center bracket
  unfold quotient at he
  simp only [Pi.div_apply]
  linear_combination -(F (pos (r i))/3 - j (r i)*pos (r i)/2) / span (p i) (r i) * he

end OracleCount.Penalised.Extreme.Fast.PressureBase
