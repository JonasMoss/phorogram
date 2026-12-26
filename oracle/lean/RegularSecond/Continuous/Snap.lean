module
public import RegularSecond.Continuous.Menu
public import RegularSecond.LineGap.Mesh

/-! # Snapping a normalized grid in a fixed relative window -/

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous

variable {Ω : Set ℝ} {B : Set (ℝ × ℝ)} {f v : ℝ → ℝ} {n : ℕ}

def normalized (G : ℝ × ℝ) : ℝ × ℝ := (G.1,Int.fract (G.2/G.1)*G.1)

theorem normalize (hB : Mesh.continuousFamily Ω B) {G : ℝ × ℝ} (hG : G ∈ B) :
    normalized G ∈ B ∧ (normalized G).2 / (normalized G).1 ∈ Ico (0:ℝ) 1 ∧
    ∀ (f : ℝ → ℝ) (X : Fin n → ℝ),
      loss f (normalized G).1 (normalized G).2 X = loss f G.1 G.2 X := by
  have hh := (fits_of_mem hB.mem hG).1
  refine ⟨?_,?_,fun f X => ?_⟩
  · rcases hB with ⟨rfl,_⟩ | rfl
    · exact hh
    · exact ⟨hh,by simp [normalized,show G.2 = 0 from hG.2]⟩
  · simp only [normalized,mul_div_cancel_right₀ _ hh.ne']
    exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  · simpa only [normalized,LineGap.lossP,LineGap.nrm,one_mul,
      show ∀ x : ℝ, x / (1/G.1) = x * G.1 by intro x; rw [one_div,div_inv_eq_mul]] using
      LineGap.lossP_nrm f hh X

def widths (κ : ℝ) (n : ℕ) (h : ℝ) : Prop :=
  κ/(n:ℝ)^(1/3:ℝ) ≤ h ∧ h ≤ 1/κ/(n:ℝ)^(1/3:ℝ)

theorem window_widths (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) :
    ∃ κ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, 0 < h →
      lineCount v n / 4 ≤ 1/h → 1/h ≤ 2*lineCount v n → allowed n h ∧ widths κ n h := by
  have hA := hf.slope_pos hΩ
  let a := ((∫ x, v x ^ 2) / 6)^(1/3:ℝ)
  have ha : 0 < a := by unfold a; positivity
  let κ := min (1/(2*a)) (a/4)
  have hk : 0 < κ := by unfold κ; positivity
  refine ⟨κ,hk,?_⟩
  filter_upwards [eventually_gt_atTop 1,Noise.log_ge (4/a),Noise.log_ge (2*a)]
    with n hn hl hu h hh hm hM
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hL := log_pos hn'
  let x := (n:ℝ)^(1/3:ℝ)
  have hx : 0 < x := by unfold x; positivity
  have eq : lineCount v n = a * x := by
    unfold lineCount a x
    rw [← mul_rpow (by positivity) (by positivity)]; ring_nf
  rw [eq] at hm hM
  have hl' : 1/log n ≤ a/4 := by
    rw [div_le_iff₀ hL]
    rw [div_le_iff₀ ha] at hl
    linarith
  have hu' : κ*(2*a) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 2*a)).mp (min_le_left _ _)
  have hl'' : κ ≤ a/4 := min_le_right _ _
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · refine le_trans ?_ hm
    change x / log n ≤ a*x/4
    linarith [mul_le_mul_of_nonneg_right hl' hx.le,
      show (1:ℝ)/log n*x = x/log n by ring]
  · exact hM.trans (by change 2*(a*x) ≤ x*log n; nlinarith)
  · rw [div_le_iff₀ hx]
    rw [div_le_iff₀ hh] at hM
    nlinarith only [mul_le_mul_of_nonneg_right hM hk.le,
      mul_le_mul_of_nonneg_right hu' (mul_nonneg hx.le hh.le)]
  · rw [le_div_iff₀ hx,le_div_iff₀ hk]
    rw [le_div_iff₀ hh] at hm
    nlinarith only [mul_le_mul_of_nonneg_right hl'' (mul_nonneg hx.le hh.le),hm]

theorem snap (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) (hB : Mesh.continuousFamily Ω B) :
    ∃ κ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ G ∈ B, G.2/G.1 ∈ Ico (0:ℝ) 1 →
      |1/G.1 - lineCount v n| ≤ lineCount v n/2 →
      widths κ n G.1 ∧ ∃ H ∈ mesh B n, adjacent n G H ∧ widths κ n H.1 := by
  obtain ⟨κ,hκ,hw⟩ := window_widths hΩ hf
  refine ⟨κ,hκ,?_⟩
  filter_upwards [hw,eventually_ge_atTop 1,(hf.count_tendsto hΩ).eventually_ge_atTop 4]
    with n hw hn hm G hG hp hg
  have hh := (fits_of_mem hB.mem hG).1
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  let R := (n:ℝ)^2
  have hR1 : 1 ≤ R := one_le_pow₀ hn1
  have hR := zero_lt_one.trans_le hR1
  let j := ⌈1/G.1*R⌉₊
  let k := ⌊G.2/G.1*R⌋₊
  have hj : 0 < j := Nat.ceil_pos.mpr (by positivity)
  have hw' : 0 < 1/((j:ℝ)/R) := by positivity
  let H : ℝ × ℝ := (1/((j:ℝ)/R),k/R*(1/((j:ℝ)/R)))
  have e : 1/H.1 = j/R := one_div_one_div _
  have e' : H.2/H.1 = k/R := mul_div_cancel_right₀ _ hw'.ne'
  have hk : (k:ℝ) ≤ G.2/G.1*R := Nat.floor_le (mul_nonneg hp.1 hR.le)
  have hk' := hk.trans_lt (mul_lt_of_lt_one_left hR hp.2)
  have hz : H ∈ B := by
    rcases hB with ⟨rfl,_⟩ | rfl
    · exact hw'
    · exact ⟨hw',by simp [H,k,show G.2 = 0 from hG.2]⟩
  have ha : adjacent n G H := by
    change |1/G.1-1/H.1| ≤ 1/R ∧ |G.2/G.1-H.2/H.1| ≤ 1/R
    rw [e,e']
    have hi : 1/G.1*R ≤ j := Nat.le_ceil _
    have hj' : (j:ℝ) < 1/G.1*R+1 := Nat.ceil_lt_add_one (by positivity)
    have hk'' : G.2/G.1*R < (k:ℝ)+1 := Nat.lt_floor_add_one _
    constructor <;> rw [le_div_iff₀ hR,← abs_of_pos hR,← abs_mul] <;>
      simp only [abs_of_pos hR] <;> rw [sub_mul,div_mul_cancel₀ _ hR.ne',abs_le] <;> constructor <;> linarith
  have hc := abs_le.mp hg
  have ht : 1/((n:ℝ)^2) ≤ 1 := (div_le_one hR).mpr hR1
  have he := abs_le.mp ha.1
  obtain ⟨h₁,h₂⟩ := hw H.1 hw' (by linarith) (by linarith)
  exact ⟨(hw G.1 hh (by linarith) (by linarith)).2,H,⟨⟨hz,j,k,hj,hk',e,e'⟩,h₁⟩,ha,h₂⟩

end OracleCount.RegularSecond.Continuous
