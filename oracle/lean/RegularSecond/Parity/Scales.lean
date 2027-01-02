module
public import RegularSecond.Parity.Integral
public import RegularSecond.Parity.CloudSequence
public import RegularSecond.LineSpline.RhoLikely
public import RegularSecond.LineGap.Interface
public import RegularSecond.LineFormula.Risk

/-! # Comparing the parity effect to the spacing of the best losses

All even and odd counts in a fixed one percent window can be compared
simultaneously. The lower bound grows like log log n in gap units. -/

open MeasureTheory Real Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Parity
open LineSpline

variable {Ω U : Set ℝ} {f v : ℝ → ℝ} {n m K : ℕ}

theorem knots (hn : 4096 ≤ n) (he : n = (2*K)^4) :
    4 ≤ K ∧ gap4 1 n = 1/(2*(K:ℝ)) := by
  have hk : 4 ≤ K := by
    by_contra! h
    have : n ≤ (2*3)^4 := by rw [he]; gcongr; omega
    omega
  refine ⟨hk,?_⟩
  rw [he,gap4,one_mul,rpow_neg (by positivity),Nat.cast_pow,
    ← rpow_natCast_mul (by positivity)]
  norm_num [one_div]

def near (v : ℝ → ℝ) (n m : ℕ) : Prop := |(m:ℝ)-lineCount v n| ≤ lineCount v n / 100

theorem scales (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) :
    ∀ᶠ n : ℕ in atTop, 0 < weight n ∧ weight n ≤ 1/2 ∧ 0 < gap4 1 n ∧
      ∀ m, near v n m → 0 < m ∧ 1/(n:ℝ) ≤ (1/(m:ℝ))/1000 ∧
        1/(m:ℝ) ≤ gap4 1 n / 1000 ∧ (1/(m:ℝ)) / gap4 1 n ≤ weight n / 1000 := by
  have hA := hf.slope_pos hΩ
  let a := ((∫ x, v x ^ 2)/6)^(1/3:ℝ)
  have ha : 0 < a := by unfold a; positivity
  have ht : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,ht.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    weight_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    Noise.log_pow_le 1 (2000/a) (by norm_num : (0:ℝ) < 1/12),
    Noise.log_pow_le 0 (2000*a) (by norm_num : (0:ℝ) < 2/3)]
    with n hn hl hll hw h₁ h₂
  change 1 ≤ log (log (n:ℝ)) at hll
  have hn' : (0:ℝ) < n := by positivity
  have hl' : 0 < log (n:ℝ) := by linarith
  have hw0 : 0 < weight n := div_pos (by linarith) (by positivity)
  have hd : 0 < gap4 1 n := by unfold gap4; positivity
  have hm := hf.count_pos hΩ hn
  have eq : lineCount v n = a * (n:ℝ)^(1/3:ℝ) := by
    unfold lineCount a
    rw [← mul_rpow (by positivity) (by positivity)]; ring_nf
  refine ⟨hw0,hw,hd,fun m h => ?_⟩
  obtain ⟨hm₁,hm₂⟩ := abs_le.mp h
  have hm0 : (0:ℝ) < m := by linarith
  have hx : 2000 ≤ weight n * (n:ℝ)^(1/12:ℝ) * a := by
    rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ ha] at h₁
    have hsq : √(log (n:ℝ)) ≤ log n := sqrt_le_iff.mpr ⟨hl'.le,by nlinarith⟩
    rw [weight,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith only [hsq,h₁,mul_le_mul_of_nonneg_right hll
      (show 0 ≤ (n:ℝ)^(1/12:ℝ) * a by positivity)]
  have hy : 1000 ≤ weight n * m * gap4 1 n := by
    calc
      _ ≤ weight n * (n:ℝ)^(1/12:ℝ) * a / 2 := by linarith
      _ = weight n * (lineCount v n / 2) * gap4 1 n := by
        rw [eq,gap4,show (1/12:ℝ) = 1/3 + -(1/4) by norm_num,rpow_add hn']; ring
      _ ≤ _ := by gcongr; linarith
  refine ⟨by exact_mod_cast hm0,?_,?_,?_⟩
  · have h2 : (m:ℝ)*1000 ≤ n := by
      rw [pow_zero,mul_one] at h₂
      calc _ ≤ 2000 * lineCount v n := by linarith
           _ = 2000 * a * (n:ℝ)^(1/3:ℝ) := by rw [eq]; ring
           _ ≤ (n:ℝ)^(2/3:ℝ) * (n:ℝ)^(1/3:ℝ) := by gcongr
           _ = _ := by rw [← rpow_add hn']; norm_num
    field_simp; linarith
  · have h2 := mul_le_mul_of_nonneg_right hw
      (show 0 ≤ (m:ℝ) * gap4 1 n by positivity)
    field_simp
    nlinarith
  · field_simp
    linarith

/-- Conversion factor between the bin width scale and the noise scale. -/
def factor (v : ℝ → ℝ) : ℝ := √((∫ x, v x ^ 2)/6)

theorem factor_pos (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) : 0 < factor v :=
  sqrt_pos.mpr (div_pos (hf.slope_pos hΩ) (by norm_num))

theorem normalization (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) (hn : 0 < n) :
    √(lineCount v n) * lineCount v n * gap4 1 n ^ 2 = factor v := by
  have hm := hf.count_pos hΩ hn
  have hn' : (0:ℝ) < n := by positivity
  have he : gap4 1 n ^ 4 = 1 / n := by
    rw [gap4,one_mul,← rpow_natCast,← rpow_mul hn'.le]
    norm_num [one_div,rpow_neg_one]
  rw [factor,← sq_eq_sq₀ (by positivity) (by have := hf.slope_pos hΩ; positivity),
    sq_sqrt (by have := hf.slope_pos hΩ; positivity)]
  calc _ = (√(lineCount v n))^2 * (lineCount v n)^2 * gap4 1 n ^ 4 := by ring
       _ = (lineCount v n)^3 * (1/n) := by rw [he,sq_sqrt hm.le]; ring
       _ = _ := by rw [hf.count_cube hΩ]; field_simp

theorem compare {i j : ℕ} {x y : ℝ} (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v)
    (hn : 0 < n) (hw : 0 < weight n) (hd : 0 < gap4 1 n)
    (hi : near v n i) (hj : near v n j)
    (he : 87/100 * weight n * (1/(i:ℝ)) / gap4 1 n ^ 2 ≤ x)
    (ho : y ≤ 73/100 * weight n * (1/(j:ℝ)) / gap4 1 n ^ 2) :
    1/(10*factor v) * log (log n) * LineGap.gapScale v n ≤ x/n - y/n := by
  have hm := hf.count_pos hΩ hn
  have hn' : (0:ℝ) < n := by positivity
  obtain ⟨_,hi'⟩ := abs_le.mp hi
  obtain ⟨hj',_⟩ := abs_le.mp hj
  have hi0 : (0:ℝ) < i := by linarith [(abs_le.mp hi).1]
  have hj0 : (0:ℝ) < j := by linarith
  let z := weight n / (lineCount v n * gap4 1 n^2)
  have hx : 85/100 * z ≤ x := by
    refine le_trans ?_ he
    unfold z; field_simp; linarith
  have hy : y ≤ 75/100 * z := by
    refine ho.trans ?_
    unfold z; field_simp; linarith
  calc
    _ = 1/10 * z / n := by
      rw [← normalization hΩ hf hn,LineGap.gapScale]
      unfold z weight
      have hs : 0 < √(lineCount v n) := by positivity
      field_simp
    _ ≤ _ := by rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) hn'.le

theorem past_mass {g b r : ℝ → ℝ} {w : ℝ} (hf : LineH1 Ω f v)
    (hw : w ≤ 1/2) (he : ∀ x, f x = g x + b x + r x)
    (hg : Integrable g) (hb : Integrable b) (hr : Integrable r)
    (hp : ∀ x, 0 ≤ b x) (hbm : (∫ x, b x) = w)
    (hrm : (∫ x, |r x|) ≤ w/10000) : (∫ x, |g x|) ≤ 2 := by
  have h : ∀ x, |g x| ≤ f x + b x + |r x| := by
    intro x
    rw [abs_le]
    constructor <;> linarith [hf.nonneg x,hp x,he x,le_abs_self (r x),neg_le_abs (r x)]
  refine (integral_mono hg.abs ((hf.integrable.add hb).add hr.abs) h).trans ?_
  rw [integral_add' (hf.integrable.add hb) hr.abs,integral_add' hf.integrable hb,hf.mass,hbm]
  linarith

end OracleCount.RegularSecond.Parity
