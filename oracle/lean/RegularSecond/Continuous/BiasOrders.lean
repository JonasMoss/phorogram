module
public import RegularSecond.Continuous.BiasMove
public import RegularSecond.Continuous.Menu

/-! # Width and displacement estimates for mesh rounding

Write x = n^(1/12). Keep the middle 2⌈x⁶⌉ cells, whose outer edges
are at distance at least 2x from zero for large x. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous.Bias
open LineFormula

variable {f v g : ℝ → ℝ} {Ω : Set ℝ} {n : ℕ} {h a η b R : ℝ} {j : ℤ}

variable {κ x r k w δ C D A B F : ℝ} {M : ℕ}

theorem domain (hx : 2 ≤ x) (hκ : 0 < κ) (hk : 4/κ ≤ x)
    (hm : x^6 ≤ M) (hh : κ/x^4 ≤ h) (ha : a/h ∈ Icc (0:ℝ) 1) (hh1 : h ≤ 1) :
    (central h a M)ᶜ ⊆ beyond (2*x) := by
  have hx0 : 0 < x := by linarith
  have hh0 : 0 < h := lt_of_lt_of_le (by positivity) hh
  have h1 : 0 ≤ a := by linarith [(le_div_iff₀ hh0).mp ha.1]
  have h2 := (div_le_one hh0).mp ha.2
  have h3 : 4*x ≤ M*h := by
    calc _ ≤ x*κ*x := mul_le_mul_of_nonneg_right ((div_le_iff₀ hκ).mp hk) hx0.le
      _ = x^6*(κ/x^4) := by field_simp
      _ ≤ _ := mul_le_mul hm hh (by positivity) (by positivity)
  intro y hy
  show 2*x < |y|
  by_contra! h
  exact hy ⟨by linarith [abs_le.mp h],by linarith [abs_le.mp h]⟩

theorem alignment (hx : 1 ≤ x) (hn : (n:ℝ) = x^12) (hm : (M:ℝ) ≤ 2*x^6)
    (h0 : 0 < h) (h1 : h ≤ 1) (k0 : 0 < k) (k1 : k ≤ 1)
    (hb : b/k ∈ Icc (0:ℝ) 1) (ha : adjacent n (h,a) (k,b)) :
    aligned h a k b M (4/x^18) ∧ |h^2-k^2| ≤ 2/x^24 := by
  have hx0 : 0 < x := by linarith
  simp only [adjacent,hn,← pow_mul,show 12*2 = (24:ℕ) by rfl] at ha
  have h2 : |h-k| ≤ 1/x^24 := by
    rw [show h-k = -(1/h-1/k)*(h*k) by field_simp; ring,abs_mul,abs_neg,
      abs_of_pos (mul_pos h0 k0)]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_right h0.le k1).trans h1)).trans ha.1
  have h3 : |a-b| ≤ 2/x^24 := by
    rw [show a-b = (a/h-b/k)*h + b/k*(h-k) by field_simp; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos h0,abs_of_nonneg hb.1]
    calc _ ≤ (1/x^24)*1 + 1*(1/x^24) := by gcongr <;> first | exact ha.2 | exact hb.2
      _ = _ := by ring
  constructor
  · intro y hy
    rw [show a+y*h-(b+y*k) = (a-b) + y*(h-k) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    calc _ ≤ 2/x^24 + 2*x^6*(1/x^24) := by gcongr; exact hy.trans hm
      _ ≤ 2/x^18 + 2*x^6*(1/x^24) := by gcongr; norm_num
      _ = _ := by field_simp; ring
  · rw [sq_sub_sq,abs_mul,abs_of_pos (by positivity : 0 < h+k)]
    exact (mul_le_mul (by linarith : h+k ≤ 2) h2 (abs_nonneg _) zero_le_two).trans_eq (by ring)

theorem leading (hx : 1 ≤ x) (hA : 0 ≤ A) (hw : 0 < w)
    (h0 : 0 < h) (hh : h ≤ w/x^4)
    (hsk : |h^2-k^2| ≤ 2/x^24)
    (hD : |δ-D| ≤ 2*(2*(C*(1/x^4)) + 2*(4/x^18)*(A/(1/x^4))))
    (hd : |D| ≤ A) :
    |h^2/12 * δ - k^2/12 * D| ≤ (w^2*(4*C+16*A)+2*A)/x^12 := by
  have hx0 : 0 < x := by linarith
  have h1 : |δ-D| ≤ (4*C+16*A)/x^4 := by
    refine hD.trans ?_
    calc _ = 4*C/x^4 + 16*A/x^14 := by field_simp; ring
      _ ≤ 4*C/x^4 + 16*A/x^4 := by gcongr; norm_num
      _ = _ := by ring
  rw [show h^2/12 * δ - k^2/12 * D =
    h^2/12*(δ-D) + ((h^2-k^2)/12)*D by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ h^2/12),abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 12)]
  calc _ ≤ (w/x^4)^2*((4*C+16*A)/x^4) + (2/x^24)*A := by
        apply add_le_add
        · exact mul_le_mul ((div_le_self (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 12)).trans
            (pow_le_pow_left₀ h0.le hh _)) h1 (abs_nonneg _) (by positivity)
        · exact mul_le_mul ((div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 12)).trans hsk)
            hd (abs_nonneg _) (by positivity)
    _ ≤ (w/x^4)^2*((4*C+16*A)/x^4) + (2/x^12)*A := by gcongr; norm_num
    _ = _ := by field_simp


theorem small_error (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v)
    (hC : 0 < C) (hw : 0 < w) (hr : 0 < r) (hx : 1 ≤ x) (hrx : r ≤ x)
    (hB : 0 < B) (hBx : B ≤ x) (hB1 : 3*C*w^3/B ≤ η/8)
    (hδ : 0 < δ) (hδ1 : B*w^2*δ ≤ η/8)
    (H : Fits Ω h a) (hh : h ≤ w/x^4)
    (hb : bias v h a ≤ C*h) (ht : remainder v h a M ≤ δ/r^2) :
    |bias f h a - localErr f h a M - h^2/12 * remainder v h a M| ≤
      (η/4) / (x^10*r) := by
  have hx0 : 0 < x := by linarith
  have hh0 := H.1
  let q := B*r/x^2
  have hq : 0 < q := by unfold q; positivity
  have hq1 : q ≤ 1 := (div_le_one (by positivity)).mpr
    (by rw [sq]; exact mul_le_mul hBx hrx hr.le hx0.le)
  have h2 : 2+1/q ≤ 3/q := by field_simp; linarith
  have h3 : 0 ≤ remainder v h a M := integral_nonneg fun _ => sq_nonneg _
  have h4 := bias_nonneg v h a
  refine (outside_expansion hΩ hf H hq M).trans ?_
  calc _ ≤ q*(w/x^4)^2*(δ/r^2) + (3/q)*(w/x^4)^2 * (C*(w/x^4)) := by
        have hb' := hb.trans (mul_le_mul_of_nonneg_left hh hC.le)
        gcongr
    _ = (B*w^2*δ+3*C*w^3/B)/(x^10*r) := by unfold q; field_simp
    _ ≤ _ := by gcongr; linarith

end OracleCount.RegularSecond.Continuous.Bias
