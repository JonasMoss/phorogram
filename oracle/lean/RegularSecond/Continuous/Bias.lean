module

public import RegularSecond.Continuous.BiasOrders

/-! # Rounding the deterministic bias in the continuous search

Only the central bins use endpoint displacement. On the complement
both biases have the same leading slope-energy term, up to small
changes in the cutoff and the bin width. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open LineFormula

variable {f v g : ℝ → ℝ} {Ω : Set ℝ} {n : ℕ} {h a η b R : ℝ} {j : ℤ}

open Bias Far

/-- The bias is stable at the scale required in §6.2, uniformly over
all adjacent grids in the first-order window. -/
theorem bias_round (hΩ : Ω ∈ lineDomains) (hf : LineH1 Ω f v) (hs : HalfSmooth Ω v)
    {θ : ℝ} (hθ : θ = 3/4 ∨ θ = 2) (hm : LogMoment f θ)
    {κ : ℝ} (hκ : 0 < κ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ G H : ℝ × ℝ, Fits Ω G.1 G.2 → Fits Ω H.1 H.2 →
    G.2/G.1 ∈ Icc (0:ℝ) 1 → H.2/H.1 ∈ Icc (0:ℝ) 1 →
    G.1 ∈ Icc (κ/(n:ℝ)^(1/3:ℝ)) (1/κ/(n:ℝ)^(1/3:ℝ)) →
    H.1 ∈ Icc (κ/(n:ℝ)^(1/3:ℝ)) (1/κ/(n:ℝ)^(1/3:ℝ)) →
    adjacent n G H →
    |bias f G.1 G.2 - bias f H.1 H.2| ≤
      η * ((n:ℝ)^(-(5/6):ℝ) / (if θ = 2 then √(log n) else 1)) := by
  obtain ⟨C,hC,hb⟩ := hf.bias_half hΩ hs
  let w := 1/κ
  let F := 1 + √(∫ t, v t^2)
  let A := ∫ t, v t^2
  let B := 24*C*w^3/η
  let δ := η/(8*B*w^2)
  let D := 32*F^2 + (w^2*(4*C+16*A) + 2*A)
  have hA : 0 ≤ A := by unfold A; positivity
  have hw : 0 < w := by unfold w; positivity
  have hB : 0 < B := by unfold B; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hB1 : 3*C*w^3/B ≤ η/8 := by unfold B; field_simp; norm_num
  have hδ1 : B*w^2*δ ≤ η/8 := by unfold δ; field_simp; norm_num
  have ht := tendsto_natCast_rpow (by norm_num : (0:ℝ) < 1/12)
  filter_upwards [slope_tail hΩ hf hs hθ hm (by norm_num : (0:ℝ) < 1/12) hδ,
    ht.eventually_ge_atTop 2,ht.eventually_ge_atTop (4/κ),ht.eventually_ge_atTop B,
    ht.eventually_ge_atTop w,ht.eventually_ge_atTop (2*D/η),
    eventually_log_ge 1,eventually_log_le 1 (by norm_num : (0:ℝ) < 1/12) one_pos,
    eventually_ge_atTop 1] with n htail hx2 hκx hBx hwx hDx hL hLx hn
  intro G H hG hH hGa hHa hGw hHw had
  let x := (n:ℝ)^(1/12:ℝ)
  let r := factor θ (log n)
  let M := ⌈x^6⌉₊
  have hx : 1 ≤ x := one_le_two.trans hx2
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hr : 0 < r := factor_pos θ hL
  have hrx : r ≤ x := by
    rw [rpow_one,one_mul] at hLx
    nlinarith [show r^2 ≤ log n from factor_sq θ hL,show log n ≤ x from hLx]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hnx : (n:ℝ) = x^12 := by unfold x; rw [← rpow_natCast,← rpow_mul hn'.le]; norm_num
  have he : (n:ℝ)^(1/3:ℝ) = x^4 := by unfold x; rw [← rpow_natCast,← rpow_mul hn'.le]; norm_num
  have h5 : (n:ℝ)^(-(5/6):ℝ) = 1/x^10 := by
    unfold x; rw [rpow_neg hn'.le,one_div,← rpow_natCast,← rpow_mul hn'.le]; norm_num
  rw [he] at hGw hHw
  have hm1 : x^6 ≤ M := Nat.le_ceil _
  have hm2 : (M:ℝ) ≤ 2*x^6 := by
    unfold M; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ x^6),one_le_pow₀ (n := 6) hx]
  have hu : w/x^4 ≤ 1 :=
    (div_le_one (by positivity)).mpr (le_trans hwx (le_self_pow₀ hx (by norm_num)))
  have h1 := hGw.2.trans hu
  have h2 := hHw.2.trans hu
  have far (g : ℝ × ℝ) (hg : Fits Ω g.1 g.2)
      (ha : g.2/g.1 ∈ Icc (0:ℝ) 1) (hs : g.1 ∈ Icc (κ/x^4) (w/x^4)) :
      |bias f g.1 g.2 - localErr f g.1 g.2 M - g.1^2/12 * remainder v g.1 g.2 M| ≤
        (η/4) / (x^10*r) := by
    refine small_error hΩ hf hC hw hr hx hrx hB hBx hB1 hδ hδ1 hg hs.2
      (hb _ _ hg (hs.2.trans hu)) ?_
    have hsub := Bias.domain hx2 hκ hκx hm1 hs.1 ha (hs.2.trans hu)
    exact (setIntegral_mono_set hf.slope.integrable_sq.integrableOn
      (.of_forall fun _ => sq_nonneg _) hsub.eventuallySubset).trans htail
  have hg := abs_le.mp (far G hG hGa hGw)
  have hh := abs_le.mp (far H hH hHa hHw)
  obtain ⟨hedge,hdiff⟩ := alignment hx hnx hm2 hG.1 h1 hH.1 h2 hHa had
  have hn0 : |localErr f G.1 G.2 M - localErr f H.1 H.2 M| ≤ 32*F^2/x^12 := by
    refine (local_move (hf.weak hΩ) (hf.le_bound hΩ) hG.1 hH.1 hedge).trans ?_
    calc 4*M*(F^2*(4/x^18)) ≤ 4*(2*x^6)*(F^2*(4/x^18)) := by gcongr
      _ = _ := by field_simp; ring
  have hres := remainder_move hf.slope (by positivity : 0 < 1/x^4) hG.1 hH.1 hedge
  have hh0 : |remainder v H.1 H.2 M| ≤ A := by
    unfold remainder
    rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact setIntegral_le_integral hf.slope.integrable_sq (.of_forall fun _ => sq_nonneg _)
  have hbx := hb (1/x^4) 0 ⟨by positivity,.inr rfl⟩
    ((div_le_one (by positivity)).mpr (one_le_pow₀ hx))
  have hlead := Bias.leading (C := C) hx hA hw hG.1 hGw.2 hdiff (hres.trans (by gcongr)) hh0
  have hsum : 32*F^2/x^12 + (w^2*(4*C+16*A)+2*A)/x^12 ≤ (η/2)/(x^10*r) := by
    rw [← add_div]
    have hxD : D ≤ η*x/2 := by
      have h : 2*D ≤ x*η := (div_le_iff₀ hη).mp hDx
      linarith
    calc D/x^12 ≤ (η*x/2)/x^12 := by gcongr
      _ = (η/2)/(x^10*x) := by field_simp
      _ ≤ _ := by gcongr
  rw [h5]
  change |bias f G.1 G.2 - bias f H.1 H.2| ≤ η * (1/x^10/r)
  rw [show η * (1/x^10/r) = 2*((η/4)/(x^10*r)) + (η/2)/(x^10*r) by ring]
  rw [abs_le] at hlead hn0 ⊢
  constructor <;> linarith only [hg.1,hg.2,hh.1,hh.2,hn0.1,hn0.2,hlead.1,hlead.2,hsum]

end OracleCount.RegularSecond.Continuous
