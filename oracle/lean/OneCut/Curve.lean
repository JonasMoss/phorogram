module
public import Information.Rate
import Mathlib.Tactic

/-! # From prices to the curve

Let D₀ - G θ be the best price when a nat costs 1/θ, with G θ ~ c θ². Then the least risk D(r) at
the rate r satisfies D(0) = D₀ and D₀ - D(r) ~ 3 (c/4)^(1/3) r^(2/3).

The prices bound D from below. For the other side, the best rule at the price 1/θ must use about
2cθ³ nats per unit, since otherwise it would beat the best price at a slightly different θ. -/
open Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.OneCut
open Information

/-- Best prices D₀ - G θ for a plan. -/
structure Priced (P : ℕ → ℝ → ℝ → Prop) (D₀ : ℝ) (G : ℝ → ℝ) (θ₂ c : ℝ) : Prop where
  pos : 0 < θ₂
  mono : ∀ {n B B' L L'}, P n B L → B ≤ B' → L ≤ L' → P n B' L'
  nats : ∀ {n B L}, P n B L → 0 ≤ B
  low : ∀ θ, 0 < θ → θ ≤ θ₂ → ∀ ε > 0, ∀ᶠ n in atTop, ∀ B L, P n B L →
    D₀-G θ-ε ≤ L+B/(θ*widthScale n)
  up : ∀ θ, 0 < θ → θ ≤ θ₂ → ∀ ε > 0, ∀ᶠ n in atTop, ∃ B L, P n B L ∧
    L+B/(θ*widthScale n) ≤ D₀-G θ+ε
  gain : ∀ θ, 0 < θ → θ ≤ θ₂ → 0 ≤ G θ
  nonneg : 0 ≤ c
  lim : Tendsto (fun θ => G θ/θ^2) (𝓝[>] 0) (𝓝 c)

namespace Priced
variable {P : ℕ → ℝ → ℝ → Prop} {D₀ θ₂ c r θ δ : ℝ} {G : ℝ → ℝ} (h : Priced P D₀ G θ₂ c)
include h

theorem below (hθ : 0 < θ) (hθ' : θ ≤ θ₂) {R : ℝ} (hR : R ∈ attainable P r) :
    D₀-G θ-r/θ ≤ R := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hs : 0 < 2+1/θ := by positivity
  set e := ε/(2+1/θ) with he
  have he0 : 0 < e := div_pos hε hs
  obtain ⟨n,h1,h2,h3⟩ := ((hR e he0).and ((h.low θ hθ hθ' e he0).and
    (scale_top.eventually (eventually_gt_atTop 0)))).exists
  have h4 := h2 _ _ h1
  have e1 : widthScale n*(r+e)/(θ*widthScale n) = r/θ+e/θ := by field_simp
  rw [e1] at h4
  have e2 : e*(2+1/θ) = ε := div_mul_cancel₀ _ hs.ne'
  have e3 : e/θ = e*(1/θ) := by ring
  nlinarith

/-- Upper bound for the rate of the best rule at θ. -/
def _root_.OracleCount.OneCut.most (G : ℝ → ℝ) (δ θ : ℝ) : ℝ :=
  (G ((1+δ)*θ)-G θ)*((1+δ)*θ/δ)

/-- Lower bound for the rate of the best rule at θ. -/
def _root_.OracleCount.OneCut.fewest (G : ℝ → ℝ) (δ θ : ℝ) : ℝ :=
  (G θ-G ((1-δ)*θ))*((1-δ)*θ/δ)

/-- The best rule at θ has a rate between `fewest` and `most`. -/
theorem attains (hθ : 0 < θ) (hδ : 0 < δ) (hδ' : δ < 1) (h2 : (1+δ)*θ ≤ θ₂)
    (hr : most G δ θ ≤ r) : D₀-G θ-fewest G δ θ/θ ∈ attainable P r := by
  intro ε hε
  have hm : 0 < 1-δ := by linarith
  have t1 : θ ≤ θ₂ := by nlinarith
  have t2 : (1-δ)*θ ≤ θ₂ := by nlinarith
  set a := (1+δ)*θ/δ
  set b := (1-δ)*θ/δ
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  set e := ε/(1+2*a+2*b/θ) with he
  have hs : 0 < 1+2*a+2*b/θ := by positivity
  have he0 : 0 < e := div_pos hε hs
  have he1 : e+e*(2*a)+e*(2*b/θ) = ε := by
    have : e*(1+2*a+2*b/θ) = ε := div_mul_cancel₀ _ hs.ne'
    linarith
  filter_upwards [h.up θ hθ t1 e he0,h.low ((1+δ)*θ) (by positivity) h2 e he0,
    h.low ((1-δ)*θ) (by positivity) t2 e he0,scale_top.eventually (eventually_gt_atTop 0)]
    with n ⟨B,L,hf,hu⟩ l1 l2 hn
  have k1 := l1 B L hf
  have k2 := l2 B L hf
  set m := widthScale n
  set i := B/m with hi
  have hB : B = m*i := by rw [hi]; field_simp
  have f0 : B/(θ*m) = i/θ := by rw [hi]; field_simp
  have f1 : B/((1+δ)*θ*m) = i/θ-i/a := by rw [hi]; simp only [a]; field_simp; ring
  have f2 : B/((1-δ)*θ*m) = i/θ+i/b := by rw [hi]; simp only [b]; field_simp; ring
  rw [f0] at hu
  rw [f1] at k1
  rw [f2] at k2
  have g1 : i ≤ most G δ θ+2*e*a := by
    have : i/a ≤ G ((1+δ)*θ)-G θ+2*e := by linarith
    rw [div_le_iff₀ ha] at this
    unfold most; nlinarith
  have g2 : fewest G δ θ-2*e*b ≤ i := by
    have : G θ-G ((1-δ)*θ)-2*e ≤ i/b := by linarith
    rw [le_div_iff₀ hb] at this
    unfold fewest; nlinarith
  have p1 : 0 ≤ e*(2*a) := by positivity
  have p2 : 0 ≤ e*(2*b/θ) := by positivity
  refine h.mono hf ?_ ?_
  · rw [hB]
    exact mul_le_mul_of_nonneg_left (by linarith) hn.le
  · have g3 := div_le_div_of_nonneg_right g2 hθ.le
    have g4 : (fewest G δ θ-2*e*b)/θ = fewest G δ θ/θ-e*(2*b/θ) := by ring
    rw [g4] at g3
    linarith

omit h in
theorem _root_.OracleCount.OneCut.scaled {G : ℝ → ℝ} {c : ℝ}
    (h : Tendsto (fun θ => G θ/θ^2) (𝓝[>] 0) (𝓝 c)) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun θ => G (s*θ)/θ^2) (𝓝[>] 0) (𝓝 (s^2*c)) := by
  have l : Tendsto (fun θ : ℝ => s*θ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have : Tendsto (fun θ : ℝ => s*θ) (𝓝 0) (𝓝 (s*0)) := tendsto_id.const_mul _
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ hθ using mul_pos hs hθ
  refine ((h.comp l).const_mul (s^2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have : (0:ℝ) < θ := hθ
  simp only [Function.comp_apply]
  field_simp

theorem most_limit (hδ : 0 < δ) :
    Tendsto (fun θ => most G δ θ/θ^3) (𝓝[>] 0) (𝓝 (c*((2+δ)*(1+δ)))) := by
  have l := ((scaled h.lim (show 0 < 1+δ by linarith)).sub h.lim).mul_const ((1+δ)/δ)
  have e : ((1+δ)^2*c-c)*((1+δ)/δ) = c*((2+δ)*(1+δ)) := by field_simp; ring
  rw [e] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have : (0:ℝ) < θ := hθ
  unfold most; field_simp

theorem fewest_limit (hδ : 0 < δ) (hδ' : δ < 1) :
    Tendsto (fun θ => (G θ+fewest G δ θ/θ)/θ^2) (𝓝[>] 0) (𝓝 (c*(1+(2-δ)*(1-δ)))) := by
  have l := h.lim.add ((h.lim.sub (scaled h.lim (show 0 < 1-δ by linarith))).mul_const ((1-δ)/δ))
  have e : c+(c-(1-δ)^2*c)*((1-δ)/δ) = c*(1+(2-δ)*(1-δ)) := by field_simp; ring
  rw [e] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have : (0:ℝ) < θ := hθ
  unfold fewest; field_simp

/-- D₀ is attainable at every rate. -/
theorem zero_mem (hr : 0 ≤ r) : D₀ ∈ attainable P r := by
  intro ε hε
  have l1 : Tendsto (fun θ => most G (1/2) θ) (𝓝[>] 0) (𝓝 0) := by
    have l : Tendsto (fun θ : ℝ => θ^3) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun θ : ℝ => θ^3) (𝓝 0) (𝓝 (0^3)) := tendsto_id.pow 3
      rw [zero_pow (by norm_num)] at this
      exact this.mono_left nhdsWithin_le_nhds
    have l2 := (h.most_limit (δ := 1/2) (by norm_num)).mul l
    rw [mul_zero] at l2
    refine l2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    have : (0:ℝ) < θ := hθ
    field_simp
  have small : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ ∧ θ < θ₂/2 := Ioo_mem_nhdsGT (half_pos h.pos)
  obtain ⟨θ,hm,hθ,hθ'⟩ := ((l1.eventually (gt_mem_nhds (half_pos hε))).and small).exists
  set a := (1+1/2)*θ/(1/2) with ha'
  have ha : 0 < a := by positivity
  set e := ε/2/(1+2*a)
  have he0 : 0 < e := by positivity
  have he1 : e*(1+2*a) = ε/2 := div_mul_cancel₀ _ (by positivity)
  filter_upwards [h.up θ hθ (by linarith) e he0,
    h.low ((1+1/2)*θ) (by positivity) (by linarith) e he0,
    scale_top.eventually (eventually_gt_atTop 0)] with n ⟨B,L,hf,hu⟩ l1 hn
  have k1 := l1 B L hf
  set m := widthScale n
  set i := B/m with hi
  have hB : B = m*i := by rw [hi]; field_simp
  have f0 : B/(θ*m) = i/θ := by rw [hi]; field_simp
  have f1 : B/((1+1/2)*θ*m) = i/θ-i/a := by rw [hi]; simp only [a]; field_simp; ring
  rw [f0] at hu
  rw [f1] at k1
  have p1 : 0 < e*(2*a) := by positivity
  have g1 : i ≤ most G (1/2) θ+2*e*a := by
    have : i/a ≤ G ((1+1/2)*θ)-G θ+2*e := by linarith
    rw [div_le_iff₀ ha] at this
    rw [show most G (1/2) θ = (G ((1+1/2)*θ)-G θ)*a from rfl]
    linarith
  have hi0 : 0 ≤ i := div_nonneg (h.nats hf) hn.le
  refine h.mono hf ?_ ?_
  · rw [hB]; exact mul_le_mul_of_nonneg_left (by nlinarith) hn.le
  · have := div_nonneg hi0 hθ.le
    have := h.gain θ hθ (by linarith)
    nlinarith

theorem bdd (r : ℝ) : BddBelow (attainable P r) :=
  ⟨_,fun _ hR => h.below h.pos le_rfl hR⟩

theorem profile_ge (hr : 0 ≤ r) (hθ : 0 < θ) (hθ' : θ ≤ θ₂) : D₀-G θ-r/θ ≤ profile P r :=
  le_csInf ⟨_,h.zero_mem hr⟩ fun _ hR => h.below hθ hθ' hR

theorem profile_le (hr : 0 ≤ r) : profile P r ≤ D₀ := csInf_le (h.bdd r) (h.zero_mem hr)

/-- No information, no gain. -/
theorem zero : profile P 0 = D₀ := by
  refine le_antisymm (h.profile_le le_rfl) ?_
  have l : Tendsto (fun θ : ℝ => θ^2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun θ : ℝ => θ^2) (𝓝 0) (𝓝 (0^2)) := tendsto_id.pow 2
    rw [zero_pow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have l2 := (h.lim.mul l).const_sub D₀
  rw [mul_zero,sub_zero] at l2
  refine le_of_tendsto l2 ?_
  filter_upwards [Ioo_mem_nhdsGT h.pos] with θ ⟨h1,h2⟩
  have := h.profile_ge le_rfl h1 h2.le
  rw [zero_div,sub_zero] at this
  rwa [div_mul_cancel₀ _ (by positivity)]

omit h in
theorem _root_.OracleCount.OneCut.power_small {s : ℝ} (hs : 0 < s) :
    Tendsto (fun r : ℝ => s*r^(1/3:ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have := ((continuous_rpow_const (q := (1/3:ℝ)) (by norm_num)).const_mul s).tendsto 0
    rw [Real.zero_rpow (by norm_num),mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hs (rpow_pos_of_pos hr _)

/-- **The curve at small rates.** -/
theorem rate : Tendsto (fun r => (D₀-profile P r)/r^(2/3:ℝ)) (𝓝[>] 0)
    (𝓝 (3*(c/4)^(1/3:ℝ))) := by
  have cube {r : ℝ} (hr : 0 < r) : (r^(1/3:ℝ))^3 = r := by
    rw [← rpow_natCast,← rpow_mul hr.le]; norm_num
  have square {r : ℝ} (hr : 0 < r) : r^(2/3:ℝ) = (r^(1/3:ℝ))^2 := by
    rw [← rpow_natCast,← rpow_mul hr.le]; norm_num
  have hc := h.nonneg
  set q := (c/4)^(1/3:ℝ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq3 : q^3 = c/4 := by
    rw [hq,← rpow_natCast,← rpow_mul (by positivity)]; norm_num
  refine tendsto_order.mpr ⟨fun K hK => ?_,fun K hK => ?_⟩
  · -- enough gain
    rcases hc.eq_or_lt with h0|h0
    · have : q = 0 := by rw [hq,← h0]; norm_num
      rw [this,mul_zero] at hK
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : (0:ℝ) < r := hr
      exact hK.trans_le (div_nonneg (sub_nonneg.mpr (h.profile_le hr'.le)) (by positivity))
    have hq1 : 0 < q := by positivity
    -- θ = s r^(1/3), with s a little less than 1/(2q)
    let s := fun δ : ℝ => (1-δ)/(2*q)
    have k1 : Tendsto (fun δ => c*(1+(2-δ)*(1-δ))*s δ^2) (𝓝[>] 0) (𝓝 (3*q)) := by
      have : Continuous fun δ => c*(1+(2-δ)*(1-δ))*s δ^2 := by simp only [s]; fun_prop
      have l := this.tendsto 0
      have e : c*(1+(2-0)*(1-0))*s 0^2 = 3*q := by
        rw [show c = 4*q^3 by linarith]; simp only [s]; field_simp; ring
      rw [e] at l
      exact l.mono_left nhdsWithin_le_nhds
    obtain ⟨δ,hδ1,hδ,hδ'⟩ := ((k1.eventually (lt_mem_nhds hK)).and
      (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).exists
    have hs : 0 < s δ := div_pos (by linarith) (by positivity)
    have hs3 : c*((2+δ)*(1+δ))*s δ^3 < 1 := by
      have e : c*((2+δ)*(1+δ))*s δ^3 = (2+δ)*(1+δ)*(1-δ)^3/2 := by
        rw [show c = 4*q^3 by linarith]; simp only [s]; field_simp; ring
      rw [e,div_lt_one two_pos]
      have d2 := mul_pos hδ hδ
      nlinarith [mul_pos d2 hδ,mul_pos d2 d2,mul_pos (mul_pos d2 d2) hδ,
        mul_pos d2 (sub_pos.mpr hδ'),mul_pos (mul_pos d2 hδ) (sub_pos.mpr hδ')]
    have l := power_small hs
    have a1 := (((h.most_limit hδ).comp l).mul_const (s δ^3)).eventually (gt_mem_nhds hs3)
    have a2 := (((h.fewest_limit hδ hδ').comp l).mul_const (s δ^2)).eventually (lt_mem_nhds hδ1)
    have a3 := l.eventually (Ioo_mem_nhdsGT (show 0 < θ₂/2 from half_pos h.pos))
    filter_upwards [a1,a2,a3,self_mem_nhdsWithin] with r b1 b2 ⟨b3,b4⟩ hr
    have hr' : (0:ℝ) < r := hr
    have hx : 0 < r^(1/3:ℝ) := rpow_pos_of_pos hr' _
    simp only [Function.comp_apply] at b1 b2
    set θ := s δ*r^(1/3:ℝ) with hθ
    have e3 : θ^3 = s δ^3*r := by rw [hθ,mul_pow,cube hr']
    have e2 : θ^2 = s δ^2*r^(2/3:ℝ) := by rw [hθ,mul_pow,square hr']
    have c1 : most G δ θ ≤ r := by
      have : most G δ θ/θ^3*s δ^3 = most G δ θ/r := by rw [e3]; field_simp
      rw [this,div_lt_one hr'] at b1
      exact b1.le
    have c2 := csInf_le (h.bdd r) (h.attains b3 hδ hδ' (by nlinarith) c1)
    refine b2.trans_le ?_
    have : (G θ+fewest G δ θ/θ)/θ^2*s δ^2 = (G θ+fewest G δ θ/θ)/r^(2/3:ℝ) := by
      rw [e2]; field_simp
    rw [this]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    change profile P r ≤ _ at c2
    linarith
  · -- not more
    obtain ⟨s,hs,hsK⟩ : ∃ s > 0, c*s^2+1/s < K := by
      rcases hc.eq_or_lt with h0|h0
      · have : q = 0 := by rw [hq,← h0]; norm_num
        rw [this,mul_zero] at hK
        refine ⟨2/K,by positivity,?_⟩
        rw [← h0,zero_mul,zero_add,one_div_div]; linarith
      · have hq1 : 0 < q := by positivity
        refine ⟨1/(2*q),by positivity,?_⟩
        have e : c*(1/(2*q))^2+1/(1/(2*q)) = 3*q := by
          rw [show c = 4*q^3 by linarith]; field_simp; ring
        rwa [e]
    have l := power_small hs
    have a1 := (((h.lim.comp l).mul_const (s^2)).add_const (1/s)).eventually (gt_mem_nhds hsK)
    have a3 := l.eventually (Ioo_mem_nhdsGT h.pos)
    filter_upwards [a1,a3,self_mem_nhdsWithin] with r b1 ⟨b3,b4⟩ hr
    have hr' : (0:ℝ) < r := hr
    have hx : 0 < r^(1/3:ℝ) := rpow_pos_of_pos hr' _
    simp only [Function.comp_apply] at b1
    have c2 := h.profile_ge hr'.le b3 b4.le
    set θ := s*r^(1/3:ℝ) with hθ
    have e2 : θ^2 = s^2*r^(2/3:ℝ) := by rw [hθ,mul_pow,square hr']
    have e1 : r/θ = 1/s*r^(2/3:ℝ) := by
      rw [square hr',div_eq_iff b3.ne',hθ]
      nth_rewrite 1 [← cube hr']
      field_simp
    have hp : 0 < r^(2/3:ℝ) := by positivity
    refine lt_of_le_of_lt ?_ b1
    rw [div_le_iff₀ hp,add_mul,← e1]
    have : G θ/θ^2*s^2*r^(2/3:ℝ) = G θ := by rw [e2]; field_simp
    rw [this]; linarith

end Priced
end OracleCount.OneCut
