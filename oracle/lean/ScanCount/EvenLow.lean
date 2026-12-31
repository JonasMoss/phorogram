import ScanCount.Even
import CountCurve.EqualBins
import Mathlib.Tactic

/-! # The lower deviation of the score of equal bins -/

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised BinNumber
open Penalised.Extreme (PrefixBudget)
open Penalised.Extreme.Fast (Dense)
open ShortBins (Chain minus)
open CountCurve (evenCuts evenCuts_wide evenCuts_len)

variable {f g : ℝ → ℝ} {c F K : ℝ} {n k : ℕ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)} {w a b z : ℝ}

theorem count_one (h : Chain w a b l) (hw : 0 < w) (z : ℝ) :
    (z < a → ShortBins.total (on (fun _ => 1) z) l = 0) ∧ ShortBins.total (on (fun _ => 1) z) l ≤ 1 := by
  induction h with
  | nil a => simp [ShortBins.total]
  | @cons a r b l h t ih =>
    obtain ⟨i1, i2⟩ := ih
    simp only [ShortBins.total_cons, on] at i1 i2 ⊢
    refine ⟨fun hz => ?_, ?_⟩
    · rw [i1 (by linarith), ite_eq_right (fun h' => absurd h'.1 hz.not_ge)]; simp
    · by_cases hz : a ≤ z ∧ z < r
      · rw [i1 hz.2, ite_eq_left hz]; simp
      · rw [ite_eq_right hz, zero_add]; exact i2

/-- One observation lowers the score of a fixed partition by little. -/
theorem fixed_step (hn : 0 < n) {v : ℝ} (hv : 0 < v) (hlen : ∀ e ∈ l, e.2 - e.1 = v)
    (hw : 0 < w) (hl : Chain w 0 1 l) (i : Fin n) (X : Fin n → ℝ) (y : ℝ) :
    (ShortBins.total (ShortBins.gain X) l - 2*com f X) -
      (ShortBins.total (ShortBins.gain (Function.update X i y)) l - 2*com f (Function.update X i y)) ≤
      2/(v*n^2) + 2/n*(|ShortBins.total (one (Function.update X i y) (X i)) l - cut1 f (X i)| +
        |ShortBins.total (one (Function.update X i y) y) l - cut1 f y|) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set Y := Function.update X i y with hY
  have h4 : ∀ e ∈ l, ShortBins.gain X e ≤ ShortBins.gain Y e + 2/n*(one Y (X i) e + -1*one Y y e) +
      1/(v*n^2)*(on (fun _ => 1) (X i) e + on (fun _ => 1) y e) := fun e he => by
    have h0 := hlen e he
    have h5 := mass_update i X y e.1 e.2
    rw [← hY] at h5
    simp only [ShortBins.gain, one, on, h0]
    set m := sampleMass Y e.1 e.2
    set m' := sampleMass X e.1 e.2
    set p : ℝ := if e.1 ≤ y ∧ y < e.2 then 1 else 0 with hp
    set q : ℝ := if e.1 ≤ X i ∧ X i < e.2 then 1 else 0 with hq
    have e1 : (if e.1 ≤ y ∧ y < e.2 then m/v else 0) = p*(m/v) := by rw [hp]; split_ifs <;> simp
    have e2 : (if e.1 ≤ X i ∧ X i < e.2 then m/v else 0) = q*(m/v) := by rw [hq]; split_ifs <;> simp
    rw [e1, e2]
    have h6 : m' = m - (p-q)/n := by linarith
    have h7 : (p-q)^2 ≤ q + p := by rw [hp, hq]; split_ifs <;> norm_num
    have e3 : m^2/v + 2/n*(q*(m/v) + -1*(p*(m/v))) + 1/(v*n^2)*(q+p) =
        (m^2 - 2*m*((p-q)/n) + (q+p)/n^2)/v := by field_simp; ring
    rw [h6, e3]
    gcongr
    have : (p-q)^2/(n:ℝ)^2 ≤ (q+p)/n^2 := by gcongr
    calc (m - (p-q)/n)^2 = m^2 - 2*m*((p-q)/n) + (p-q)^2/n^2 := by ring
      _ ≤ _ := by linarith
  have h5 := total_mono h4
  rw [total_add, total_add, total_mul, total_mul, total_add, total_add, total_mul] at h5
  have c1 := (count_one hl hw (X i)).2
  have c2 := (count_one hl hw y).2
  have h6 := com_update hn f i X y
  rw [← hY] at h6
  set S1 := ShortBins.total (one Y (X i)) l
  set S2 := ShortBins.total (one Y y) l
  have a1 := le_abs_self (S1 - cut1 f (X i))
  have a2 := neg_abs_le (S2 - cut1 f y)
  have h8 : 1/(v*(n:ℝ)^2)*(ShortBins.total (on (fun _ => 1) (X i)) l + ShortBins.total (on (fun _ => 1) y) l) ≤
      1/(v*n^2)*2 := by gcongr; linarith
  have h9 : 2/n*(S1 + -1*S2) + 2*((cut1 f y - cut1 f (X i))/n) ≤
      2/n*(|S1 - cut1 f (X i)| + |S2 - cut1 f y|) := by
    have : 2/n*(S1 + -1*S2) + 2*((cut1 f y - cut1 f (X i))/n) =
        2/n*((S1 - cut1 f (X i)) - (S2 - cut1 f y)) := by ring
    rw [this]; gcongr; linarith
  have e4 : 1/(v*(n:ℝ)^2)*2 = 2/(v*n^2) := by ring
  rw [h6]
  linarith

/-- The mean squared error of equal bins. -/
theorem Reg.even_noise (h : Reg f g c F K) (hn : 0 < n) (hk : 0 < k) (hw : 0 < w) (hl : Chain w 0 1 l)
    (hlen : ∀ e ∈ l, e.2 - e.1 = 1/(k:ℝ)) (hlk : l.length = k) :
    Integrable (fun X => ShortBins.total (ShortBins.noise f X) l) (sampleLaw f n) ∧
      ((k:ℝ)-F)/n ≤ ∫ X, ShortBins.total (ShortBins.noise f X) l ∂sampleLaw f n := by
  have hprob := h.dens.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hF := h.F_pos
  have hin := Chain.mem hl hw
  have hi : ∀ e ∈ l, Integrable (fun X => ShortBins.noise f X e) (sampleLaw f n) ∧
      ∫ X, ShortBins.noise f X e ∂sampleLaw f n =
        k/n*((prim f e.2 - prim f e.1)*(1-(prim f e.2 - prim f e.1))) := fun e he => by
    obtain ⟨q1, q2, q3⟩ := hin e he
    have q4 : e.1 ≤ e.2 := by linarith
    constructor
    · exact ((h.dens.mass_var (n := n) hn q1 q4 q3).1).div_const _
    · simp only [ShortBins.noise, hlen e he]
      rw [integral_div]
      change (∫ X, massErr f X e.1 e.2 ^ 2 ∂iidLaw (densLaw f) n)/_ = _
      rw [mass_var_eq h.dens hn q1 q4 q3]; field_simp
  obtain ⟨i1, i2⟩ := int_total l fun e he => (hi e he).1
  refine ⟨i1, ?_⟩
  rw [i2]
  have h1 : ShortBins.total (fun e => k/n*((1-F/k)*(prim f e.2 - prim f e.1))) l ≤
      ShortBins.total (fun e => ∫ X, ShortBins.noise f X e ∂sampleLaw f n) l := by
    refine total_mono fun e he => ?_
    obtain ⟨q1, q2, q3⟩ := hin e he
    have q4 : e.1 ≤ e.2 := by linarith
    have q5 := h.slopes _ _ q1 q4 q3
    rw [hlen e he] at q5
    have q6 : 0 ≤ prim f e.2 - prim f e.1 := le_trans (by have := h.c_pos; positivity) q5.1
    rw [(hi e he).2]
    have q7 : prim f e.2 - prim f e.1 ≤ F/k := q5.2.trans (le_of_eq (by ring))
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) q6
  refine le_trans (le_of_eq ?_) h1
  have h2 : ∀ {a b : ℝ} {l : List (ℝ × ℝ)}, Chain w a b l →
      ShortBins.total (fun e => prim f e.2 - prim f e.1) l = prim f b - prim f a := by
    intro a b l hl
    induction hl with
    | nil a => simp [ShortBins.total]
    | cons _ _ ih => rw [ShortBins.total_cons, ih]; ring
  have h3 : prim f 1 - prim f 0 = 1 := by
    rw [prim_sub h.dens.cont]; exact h.dens.mass
  rw [total_mul, total_mul, h2 hl, h3]
  field_simp

theorem even_list (hk : 0 < k) (hkw : k*w ≤ 1) (hw : 0 < w) : ∃ l, Chain w 0 1 l ∧ l.length = k ∧
    (∀ e ∈ l, e.2 - e.1 = 1/(k:ℝ)) ∧
    ∀ φ : ℝ × ℝ → ℝ, ∑ j : Fin k, φ (evenCuts k j.castSucc, evenCuts k j.succ) = ShortBins.total φ l := by
  obtain ⟨l, l1, l2, l3⟩ := ShortBins.of_cuts (evenCuts_wide hk hkw)
  refine ⟨l, l1, l2, fun e he => ?_, l3⟩
  have h1 := l3 fun e => |e.2 - e.1 - 1/(k:ℝ)|
  rw [Finset.sum_eq_zero fun j _ => by simp only; rw [evenCuts_len hk, sub_self, abs_zero]] at h1
  have h2 : |e.2 - e.1 - 1/(k:ℝ)| ≤ ShortBins.total (fun e => |e.2 - e.1 - 1/(k:ℝ)|) l :=
    List.single_le_sum (fun x hx => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
      exact abs_nonneg _) _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  rw [← h1] at h2
  linarith [abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _))]

/-- The gain of a partition less twice the common part. -/
def net (f : ℝ → ℝ) (X : Fin n → ℝ) (l : List (ℝ × ℝ)) : ℝ :=
  ShortBins.total (ShortBins.gain X) l - 2*com f X

/-- **Equal bins.** -/
theorem Reg.even_low (h : Reg f g c F K) {w : ℕ → ℝ} (hw : Dense w) : ∃ B > 0, ∀ᶠ n : ℕ in atTop,
    ∀ k : ℕ, dd w n ≤ k → k*w n ≤ 1 → ∃ l, Chain (w n) 0 1 l ∧ l.length = k ∧
      (∀ e ∈ l, e.2 - e.1 = 1/(k:ℝ)) ∧ ShortBins.total (ShortBins.bias f) l ≤ K^2/k^2 ∧
      Integrable (fun X : Fin n → ℝ => net f X l) (sampleLaw f n) ∧
      Integrable (fun X : Fin n → ℝ => (max ((∫ X', net f X' l ∂sampleLaw f n) - net f X l) 0)^4) (sampleLaw f n) ∧
        ∫ X, (max ((∫ X', net f X' l ∂sampleLaw f n) - net f X l) 0)^4 ∂sampleLaw f n ≤
          B*(k*Real.log n/n^2)^2 := by
  have hF := h.F_pos
  have hK := h.K_pos
  have hprob := h.dens.prob
  obtain ⟨A, hA, hall⟩ := h.fourth_of hw
  obtain ⟨B, hB, hB2⟩ := hall (K^2+2*F) (by positivity)
  refine ⟨B, hB, ?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hB2, wide_enough hw 1, (dd_top hw).eventually_gt_atTop 0, eventually_ge_atTop 2,
    hlog.eventually_ge_atTop 1, hw.positive] with n hn b1 b5 hn' b6 hw0 k hk hkw
  have hn1 : 0 < n := by omega
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  have hn2 : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hk0 : (0:ℝ) < k := b5.trans_le hk
  have hk1 : 0 < k := by exact_mod_cast hk0
  have hkn : (k:ℝ) ≤ n := by
    calc (k:ℝ) ≤ k*(n*w n) := le_mul_of_one_le_right hk0.le (by linarith)
      _ = n*(k*w n) := by ring
      _ ≤ n := mul_le_of_le_one_right hn0.le hkw
  obtain ⟨l, l1, l2, l3, l4⟩ := even_list hk1 hkw hw0
  have hW : WideCuts (w n) (evenCuts k) := evenCuts_wide hk1 hkw
  have hbias : ShortBins.total (ShortBins.bias f) l ≤ K^2/k^2 := by
    have h1 : ShortBins.total (ShortBins.bias f) l ≤ ShortBins.total (fun _ => K^2/k^3) l := by
      refine total_mono fun e he => ?_
      obtain ⟨q1, q2, q3⟩ := Chain.mem l1 hw0 e he
      have h3 := h.bias_top (a := e.1) (b := e.2) q1 (by linarith) q3
      rw [l3 e he] at h3
      exact h3.trans (le_of_eq (by field_simp))
    refine h1.trans (le_of_eq ?_)
    rw [const_total, l2]; field_simp
  have hg : ∀ X : Fin n → ℝ, minus (fun _ => evenCuts k) X = ShortBins.total (ShortBins.gain X) l := fun X => by
    unfold minus; rw [ShortBins.gain_cuts (hW.cuts hw0) X, l4]
  have hh : ∀ (X : Fin n → ℝ) z, hgt X (evenCuts k) z = ShortBins.total (one X z) l := fun X z => l4 _
  have hbd : ∀ X : Fin n → ℝ, |net f X l| ≤ n*(1+2*F+2*F^2) := fun X => by
    have h1 := ShortBins.gain_le hw0 hW X
    rw [ShortBins.gain_cuts (hW.cuts hw0) X, l4] at h1
    have h2 := abs_le.mp (h.com_bound hn1 X)
    have h3 : (F+F^2) ≤ n*(F+F^2) := le_mul_of_one_le_left (by positivity) hn2
    have h4 : 1/w n ≤ n := by rw [div_le_iff₀ hw0]; linarith
    unfold net
    rw [abs_le]; constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hgm : Measurable fun X : Fin n → ℝ => ShortBins.total (ShortBins.gain X) l := by
    have e : (fun X : Fin n → ℝ => ShortBins.total (ShortBins.gain X) l) = fun X => ∑ j : Fin k,
        ShortBins.gain X (evenCuts k j.castSucc, evenCuts k j.succ) := funext fun X => (l4 _).symm
    rw [e]
    exact Finset.measurable_sum _ fun j _ =>
      ((mass_meas measurable_const measurable_const).pow_const 2).div_const _
  have hm : Measurable fun X : Fin n → ℝ => net f X l := hgm.sub ((com_meas h.cut1_meas).const_mul 2)
  have hi : Integrable (fun X : Fin n → ℝ => net f X l) (sampleLaw f n) :=
    Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hbd)
  set m := ∫ X', net f X' l ∂sampleLaw f n with hmdef
  have key := hn k (fun _ => evenCuts k) (fun X => -net f X l) (2/((1/(k:ℝ))*n^2)) measurable_const hm.neg (fun _ => hW)
    (fun X => by rw [abs_neg]; exact hbd X) (by positivity) ?_ hk hkw (fun i X y => ?_) fun X l' hX hT hnk m1 m2 m3 => ?_
  · have e : (fun X : Fin n → ℝ => (max (-net f X l - ∫ X', -net f X' l ∂sampleLaw f n) 0)^4) =
        fun X => (max (m - net f X l) 0)^4 := by
      funext X; rw [integral_neg]; congr 2; ring
    rw [e] at key
    refine ⟨l, l1, l2, l3, hbias, hi, ?_, key⟩
    have hm1 : |m| ≤ n*(1+2*F+2*F^2) := by
      have := norm_integral_le_of_norm_le_const (μ := sampleLaw f n) (f := fun X => net f X l)
        (C := n*(1+2*F+2*F^2)) (ae_of_all _ hbd)
      simpa using this
    refine Integrable.of_bound (((hm.const_sub m).max measurable_const).pow_const 4).aestronglyMeasurable
      ((2*(n*(1+2*F+2*F^2)))^4) (ae_of_all _ fun X => ?_)
    have h1 : 0 ≤ max (m - net f X l) 0 := le_max_right _ _
    rw [Real.norm_of_nonneg (pow_nonneg h1 4)]
    refine pow_le_pow_left₀ h1 (max_le ?_ (by positivity)) 4
    linarith [(abs_le.mp hm1).2, (abs_le.mp (hbd X)).1]
  · have : (2/((1/(k:ℝ))*n^2))^2*n = 4*(k*k/n^2)*(1/n) := by field_simp; ring
    rw [this]
    calc 4*((k:ℝ)*k/(n:ℝ)^2)*(1/n) ≤ 4*((k:ℝ)*n/(n:ℝ)^2)*(1/n) := by gcongr
      _ = 4*((k:ℝ)*1/(n:ℝ)^2) := by field_simp
      _ ≤ _ := by gcongr
  · have h1 := fixed_step (f := f) hn1 (show 0 < 1/(k:ℝ) by positivity) l3 hw0 l1 i X y
    unfold eff
    rw [hh, hh, Function.update_self]
    unfold net
    linarith
  · have hk1' : ∀ φ, ShortBins.total φ l' = ShortBins.total φ l := fun φ => by rw [← m3, l4]
    rw [hk1', hk1']
    have h1 := h.good_noise hn1 hw0 (by linarith) hX l1
    rw [l2] at h1
    set T := A*Real.log n
    have h2 : F*(T+1)/n*k ≤ 2*F*(k*T/n) := by
      calc F*(T+1)/n*k ≤ F*(T+T)/n*k := by gcongr
        _ = _ := by ring
    have h3 : K^2/(k:ℝ)^2 ≤ K^2*(k*T/n) := by
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
      rw [div_le_div_iff₀ (by positivity) hn0, one_mul]; linarith
    linarith

end OracleCount.ScanCount
