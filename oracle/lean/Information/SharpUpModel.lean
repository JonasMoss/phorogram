module

public import Information.SharpUpMenu
public import Information.DuoModel
import Mathlib.Tactic

@[expose] public section

/-! # The gain of labelled menus in the limit of long blocks -/

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace OracleCount.Information
open SharpRisk GeneralPilot
variable {f g : ℝ → ℝ} {T ν : ℕ}

/-- The equal partition into B+1 bins. -/
def gridLayout (ν B : ℕ) : Layout ν :=
  ⟨B+1, B.succ_pos, fun _ c => ∑ j ∈ Finset.range (B+1), c j (j+1), fun _ => by
    induction B+1 with
    | zero => simpa using Route.nil (u := 0)
    | succ m ih => simpa only [Finset.sum_range_succ] using ih.snoc m.lt_succ_self⟩

theorem gridLayout_risk (ν B : ℕ) (a : ℝ) {b : ℝ} (T : ℕ) :
    (gridLayout ν B).risk a b T ≤ a^2*(T:ℝ)^3/(12*((B:ℝ)+1)^2) + b*((B:ℝ)+1) := by
  have h := ((gridLayout ν B).hF 0).integrable (μ := gaussLaw)
    (c := modelCost a b ((T:ℝ)/(gridLayout ν B).k)) fun i j _ _ => modelCost_integrable _ _ _ _ _
  refine (integral_mono (bestCost_integrable (gridLayout ν B).hF
    fun i j _ _ => modelCost_integrable _ _ _ _ _) h.1 fun γ => bestCost_le _ _ 0).trans ?_
  rw [h.2]
  change ∑ j ∈ Finset.range (B+1),
    ∫ γ, modelCost a b ((T:ℝ)/((B+1:ℕ):ℝ)) γ j (j+1) ∂gaussLaw ≤ _
  rw [Finset.sum_congr rfl fun j _ => modelCost_mean a b _ (Nat.lt_succ_self j)]
  refine le_of_eq ?_
  simp
  field_simp

/-- Gain constant for ν+1 candidates. -/
def gainC (ε : ℝ) (ν : ℕ) : ℝ := (1-ε)*(√(2/3)*emax ν)

/-- All layouts used below. -/
theorem exists_layouts {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ des : ∀ ν : ℕ, ℕ → Layout ν, (∀ ν, des ν 0 = oneLayout ν) ∧
      (∀ ν B, des ν (2*B+1) = gridLayout ν B) ∧
      ∀ ν, ∃ D Q M₀ : ℕ, 0 < D ∧ ∀ M ≥ M₀, ∀ (a b : ℝ) (T : ℕ), 0 ≤ b →
        (des ν (2*M+2)).risk a b T ≤
          a^2*(T:ℝ)^3/(12*((D:ℝ)*M)^2) + b*((D:ℝ)*M + Q - gainC ε ν*√((D:ℝ)*M)) := by
  have key (ν : ℕ) : ∃ D Q M₀ : ℕ, 0 < D ∧ ∀ M ≥ M₀, ∃ L : Layout ν, ∀ (a b : ℝ) (T : ℕ), 0 ≤ b →
      L.risk a b T ≤
        a^2*(T:ℝ)^3/(12*((D:ℝ)*M)^2) + b*((D:ℝ)*M + Q - gainC ε ν*√((D:ℝ)*M)) := by
    rcases (emax_nonneg ν).eq_or_lt with h | h
    · refine ⟨1,0,1,one_pos,fun M hM => ⟨gridLayout ν (M-1),fun a b T hb => ?_⟩⟩
      have h1 := gridLayout_risk ν (M-1) a (b := b) T
      have h2 : ((M-1:ℕ):ℝ)+1 = M := by exact_mod_cast Nat.sub_add_cancel hM
      rw [h2] at h1
      simpa [gainC, ← h] using h1
    · have h0 : 0 < √(2/3:ℝ)*emax ν := by positivity
      obtain ⟨D,Q,M₀,hD,hM⟩ := shift_design ν (l := gainC ε ν)
        (mul_nonneg (by linarith) h0.le) (by unfold gainC; nlinarith)
      refine ⟨D,Q,M₀,hD,fun M hM' => ?_⟩
      obtain ⟨k,hk,F,hF,hr⟩ := hM M hM'
      exact ⟨⟨k,hk,F,hF⟩,hr⟩
  choose D Q M₀ hD hL using key
  classical
  let des (ν β : ℕ) : Layout ν := if β = 0 then oneLayout ν else
    if β % 2 = 1 then gridLayout ν (β/2) else
      if h : M₀ ν ≤ β/2-1 then (hL ν (β/2-1) h).choose else oneLayout ν
  refine ⟨des, fun ν => by simp [des], fun ν B => ?_, fun ν => ⟨D ν,Q ν,M₀ ν,hD ν,fun M hM => ?_⟩⟩
  · have h1 : (2*B+1) % 2 = 1 := by omega
    have h2 : (2*B+1)/2 = B := by omega
    simp only [des, h1, h2]
    simp
  · have h1 : (2*M+2) % 2 ≠ 1 := by omega
    have h2 : (2*M+2)/2-1 = M := by omega
    have e : des ν (2*M+2) = (hL ν M hM).choose := by
      simp only [des, h1, h2, hM]
      simp
    rw [e]
    exact (hL ν M hM).choose_spec

theorem target_opt {a b : ℝ} (ha : a ≠ 0) (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ target a b = a^2/12*t^2 + b/t ∧ b/t = 2/3*target a b := by
  let t := (6*b/a^2)^(1/3:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have ht3 : t^3 = 6*b/a^2 := by
    rw [show t = _ from rfl, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 6*b/a^2)]
    norm_num
  have hfirst : a^2/12*t^2 = b/(2*t) := by
    field_simp
    field_simp at ht3
    linarith
  have h6 : ((6:ℝ)^(1/3:ℝ))^3 = 6 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 6)]; norm_num
  have hpow : ((b * |a|)^(2/3:ℝ))^3 = b^2*a^2 := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ b*|a|)]
    norm_num [mul_pow]
  have key : target a b = 3*b/(2*t) := by
    apply (pow_left_inj₀ (by unfold target classicalK; positivity) (by positivity)
      (by decide : 3 ≠ 0)).mp
    rw [target, classicalK, mul_pow, div_pow, mul_pow, h6, hpow, div_pow,
      mul_pow, mul_pow, ht3]
    field_simp
  refine ⟨t,ht,?_,?_⟩
  · rw [key, hfirst]; field_simp; ring
  · rw [key]; field_simp

/-- The weight that a unit of log menu size gets. -/
def weight (a b : ℝ) : ℝ := 2/3*(b*target a b)

/-- Number of layouts searched for blocks of length T. -/
def layouts (T : ℕ) : ℕ := 2*T^2+2

section family
variable {des : ∀ ν : ℕ, ℕ → Layout ν}

theorem labRisk_round (h1 : ∀ ν B, des ν (2*B+1) = gridLayout ν B) (ν : ℕ) (a : ℝ) {b : ℝ}
    (hb : 0 ≤ b) (hT : 0 < T) :
    labRisk des (layouts T) ν a b T / T ≤ target a b + 2*b/T + a^2/(12*T^2) := by
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  have key {κ : ℕ} (hκ : κ < T^2) {u : ℝ}
      (h : a^2*((T:ℝ)/(κ+1))^2/12 + b*(κ+1)/T ≤ u) : labRisk des (layouts T) ν a b T / T ≤ u := by
    rw [div_le_iff₀ hT']
    have h2 := gridLayout_risk ν κ a (b := b) T
    rw [← h1] at h2
    refine ((least_le (β := 2*κ+1) _ (by unfold layouts; omega)).trans h2).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h hT'.le))
    field_simp
  have hT2 : 0 < T^2 := by positivity
  have hlast : ((T^2-1:ℕ):ℝ)+1 = (T:ℝ)^2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hbT : 0 ≤ b/T := by positivity
  have hat : 0 ≤ a^2/(12*(T:ℝ)^2) := by positivity
  have e2 : 2*b/T = b/T + b/T := by ring
  rcases hb.eq_or_lt with rfl | hb'
  · refine key (κ := T^2-1) (by omega) ?_
    rw [hlast]
    apply le_of_eq
    simp [target]; field_simp
  by_cases ha : a = 0
  · subst ha
    refine key hT2 ?_
    simp [target]
    rw [e2]; linarith
  obtain ⟨t,ht,hopt⟩ := target_optimal_width ha hb'
  have hbt : b*((T:ℝ)/t)/T = b/t := by field_simp
  by_cases hbig : (T:ℝ)/t < T^2
  · have hj : (⌊(T:ℝ)/t⌋₊:ℝ) ≤ T/t := Nat.floor_le (by positivity)
    refine key (κ := ⌊(T:ℝ)/t⌋₊) (by exact_mod_cast hj.trans_lt hbig) ?_
    have hu : (T:ℝ)/(⌊(T:ℝ)/t⌋₊+1 : ℝ) ≤ t := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact ((div_lt_iff₀ ht).mp (Nat.lt_floor_add_one ((T:ℝ)/t))).le
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) (sq_nonneg a)
    have h2 : b*((⌊(T:ℝ)/t⌋₊:ℝ)+1)/T ≤ b*((T:ℝ)/t+1)/T := by gcongr
    have h3 : b*((T:ℝ)/t+1)/T = b/t + b/T := by rw [← hbt]; ring
    rw [hopt, e2]; linarith
  · push Not at hbig
    refine key (κ := T^2-1) (by omega) ?_
    rw [hlast, hopt, e2]
    have h1 : a^2*((T:ℝ)/(T:ℝ)^2)^2/12 = a^2/(12*(T:ℝ)^2) := by field_simp
    have h2 : b*(T:ℝ)^2/T ≤ b*((T:ℝ)/t)/T := by gcongr
    rw [h1]
    have : 0 ≤ a^2/12*t^2 := by positivity
    linarith

/-- Scaled gain over the classical constant, with room for rounding. -/
def slack (des : ∀ ν : ℕ, ℕ → Layout ν) (T ν : ℕ) (a b : ℝ) : ℝ :=
  √(T:ℝ) * (target a b + 2*b/T + a^2/(12*T^2) - labRisk des (layouts T) ν a b T / T)

theorem slack_nonneg (h1 : ∀ ν B, des ν (2*B+1) = gridLayout ν B) (ν : ℕ) (a : ℝ) {b : ℝ}
    (hb : 0 ≤ b) (hT : 0 < T) : 0 ≤ slack des T ν a b :=
  mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (labRisk_round h1 ν a hb hT))

theorem slack_ge {ε : ℝ} (hε1 : ε < 1) (h1 : ∀ ν B, des ν (2*B+1) = gridLayout ν B) {ν : ℕ}
    (h2 : ∃ D Q M₀ : ℕ, 0 < D ∧ ∀ M ≥ M₀, ∀ (a b : ℝ) (T : ℕ), 0 ≤ b →
      (des ν (2*M+2)).risk a b T ≤
        a^2*(T:ℝ)^3/(12*((D:ℝ)*M)^2) + b*((D:ℝ)*M + Q - gainC ε ν*√((D:ℝ)*M)))
    (a : ℝ) {b : ℝ} (hb : 0 ≤ b) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℕ in atTop, gainC ε ν*√(weight a b) - η ≤ slack des T ν a b := by
  by_cases h0 : a = 0 ∨ b = 0
  · have hw : weight a b = 0 := by rcases h0 with rfl | rfl <;> simp [weight, target]
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [hw]; simp only [Real.sqrt_zero, mul_zero]
    linarith [slack_nonneg h1 ν a hb hT]
  push Not at h0
  have hb0 : 0 < b := lt_of_le_of_ne hb h0.2.symm
  obtain ⟨t,ht,hopt,hw⟩ := target_opt h0.1 hb0
  have hwt : √(weight a b) = b/√t := by
    rw [Real.sqrt_eq_iff_eq_sq (by unfold weight target classicalK; positivity) (by positivity),
      div_pow, Real.sq_sqrt ht.le, weight]
    calc _ = b*(2/3*target a b) := by ring
      _ = _ := by rw [← hw]; ring
  obtain ⟨D,Q,M₀,hD,hr⟩ := h2
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have hl : 0 ≤ gainC ε ν := by
    have := emax_nonneg ν
    unfold gainC
    exact mul_nonneg (by linarith) (by positivity)
  have hT1 := (tendsto_natCast_atTop_atTop (R := ℝ))
  have hT2 := Real.tendsto_sqrt_atTop.comp hT1
  filter_upwards [eventually_gt_atTop 0, hT1.eventually_ge_atTop (M₀*(t*D)),
    hT1.eventually_ge_atTop (1/(t*D)+1),
    hT2.eventually_ge_atTop (b*(D+Q)/η)] with T hT k1 k2 k3
  have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0:ℝ) < T := by linarith
  simp only [Function.comp] at k3
  let M := ⌊(T:ℝ)/(t*D)⌋₊+1
  have m1 : (T:ℝ)/(t*D) < M := by exact_mod_cast Nat.lt_floor_add_one ((T:ℝ)/(t*D))
  have m2 : (M:ℝ) ≤ T/(t*D)+1 := by
    simp only [M]; push_cast; gcongr; exact Nat.floor_le (by positivity)
  have hM0 : M₀ ≤ M := by
    have : (M₀:ℝ) ≤ T/(t*D) := by rw [le_div_iff₀ (by positivity)]; exact k1
    exact_mod_cast this.trans m1.le
  have hMT : M ≤ T^2 := by
    have h3 : (T:ℝ)/(t*D) + 1 ≤ T*(1/(t*D)+1) := by
      rw [mul_add, mul_one_div]; linarith
    have h4 : (T:ℝ)*(1/(t*D)+1) ≤ T*T := mul_le_mul_of_nonneg_left k2 hT0.le
    have : (M:ℝ) ≤ (T:ℝ)^2 := by rw [pow_two]; linarith
    exact_mod_cast this
  let W : ℝ := (D:ℝ)*M
  have w1 : (T:ℝ)/t ≤ W := by
    have := mul_le_mul_of_nonneg_left m1.le hD'.le
    refine le_trans (le_of_eq ?_) this
    field_simp
  have w2 : W ≤ T/t + D := by
    have := mul_le_mul_of_nonneg_left m2 hD'.le
    refine this.trans (le_of_eq ?_)
    field_simp
  have hW : 0 < W := lt_of_lt_of_le (by positivity) w1
  have hrisk : labRisk des (layouts T) ν a b T ≤
      a^2*(T:ℝ)^3/(12*W^2) + b*(W + Q - gainC ε ν*√W) :=
    (least_le (β := 2*M+2) _ (by unfold layouts; omega)).trans (hr M hM0 a b T hb)
  have e1 : a^2*(T:ℝ)^3/(12*W^2) ≤ T*(a^2/12*t^2) := by
    have : (T:ℝ)/W ≤ t := by
      rw [div_le_iff₀ hW]; rw [div_le_iff₀ ht] at w1; linarith
    have h3 := pow_le_pow_left₀ (by positivity) this 2
    calc _ = (T:ℝ)*(a^2/12*((T:ℝ)/W)^2) := by field_simp
      _ ≤ _ := by gcongr
  have e2 : √(T:ℝ)/√t ≤ √W := by
    rw [← Real.sqrt_div hT0.le]; exact Real.sqrt_le_sqrt w1
  have e3 : labRisk des (layouts T) ν a b T ≤
      T*target a b + b*(D+Q) - gainC ε ν*(b*(√(T:ℝ)/√t)) := by
    have h3 : b*W ≤ b*(T/t+D) := mul_le_mul_of_nonneg_left w2 hb
    have h4 := mul_le_mul_of_nonneg_left e2 (mul_nonneg hl hb)
    have h5 : (T:ℝ)*(b/t) = b*(T/t) := by ring
    rw [hopt, mul_add, h5]
    nlinarith
  have hs : 0 < √(T:ℝ) := Real.sqrt_pos.mpr hT0
  have hss : √(T:ℝ)*√T = T := Real.mul_self_sqrt hT0.le
  have e4 : b*(D+Q)/√(T:ℝ) ≤ η := by
    rw [div_le_iff₀ hs, mul_comm η]; exact (div_le_iff₀ hη).mp k3
  have e5 : gainC ε ν*(b/√t) - b*(D+Q)/√(T:ℝ) ≤
      √(T:ℝ)*(target a b - labRisk des (layouts T) ν a b T/T) := by
    have h3 : √(T:ℝ)*(target a b - labRisk des (layouts T) ν a b T/T) =
        (T*target a b - labRisk des (layouts T) ν a b T)/√(T:ℝ) := by
      rw [eq_div_iff hs.ne']
      calc _ = (√(T:ℝ)*√T)*(target a b - labRisk des (layouts T) ν a b T/T) := by ring
        _ = _ := by rw [hss]; field_simp
    rw [h3, le_div_iff₀ hs, sub_mul, div_mul_cancel₀ _ hs.ne']
    have h4 : gainC ε ν*(b/√t)*√(T:ℝ) = gainC ε ν*(b*(√(T:ℝ)/√t)) := by ring
    rw [h4]; linarith
  have e6 : √(T:ℝ)*(target a b - labRisk des (layouts T) ν a b T/T) ≤ slack des T ν a b := by
    unfold slack
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    have : 0 ≤ 2*b/(T:ℝ) := by positivity
    have : 0 ≤ a^2/(12*(T:ℝ)^2) := by positivity
    linarith
  rw [hwt]
  linarith

end family
end OracleCount.Information
