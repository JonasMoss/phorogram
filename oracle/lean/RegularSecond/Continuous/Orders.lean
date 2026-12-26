module
public import RegularSecond.Continuous.Residual
public import RegularSecond.Continuous.Menu

/-! # Scales in the fixed-moment bounds on the fine mesh -/

open MeasureTheory Set Real Filter
open scoped BigOperators ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Continuous
open LineSpline
open Spline (Ord ord_small)

variable {U Ω : Set ℝ} {f v : ℝ → ℝ} {C c : ℝ}

theorem pow_absorb (K : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, ∀ x, Ord n x K a → x ≤ (n:ℝ)^b := by
  simpa using ord_small K hab one_pos

theorem sq_absorb (K : ℝ) {a b : ℝ} (hab : a < b*2) :
    ∀ᶠ n : ℕ in atTop, ∀ x, Ord n x K a → x ≤ ((n:ℝ)^b)^2 := by
  filter_upwards [pow_absorb K hab] with n hn x hx
  simpa [rpow_mul (Nat.cast_nonneg n)] using hn x hx

/-- The moment order is fixed before passing to large n. -/
theorem orders (D : LineSpline.Dens U f v C) (hc : 0 < c) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, 0 < h → allowed n h →
    let δ := gap4 c n
    let b := 7*h/δ^2
    let R := top v * (48 * h ^ 2 / δ ^ 3)
    let s := √(h * (196 * C * δ))
    let V := top v * (h ^ 2 * (196 * C * δ))
    let T := (n:ℝ)^(51/100:ℝ)
    let A := (n:ℝ)^(56/100:ℝ)
    let B := (n:ℝ)^(6/100:ℝ)
    let W := (n:ℝ)^(70/100:ℝ)
    let t := (n:ℝ)^(-(17/20):ℝ)
    2 * coeff j * n ≤ T^2 ∧ 8*b ≤ A ∧ 2 * coeff j * n * (16*R) ≤ A^2 ∧
      2*s ≤ B ∧ 2 * coeff j * n * V ≤ B^2 ∧ 2*b ≤ W ∧ 2 * coeff j * n * b^2 ≤ W^2 ∧
      3 * √R / n ≤ t ∧ 6 * h^2 / δ^3 / n ≤ t := by
  have hC := D.mod.pos
  have hF := top_pos v
  set F := top v
  let Kb := 7 * 1 * c⁻¹ ^ 2
  let KR := F * (48 * 1 ^ 2 * c⁻¹ ^ 3)
  let KV := F * (1 ^ 2 * (196 * C * c))
  let Ks := 1 * (196 * C * c)
  let Z := 2 * coeff j
  have KZ : 0 ≤ Z := by unfold Z coeff; positivity
  filter_upwards [gap4_ord hc,allowed_bounds,eventually_ge_atTop 1,
    sq_absorb (Z*1) (a := 0+1) (b := 51/100) (by norm_num),
    pow_absorb (8*Kb) (a := 0+(1/6+1/100)) (b := 56/100) (by norm_num),
    sq_absorb (Z*1*(16*KR)) (a := 0+1+(0+(1/12+2/100))) (b := 56/100) (by norm_num),
    pow_absorb (2*√Ks) (a := 0+(-(7/12)+1/100)/2) (b := 6/100) (by norm_num),
    sq_absorb (Z*1*KV) (a := 0+1+(-(11/12)+2/100)) (b := 6/100) (by norm_num),
    pow_absorb (2*Kb) (a := 0+(1/6+1/100)) (b := 70/100) (by norm_num),
    sq_absorb (Z*1*Kb^2) (a := 0+1+(1/6+1/100)*2) (b := 70/100) (by norm_num),
    pow_absorb (3*√KR) (a := 0+(1/12+2/100)/2) (b := -(17/20)+1) (by norm_num),
    pow_absorb (6*1^2*c⁻¹^3) (a := 0+(-(1/3-1/100))*2+1/4*3) (b := -(17/20)+1) (by norm_num)]
      with n ⟨hδ,_,hJ,hJi⟩ he h3 ht h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h hh ha
  have hn : (0:ℝ) < n := by exact_mod_cast h3
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast h3
  have hmi : Ord n h 1 (-(1/3-1/100)) := ⟨hh.le,by simpa using (he h hh ha).2.2⟩
  set δ := gap4 c n
  have k (r : ℝ) (hr : 0 ≤ r) : Ord n r r 0 := Ord.const hr
  have ob : Ord n (7 * h / δ ^ 2 : ℝ) (7 * 1 * c⁻¹ ^ 2) (1 / 6 + 1 / 100) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact (((k 7 (by norm_num)).mul hn hmi).mul hn (hJi.pow hn 2)).mono hn1 (by norm_num)
  have oR : Ord n (F * (48 * h ^ 2 / δ ^ 3) : ℝ) (F * (48 * 1 ^ 2 * c⁻¹ ^ 3)) (1 / 12 + 2 / 100) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact ((k F hF.le).mul hn (((k 48 (by norm_num)).mul hn (hmi.pow hn 2)).mul hn (hJi.pow hn 3))).mono
      hn1 (by norm_num)
  have oV : Ord n (F * (h ^ 2 * (196 * C * δ)) : ℝ) (F * (1 ^ 2 * (196 * C * c))) (-(11 / 12) + 2 / 100) :=
    ((k F hF.le).mul hn ((hmi.pow hn 2).mul hn ((k (196 * C) (by positivity)).mul hn hJ))).mono
      hn1 (by norm_num)
  have os : Ord n (h * (196 * C * δ) : ℝ) (1 * (196 * C * c)) (-(7 / 12) + 1 / 100) :=
    (hmi.mul hn ((k (196 * C) (by positivity)).mul hn hJ)).mono hn1 (by norm_num)
  have hz := (k _ KZ).mul hn (Ord.base hn)
  refine ⟨ht _ hz,h₁ _ ((k _ (by norm_num)).mul hn ob),
    h₂ _ (hz.mul hn ((k _ (by norm_num)).mul hn oR)),h₃ _ ((k _ (by norm_num)).mul hn (os.sqrt hn)),
    h₄ _ (hz.mul hn oV),h₅ _ ((k _ (by norm_num)).mul hn ob),h₆ _ (hz.mul hn (ob.pow hn 2)),?_,?_⟩
  · rw [div_le_iff₀ hn]
    simpa only [rpow_add hn,rpow_one] using h₇ _ ((k 3 (by norm_num)).mul hn (oR.sqrt hn))
  · rw [div_le_iff₀ hn,div_eq_mul_inv,← inv_pow]
    simpa only [rpow_add hn,rpow_one] using h₈ _
      (((k 6 (by norm_num)).mul hn (hmi.pow hn 2)).mul hn (hJi.pow hn 3))

private theorem powers {x : ℝ} (h : 1 ≤ x) :
    let T := x^(51/100:ℝ)
    let A := x^(56/100:ℝ)
    let B := x^(6/100:ℝ)
    let W := x^(70/100:ℝ)
    let t := x^(-(17/20):ℝ)
    (T*A/x^2/t)^128 ≤ x^(-(8:ℝ)) ∧ (B/x/t)^128 ≤ x^(-(8:ℝ)) ∧
      (W/x/(x*t))^128 ≤ x^(-(8:ℝ)) := by
  have h0 := zero_lt_one.trans_le h
  have hh {e : ℝ} (he : e*128 ≤ -8) : (x^e)^128 ≤ x^(-(8:ℝ)) := by
    rw [← rpow_natCast,← rpow_mul h0.le]
    apply rpow_le_rpow_of_exponent_le h
    simpa using he
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [← rpow_add h0,← rpow_natCast x 2,← rpow_sub h0,← rpow_sub h0]
    exact hh (by norm_num)
  · rw [show x^(6/100:ℝ)/x = x^(6/100-1:ℝ) by rw [rpow_sub h0,rpow_one],← rpow_sub h0]
    exact hh (by norm_num)
  · rw [show x^(70/100:ℝ)/x = x^(70/100-1:ℝ) by rw [rpow_sub h0,rpow_one],
      show x*x^(-(17/20):ℝ) = x^(1+ -(17/20):ℝ) by rw [rpow_add h0,rpow_one],← rpow_sub h0]
    exact hh (by norm_num)

def controlled (f : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (δ h a : ℝ) {n : ℕ} (X : Fin n → ℝ) : Prop :=
  |Shift.rhoOut a f h k X| ≤ 3*(n:ℝ)^(-(17/20):ℝ) ∧
  |(∑ i, Shift.dq a k h (X i) (X i))/(n:ℝ)^2| ≤
    2*(n:ℝ)^(-(17/20):ℝ) + 7*h/δ^2/n * Shift.spread a f h

theorem control_one (D : LineSpline.Dens U f v C) (P : Pair Ω U) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ k, Ker U (gap4 c n) k → ∀ h a, 0 < h → Aligned U a → allowed n h →
      sampleLaw f n {X | ¬ controlled f k (gap4 c n) h a X} ≤
        ENNReal.ofReal (3*(n:ℝ)^(-(8:ℝ))) := by
  filter_upwards [orders D hc 128,gap4_ord hc,eventually_ge_atTop 1]
    with n h₀ ⟨hδ,hδ1,_⟩ hn k hk h a hh ha hi
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < n := hn
  obtain ⟨p,hp,ho⟩ := exists_proj P hδ D.h1.sq
  have H : Proj U (gap4 c n) f p := ⟨hp,ho⟩
  let t := (n:ℝ)^(-(17/20):ℝ)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨hT,hA,hR,hB,hV,hW,hb,h₁,h₂⟩ := h₀ h hh hi
  obtain ⟨e₁,e₂,e₃⟩ := powers hn1
  have j1 := shifted_tail D hk hδ hh ha H hδ1 hn0 ht rfl rfl rfl rfl
    (by decide : 2 ≤ 128) (by decide) (one_le_rpow hn1 (by norm_num : (0:ℝ) ≤ 51/100))
    hT (by positivity) hA hR (by positivity) hB hV
  have j2 := diagonal_tail D hk hδ hh ha hn0 ht rfl (by decide : 2 ≤ 128)
    (by decide) (by positivity) hW hb
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans ((add_le_add j1 j2).trans ?_))
  · intro X hX
    by_contra h3
    simp only [mem_union,mem_ofPred_eq,not_or,not_lt] at h3
    apply hX
    unfold t at h3
    obtain ⟨h31,h32⟩ := h3
    rw [add_div,mul_div_right_comm _ (Shift.spread a f h)] at h32
    constructor <;> linarith
  · refine (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal e₁)
      (ENNReal.ofReal_le_ofReal e₂)) (ENNReal.ofReal_le_ofReal e₃)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    linarith

theorem mesh_control (D : LineSpline.Dens U f v C) (P : Pair Ω U) (hc : 0 < c)
    {B : Set (ℝ × ℝ)} (hB : Mesh.continuousFamily Ω B) {k : ℕ → ℝ → ℝ → ℝ}
    (K : ∀ n, 0 < n → Ker U (gap4 c n) (k n)) :
    Likely f fun n X => ∀ G ∈ mesh B n, controlled f (k n) (gap4 c n) G.1 G.2 X := by
  classical
  apply tendsto_measure_of_le (u := fun n : ℕ => 3 * (n:ℝ)^(-(2:ℝ)))
  · simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 3
  filter_upwards [mesh_list hB,control_one D P hc,eventually_gt_atTop 0] with n ⟨S,hS,hc⟩ h hn
  have hm (G) : G ∈ S ↔ G ∈ mesh B n := Set.ext_iff.mp hS G
  let E (G : ℝ × ℝ) := {X : Fin n → ℝ | ¬ controlled f (k n) (gap4 c n) G.1 G.2 X}
  refine (measure_mono (t := ⋃ G ∈ S, E G) ?_).trans ((measure_biUnion_finset_le _ _).trans ?_)
  · intro X hX
    simp only [mem_ofPred_eq,not_forall] at hX
    obtain ⟨G,hg,hx⟩ := hX
    exact mem_iUnion₂.mpr ⟨G,(hm _).mpr hg,hx⟩
  have h1 (G) (hG : G ∈ S) : sampleLaw f n (E G) ≤ ENNReal.ofReal (3*(n:ℝ)^(-(8:ℝ))) := by
    obtain ⟨hf,ha⟩ := fits_of_mem hB.mem (sub B n ((hm G).mp hG))
    refine h _ (K n hn) _ _ hf ?_ ((hm G).mp hG).2
    rcases ha with rfl | ha
    · right; rcases P with h | h
      · exact h.2
      · have hneg : (-1:ℝ) ∈ Ici 0 := h.1 ▸ (mem_univ (-1:ℝ))
        norm_num at hneg
    · exact Or.inl ha
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc _ ≤ (n:ℝ)^6*(3*(n:ℝ)^(-(8:ℝ))) := by gcongr; exact_mod_cast hc
       _ = _ := by
         rw [mul_left_comm,← rpow_natCast _ 6,← rpow_add (by positivity)]
         norm_num

end OracleCount.RegularSecond.Continuous
