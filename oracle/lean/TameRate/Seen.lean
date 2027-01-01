import TameRate.Floor

/-! # A cell with enough observations

Let b ≤ f ≤ K b on a cell of length w, with n b w ≥ L. If both ends of the cell, of length δ w, have a bias of at least
κ b/n, then every histogram has a loss of order b/n there, in the mean (`seen_cell`).

A histogram with no cut in one of the ends has this bias. Otherwise it has a cut in each, and its bins between them have
the count error D of the middle part, up to the count errors in the ends. These are smaller, since δ is small. Their
largest values are bounded by `window_pairs`. Only second and fourth moments are used, not the limit of the loss. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.TameRate
open GeneralPilot hiding bias
open SharpRisk JumpRisk RoughRisk SquareRisk.Lower TameRisk

variable {f : ℝ → ℝ} {n : ℕ} {u v p q M K b : ℝ}

/-- The largest count error in a window, for a density in L². -/
theorem window (hM : WindowBound M) (h : SDens f) (hn : 2 ≤ n) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (hP : prim f q - prim f p ≤ 1/2) : ∃ W : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ W X) ∧ Integrable W (iidLaw (densLaw f) n) ∧
      (∫ X, W X ∂iidLaw (densLaw f) n) ≤ M * (n * (prim f q - prim f p) + 1)^2 ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ l r, p ≤ l → l ≤ r → r ≤ q → (n * massErr f X l r)^4 ≤ W X := by
  obtain ⟨W, hm, h0, hi, he, hW⟩ := hM _ _ uniDens n hn (prim f p) (prim f q)
    (h.prim_mem ⟨hp, hpq.trans hq⟩).1 (h.mono hpq) (h.prim_mem ⟨hp.trans hpq, hq⟩).2
    (by simpa only [prim_uni] using hP)
  simp only [prim_uni] at he
  have hv := h.unif n
  refine ⟨fun X => W fun i => prim f (X i), fun X => h0 _, hv.integrable_comp_of_integrable hi, ?_, ?_⟩
  · refine le_of_eq_of_le ?_ he
    rw [← hv.map_eq, integral_map hv.measurable.aemeasurable hm.aestronglyMeasurable]
  · filter_upwards [hv.quasiMeasurePreserving.ae hW, h.ae_massErr n] with X hX hE l r hl hlr hr
    rw [hE l r]
    exact hX _ _ (h.mono hl) (h.mono hlr) (h.mono hr)

/-- The mass between two levels of f. -/
theorem mass_between (h : SDens f) (hpq : p ≤ q) {c d : ℝ} (hf : ∀ x ∈ Ioo p q, c ≤ f x ∧ f x ≤ d) :
    c*(q-p) ≤ prim f q - prim f p ∧ prim f q - prim f p ≤ d*(q-p) := by
  rw [h.prim_sub]
  have e (c : ℝ) : ∫ _ in p..q, c = c*(q-p) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [← e c, ← e d]
  exact ⟨intervalIntegral.integral_mono_on_of_le_Ioo hpq intervalIntegrable_const (h.int _ _) fun x hx => (hf x hx).1,
    intervalIntegral.integral_mono_on_of_le_Ioo hpq (h.int _ _) intervalIntegrable_const fun x hx => (hf x hx).2⟩

/-- The bound for one sample: R is the scaled loss, y the scaled bias, Z the count error squared. -/
theorem seen_point {θ y Z W R : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hy : 0 < y) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hZ : 0 < Z → 4*Z^2 ≤ W) (h : y ≤ R ∨ Z ≤ R) : θ*Z - θ^2/(16*y)*W ≤ R := by
  have hp : 0 ≤ θ^2/(16*y)*W := by positivity
  rcases le_or_gt Z 0 with hz | hz
  · have := mul_nonpos_of_nonneg_of_nonpos hθ.le hz
    linarith
  rcases h with h | h
  · have h5 : θ^2/(16*y)*(4*Z^2) ≤ θ^2/(16*y)*W := by gcongr; exact hZ hz
    have e : θ*Z - θ^2/(16*y)*(4*Z^2) = y - (θ*Z - 2*y)^2/(4*y) := by field_simp; ring
    have : 0 ≤ (θ*Z - 2*y)^2/(4*y) := by positivity
    linarith
  · have := mul_le_of_le_one_left hz.le hθ1
    linarith

/-- The mean of the squared count error. -/
theorem mean_count (h : SDens f) (hn : 0 < n) (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    ∫ X, (n:ℝ)^2 * massErr f X p q ^ 2 ∂iidLaw (densLaw f) n =
      n * ((prim f q - prim f p) * (1 - (prim f q - prim f p))) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [integral_const_mul, show ∫ X, massErr f X p q ^ 2 ∂iidLaw (densLaw f) n = _ from
    PoleRisk.var_eq h hn hp hpq hq]
  field_simp

theorem mean_three {α : Type*} [MeasurableSpace α] {μ : Measure α} {E S T : α → ℝ} (hE : Integrable E μ)
    (hS : Integrable S μ) (hT : Integrable T μ) : Integrable (fun x => E x/2 - 2*S x - 2*T x) μ ∧
      ∫ x, (E x/2 - 2*S x - 2*T x) ∂μ = (∫ x, E x ∂μ)/2 - 2*(∫ x, S x ∂μ) - 2*∫ x, T x ∂μ := by
  have h1 : Integrable (fun x => E x/2) μ := hE.div_const 2
  have h2 : Integrable (fun x => 2*S x) μ := hS.const_mul 2
  have h3 : Integrable (fun x => 2*T x) μ := hT.const_mul 2
  have h4 : Integrable (fun x => E x/2 - 2*S x) μ := h1.sub h2
  refine ⟨h4.sub h3, ?_⟩
  rw [integral_sub h4 h3, integral_sub h1 h2, integral_div, integral_const_mul, integral_const_mul]

theorem mean_two {α : Type*} [MeasurableSpace α] {μ : Measure α} {Z W : α → ℝ} (hZ : Integrable Z μ)
    (hW : Integrable W μ) (a b c : ℝ) : Integrable (fun x => (a*Z x - b*W x)/c) μ ∧
      ∫ x, (a*Z x - b*W x)/c ∂μ = (a*(∫ x, Z x ∂μ) - b*∫ x, W x ∂μ)/c := by
  have h1 : Integrable (fun x => a*Z x) μ := hZ.const_mul a
  have h2 : Integrable (fun x => b*W x) μ := hW.const_mul b
  have h3 : Integrable (fun x => a*Z x - b*W x) μ := h1.sub h2
  refine ⟨h3.div_const c, ?_⟩
  rw [integral_div, integral_sub h1 h2, integral_const_mul, integral_const_mul]

theorem three_sq (a b c : ℝ) : b^2/2 - 2*a^2 - 2*c^2 ≤ (a+b+c)^2 := by
  nlinarith [sq_nonneg (2*(a+c) + b), sq_nonneg (a-c)]

set_option maxHeartbeats 800000 in
/-- **A seen cell.** -/
theorem seen_cell (hK : 1 ≤ K) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ ∀ κ > 0, ∃ c > 0, ∃ L ≥ 1, ∀ {f : ℝ → ℝ}, SDens f →
    ∀ {n : ℕ}, 2 ≤ n → ∀ {u v b : ℝ}, 0 ≤ u → u < v → v ≤ 1 → prim f v - prim f u ≤ 1/2 → 0 < b →
      (∀ x ∈ Ioo u v, b ≤ f x ∧ f x ≤ K*b) → L ≤ n*b*(v-u) → κ*(b/n) ≤ bias f u (u+δ*(v-u)) →
      κ*(b/n) ≤ bias f (v-δ*(v-u)) v → Floor f n u v (c*(b/n)) := by
  obtain ⟨M, hM1, hM⟩ := window_pairs
  have hsM : 1 ≤ √M := Real.one_le_sqrt.mpr hM1
  have hK0 : 0 < K := by linarith
  refine ⟨1/(256*√M*K), by positivity, ?_, fun κ hκ => ?_⟩
  · refine one_div_le_one_div_of_le (by norm_num) ?_
    nlinarith
  set δ := 1/(256*√M*K) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ4 : δ ≤ 1/4 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    nlinarith
  have hδe : 4*(√M*(K*δ)) = 1/64 := by rw [hδ]; field_simp; norm_num
  set θ := min 1 (κ/(8*M*K^2)) with hθ
  have hM0 : 0 < M := by linarith
  have hθ0 : 0 < θ := lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθ2 : θ*(M*K^2) ≤ κ/8 := by
    have h1 : θ ≤ κ/(8*M*K^2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  refine ⟨θ/32, by positivity, 256*√M, by linarith, ?_⟩
  intro f h n hn u v b hu huv hv hP hb hf hL hβ1 hβ2
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hprob := h.prob
  set w := v - u with hw
  have hw0 : 0 < w := sub_pos.mpr huv
  set p := u + δ*w with hp
  set q := v - δ*w with hq
  have hδw : 0 < δ*w := by positivity
  have hδw4 : δ*w ≤ w/4 := by nlinarith
  have hup : u < p := by linarith
  have hpq : p < q := by linarith
  have hqv : q < v := by linarith
  set l := n*b*w with hl
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  -- the masses
  have m1 := (mass_between h hup.le fun x hx => hf x ⟨hx.1, by linarith [hx.2]⟩).2
  have m2 := mass_between h hpq.le fun x hx => hf x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have m3 := (mass_between h hqv.le fun x hx => hf x ⟨by linarith [hx.1], hx.2⟩).2
  have hpu := h.mono hup.le
  have hqp := h.mono hpq.le
  have hvq := h.mono hqv.le
  obtain ⟨W1, a1, a2, a3, a4⟩ := window hM h hn hu hup.le (by linarith) (by linarith)
  obtain ⟨W2, b1, b2, b3, b4⟩ := window hM h hn (by linarith : 0 ≤ p) hpq.le (by linarith) (by linarith)
  obtain ⟨W3, c1, c2, c3, c4⟩ := window hM h hn (by linarith : 0 ≤ q) hqv.le hv (by linarith)
  have hnb : (n:ℝ)*(K*b*(δ*w)) = K*δ*l := by rw [hl]; ring
  have a5 : (n:ℝ)*(prim f p - prim f u) + 1 ≤ K*δ*l + 1 := by
    have h1 : prim f p - prim f u ≤ K*b*(δ*w) := m1.trans_eq (by rw [hp]; ring)
    have h2 := mul_le_mul_of_nonneg_left h1 hn'.le
    linarith
  have c5 : (n:ℝ)*(prim f v - prim f q) + 1 ≤ K*δ*l + 1 := by
    have h1 : prim f v - prim f q ≤ K*b*(δ*w) := m3.trans_eq (by rw [hq]; ring)
    have h2 := mul_le_mul_of_nonneg_left h1 hn'.le
    linarith
  have hKb : 0 < K*b := mul_pos hK0 hb
  have b5 : (n:ℝ)*(prim f q - prim f p) + 1 ≤ 2*K*l := by
    have h1 : prim f q - prim f p ≤ K*b*w := m2.2.trans (mul_le_mul_of_nonneg_left (by linarith) hKb.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hn'.le
    have e : (n:ℝ)*(K*b*w) = K*l := by rw [hl]; ring
    have h3 : 1*1 ≤ K*l := mul_le_mul hK hl1 zero_le_one hK0.le
    linarith
  have p1 : 0 ≤ (n:ℝ)*(prim f p - prim f u) + 1 := add_nonneg (mul_nonneg hn'.le (sub_nonneg.mpr hpu)) zero_le_one
  have p3 : 0 ≤ (n:ℝ)*(prim f v - prim f q) + 1 := add_nonneg (mul_nonneg hn'.le (sub_nonneg.mpr hvq)) zero_le_one
  have p2 : 0 ≤ (n:ℝ)*(prim f q - prim f p) + 1 := add_nonneg (mul_nonneg hn'.le (sub_nonneg.mpr hqp)) zero_le_one
  obtain ⟨s1, s2⟩ := mean_sqrt a2 a1 p1 a3
  obtain ⟨t1, t2⟩ := mean_sqrt c2 c1 p3 c3
  have hv1 := h.mass_var hn0 (by linarith : 0 ≤ p) hpq.le (by linarith)
  let E (X : Fin n → ℝ) : ℝ := (n:ℝ)^2 * massErr f X p q ^ 2
  let Z (X : Fin n → ℝ) : ℝ := E X/2 - 2*√(W1 X) - 2*√(W3 X)
  have hEi : Integrable E (iidLaw (densLaw f) n) := hv1.1.const_mul _
  obtain ⟨hZi, hZe⟩ : Integrable Z (iidLaw (densLaw f) n) ∧ _ := mean_three hEi s1 t1
  have hE : l/4 ≤ ∫ X, E X ∂iidLaw (densLaw f) n := by
    rw [show ∫ X, E X ∂iidLaw (densLaw f) n = _ from mean_count h hn0 (by linarith : 0 ≤ p) hpq.le (by linarith)]
    have h1 : b*w/2 ≤ prim f q - prim f p := by
      have h0 : w/2 ≤ q - p := by linarith
      have h1 := mul_le_mul_of_nonneg_left h0 hb.le
      linarith [m2.1]
    have h2 : b*w/2*(1/2) ≤ (prim f q - prim f p) * (1 - (prim f q - prim f p)) :=
      mul_le_mul h1 (by linarith) (by norm_num) (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 hn'.le
    have e3 : (n:ℝ)*(b*w/2*(1/2)) = l/4 := by rw [hl]; ring
    linarith
  have hZ : l/16 ≤ ∫ X, Z X ∂iidLaw (densLaw f) n := by
    have h1 : √M*(K*δ*l + 1) ≤ l/256 + l/256 := by
      have e : √M*(K*δ*l + 1) = (√M*(K*δ))*l + √M := by ring
      have e2 : √M*(K*δ) = 1/256 := by linarith
      rw [e, e2]; linarith
    have h2 := s2.trans (mul_le_mul_of_nonneg_left a5 (by linarith))
    have h3 := t2.trans (mul_le_mul_of_nonneg_left c5 (by linarith))
    rw [show ∫ X, Z X ∂iidLaw (densLaw f) n = _ from hZe]; linarith
  have hW : ∫ X, W2 X ∂iidLaw (densLaw f) n ≤ M*(2*K*l)^2 := by
    refine b3.trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p2 b5 2) hM0.le
  have hnw : 0 < (n:ℝ)^2*w := mul_pos (pow_pos hn' 2) hw0
  obtain ⟨hGi, hGe⟩ := mean_two hZi b2 θ (θ^2/(16*(κ*l))) ((n:ℝ)^2*w)
  refine ⟨_, hGi, ?_, ?_⟩
  · filter_upwards [a4, b4, c4, h.ae_obs n] with X x1 x2 x3 x4 B hB
    have y2 : E X^2 ≤ W2 X := by
      refine le_of_eq_of_le ?_ (x2 p q le_rfl hpq.le le_rfl)
      simp only [E]; ring
    rw [div_le_iff₀ hnw]
    have hkl : 0 < κ*l := mul_pos hκ hl0
    have hS1 := Real.sqrt_nonneg (W1 X)
    have hS3 := Real.sqrt_nonneg (W3 X)
    refine seen_point hθ0 hθ1 hkl (b1 X) (mul_nonneg (part_nonneg huv.le) hnw.le) (fun hz => ?_) ?_
    · have h1 : 2*Z X ≤ E X := by simp only [Z]; linarith
      refine le_trans ?_ y2
      calc 4*Z X^2 = (2*Z X)^2 := by ring
        _ ≤ E X^2 := pow_le_pow_left₀ (by linarith) h1 2
    rcases two_ends (X := X) h hB hu hup hpq.le hqv hv with h1 | ⟨s, hs, t, ht, k1, k2⟩
    · left
      have h2 : κ*(b/n) ≤ part f X B u v := (le_min hβ1 hβ2).trans h1
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h2 hnw.le)
      rw [hl]; field_simp
    · right
      have h2 := knots_mass h (fun i => (x4 i).1.le) hB hu hs.1.le (by linarith [hs.2, ht.1]) ht.2.le hv k1 k2
      rw [← hw, div_le_iff₀ hw0] at h2
      have h3 : massErr f X s t = massErr f X s p + massErr f X p q + massErr f X q t := by
        rw [massErr_join hs.2.le hpq.le, massErr_join (hs.2.le.trans hpq.le) ht.1.le]
      have h4 : (n * massErr f X s p)^2 ≤ √(W1 X) := Real.le_sqrt_of_sq_le
        (le_of_eq_of_le (by ring) (x1 s p hs.1.le hs.2.le le_rfl))
      have h5 : (n * massErr f X q t)^2 ≤ √(W3 X) := Real.le_sqrt_of_sq_le
        (le_of_eq_of_le (by ring) (x3 q t le_rfl ht.1.le ht.2.le))
      have h6 := three_sq (n * massErr f X s p) (n * massErr f X p q) (n * massErr f X q t)
      have h7 : (n * massErr f X s p + n * massErr f X p q + n * massErr f X q t)^2 = (n:ℝ)^2 * massErr f X s t ^ 2 := by
        rw [h3]; ring
      have h8 : E X = (n * massErr f X p q)^2 := by simp only [E]; ring
      have h9 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (n:ℝ))
      have e9 : (n:ℝ)^2 * (part f X B u v * w) = part f X B u v * ((n:ℝ)^2*w) := by ring
      rw [e9] at h9
      simp only [Z, h8]
      linarith
  · rw [hGe, le_div_iff₀ hnw]
    have e1 : θ/32*(b/n)*((n:ℝ)^2*w) = θ*l/32 := by rw [hl]; field_simp
    rw [e1]
    have h1 : θ^2/(16*(κ*l))*(∫ X, W2 X ∂iidLaw (densLaw f) n) ≤ θ*l/32 := by
      calc _ ≤ θ^2/(16*(κ*l))*(M*(2*K*l)^2) := by gcongr
        _ = θ*(θ*(M*K^2))*l/(4*κ) := by field_simp; ring
        _ ≤ θ*(κ/8)*l/(4*κ) := by gcongr
        _ = _ := by field_simp; norm_num
    have h2 := mul_le_mul_of_nonneg_left hZ hθ0.le
    linarith

end OracleCount.TameRate
