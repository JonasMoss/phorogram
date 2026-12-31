import OneFraction.CutUp
import Mathlib.Tactic

/-! # One cut of a sample pays less than a square of a normal variable, also where the density is zero

`cut_up` needs a share away from 0 and 1 and many observations. `flat_up` covers every share and every
number of observations, when the squared deviation is divided by the width of the bin and not by the
number of observations in it. This is what least squares does. -/
open MeasureTheory ProbabilityTheory Set Filter Real
noncomputable section
namespace OracleCount.OneFraction
open TwoNormal PricedTree PricedTree.Grid

local notation "γ" => gaussianReal 0 1

/-- Every function of a binomial number is a function of a normal variable. -/
theorem bin_map {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (N : ℕ) (Y : ℕ → ℝ) : ∃ Q : ℝ → ℝ, Measurable Q ∧
    ∀ f : ℝ → ℝ, Measurable f → Integrable (fun z => f (Q z)) γ ∧ ∫ z, f (Q z) ∂γ = binMean q N fun a => f (Y a) := by
  have hs := normal_mono 0 (V := 1) one_ne_zero
  have hct := normal_cont 0 (V := 1) one_ne_zero
  let P : Measure ℝ := binLaw q N Y
  have mQ : Measurable (quant γ P) := quant_meas hs
  have lQ : (γ).map (quant γ P) = P := quant_law hs hct
  refine ⟨quant γ P, mQ, fun f hf => ⟨?_, ?_⟩⟩
  · let G : Finset ℝ := (Finset.range (N+1)).image Y
    have vals : ∀ᵐ x ∂γ, quant γ P x ∈ G := by
      refine ae_of_ae_map mQ.aemeasurable ?_
      rw [lQ]
      refine (ae_map_iff (measurable_binZ _ _ _).aemeasurable G.measurableSet).2 (.of_forall fun X => ?_)
      refine Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.lt_succ_of_le ?_))
      simpa using (inside X (Ico 0 q)).card_le_univ
    refine (integrable_const (∑ z ∈ G, |f z|)).mono' (hf.comp mQ).aestronglyMeasurable ?_
    filter_upwards [vals] with x hx
    exact Finset.single_le_sum (f := fun z => |f z|) (fun _ _ => abs_nonneg _) hx
  · rw [← binLaw_mean h0 h1 _ _ hf, ← integral_map mQ.aemeasurable hf.aestronglyMeasurable, lQ]

theorem convex_scale {ψ : ℝ → ℝ} (h : Grid.Convex ψ) {c : ℝ} (hc : 0 < c) : Grid.Convex fun u => c⁻¹*ψ (c*u) := by
  refine ⟨fun x y hxy => mul_le_mul_of_nonneg_left (h.1 (mul_le_mul_of_nonneg_left hxy hc.le)) (by positivity),
    LipschitzWith.of_dist_le_mul fun x y => ?_, convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  · have := h.2.1.dist_le_mul (c*x) (c*y)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul, abs_of_pos hc] at this
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hc),
      inv_mul_le_iff₀ hc]
    exact this
  · have := h.2.2.2 (mem_univ (c*x)) (mem_univ (c*y)) ha hb hab
    simp only [smul_eq_mul] at this ⊢
    rw [show c*(a*x+b*y) = a*(c*x)+b*(c*y) by ring]
    have := mul_le_mul_of_nonneg_left this (inv_pos.2 hc).le
    linarith

/-- An inequality for all test functions may be scaled. -/
theorem scale_up {q : ℝ} {N : ℕ} {Y : ℕ → ℝ} {c d : ℝ} (hc : 0 < c)
    (h : ∀ ψ, Grid.Convex ψ → binMean q N (fun a => ψ (Y a)) ≤ ∫ z, ψ (d*z^2) ∂γ) {ψ : ℝ → ℝ} (hψ : Grid.Convex ψ) :
    binMean q N (fun a => ψ (c*Y a)) ≤ ∫ z, ψ (c*d*z^2) ∂γ := by
  have := h _ (convex_scale hψ hc)
  have e := binMean_smul q N c⁻¹ fun a => ψ (c*Y a)
  simp only [smul_eq_mul] at e
  rw [e, integral_const_mul] at this
  have := le_of_mul_le_mul_left this (inv_pos.2 hc)
  simpa only [mul_assoc] using this

theorem more_up {ψ : ℝ → ℝ} (hψ : Grid.Convex ψ) {c d : ℝ} (h : c ≤ d) :
    ∫ z : ℝ, ψ (c*z^2) ∂γ ≤ ∫ z : ℝ, ψ (d*z^2) ∂γ :=
  integral_mono (lip_int hψ.2.1 (sq_int.const_mul c)) (lip_int hψ.2.1 (sq_int.const_mul d))
    fun z => hψ.1 (mul_le_mul_of_nonneg_right h (sq_nonneg z))

/-- A binomial number with a small variance, large deviations cut off. -/
theorem thin_tail {q ε D θ s : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {N : ℕ} (hε : 0 < ε) (hD : 0 < D)
    (hV : N*(q*(1-q)) ≤ ε*D) (hθ : θ ≤ ε) (hs : 0 < s) :
    binMean q N (fun a => if s ≤ (if |(a:ℝ)-N*q| ≤ 2*θ*D then ((a:ℝ)-N*q)^2/(ε*D) else 0) then (1:ℝ) else 0) ≤
      2*exp (-(s/4)) := by
  set B := ε*D
  have hB : 0 < B := mul_pos hε hD
  set t := √(s/(4*B))
  have t0 : 0 ≤ t := sqrt_nonneg _
  have t2 : t^2 = s/(4*B) := sq_sqrt (by positivity)
  by_cases ht : t ≤ 1
  · have a := bin_exp h0 h1 le_rfl (by rwa [abs_of_nonneg t0]) N
    have b := bin_exp h0 h1 le_rfl (t := -t) (by rwa [abs_neg, abs_of_nonneg t0]) N
    rw [neg_sq] at b
    have e : exp ((1+1)/2*t^2*(N*(q*(1-q)))) ≤ exp (s/4) := by
      refine exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hV (sq_nonneg t)
      rw [t2] at this ⊢
      have k : s/(4*B)*B = s/4 := by field_simp
      linarith
    have k := binMean_mono h0 h1 N
      (f := fun a => if s ≤ (if |(a:ℝ)-N*q| ≤ 2*θ*D then ((a:ℝ)-N*q)^2/B else 0) then (1:ℝ) else 0)
      (g := fun a => exp (-(s/2)) • (exp (t*((a:ℝ) - N*q)) + exp (-t*((a:ℝ) - N*q)))) fun a _ => by
        rw [smul_eq_mul, mul_add, ← exp_add, ← exp_add]
        split_ifs with h h2 h2
        · have h3 : s/2 ≤ t*|(a:ℝ) - N*q| := by
            refine le_of_sq_le_sq ?_ (by positivity)
            rw [mul_pow, sq_abs, t2]
            rw [le_div_iff₀ hB] at h2
            calc (s/2)^2 = s/(4*B)*(s*B) := by field_simp; ring
              _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
          rcases abs_cases ((a:ℝ) - N*q) with ⟨h4, -⟩ | ⟨h4, -⟩
          · rw [h4] at h3
            have := one_le_exp (show 0 ≤ -(s/2) + t*((a:ℝ) - N*q) by linarith)
            linarith [exp_pos (-(s/2) + -t*((a:ℝ) - N*q))]
          · rw [h4] at h3
            have := one_le_exp (show 0 ≤ -(s/2) + -t*((a:ℝ) - N*q) by linarith)
            linarith [exp_pos (-(s/2) + t*((a:ℝ) - N*q))]
        · positivity
        · linarith
        · positivity
    refine k.trans ?_
    rw [binMean_smul, binMean_add, smul_eq_mul]
    have e2 : exp (-(s/2))*exp (s/4) = exp (-(s/4)) := by rw [← exp_add]; congr 1; ring
    rw [← e2]
    have := mul_le_mul_of_nonneg_left (add_le_add (a.trans e) (b.trans e)) (exp_pos (-(s/2))).le
    linarith
  · have z (a : ℕ) : (if s ≤ (if |(a:ℝ)-N*q| ≤ 2*θ*D then ((a:ℝ)-N*q)^2/B else 0) then (1:ℝ) else 0) = 0 := by
      rw [ite_eq_right]
      split_ifs with h
      · intro h2
        rw [le_div_iff₀ hB] at h2
        have h3 : ((a:ℝ)-N*q)^2 ≤ (2*B)^2 := by
          rw [← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) (h.trans ?_) 2
          simp only [B]; nlinarith
        have h4 : s ≤ 4*B := by
          by_contra hc
          nlinarith [not_le.1 hc]
        refine ht (sqrt_le_one.2 ?_)
        rw [div_le_one (by positivity)]; exact h4
      · exact not_le.2 hs
    simp only [z, binMean_const]
    positivity

/-- **Small variance.** The constant K does not depend on the share or the number of observations. -/
theorem thin_up : ∃ K : ℝ, 0 < K ∧ ∀ (q ε D θ : ℝ) (N : ℕ), 0 ≤ q → q ≤ 1 → 0 < ε → 0 < D →
    N*(q*(1-q)) ≤ ε*D → θ ≤ ε → ∀ ψ, Grid.Convex ψ →
      binMean q N (fun a => ψ (if |(a:ℝ)-N*q| ≤ 2*θ*D then ((a:ℝ)-N*q)^2/D else 0)) ≤ ∫ z, ψ (K*ε*z^2) ∂γ := by
  obtain ⟨A, hA, htail⟩ := tail_order (δ := 1/2) (by norm_num) (by norm_num)
  refine ⟨3*(A+1), by positivity, fun q ε D θ N h0 h1 hε hD hV hθ => ?_⟩
  -- the statement for the number divided by 3ε
  have key : ∀ ψ, Grid.Convex ψ → binMean q N
      (fun a => ψ (1/3*(if |(a:ℝ)-N*q| ≤ 2*θ*D then ((a:ℝ)-N*q)^2/(ε*D) else 0))) ≤ ∫ z, ψ ((A+1)*z^2) ∂γ := by
    intro ψ hψ
    set Y : ℕ → ℝ := fun a => 1/3*(if |(a:ℝ)-N*q| ≤ 2*θ*D then ((a:ℝ)-N*q)^2/(ε*D) else 0)
    obtain ⟨Q, mQ, hQ⟩ := bin_map h0 h1 N Y
    obtain ⟨m, m0, m1, -, m3⟩ := support hψ A
    let ρ : ℝ → ℝ := fun x => ψ (max x A) - ψ A
    have ρm : Monotone ρ := fun x y hxy => sub_le_sub_right (hψ.1 (max_le_max hxy le_rfl)) _
    have ρA : ∀ x ≤ A, ρ x = 0 := fun x hx => by simp only [ρ, max_eq_right hx]; ring
    have ρ0 : ∀ x, 0 ≤ ρ x := fun x => sub_nonneg.2 (hψ.1 (le_max_right _ _))
    have iA : Integrable (fun z : ℝ => max (z^2) A - A) γ := (sq_int.sup (integrable_const A)).sub (integrable_const A)
    have iρ : Integrable (fun z : ℝ => ρ (z^2)) γ :=
      (lip_int hψ.2.1 (sq_int.sup (integrable_const A))).sub (integrable_const (ψ A))
    have dom : ∫ z, ρ (Q z) ∂γ ≤ ∫ z, ρ (z^2) ∂γ := by
      refine dominated mQ (Y := fun z => z^2) (by fun_prop) (A := A) (fun s hs => ?_) ρm ρ0 ρA iρ
      have s0 : 0 < s := hA.trans_le hs
      refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
      refine le_trans ?_ (htail s hs)
      have hms : MeasurableSet {x : ℝ | s ≤ x} := measurableSet_Ici
      have e : ((γ) {z | s ≤ Q z}).toReal = binMean q N fun a => if s ≤ Y a then (1:ℝ) else 0 := by
        rw [← (hQ (fun x => if s ≤ x then (1:ℝ) else 0) (Measurable.ite hms measurable_const measurable_const)).2]
        have : (fun z => if s ≤ Q z then (1:ℝ) else 0) = {z | s ≤ Q z}.indicator 1 := by
          funext z; simp [indicator]
        rw [this]; exact (integral_indicator_one (μ := gaussianReal 0 1) (mQ hms)).symm
      rw [e]
      have t := thin_tail (θ := θ) h0 h1 hε hD hV hθ (show 0 < 3*s by positivity)
      have c (a : ℕ) : s ≤ Y a ↔ 3*s ≤ (if |(a:ℝ)-N*q| ≤ 2*θ*D then ((a:ℝ)-N*q)^2/(ε*D) else 0) := by
        simp only [Y]; constructor <;> intro h <;> linarith
      simp only [c]
      refine t.trans (le_of_eq ?_)
      congr 2; ring
    have pt (z : ℝ) : ψ A - m*A + m*(A+1)*z^2 - m*(max (z^2) A - A) + ρ (z^2) ≤ ψ ((A+1)*z^2) := by
      have z0 := sq_nonneg z
      rcases le_total (z^2) A with h | h
      · rw [ρA _ h, max_eq_right h]; have := m1 ((A+1)*z^2); linarith
      · have := m3 (z^2) ((A+1)*z^2) h (by nlinarith)
        simp only [ρ, max_eq_left h]; linarith
    have hσ : ∫ z : ℝ, (max (z^2) A - A) ∂γ ≤ 1 := by
      rw [← sq_mean]
      exact integral_mono iA sq_int fun z => by
        simp only; rw [sub_le_iff_le_add]; exact max_le (by linarith) (by nlinarith [sq_nonneg z])
    have h1' : binMean q N (fun a => ψ (Y a)) ≤ ψ A + ∫ z, ρ (z^2) ∂γ := by
      rw [← (hQ ψ hψ.1.measurable).2]
      have i1 := (hQ ρ ρm.measurable).1
      refine (integral_mono (hQ ψ hψ.1.measurable).1 ((integrable_const (ψ A)).add i1) fun z => ?_).trans ?_
      · simp only [ρ, Pi.add_apply]; linarith [hψ.1 (le_max_left (Q z) A)]
      · rw [integral_add' (integrable_const _) i1, integral_const, probReal_univ, one_smul]
        linarith
    refine h1'.trans ?_
    have j1 : Integrable (fun z : ℝ => ψ A - m*A + m*(A+1)*z^2) γ := (integrable_const _).add (sq_int.const_mul _)
    have j2 := j1.sub (iA.const_mul m)
    refine le_trans ?_ (integral_mono (j2.add iρ) (lip_int hψ.2.1 (sq_int.const_mul (A+1))) pt)
    rw [integral_add' j2 iρ, integral_sub' j1 (iA.const_mul m), integral_const_mul,
      integral_add (integrable_const _) (sq_int.const_mul _), integral_const_mul, sq_mean, integral_const, probReal_univ, one_smul]
    nlinarith [mul_le_mul_of_nonneg_left hσ m0]
  intro ψ hψ
  have h := scale_up (show 0 < 3*ε by positivity) key hψ
  refine le_of_eq_of_le ?_ (h.trans (le_of_eq ?_))
  · congr 1; funext a; congr 1
    split_ifs
    · field_simp
    · simp
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only; congr 1; ring

/-- The chance of the left part when the mean heights are U and V. -/
theorem mix_range {p U V : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    0 ≤ p*U/(p*U+(1-p)*V) ∧ p*U/(p*U+(1-p)*V) ≤ 1 := by
  have a := mul_nonneg p0 hU
  have b := mul_nonneg (sub_nonneg.2 p1) hV
  exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- **A cut for least squares.** A bin holds N observations and D is n times its width. It is cut at the share p,
the mean densities on the two sides are U and V, both at most M, and θ bounds the error of the height. The
density may be zero in a part of the bin. The squared deviation of the number on the left, divided by D p (1-p), pays less than (1+ω) M Z². -/
theorem flat_up {M ω η : ℝ} (hM : 0 < M) (hω : 0 < ω) (hω1 : ω ≤ 1) (hη : 0 < η) : ∃ θ D₀ : ℝ, 0 < θ ∧ 0 < D₀ ∧
    ∀ D ≥ D₀, ∀ p U V : ℝ, η ≤ p → p ≤ 1-η → 0 ≤ U → U ≤ M → 0 ≤ V → V ≤ M → ∀ N : ℕ,
      (N:ℝ) ≤ D*(p*U+(1-p)*V+θ) → ∀ ψ, Grid.Convex ψ →
      binMean (p*U/(p*U+(1-p)*V)) N (fun a => ψ (if |(a:ℝ)-N*(p*U/(p*U+(1-p)*V))| ≤ 2*θ*D then
        ((a:ℝ)-N*(p*U/(p*U+(1-p)*V)))^2/(D*(p*(1-p))) else 0)) ≤ ∫ z, ψ ((1+ω)*M*z^2) ∂γ := by
  obtain ⟨K, hK, hthin⟩ := thin_up
  set ε := η^2*M/K
  have hε : 0 < ε := by positivity
  set σ := ε/(M+1)
  have hσ : 0 < σ := by positivity
  obtain ⟨κ, N₀, hκ, -, hcut⟩ := cut_up hσ (show 0 < ω/4 by positivity) (by linarith)
  set θ := min 1 (min (ε*ω/8) (κ*ε/2))
  have hθ : 0 < θ := by positivity
  have θ1 : θ ≤ 1 := min_le_left _ _
  have θ2 : θ ≤ ε*ω/8 := (min_le_right _ _).trans (min_le_left _ _)
  have θ3 : θ ≤ κ*ε/2 := (min_le_right _ _).trans (min_le_right _ _)
  have θ4 : θ ≤ ε/8 := θ2.trans (by nlinarith)
  refine ⟨θ, N₀/ε+1, hθ, by positivity, fun D hD p U V p0 p1 U0 U1 V0 V1 N hN ψ hψ => ?_⟩
  have D0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have pp := var_low hη p0 p1
  have pp0 : 0 < p*(1-p) := lt_of_lt_of_le (by positivity) pp
  have p0' : 0 < p := hη.trans_le p0
  have p1' : 0 < 1-p := by linarith
  obtain ⟨q0, q1⟩ := mix_range p0'.le (by linarith) U0 V0
  set Z := p*U+(1-p)*V
  set q := p*U/Z
  have Z0 : 0 ≤ Z := add_nonneg (mul_nonneg p0'.le U0) (mul_nonneg p1'.le V0)
  have ZM : Z ≤ M := by simp only [Z]; nlinarith
  have N0 : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have qq0 : 0 ≤ q*(1-q) := mul_nonneg q0 (by linarith)
  -- a small variance
  have small (hV : N*(q*(1-q)) ≤ ε*D) : binMean q N (fun a => ψ (if |(a:ℝ)-N*q| ≤ 2*θ*D then
      ((a:ℝ)-N*q)^2/(D*(p*(1-p))) else 0)) ≤ ∫ z, ψ ((1+ω)*M*z^2) ∂γ := by
    have h := scale_up (show 0 < (p*(1-p))⁻¹ by positivity)
      (hthin q ε D θ N q0 q1 hε D0 hV (θ4.trans (by linarith))) hψ
    refine le_of_eq_of_le ?_ (h.trans (more_up hψ ?_))
    · congr 1; funext a; congr 1
      split_ifs
      · field_simp
      · simp
    · rw [inv_mul_le_iff₀ pp0]
      have : K*ε = η^2*M := by simp only [ε]; field_simp
      rw [this]
      have a := mul_le_mul_of_nonneg_right pp hM.le
      have b : 0 ≤ p*(1-p)*(ω*M) := by positivity
      linarith
  by_cases c1 : N ≤ ε*D
  · refine small (le_trans ?_ c1)
    exact mul_le_of_le_one_right N0 (by nlinarith)
  by_cases c2 : q*(1-q) ≤ σ
  · refine small ?_
    calc N*(q*(1-q)) ≤ D*(M+1)*σ := mul_le_mul (hN.trans (mul_le_mul_of_nonneg_left (by linarith) D0.le)) c2 qq0 (by positivity)
      _ = ε*D := by simp only [σ]; field_simp
  rw [not_le] at c1 c2
  have k1 : σ ≤ q := by nlinarith
  have k2 : q ≤ 1-σ := by nlinarith
  have hN₀ : N₀ ≤ N := by
    have h1 : (N₀:ℝ)/ε ≤ D := by linarith
    rw [div_le_iff₀' hε] at h1
    exact_mod_cast h1.trans c1.le
  have Zε : ε/2 ≤ Z := by
    have : ε*D < D*(Z+θ) := c1.trans_le hN
    rw [mul_comm] at this
    have := lt_of_mul_lt_mul_left this D0.le
    linarith
  have Zp : 0 < Z := by linarith
  have Np : (0:ℝ) < N := lt_trans (by positivity) c1
  have h := scale_up (d := 1) (Y := upE (ω/4) κ N₀ q N) (show 0 < (1+ω)*M by positivity) (fun ψ hψ => by
    have := hcut q k1 k2 N ψ hψ
    simpa only [one_mul] using this) hψ
  rw [mul_one] at h
  refine le_trans (binMean_mono q0 q1 N fun a _ => hψ.1 ?_) h
  split_ifs with hc
  swap
  · exact mul_nonneg (by positivity) (upE_nonneg (by linarith) _ _ _)
  have hκN : |(a:ℝ)-N*q| ≤ κ*N := hc.trans (by nlinarith)
  rw [upE, ite_eq_left ⟨hN₀, hκN⟩, st_sq (mul_pos Np (hσ.trans c2))]
  set x := ((a:ℝ)-N*q)^2
  have x0 : 0 ≤ x := sq_nonneg _
  have qq : q*(1-q) = p*(1-p)*(U*V)/Z^2 := by
    simp only [q]; field_simp; simp only [Z]; ring
  have r1 : N*(q*(1-q)) ≤ (1+ω/4)*M*(D*(p*(1-p))) := by
    have a1 : (N:ℝ) ≤ D*(Z*(1+ω/4)) := hN.trans (mul_le_mul_of_nonneg_left (by nlinarith) D0.le)
    have a2 : U*V ≤ M*Z := by
      simp only [Z]; nlinarith [mul_nonneg p0'.le (mul_nonneg U0 (sub_nonneg.2 V1)), mul_nonneg p1'.le (mul_nonneg V0 (sub_nonneg.2 U1))]
    calc N*(q*(1-q)) ≤ D*(Z*(1+ω/4))*(p*(1-p)*(M*Z)/Z^2) := by
          rw [qq]; refine mul_le_mul a1 ?_ ?_ (by positivity)
          · gcongr
          · rw [← qq]; exact qq0
      _ = _ := by field_simp
  have V0' : 0 < N*(q*(1-q)) := mul_pos Np (hσ.trans c2)
  have r2 : (1+ω/4) ≤ (1+ω)*(1-ω/4) := by nlinarith
  rw [show (1+ω)*M*((1-ω/4)*(x/(N*(q*(1-q))))) = (1+ω)*M*(1-ω/4)*x/(N*(q*(1-q))) by ring, div_le_div_iff₀ (by positivity) V0']
  have r3 : N*(q*(1-q)) ≤ (1+ω)*M*(1-ω/4)*(D*(p*(1-p))) := r1.trans (by
    have := mul_le_mul_of_nonneg_right r2 (show 0 ≤ M*(D*(p*(1-p))) by positivity)
    linarith)
  have := mul_le_mul_of_nonneg_left r3 x0
  linarith
end OracleCount.OneFraction
