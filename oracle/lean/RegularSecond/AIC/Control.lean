module
public import RegularSecond.AIC.Scale

/-! # Joint control through n^4
See oracle/notes/regular-ranking.md section 15.3. -/
open MeasureTheory Filter Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC

variable {f f' : ℝ → ℝ} {n m : ℕ}

abbrev Q (f : ℝ → ℝ) (m : ℕ) (X : Fin n → ℝ) := quadPart 0 lossWeights f m X

theorem uniform_lower (hf : UnitH1 f f') :
    ∃ K F : ℝ, 1 ≤ K ∧ 1 ≤ F ∧ ∀ n : ℕ, 2 ≤ n →
      (sampleLaw f n).real {X | ∃ m : ℕ, 0 < m ∧ m ≤ n^4 ∧
        (m:ℝ)/n^2*radius F (20*log n) n m < -Q f m X} ≤ K/(n:ℝ)^12 := by
  obtain ⟨K,hK,F,hF,h⟩ := Noise.loss_tail_one hf
  refine ⟨K,F,hK,hF,fun n hn => ?_⟩
  have := hf.isProbability_sample n
  have h1 : (1:ℝ) < n := by exact_mod_cast hn
  have h0 : 0 < (n:ℝ) := by linarith
  let x := 20*log n
  have hx : 0 < x := mul_pos (by norm_num) (log_pos h1)
  let A := fun m : ℕ => {X : Fin n → ℝ | (m:ℝ)/n^2*radius F x n m < -Q f m X}
  have u (m : ℕ) (hm : m ∈ Icc 1 (n^4)) :
      (sampleLaw f n).real (A m) ≤ K*(n:ℝ)^4 / (n:ℝ)^20 := by
    have hm' := (mem_Icc.mp hm).1
    let V := 6*F*n^2/m + 2*n
    have hv : 0 < V := by unfold V; positivity
    have a : 2*√(V*x) ≤ radius F x n m := by
      unfold radius
      have c : 0 ≤ x*cap F x n m := by unfold cap; positivity
      unfold V; linarith
    have b : 0 ≤ radius F x n m := (by positivity : 0 ≤ 2*√(V*x)).trans a
    have e := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h (by omega : 0 < n) hm' _ b)
    rw [ENNReal.toReal_ofReal (by positivity)] at e
    have d : x ≤ (radius F x n m)^2/(2*V) := by
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) a 2)
      rw [mul_pow,sq_sqrt (by positivity)]
      nlinarith
    refine e.trans (le_trans (b := K*√n*exp (-x)) ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg d)) (by positivity)
    · rw [exp_neg,show x = log ((n:ℝ)^20) by rw [log_pow]; norm_num [x],
        exp_log (by positivity),← div_eq_mul_inv]
      gcongr
      apply sqrt_le_iff.mpr
      rw [← pow_mul]
      exact ⟨by positivity,le_self_pow₀ h1.le (by decide)⟩
  refine (measureReal_mono (s₂ := ⋃ m ∈ Icc 1 (n^4), A m) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ((sum_le_sum u).trans_eq ?_))
  · rintro X ⟨m,a,b,c⟩
    exact Set.mem_iUnion₂.mpr ⟨m,mem_Icc.mpr ⟨a,b⟩,c⟩
  · rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_pow]
    field_simp

theorem center_upper (hf : UnitH1 f f') (hn : 0 < n) (hm : 0 < m) (X : Fin n → ℝ)
    {r : ℝ} (h : ∑ j ∈ range m, xi f m X j ^ 2 ≤ n+r) :
    Q f m X ≤ m/(n:ℝ)^2*r + (∫ x, f x ^ 2)/n := by
  have eq : ∑ j ∈ range m, (xi f m X j ^ 2 - n * (pr f m j - pr f m j ^ 2)) =
      (∑ j ∈ range m, xi f m X j ^ 2) - n * (1 - ∑ j ∈ range m, pr f m j ^ 2) := by
    rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, hf.sum_pr hm]
  rw [Q,quadPart,lagTotal_loss,eq]
  simp only [zero_lt_one,Icc_eq_empty_of_lt,sum_empty,sub_zero,one_mul]
  have b := sum_pr_sq hf hm
  have u := bias_nonneg f (1/m) 0
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left (b.trans_le (sub_le_self _ u)) (Nat.cast_nonneg n)]

def Strong (f : ℝ → ℝ) (P : ∀ n : ℕ, (Fin n → ℝ) → Prop) :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, (sampleLaw f n).real {X | ¬ P n X} ≤ K / (n:ℝ)^12

theorem Strong.mono {P R : ∀ n : ℕ, (Fin n → ℝ) → Prop} (hf : UnitH1 f f')
    (h : Strong f P) (u : ∀ᶠ n in atTop, ∀ᵐ X ∂sampleLaw f n, P n X → R n X) :
    Strong f R := by
  obtain ⟨K,p,b⟩ := h
  refine ⟨K,p,?_⟩
  filter_upwards [b,u] with n hn hu
  have := hf.isProbability_sample n
  refine le_trans ?_ hn
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  refine measure_mono_ae ?_
  filter_upwards [hu] with X hx hX using fun w => hX (hx w)

theorem Strong.combine {P R : ∀ n : ℕ, (Fin n → ℝ) → Prop} (hf : UnitH1 f f')
    (h : Strong f P) (u : Strong f R) : Strong f fun n X => P n X ∧ R n X := by
  obtain ⟨K,p,b⟩ := h
  obtain ⟨J,q,c⟩ := u
  refine ⟨K+J,by positivity,?_⟩
  filter_upwards [b,c] with n hn hu
  have := hf.isProbability_sample n
  rw [add_div]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hn hu))
  intro X hx
  exact not_and_or.mp hx

def controlled (f f' : ℝ → ℝ) (C : ℝ) (n : ℕ) (X : Fin n → ℝ) :=
  ∀ m : ℕ, 0 < m → m ≤ n^4 →
    |Q f m X| + |slopePart f m X| ≤ C * (unitScale f f' n +
      tiltRate f f' n * (bias f (1/m) 0 + m/n))

theorem control (hf : UnitH1 f f') :
    ∃ C : ℝ, 0 < C ∧ Strong f (controlled f f' C) := by
  obtain ⟨F,hF,hb⟩ := hf.bounded
  obtain ⟨L,G,hL,hG,lo⟩ := uniform_lower hf
  obtain ⟨K,hK,up⟩ := uniform_upper hf hF hb
  obtain ⟨H,hH,r⟩ := prices hf
  let U := fun F : ℝ => 2*(6*F+2)*H+8*F+32
  let B := ∫ x, f x ^ 2
  have p : 0 ≤ B := by unfold B; positivity
  refine ⟨U F + U G + B + F + H,by unfold U; positivity,
    K+L+2,by positivity,?_⟩
  filter_upwards [r,rate_small hf (show 0 < 1/(2*F) by positivity),eventually_ge_atTop 2]
    with n hr ha hn
  have := hf.isProbability_sample n
  have hn' : 0 < n := by omega
  obtain ⟨hx,h1,h2,h3,h4⟩ := hr
  let a := tiltRate f f' n
  let g := unitScale f f' n
  have hp : 0 < a := ha.1
  have hg : 0 < g := pos_of_mul_pos_left (by linarith : 0 < g*n) (Nat.cast_nonneg _)
  have hs : 2*a*F ≤ 1 := by linarith [(le_div_iff₀ (by positivity : 0 < 2*F)).mp ha.2]
  have w := uniform_linear hf hF hb hp hs hn'
  rw [add_div,add_div]
  have small : 2/(n:ℝ)^16 ≤ 2/(n:ℝ)^12 := by
    have : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
    gcongr; norm_num
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add (up n hn) (lo n hn))) (w.trans small)))
  intro X fail
  by_contra bad
  apply fail
  intro m hm hm'
  have er (Y : ℝ) (hY : 1 ≤ Y) :
      (m:ℝ)/n^2*radius Y (20*log n) n m ≤ U Y*(g+a*(m/n)) := by
    have e := radius_le hn' hm hY hH hx hp (by positivity : 0 < g*n) h1 h2 h3
    rwa [mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0)] at e
  have u := center_upper hf hn' hm X (le_of_not_ge fun h =>
    bad (.inl (.inl ⟨m,hm,hm',h⟩)))
  have l : -Q f m X ≤ (m:ℝ)/n^2*radius G (20*log n) n m :=
    le_of_not_gt fun h => bad (.inl (.inr ⟨m,hm,hm',h⟩))
  have v : |slopePart f m X| ≤ a*F*bias f (1/m) 0 + 20*log n/a/n :=
    le_of_not_ge fun h => bad (.inr ⟨m,hm,hm',h⟩)
  have z : 20*log n/a/n ≤ H*g := by
    rw [div_le_iff₀ (by positivity),div_le_iff₀ hp]
    change 20*log n ≤ H*a*(g*n) at h2
    linarith
  have d : B/n ≤ B*g := (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    (by rw [mul_assoc]; exact le_mul_of_one_le_right p h4)
  let R := g+a*(bias f (1/m) 0 + m/n)
  have pp := bias_nonneg f (1/m) 0
  have e : g+a*(m/n) ≤ R := by unfold R; gcongr; linarith
  have e' : g ≤ R := by unfold R; exact le_add_of_nonneg_right (by positivity)
  have t : 0 < R := hg.trans_le e'
  have fu : 0 ≤ U F := by unfold U; positivity
  have gu : 0 ≤ U G := by unfold U; positivity
  have qa : |Q f m X| ≤ (U F + U G + B)*R := by
    apply abs_le.mpr
    change Q f m X ≤ _ + B/n at u
    constructor
    · linarith [er G hG,mul_le_mul_of_nonneg_left e gu,mul_nonneg fu t.le,mul_nonneg p t.le]
    · linarith [er F hF,mul_le_mul_of_nonneg_left e fu,mul_nonneg gu t.le,
        mul_le_mul_of_nonneg_left e' p]
  have wb : |slopePart f m X| ≤ F*R+H*R := by
    have h : a*bias f (1/m) 0 ≤ R := by
      unfold R; linarith [show 0 ≤ a*(m/n) by positivity]
    linarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ F),
      mul_le_mul_of_nonneg_left e' (by linarith : 0 ≤ H)]
  exact (add_le_add qa wb).trans_eq (by unfold R g a; ring)

end OracleCount.RegularSecond.AIC
