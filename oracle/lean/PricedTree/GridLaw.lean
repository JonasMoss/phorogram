import PricedTree.GridSpec
import PricedTree.Main

/-! The integer laws stay below the true laws. "Below" is tested on a class of functions: all
nondecreasing 1-Lipschitz functions, or those which are also convex. -/
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OracleCount.PricedTree.Grid
attribute [local irreducible] N B

/-- A class of test functions which the recursion x ↦ (s + x - t)₊ respects. -/
structure Tests (t : ℝ) (P : (ℝ → ℝ) → Prop) : Prop where
  mono : ∀ f, P f → Monotone f
  lip : ∀ f, P f → LipschitzWith 1 f
  shift : ∀ f, P f → ∀ s, 0 ≤ s → P fun x => f (max 0 (s + x - t))

theorem ramp_lip (t : ℝ) : LipschitzWith 1 fun x : ℝ => max 0 (x - t) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  have := abs_max_sub_max_le_max (0:ℝ) (x-t) 0 (y-t)
  rwa [sub_self, abs_zero, max_eq_right (abs_nonneg (x-t-(y-t))), show x - t - (y - t) = x - y by ring] at this

theorem shift_lip {f : ℝ → ℝ} (h : LipschitzWith 1 f) (s : ℝ) : LipschitzWith 1 fun x => f (s + x) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using h.dist_le_mul (s+x) (s+y)

def Mono (f : ℝ → ℝ) : Prop := Monotone f ∧ LipschitzWith 1 f
def Convex (f : ℝ → ℝ) : Prop := Monotone f ∧ LipschitzWith 1 f ∧ ConvexOn ℝ Set.univ f

theorem mono_shift {f : ℝ → ℝ} (h : Mono f) (s t : ℝ) : Mono fun x => f (max 0 (s + x - t)) := by
  refine ⟨fun x y hxy => h.1 (max_le_max le_rfl (by linarith)), ?_⟩
  have := h.2.comp (shift_lip (ramp_lip t) s)
  rwa [one_mul] at this

theorem mono_tests (t : ℝ) : Tests t Mono := ⟨fun _ h => h.1, fun _ h => h.2, fun _ h s _ => mono_shift h s t⟩

theorem convex_tests (t : ℝ) : Tests t Convex := by
  refine ⟨fun _ h => h.1, fun _ h => h.2.1, fun f h s _ => ?_⟩
  obtain ⟨h1, h2⟩ := mono_shift ⟨h.1, h.2.1⟩ s t
  refine ⟨h1, h2, convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  refine (h.1 ?_).trans (h.2.2.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)
  simp only [smul_eq_mul]
  refine max_le (by positivity) ?_
  have h3 := mul_le_mul_of_nonneg_left (le_max_right 0 (s+x-t)) ha
  have h4 := mul_le_mul_of_nonneg_left (le_max_right 0 (s+y-t)) hb
  calc s + (a*x+b*y) - t = a*(s+x-t) + b*(s+y-t) := by linear_combination (t-s)*hab
    _ ≤ _ := add_le_add h3 h4

theorem lip_int {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {F : ℝ → ℝ}
    (hF : LipschitzWith 1 F) {X : Ω → ℝ} (hX : Integrable X μ) : Integrable (fun o => F (X o)) μ := by
  refine ((integrable_const |F 0|).add hX.norm).mono' (hF.continuous.comp_aestronglyMeasurable hX.1)
    (ae_of_all _ fun o => ?_)
  have := hF.dist_le_mul (X o) 0
  rw [Real.dist_eq, NNReal.coe_one, one_mul, Real.dist_eq, sub_zero] at this
  rw [Real.norm_eq_abs]
  change _ ≤ |F 0| + ‖X o‖
  rw [Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (F (X o)) (F 0)]

theorem sum_int {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (I : Finset ℕ) (e : ℕ → ℝ) {f : ℕ → Ω → ℝ}
    {g : Ω → ℝ} (hf : ∀ b, Integrable (f b) μ) (hg : Integrable g μ) (h : ∀ o, ∑ b ∈ I, e b * f b o ≤ g o) :
    ∑ b ∈ I, e b * ∫ o, f b o ∂μ ≤ ∫ o, g o ∂μ := by
  rw [sum_congr rfl fun b _ => (integral_const_mul (e b) (f b)).symm,
    ← integral_finsetSum _ fun b _ => (hf b).const_mul _]
  exact integral_mono (integrable_finsetSum _ fun b _ => (hf b).const_mul _) hg h

/-- The masses z at 0, h, 2h, … are below the law of Z². -/
def SquareBelow (P : (ℝ → ℝ) → Prop) (h : ℝ) (Q : ℕ) (z : ℕ → ℕ) : Prop :=
  ∀ f, P f → ∑ c ∈ range Q, (z c : ℝ) * f (c*h) ≤ N * ∫ x, f (x^2) ∂gaussianReal 0 1

/-- The masses e are below the law of the gain to depth j. -/
def GainBelow (P : (ℝ → ℝ) → Prop) (h t : ℝ) (K : ℕ) (e : ℕ → ℕ) (j : ℕ) : Prop :=
  ∀ f, P f → ∑ i ∈ range K, (e i : ℝ) * f (i*h) ≤ N * ∫ Z, f (gain t j Z) ∂noise

theorem triple_below {P : (ℝ → ℝ) → Prop} {h t : ℝ} (hh : 0 ≤ h) {K Q j : ℕ} {e z : ℕ → ℕ}
    (hz : SquareBelow P h Q z) (he : GainBelow P h t K e j) {F : ℝ → ℝ} (hF : LipschitzWith 1 F)
    (hP : ∀ s, 0 ≤ s → P fun x => F (s + x)) :
    triple K Q e z (fun i => F (i*h)) ≤ (N:ℝ)^3 * ∫ p : ℝ × Field × Field,
      F (p.1^2 + gain t j p.2.1 + gain t j p.2.2) ∂(gaussianReal 0 1).prod (noise.prod noise) := by
  set γ := gaussianReal 0 1
  set G := gain t j
  have iG : Integrable G noise := gain_int t j
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have i1 (s : ℝ) : Integrable (fun x : ℝ => F (s + x^2)) γ := lip_int (shift_lip hF s) sq_int
  have i2 (s : ℝ) : Integrable (fun p : ℝ × Field => F (s + p.1^2 + G p.2)) (γ.prod noise) :=
    lip_int hF (((integrable_const s).add (sq_int.comp_fst _)).add (iG.comp_snd _))
  have i3 : Integrable (fun p : (ℝ × Field) × Field => F (p.1.1^2 + G p.1.2 + G p.2))
      ((γ.prod noise).prod noise) :=
    lip_int hF ((((sq_int.comp_fst _).add (iG.comp_snd _)).comp_fst _).add (iG.comp_snd _))
  have step1 (a b : ℕ) : ∑ c ∈ range Q, (z c:ℝ) * F (((a+b+c:ℕ):ℝ)*h) ≤ N * ∫ x, F (a*h + b*h + x^2) ∂γ := by
    refine le_of_eq_of_le (sum_congr rfl fun c _ => ?_) (hz (fun y => F (a*h+b*h+y)) (hP (a*h+b*h) (by positivity)))
    push_cast; rw [add_mul, add_mul]
  have step2 (a : ℕ) : ∑ b ∈ range K, (e b:ℝ) * ∫ x, F (a*h + b*h + x^2) ∂γ ≤
      N * ∫ p : ℝ × Field, F (a*h + p.1^2 + G p.2) ∂γ.prod noise := by
    rw [integral_prod _ (i2 _), ← integral_const_mul]
    have k := (i2 (a*h)).integral_prod_left.const_mul (N:ℝ)
    refine sum_int (range K) (fun b => (e b:ℝ)) (f := fun (b : ℕ) (x : ℝ) => F (a*h + b*h + x^2))
      (fun b => i1 (a*h+b*h)) k fun x => ?_
    refine le_of_eq_of_le (sum_congr rfl fun b _ => ?_) (he (fun y => F (a*h+x^2+y)) (hP (a*h+x^2) (by positivity)))
    rw [show (a:ℝ)*h + b*h + x^2 = a*h + x^2 + b*h by ring]
  have step3 : ∑ a ∈ range K, (e a:ℝ) * ∫ p : ℝ × Field, F (a*h + p.1^2 + G p.2) ∂γ.prod noise ≤
      N * ∫ p : (ℝ × Field) × Field, F (p.1.1^2 + G p.1.2 + G p.2) ∂(γ.prod noise).prod noise := by
    rw [integral_prod _ i3, ← integral_const_mul]
    have k := i3.integral_prod_left.const_mul (N:ℝ)
    refine sum_int (range K) (fun a => (e a:ℝ))
      (f := fun (a : ℕ) (p : ℝ × Field) => F (a*h + p.1^2 + G p.2)) (fun a => i2 (a*h)) k fun p => ?_
    refine le_of_eq_of_le (sum_congr rfl fun a _ => ?_)
      (he (fun y => F (p.1^2 + G p.2 + y)) (hP (p.1^2 + G p.2) (add_nonneg (sq_nonneg _) (gain_nonneg t j p.2))))
    rw [show (a:ℝ)*h + p.1^2 + G p.2 = p.1^2 + G p.2 + a*h by ring]
  have assoc : ∫ p : (ℝ × Field) × Field, F (p.1.1^2 + G p.1.2 + G p.2) ∂(γ.prod noise).prod noise =
      ∫ p : ℝ × Field × Field, F (p.1^2 + G p.2.1 + G p.2.2) ∂γ.prod (noise.prod noise) :=
    (measurePreserving_prodAssoc γ noise noise).integral_comp MeasurableEquiv.prodAssoc.measurableEmbedding
      fun p : ℝ × Field × Field => F (p.1^2 + G p.2.1 + G p.2.2)
  rw [assoc] at step3
  calc _ = ∑ a ∈ range K, (e a:ℝ) * ∑ b ∈ range K, (e b:ℝ) * ∑ c ∈ range Q, (z c:ℝ) * F (((a+b+c:ℕ):ℝ)*h) := by
        simp only [triple, mul_sum, ← mul_assoc]
    _ ≤ ∑ a ∈ range K, (e a:ℝ) * ∑ b ∈ range K, (e b:ℝ) * (N * ∫ x, F (a*h + b*h + x^2) ∂γ) := by
        gcongr with a _ b _; exact step1 a b
    _ = ∑ a ∈ range K, (e a:ℝ) * (N * ∑ b ∈ range K, (e b:ℝ) * ∫ x, F (a*h + b*h + x^2) ∂γ) := by
        refine sum_congr rfl fun a _ => ?_
        congr 1; rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
    _ ≤ ∑ a ∈ range K, (e a:ℝ) * (N * (N * ∫ p : ℝ × Field, F (a*h + p.1^2 + G p.2) ∂γ.prod noise)) := by
        gcongr with a _; exact step2 a
    _ = N^2 * ∑ a ∈ range K, (e a:ℝ) * ∫ p : ℝ × Field, F (a*h + p.1^2 + G p.2) ∂γ.prod noise := by
        rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    _ ≤ N^2 * (N * ∫ p : ℝ × Field × Field, F (p.1^2 + G p.2.1 + G p.2.2) ∂γ.prod (noise.prod noise)) := by gcongr
    _ = _ := by ring

theorem gain_step {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (t : ℝ) (j : ℕ) :
    ∫ Z, f (gain t (j+1) Z) ∂noise = ∫ p : ℝ × Field × Field,
      f (max 0 (p.1^2 + gain t j p.2.1 + gain t j p.2.2 - t)) ∂(gaussianReal 0 1).prod (noise.prod noise) := by
  have m : AEStronglyMeasurable (fun Z => f (gain t (j+1) Z)) noise :=
    (hf.continuous.measurable.comp (gain_meas t _)).aestronglyMeasurable
  have h := split.map_eq
  rw [← h] at m
  conv_lhs => rw [← h]
  rw [integral_map split.measurable.aemeasurable m]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change f (max 0 (p.1^2 - t + gain t j p.2.1 + gain t j p.2.2)) = _
  congr 2; ring

theorem step_below {P : (ℝ → ℝ) → Prop} {h t : ℝ} (hh : 0 ≤ h) {K Q T C r g q j : ℕ} {e z : ℕ → ℕ}
    (hP : Tests t P) (ht : t = T*h) (hC : 0 < C) (hK : K = C+1) (hg : Law K g e) (hq : Law Q q z)
    (hr : 2*K + Q ≤ T+1+(C-1)+r) (hz : SquareBelow P h Q z) (he : GainBelow P h t K e j) :
    ∃ e', Law K (step q T C r g) e' ∧ GainBelow P h t K e' (j+1) := by
  obtain ⟨e', h1, h2⟩ := step_law hC hK hg hq hr
  refine ⟨e', h1, fun f hf => ?_⟩
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr N_pos
  have a := h2 (fun i => f (i*h)) fun i k hik => hP.mono f hf (by gcongr)
  have lf := hP.lip f hf
  have b := triple_below hh hz he (F := fun y => f (max 0 (y - t))) (by have := lf.comp (ramp_lip t); rwa [one_mul] at this)
    (fun s hs => hP.shift f hf s hs)
  have c : triple K Q e z (fun i => f (((i-T:ℕ):ℝ)*h)) = triple K Q e z fun i => f (max 0 (i*h - t)) := by
    unfold triple
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun w _ => ?_
    congr 1
    change f _ = f _
    congr 1
    rcases le_total T (x+y+w) with l | l
    · rw [Nat.cast_sub l, ht, sub_mul, max_eq_right]
      rw [← sub_mul]; exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast l)) hh
    · rw [Nat.sub_eq_zero_of_le l, ht, max_eq_left]; · simp
      rw [← sub_mul]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast l)) hh
  rw [c] at a
  rw [gain_step lf]
  have d := a.trans b
  rw [show ((N:ℝ)^3) = N^2*N by ring, mul_assoc] at d
  exact le_of_mul_le_mul_left d (by positivity)

theorem start_law {K : ℕ} (hK : 0 < K) : Law K N fun i => if i = 0 then N else 0 := by
  constructor <;> simp [hK]

theorem start_below {P : (ℝ → ℝ) → Prop} (h t : ℝ) {K : ℕ} (hK : 0 < K) :
    GainBelow P h t K (fun i => if i = 0 then N else 0) 0 := by
  intro f _
  simp only [Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul, sum_ite_eq', mem_range, hK, ite_true, gain,
    integral_const, probReal_univ, one_smul]
  exact le_rfl

theorem iter_below {P : (ℝ → ℝ) → Prop} {h t : ℝ} (hh : 0 ≤ h) {K Q T C r q : ℕ} {z : ℕ → ℕ}
    (hP : Tests t P) (ht : t = T*h) (hC : 0 < C) (hK : K = C+1) (hq : Law Q q z)
    (hr : 2*K + Q ≤ T+1+(C-1)+r) (hz : SquareBelow P h Q z) (m : ℕ) : ∀ (g j : ℕ) (e : ℕ → ℕ),
    Law K g e → GainBelow P h t K e j → ∃ e', Law K (iter q T C r m g) e' ∧ GainBelow P h t K e' (j+m) := by
  induction m with
  | zero => exact fun g j e a b => ⟨e, a, b⟩
  | succ m ih =>
    intro g j e a b
    obtain ⟨e1, a1, b1⟩ := step_below hh hP ht hC hK a hq hr hz b
    rw [iter, force_eq, show j+(m+1) = j+1+m by ring]
    exact ih _ _ _ a1 b1

theorem Law.dig_eq {K g : ℕ} {e : ℕ → ℕ} (h : Law K g e) {i : ℕ} (hi : i < K) : dig g i = e i := by
  let M (i : ℕ) := if i < K then e i else 0
  have e1 : g = ∑ i ∈ range K, M i * B^i := by
    rw [h.2]; exact sum_congr rfl fun i hi => by simp [M, mem_range.mp hi]
  rw [e1, dig_sum _ hi]; · simp [M, hi]
  intro i
  refine lt_of_le_of_lt (b := N) ?_ ((Nat.le_self_pow (by norm_num) N).trans_lt N_lt)
  by_cases hi : i < K
  · simp only [M, hi, ite_true]; rw [← h.1]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  · simp [M, hi]

theorem mean_eq (k n i s : ℕ) : mean k n i s = s + ∑ a ∈ range k, (i+a) * dig n a := by
  induction k generalizing n i s with
  | zero => simp [mean]
  | succ k ih =>
    rw [mean, force_eq, force_eq, ih, sum_range_succ', dig_zero]
    simp only [dig_succ, show ∀ a, i+1+a = i+(a+1) from fun a => by ring]; ring

theorem pack_eq (l : List ℕ) : pack l = ∑ i ∈ range l.length, l.getD i 0 * B^i := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    rw [pack, ih, List.length_cons, sum_range_succ', mul_sum]
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, pow_succ]
    rw [add_comm]; congr 1; exact sum_congr rfl fun i _ => by ring

theorem sum_getD (l : List ℕ) : ∑ i ∈ range l.length, l.getD i 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.length_cons, sum_range_succ']; simp only [List.getD_cons_zero, List.getD_cons_succ, ih, List.sum_cons, add_comm]

theorem pack_law {l : List ℕ} (h : l.sum = N) : Law l.length (pack l) fun i => l.getD i 0 :=
  ⟨(sum_getD l).trans h, pack_eq l⟩

end OracleCount.PricedTree.Grid
