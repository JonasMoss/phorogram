import NoLog.Main

/-! # Many small steps in a region of low height

`pairs g m` is 2 - g on [0,1/2). On [1/2,1) it alternates between 2g and 0 on intervals of length 2^(-m-1). Its square has
a bounded dyadic roughness if g²/2^(-m) is bounded. -/

open MeasureTheory Set
noncomputable section
namespace NoLog
open SampleTree Survey

/-- 2g and 0 in turn, on intervals of length 2^(-m-1). -/
def alt (g : ℝ) (m : ℕ) (x : ℝ) : ℝ := if Even ⌊2^(m+1) * x⌋ then 2*g else 0

/-- The density. -/
def pairs (g : ℝ) (m : ℕ) (x : ℝ) : ℝ := if x < 1/2 then 2 - g else alt g m x

variable {g : ℝ} {m : ℕ}

lemma alt_meas (g : ℝ) (m : ℕ) : Measurable (alt g m) := by
  have h : Measurable fun x : ℝ => ⌊2^(m+1) * x⌋ := Int.measurable_floor.comp (measurable_id.const_mul _)
  exact Measurable.ite (h (MeasurableSet.of_discrete (s := {z : ℤ | Even z}))) measurable_const measurable_const

lemma pairs_meas (g : ℝ) (m : ℕ) : Measurable (pairs g m) := Measurable.ite measurableSet_Iio measurable_const (alt_meas g m)

lemma alt_mem (h0 : 0 ≤ g) (x : ℝ) : 0 ≤ alt g m x ∧ alt g m x ≤ 2*g := by unfold alt; split_ifs <;> constructor <;> linarith

lemma pairs_mem (h0 : 0 ≤ g) (h1 : g ≤ 1) (x : ℝ) : 0 ≤ pairs g m x ∧ pairs g m x ≤ 2 := by
  have := alt_mem (m := m) h0 x
  unfold pairs; split_ifs <;> constructor <;> linarith

lemma half_alt (c : Bool) (g : ℝ) (m : ℕ) : half c (alt g (m+1)) = alt g m := by
  funext x
  cases c
  · simp only [half, alt]; congr 3; ring_nf
  · simp only [half, alt]
    have e : (2:ℝ)^(m+1+1) * ((x+1)/2) = 2^(m+1) * x + ((2^(m+1) : ℤ) : ℝ) := by push_cast; ring
    have h : Even ((2:ℤ)^(m+1)) := by rw [pow_succ]; exact Even.mul_left even_two _
    rw [e, Int.floor_add_intCast]; simp only [Int.even_add, h, iff_true]

lemma half_alt_zero {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : half false (alt g 0) x = 2*g ∧ half true (alt g 0) x = 0 := by
  have h1 : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.2 hx
  constructor
  · simp only [half, alt]; rw [show (2:ℝ)^(0+1) * (x/2) = x by ring, h1]; simp
  · simp only [half, alt]; rw [show (2:ℝ)^(0+1) * ((x+1)/2) = x + 1 by ring, Int.floor_add_one, h1]; simp

lemma alt_bd (h0 : 0 ≤ g) (m : ℕ) : Bd (alt g m) :=
  ⟨alt_meas g m, 2*g, fun x => abs_le.2 ⟨by linarith [(alt_mem (m := m) h0 x).1], (alt_mem h0 x).2⟩⟩

lemma alt_avg (h0 : 0 ≤ g) (m : ℕ) : avg (alt g m) = g := by
  induction m with
  | zero =>
    rw [split (alt_bd h0 0).int, avg_congr (g := fun _ => 2*g) fun x hx => (half_alt_zero hx).1,
      avg_congr (g := fun _ => 0) fun x hx => (half_alt_zero hx).2, avg_const, avg_const]; ring
  | succ m ih => rw [split (alt_bd h0 _).int, half_alt, half_alt, ih]; ring

lemma half_pairs {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    half false (pairs g (m+1)) x = 2 - g ∧ half true (pairs g (m+1)) x = alt g m x := by
  constructor
  · simp only [half, pairs]; rw [ite_eq_left (by linarith [hx.2])]
  · rw [← half_alt true]; simp only [half, pairs]; rw [ite_eq_right (by linarith [hx.1])]

lemma pairs_bd (h0 : 0 ≤ g) (h1 : g ≤ 1) (m : ℕ) : Bd (pairs g m) :=
  ⟨pairs_meas g m, 2, fun x => abs_le.2 ⟨by linarith [(pairs_mem (m := m) h0 h1 x).1], (pairs_mem h0 h1 x).2⟩⟩

lemma pairs_avg (h0 : 0 ≤ g) (h1 : g ≤ 1) (m : ℕ) : avg (pairs g (m+1)) = 1 := by
  rw [split (pairs_bd h0 h1 _).int, avg_congr (g := fun _ => 2-g) fun x hx => (half_pairs hx).1,
    avg_congr (g := alt g m) fun x hx => (half_pairs hx).2, avg_const, alt_avg h0]; ring

/-! ### The roughness -/

lemma res_near_const {f : ℝ → ℝ} (hf : Sq f) {c d : ℝ} (hd : 0 ≤ d) (h : ∀ x ∈ Ico (0:ℝ) 1, |f x - c| ≤ d) : √(res 0 f) ≤ d := by
  refine Real.sqrt_le_iff.2 ⟨hd, ?_⟩
  have h1 := dev hf c
  have h2 : avg (fun x => (f x - c)^2) ≤ avg fun _ => d^2 :=
    integral_mono_ae (hf.sub (.const c)).int_sq (integrable_const _) (ae_unit fun x hx => by
      change (f x - c)^2 ≤ d^2
      rw [← sq_abs]; have := h x hx; gcongr)
  rw [avg_const] at h2
  linarith [sq_nonneg (avg f - c)]

lemma spread_const {f : ℝ → ℝ} {c : ℝ} (h : ∀ x ∈ Ico (0:ℝ) 1, f x = c) (I : Node) :
    spread f (start I) (start I + len I) = 0 := by
  induction I generalizing f with
  | nil =>
    rw [spread_nil, res, avg_congr h, avg_const, avg_congr (g := fun _ => 0) fun x hx => by rw [h x hx]; ring, avg_const,
      Real.sqrt_zero]
  | cons d I ih =>
    rw [spread_cons]
    refine ih fun x ⟨a, b⟩ => ?_
    cases d <;> exact h _ ⟨by linarith, by linarith⟩

lemma alt_spread (h0 : 0 ≤ g) (I : Node) : spread (fun x => alt g m x ^ 2) (start I) (start I + len I) ≤
    if I.length ≤ m then 2*g^2 else 0 := by
  induction I generalizing m with
  | nil =>
    rw [spread_nil]; simp only [List.length_nil, zero_le, ite_true]
    refine res_near_const (c := 2*g^2) (.of_bd (alt_bd h0 m).sq) (by positivity) fun x _ => ?_
    unfold alt; split_ifs
    · rw [show (2*g)^2 - 2*g^2 = 2*g^2 by ring, abs_of_nonneg (by positivity)]
    · rw [show (0:ℝ)^2 - 2*g^2 = -(2*g^2) by ring, abs_neg, abs_of_nonneg (by positivity)]
  | cons c I ih =>
    rw [spread_cons, half_sq]
    cases m with
    | succ m => rw [half_alt]; simpa using ih (m := m)
    | zero =>
      cases c
      · rw [spread_const (c := (2*g)^2) fun x hx => by rw [(half_alt_zero hx).1]]; simp
      · rw [spread_const (c := 0) fun x hx => by rw [(half_alt_zero hx).2]; ring]; simp

lemma spread_congr {f h : ℝ → ℝ} (e : ∀ x ∈ Ico (0:ℝ) 1, f x = h x) (I : Node) :
    spread f (start I) (start I + len I) = spread h (start I) (start I + len I) := by
  induction I generalizing f h with
  | nil =>
    rw [spread_nil, spread_nil, res, res, avg_congr e, avg_congr (g := fun x => (h x - avg h)^2) fun x hx => by rw [e x hx]]
  | cons d I ih =>
    rw [spread_cons, spread_cons]
    refine ih fun x ⟨a, b⟩ => ?_
    cases d <;> exact e _ ⟨by linarith, by linarith⟩

theorem pairs_rel (h0 : 0 ≤ g) (h1 : g ≤ 1) (I : Node) :
    rel (fun x => pairs g (m+1) x ^ 2) I ≤ 4 + 2*g^2*2^(m+1) := by
  have hl := len_pos I
  have hp : 0 ≤ 2*g^2*2^(m+1) := by positivity
  rcases I with _ | ⟨c, I⟩
  · rw [rel, spread_nil]
    have : √(res 0 fun x => pairs g (m+1) x ^ 2) ≤ 4 :=
      res_near_const (c := 0) (.of_bd (pairs_bd h0 h1 _).sq) (by norm_num) fun x _ => by
        have := pairs_mem (m := m+1) h0 h1 x
        rw [sub_zero, abs_of_nonneg (sq_nonneg _)]; nlinarith
    simp only [len, List.length_nil, pow_zero, div_one]; linarith
  rw [rel, div_le_iff₀ hl, spread_cons, half_sq]
  cases c
  · rw [spread_const (c := (2-g)^2) fun x hx => by rw [(half_pairs hx).1]]; positivity
  · rw [spread_congr (h := fun x => alt g m x ^ 2) fun x hx => by rw [(half_pairs hx).2]]
    refine (alt_spread h0 I).trans ?_
    split_ifs with h
    · have h2 : 1 ≤ 2^(m+1) * len (true :: I) := by
        rw [len, List.length_cons, one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_right₀ one_le_two (by omega)
      have h3 : 2*g^2*1 ≤ 2*g^2*(2^(m+1) * len (true :: I)) := by gcongr
      nlinarith
    · positivity

/-- Disjoint dyadic intervals have together at most the length 1. -/
lemma family_len {S : Finset Node} (hS : (S : Set Node).Pairwise Apart) : ∑ I ∈ S, len I ≤ 1 := by
  have h := family_le (g := fun _ => 0) (p := 0) (V := 1) (fun S hS => by
    have hF : OracleCount.RoughRisk.Family S := ⟨hS.inside, hS.disjoint⟩
    have := hF.len_le (c := 0) (e := 1) (fun I hI => ⟨(hF.sub I hI).1, (hF.sub I hI).2.2⟩) zero_le_one
    simpa [roughSum, OracleCount.RoughRisk.len] using this) hS
  simpa using h

theorem pairs_rough {p D : ℝ} (hp : 0 ≤ p) (h0 : 0 ≤ g) (h1 : g ≤ 1) (hD : 4 + 2*g^2*2^(m+1) ≤ D) {S : Finset Node}
    (hS : (S : Set Node).Pairwise Apart) : ∑ I ∈ S, rel (fun x => pairs g (m+1) x ^ 2) I ^ p * len I ≤ D^p := by
  calc _ ≤ ∑ I ∈ S, D^p * len I := Finset.sum_le_sum fun I _ =>
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (rel_nonneg _ _) ((pairs_rel h0 h1 I).trans hD) hp) (len_pos I).le
    _ = D^p * ∑ I ∈ S, len I := (Finset.mul_sum _ _ _).symm
    _ ≤ D^p * 1 := by
        have : 0 ≤ 2*g^2*2^(m+1) := by positivity
        exact mul_le_mul_of_nonneg_left (family_len hS) (Real.rpow_nonneg (by linarith) _)
    _ = _ := mul_one _

end NoLog
