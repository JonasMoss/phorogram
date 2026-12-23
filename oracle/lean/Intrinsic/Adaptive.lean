module

public import Intrinsic.Sampling
public import Intrinsic.Selection

open Finset Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.CellLaw

variable {α : Type*} [Fintype α] (P : CellLaw α) {n : ℕ}
    {ι : Type*} [Fintype ι]

/-- Adaptive noise without nestedness or independence of the choice.
Each candidate may use a different partition of the fine cells. -/
theorem selected_noise {β : Type*} [Fintype β] [DecidableEq β]
    (B : ι → α → β) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (s : (Fin n → α) → ι) {t : ℝ} (ht : 0 < t) :
    P.expect (fun x => n * P.noise (B (s x)) (d (s x)) x) ≤
      t * P.expect (fun x => d (s x)) + 96 / t * ∑ i, d i := by
  let R := fun i (x : Fin n → α) => (n:ℝ)^2 / (t*d i) * P.noise (B i) (d i) x ^ 2
  have hr (i) (x : Fin n → α) : 0 ≤ R i x := by
    unfold R
    have := hd i
    positivity
  have h (x : Fin n → α) : n * P.noise (B (s x)) (d (s x)) x ≤
      t * d (s x) + ∑ i, R i x := by
    apply le_trans _ (add_le_add (le_refl _) (single_le_sum
      (f := fun i => R i x) (fun i _ => hr i x) (mem_univ (s x))))
    unfold R
    have := hd (s x)
    field_simp
    nlinarith [sq_nonneg (t*d (s x) - n*P.noise (B (s x)) (d (s x)) x),
      sq_nonneg (t*d (s x)), sq_nonneg ((n:ℝ)*P.noise (B (s x)) (d (s x)) x)]
  refine (P.expect_mono h).trans ?_
  rw [expect_add, expect_mul, expect_sum, mul_sum]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro i _
  unfold R
  rw [expect_mul]
  have := hd i
  refine (mul_le_mul_of_nonneg_left (P.noise_fourth n (B i) (d i)) (by positivity)).trans ?_
  by_cases hn : n = 0
  · subst n; simp; positivity
  apply le_of_eq
  field_simp

/-- For dyadic dimensions the sum is at most 2K. The selector may depend
on every observation. A common output alphabet can be obtained by padding. -/
theorem selected_noise_limit
    {A B I : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    [∀ n, DecidableEq (B n)] [∀ n, Fintype (I n)]
    (p : ∀ n, CellLaw (A n)) (C : ∀ n, I n → A n → B n)
    (d : ∀ n, I n → ℝ) (hd : ∀ n i, 0 < d n i)
    (s : ∀ n, (Fin n → A n) → I n) (K : ℕ → ℝ) (hK : ∀ n, 0 < K n)
    (hsum : ∀ n, ∑ i, d n i ≤ 2 * K n)
    (hlim : Tendsto (fun n => (p n).expect (fun x => d n (s n x)) / K n) atTop (𝓝 0)) :
    Tendsto (fun n => (p n).expect (fun x =>
      n * (p n).noise (C n (s n x)) (d n (s n x)) x) / K n) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le ?_, ?_⟩
  · apply div_nonneg _ (hK n).le
    rw [← (p n).expect_const (n := n) 0]
    apply expect_mono
    intro x
    have := hd n (s n x)
    unfold noise
    positivity
  intro ε he
  let t := 384 / ε
  have ht : 0 < t := by unfold t; positivity
  filter_upwards [(hlim.const_mul t).eventually
    (gt_mem_nhds (show t*0 < ε/2 by rw [mul_zero]; positivity))] with n hn
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right
    ((p n).selected_noise (C n) (d n) (hd n) (s n) ht) (hK n).le)
  rw [add_div, mul_div_assoc]
  apply lt_of_lt_of_le (add_lt_add_of_lt_of_le hn
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hsum n)
      (show 0 ≤ 96/t by positivity)) (hK n).le))
  have := hK n
  unfold t
  apply le_of_eq
  field_simp
  ring

def empirical (f : α → ℝ) (x : Fin n → α) := (1 / (n:ℝ)) * ∑ i, f (x i)

def ordered (H : α → α → ℝ) (x : Fin n → α) :=
  (1 / ((n:ℝ)*(n-1))) * ∑ i, ∑ j, pair H i j x

theorem empirical_bound (f : α → ℝ) (hf : P.avg f = 0)
    {M : ℝ} (hv : P.avg (fun a => f a ^ 2) ≤ M) :
    P.expect (n := n) (fun x => empirical f x ^ 2) ≤ M / n := by
  simp only [empirical, mul_pow]
  rw [expect_mul, P.empirical_sq n f hf]
  by_cases hn : n = 0
  · simp [hn]
  field_simp
  exact hv

theorem ordered_bound (hn : 2 ≤ n) (H : α → α → ℝ)
    (hs : ∀ a b, H a b = H b a) (hc : ∀ a, P.avg (H a) = 0)
    {V : ℝ} (hV : 0 ≤ V) (hv : P.avg (fun a => P.avg (fun b => H a b ^ 2)) ≤ V) :
    P.expect (n := n) (fun x => ordered H x ^ 2) ≤ 2*V / ((n:ℝ)-1)^2 := by
  unfold ordered
  simp only [mul_pow]
  rw [expect_mul]
  refine (mul_le_mul_of_nonneg_left (P.pair_sq n H hs hc hV hv) (by positivity)).trans ?_
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have : 0 < (n:ℝ)-1 := by linarith
  have : 0 < (n:ℝ) := by linarith
  apply le_of_eq
  field_simp

/-- Finite-sample comparison for a score with a common offset and a
Hoeffding decomposition. L is the normalized linear component (zero for
zero bias). V may depend on resolution. No maximum or tail bound assumed. -/
theorem selected_bias (hn : 2 ≤ n)
    (score : (Fin n → α) → ι → ℝ) (s : (Fin n → α) → ι) (j : ι)
    (bias pen : ι → ℝ) (offset : (Fin n → α) → ℝ)
    (L : ι → α → ℝ) (H : ι → α → α → ℝ)
    (hp : ∀ i, 0 ≤ pen i) (hb : ∀ i, 0 ≤ bias i)
    (hmin : ∀ x, score x (s x) ≤ score x j)
    (hscore : ∀ x i, score x i + offset x - (bias i ^ 2 + pen i) =
      2 * empirical (L i) x * bias i + ordered (H i) x)
    (hc : ∀ i, P.avg (L i) = 0) {M : ℝ}
    (hv : ∀ i, P.avg (fun a => L i a ^ 2) ≤ M)
    (hs : ∀ i a b, H i a b = H i b a) (hz : ∀ i a, P.avg (H i a) = 0)
    (V : ι → ℝ) (hV : ∀ i, 0 ≤ V i)
    (hpair : ∀ i, P.avg (fun a => P.avg (fun b => H i a b ^ 2)) ≤ V i)
    {t : ℝ} (ht : 0 < t) :
    P.expect (fun x => bias (s x) ^ 2 + pen (s x)) ≤
      3 * (bias j ^ 2 + pen j) + 8 * (Fintype.card ι * (M/n)) +
        4 * (t + 1/t * ∑ i, 2 * V i / ((n:ℝ)-1)^2) := by
  let Z := fun x : Fin n → α => ∑ i, empirical (L i) x ^ 2
  let W := fun x : Fin n → α => ∑ i, ordered (H i) x ^ 2
  have he (x : Fin n → α) : bias (s x) ^ 2 + pen (s x) ≤
      3 * (bias j ^ 2 + pen j) + 8 * Z x + 4 * (t + 1/t * W x) := by
    have hnz : 0 ≤ Z x := sum_nonneg fun _ _ => sq_nonneg _
    rw [← Real.sq_sqrt hnz]
    apply scale_bound (score x) bias pen (s x) j _ _ (offset x) hp (hmin x)
    intro i
    rw [hscore]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_mul, abs_mul, abs_of_nonneg (hb i), abs_of_pos (by norm_num : (0:ℝ) < 2)]
      apply mul_le_mul_of_nonneg_right _ (hb i)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs]
      exact single_le_sum (f := fun i => empirical (L i) x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    · have hu : ordered (H i) x ^ 2 ≤ W x :=
        single_le_sum (f := fun i => ordered (H i) x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
      field_simp
      nlinarith [sq_nonneg (t - |ordered (H i) x|), sq_abs (ordered (H i) x),
        mul_nonneg ht.le (abs_nonneg (ordered (H i) x))]
  refine (P.expect_mono he).trans ?_
  rw [expect_add, expect_add, expect_const, expect_mul, expect_mul, expect_add,
    expect_const, expect_mul]
  unfold Z W
  rw [expect_sum, expect_sum]
  gcongr
  · simpa using sum_le_sum (s := univ) (fun i _ => P.empirical_bound (n := n)
      (L i) (hc i) (hv i))
  · exact P.ordered_bound hn _ (hs _) (hz _) (hV _) (hpair _)

end OracleCount.Intrinsic.CellLaw
