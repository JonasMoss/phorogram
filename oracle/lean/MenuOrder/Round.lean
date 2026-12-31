import MenuOrder.Compare
import MeshExcess.UpperRound

/-! # Rounding the knots to even points

All odd knots move one step to the left, or all move one step to the right. The mean of the two costs
bounds the optimum with even knots (`round_mean`). The first order terms of the bias cancel. -/

open Set
noncomputable section
namespace OracleCount.MenuOrder
open SharpRisk MeshExcess

variable {α g Ξ : ℕ → ℝ} {A : ℝ} {i j k m M : ℕ}

/-- Squared noise of the two cells next to k. -/
def cell2 (g : ℕ → ℝ) (k : ℕ) : ℝ := g (k-1) ^ 2 + g k ^ 2

theorem cell2_nonneg (g : ℕ → ℝ) (k : ℕ) : 0 ≤ cell2 g k := by unfold cell2; positivity

/-- Sum of range times squared noise over the knots. -/
def weight (A : ℝ) (α g : ℕ → ℝ) (M : ℕ) : ℝ :=
  knotSum (taxed A α g) (fun i k j => (osc α i k + osc α k j) * cell2 g k) M

/-- Sum of the squared ranges over the knots. -/
def ranges (A : ℝ) (α g : ℕ → ℝ) (M : ℕ) : ℝ :=
  knotSum (taxed A α g) (fun i k j => (osc α i k + osc α k j)^2) M

/-- Base cost of the taxed chain. -/
def chainBase (A : ℝ) (α g : ℕ → ℝ) (M : ℕ) : ℝ := binSum (taxed A α g) (base α g) M

theorem opt_ceil_le (c c' : ℕ → ℕ → ℝ) (n : ℕ) : opt c' ((n+1)/2) ≤
    binSum c (fun i j => if (i+1)/2 = (j+1)/2 then 0 else c' ((i+1)/2) ((j+1)/2)) n := by
  induction n using chain_ind c with
  | h0 => simp [binSum_zero, opt_zero]
  | hs n hn ih =>
    rw [binSum_pos _ _ hn]
    split_ifs with h
    · rw [← h]; linarith
    · have h1 := prev_lt c hn
      have := opt_le c' (show (prev c n + 1) / 2 < (n+1) / 2 by omega)
      linarith

/-- Extra cost of one rounded bin. The end k moves by u k. This changes the sums of g, α and α² by
x k, y k and z k. -/
def extra (α g : ℕ → ℝ) (u x y z : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (z j - z i) + 2*(MeshExcess.slope g i j * (x j - x i)) +
    (MeshExcess.slope α i j ^ 2 - MeshExcess.slope g i j ^ 2) * (u j - u i) -
    2*(MeshExcess.slope α i j * (y j - y i)) +
    12/((j:ℝ) - i) * (x i ^ 2 + x j ^ 2) + 6*(MeshExcess.slope g i j ^ 2/((j:ℝ) - i))

theorem round_core {n v S P x y : ℝ} (hn : 0 < n) (hv : v^2 ≤ 1) (h3 : n ≤ 3*(n+v)) :
    ((S+x)^2 - (P+y)^2)/(n+v) ≤ (S^2 - P^2)/n + 2*((S/n)*x) + ((P/n)^2 - (S/n)^2)*v -
      2*((P/n)*y) + 6*(x^2/n) + 6*((S/n)^2/n) := by
  have hh : 0 < n + v := by linarith
  have e : ((S+x)^2 - (P+y)^2)/(n+v) = (S^2 - P^2)/n + 2*((S/n)*x) + ((P/n)^2 - (S/n)^2)*v -
      2*((P/n)*y) + (x - S/n*v)^2/(n+v) - (y - P/n*v)^2/(n+v) := by field_simp; ring
  have h1 : 0 ≤ (y - P/n*v)^2/(n+v) := by positivity
  have h2 : (x - S/n*v)^2/(n+v) ≤ (6*(x^2 + (S/n)^2))/n := by
    rw [div_le_div_iff₀ hh hn]
    have h4 : (S/n*v)^2 ≤ (S/n)^2 := by
      rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) hv
    have h5 : (x - S/n*v)^2 ≤ 2*(x^2 + (S/n)^2) := by nlinarith [sq_nonneg (x + S/n*v)]
    calc _ ≤ 2*(x^2 + (S/n)^2) * (3*(n+v)) := by gcongr
      _ = _ := by ring
  have e2 : (6*(x^2 + (S/n)^2))/n = 6*(x^2/n) + 6*((S/n)^2/n) := by ring
  linarith

/-- One rounded bin, for any rounding ρ that moves points by at most one step. -/
theorem round_bin (ρ : ℕ → ℕ) (h : i < j) (hv : (((ρ j:ℝ) - j) - ((ρ i:ℝ) - i))^2 ≤ 1)
    (hc : (ρ i = ρ j ∧ j = i + 1) ∨ (ρ i < ρ j ∧ (j:ℝ) - i ≤ 3*((ρ j:ℝ) - ρ i))) :
    (if ρ i = ρ j then 0 else base α g (ρ i) (ρ j)) ≤ base α g i j +
      extra α g (fun k => (ρ k:ℝ) - k) (fun k => psum g (ρ k) - psum g k)
        (fun k => psum α (ρ k) - psum α k)
        (fun k => psum (fun l => α l ^ 2) (ρ k) - psum (fun l => α l ^ 2) k) i j := by
  have hn := len_pos h
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h1]
    have e1 : (j:ℝ) - i = 1 := by rw [h2]; push_cast; ring
    unfold base extra MeshExcess.slope
    beta_reduce
    rw [h1]
    have e2 : ((ρ j:ℝ) - j) - ((ρ j:ℝ) - i) = -1 := by linarith
    rw [e1, e2]
    set S := psum g j - psum g i with hS
    set P := psum α j - psum α i with hP
    have e3 : (psum g (ρ j) - psum g j) - (psum g (ρ j) - psum g i) = -S := by rw [hS]; ring
    have e4 : (psum α (ρ j) - psum α j) - (psum α (ρ j) - psum α i) = -P := by rw [hP]; ring
    rw [e3, e4]
    have := sq_nonneg (psum g (ρ j) - psum g i)
    have := sq_nonneg (psum g (ρ j) - psum g j)
    have := sq_nonneg S
    ring_nf at *
    nlinarith
  · rw [ite_eq_right h1.ne]
    set n := (j:ℝ) - i with hndef
    set v := ((ρ j:ℝ) - j) - ((ρ i:ℝ) - i) with hvdef
    have e1 : (ρ j:ℝ) - ρ i = n + v := by rw [hndef, hvdef]; ring
    rw [e1] at h2
    have h3 := round_core (S := psum g j - psum g i) (P := psum α j - psum α i)
      (x := (psum g (ρ j) - psum g j) - (psum g (ρ i) - psum g i))
      (y := (psum α (ρ j) - psum α j) - (psum α (ρ i) - psum α i)) hn hv h2
    have h6 : 6*(((psum g (ρ j) - psum g j) - (psum g (ρ i) - psum g i))^2/n) ≤
        12/n*((psum g (ρ i) - psum g i)^2 + (psum g (ρ j) - psum g j)^2) := by
      set a := psum g (ρ j) - psum g j
      set b := psum g (ρ i) - psum g i
      have h7 : (a - b)^2/n ≤ 2*(b^2 + a^2)/n := by
        gcongr; nlinarith [sq_nonneg (a + b)]
      have h8 : 12/n*(b^2 + a^2) = 6*(2*(b^2 + a^2)/n) := by ring
      rw [h8]; linarith
    unfold base extra MeshExcess.slope
    rw [e1]
    have e2 : psum g (ρ j) - psum g (ρ i) = (psum g j - psum g i) +
      ((psum g (ρ j) - psum g j) - (psum g (ρ i) - psum g i)) := by ring
    have e3 : psum α (ρ j) - psum α (ρ i) = (psum α j - psum α i) +
      ((psum α (ρ j) - psum α j) - (psum α (ρ i) - psum α i)) := by ring
    rw [e2, e3]
    linarith

/-! ### The noise of the bins -/

/-- Ξ l bounds the squared slope of the noise on every interval near l. -/
def Dominates (Ξ : ℕ → ℝ) (g : ℕ → ℝ) (M : ℕ) : Prop :=
  ∀ i j l, i < j → j ≤ M → i ≤ l + (j-i) → l ≤ j + (j-i) → MeshExcess.slope g i j ^ 2 ≤ Ξ l

/-- Variation of α, weighted with Ξ. -/
def wvar (α Ξ : ℕ → ℝ) (j : ℕ) : ℝ := ∑ l ∈ Finset.range j, |α (l+1) - α l| * Ξ l

theorem pair_le_var (h1 : i < k) (h2 : k < j) : osc α i k + osc α k j ≤ var α j - var α i := by
  have := osc_le_var (α := α) h1.le
  have := osc_le_var (α := α) h2.le
  linarith

theorem range_mul_le (h1 : i < k) (h2 : k < j) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ l ∈ Finset.Ico i j, t ≤ Ξ l) :
    (osc α i k + osc α k j) * t ≤ wvar α Ξ j - wvar α Ξ i := by
  refine (mul_le_mul_of_nonneg_right (pair_le_var h1 h2) ht).trans ?_
  unfold var wvar
  rw [← Finset.sum_Ico_eq_sub _ (h1.trans h2).le, ← Finset.sum_Ico_eq_sub _ (h1.trans h2).le,
    Finset.sum_mul]
  exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (h l hl) (abs_nonneg _)

theorem square_le_base (α g : ℕ → ℝ) (h : i < j) :
    MeshExcess.slope g i j ^ 2/((j:ℝ) - i) ≤ base α g i j / ((j:ℝ)-i)^2 := by
  have h1 := len_pos h
  rw [base_eq α g h, MeshExcess.slope]
  have h2 : 0 ≤ ∑ l ∈ Finset.Ico i j, (α l - MeshExcess.slope α i j)^2 := by positivity
  rw [div_le_div_iff₀ h1 (by positivity)]
  have e : ((psum g j - psum g i)/((j:ℝ)-i))^2 * ((j:ℝ)-i)^2 = (psum g j - psum g i)^2 := by
    field_simp
  have e2 : (psum g j - psum g i)^2/((j:ℝ)-i)*((j:ℝ)-i) = (psum g j - psum g i)^2 := by field_simp
  rw [e, add_mul, e2]
  have := mul_nonneg h2 h1.le
  linarith

/-- Sum over the bins of squared slope over length. -/
theorem slopes_le (hΞ : Dominates Ξ g M) (hM : 0 < M) (hΞ0 : ∀ l, 0 ≤ Ξ l) :
    binSum (taxed A α g) (fun i j => MeshExcess.slope g i j ^ 2/((j:ℝ) - i)) M ≤
      12 * wvar α Ξ M + 8 * ranges A α g M + chainBase A α g M / (M:ℝ)^2 := by
  set c := taxed A α g with hc
  have h1 := binSum_le_knotSum (c := c) (f := fun i j => MeshExcess.slope g i j ^ 2/((j:ℝ) - i)) hM
    fun i j h _ => by have := len_pos h; positivity
  have h2 : knotSum c (fun i k j => MeshExcess.slope g i k ^ 2/((k:ℝ) - i) +
      MeshExcess.slope g k j ^ 2/((j:ℝ) - k)) M ≤
      knotSum c (fun i k j => 6*(wvar α Ξ j - wvar α Ξ i) + 8*(osc α i k + osc α k j)^2) M := by
    refine knotSum_mono' fun i k j h1 h2 h3 ho => ?_
    obtain ⟨h4, h5⟩ := taxed_knot h1 h2 ho
    have hl := pair_nonneg α i k j
    have ha := one_le_len h1
    have hb := one_le_len h2
    have dom {t : ℝ} (ht : 0 ≤ t) (h : ∀ l ∈ Finset.Ico i j, t ≤ Ξ l) :=
      range_mul_le (α := α) h1 h2 ht h
    set l := osc α i k + osc α k j
    set s := MeshExcess.slope g i k
    set t := MeshExcess.slope g k j
    have h6 : (t - s)^2 ≤ (2*l)^2 := sq_le_sq' (abs_le.1 h4).1 (abs_le.1 h4).2
    -- the longer bin
    have main {p q u : ℝ} (hu : 0 ≤ u) (hp : p^2 ≤ u) (hq : (q-p)^2 ≤ (2*l)^2) (hu' : l*u ≤
        wvar α Ξ j - wvar α Ξ i) {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : 1/a + 1/b ≤ 2*l) :
        q^2/a + p^2/b ≤ 6*(wvar α Ξ j - wvar α Ξ i) + 8*l^2 := by
      have i1 : 1/a ≤ 1 := by rw [div_le_one (by linarith)]; exact ha
      have i2 : 0 ≤ 1/a := by positivity
      have i3 : 0 ≤ 1/b := by positivity
      have q1 : q^2 ≤ 2*u + 8*l^2 := by nlinarith [sq_nonneg (q-p-p)]
      have q2 := mul_le_mul_of_nonneg_right q1 i2
      have q3 := mul_le_mul_of_nonneg_right hp i3
      have q4 := mul_le_mul_of_nonneg_left hab hu
      have q5 := mul_le_mul_of_nonneg_left i1 (show 0 ≤ 8*l^2 by positivity)
      have q6 := mul_nonneg hu i3
      have q7 := mul_nonneg hl hu
      have e1 : q^2/a + p^2/b = q^2*(1/a) + p^2*(1/b) := by ring
      rw [e1]; linarith
    rcases le_total (k-i) (j-k) with hab | hab
    · exact main (sq_nonneg t) le_rfl (by rw [← sq_abs, abs_sub_comm, sq_abs]; exact h6)
        (dom (sq_nonneg t) fun l hl => by
          rw [Finset.mem_Ico] at hl; exact hΞ k j l h2 h3 (by omega) (by omega)) ha hb h5
    · have := main (sq_nonneg s) le_rfl h6
        (dom (sq_nonneg s) fun l hl => by
          rw [Finset.mem_Ico] at hl
          exact hΞ i k l h1 (h2.le.trans h3) (by omega) (by omega)) hb ha (by linarith)
      linarith
  have h3 : knotSum c (fun i k j => wvar α Ξ j - wvar α Ξ i) M ≤ 2 * wvar α Ξ M := by
    have h4 : knotSum c (fun i k j => wvar α Ξ j - wvar α Ξ i) M =
        knotSum c (fun i k j => (wvar α Ξ k - wvar α Ξ i) + (wvar α Ξ j - wvar α Ξ k)) M :=
      knotSum_congr fun _ _ _ _ _ _ => by ring
    have h5 := knotSum_pair_le (c := c) (f := fun i j => wvar α Ξ j - wvar α Ξ i) (m := M)
      fun i j h _ => sub_nonneg.2 (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono h.le) fun l _ _ => mul_nonneg (abs_nonneg _) (hΞ0 l))
    rw [binSum_telescope] at h5
    have : wvar α Ξ 0 = 0 := by simp [wvar]
    rw [h4]; linarith
  have h4 : (if prev c M = 0 then MeshExcess.slope g 0 M ^ 2/((M:ℝ) - (0:ℕ)) else 0) ≤
      chainBase A α g M / (M:ℝ)^2 := by
    split_ifs with hp
    · have e : chainBase A α g M = base α g 0 M := by
        rw [chainBase, binSum_pos _ _ hM, ← hc, hp, binSum_zero, zero_add]
      rw [e]
      simpa using square_le_base α g hM
    · have : 0 ≤ chainBase A α g M := binSum_nonneg fun _ _ h _ => base_nonneg α g h
      positivity
  rw [knotSum_add c (fun i _ j => 6*(wvar α Ξ j - wvar α Ξ i)),
    knotSum_mul c (fun i _ j => wvar α Ξ j - wvar α Ξ i),
    knotSum_mul c (fun i k j => (osc α i k + osc α k j)^2)] at h2
  unfold ranges
  linarith

/-! ### The two roundings -/

def lowEven (k : ℕ) : ℕ := 2*(k/2)
def highEven (k : ℕ) : ℕ := 2*((k+1)/2)

theorem low_even (h : k % 2 = 0) : lowEven k = k := by unfold lowEven; omega
theorem high_even (h : k % 2 = 0) : highEven k = k := by unfold highEven; omega
theorem low_odd (h : k % 2 = 1) : lowEven k + 1 = k := by unfold lowEven; omega
theorem high_odd (h : k % 2 = 1) : highEven k = k + 1 := by unfold highEven; omega

/-- Second difference at the odd points. -/
def bend (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  (psum g (lowEven k) - psum g k) + (psum g (highEven k) - psum g k)

theorem bend_even (g : ℕ → ℝ) (h : k % 2 = 0) : bend g k = 0 := by
  rw [bend, low_even h, high_even h]; ring

theorem bend_odd (g : ℕ → ℝ) (h : k % 2 = 1) : bend g k = g k - g (k-1) := by
  have h1 := low_odd h
  have e : psum g k = psum g (lowEven k) + g (k-1) := by
    conv_lhs => rw [← h1]
    rw [psum_succ]; congr 2; omega
  rw [bend, high_odd h, psum_succ, e]; ring

theorem moves_sq (g : ℕ → ℝ) (k : ℕ) :
    (psum g (lowEven k) - psum g k)^2 + (psum g (highEven k) - psum g k)^2 ≤ cell2 g k := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [low_even h, high_even h]; simpa using cell2_nonneg g k
  · have h1 := low_odd h
    have e : psum g k = psum g (lowEven k) + g (k-1) := by
      conv_lhs => rw [← h1]
      rw [psum_succ]; congr 2; omega
    rw [high_odd h, psum_succ, e, cell2]; ring_nf; exact le_rfl

theorem bend_le (g : ℕ → ℝ) (k : ℕ) : |bend g k| ≤ 1 + cell2 g k := by
  have h := moves_sq g k
  unfold bend
  set x := psum g (lowEven k) - psum g k
  set y := psum g (highEven k) - psum g k
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x-1), sq_nonneg (y-1), sq_nonneg (x+1),
    sq_nonneg (y+1)]

theorem steps_cancel (k : ℕ) : ((lowEven k:ℝ) - k) + ((highEven k:ℝ) - k) = 0 := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [low_even h, high_even h]; ring
  · have h1 : (lowEven k:ℝ) + 1 = k := by exact_mod_cast low_odd h
    rw [high_odd h]; push_cast; linarith

/-- **Rounding.** The best partition with even knots against the taxed partition. -/
theorem round_mean (hΞ : Dominates Ξ g M) (hΞ0 : ∀ l, 0 ≤ Ξ l) (hm : 0 < m) (hM : M = 2*m) :
    opt (fun i j => base α g (2*i) (2*j)) m ≤ chainBase A α g M +
      6 * (chainBase A α g M / (M:ℝ)^2) + 4 * var α M + 14 * weight A α g M + 49 * ranges A α g M + 72 * wvar α Ξ M := by
  set c := taxed A α g with hc
  have hM0 : 0 < M := by omega
  have hMe : M%2 = 0 := by omega
  have b0 (g : ℕ → ℝ) : bend g 0 = 0 := bend_even g rfl
  have bM (g : ℕ → ℝ) : bend g M = 0 := bend_even g hMe
  let W (k : ℕ) : ℝ := (psum g (lowEven k) - psum g k)^2 + (psum g (highEven k) - psum g k)^2
  have W0 : W 0 = 0 := by simp only [W]; rw [low_even rfl, high_even rfl]; ring
  have WM : W M = 0 := by simp only [W]; rw [low_even hMe, high_even hMe]; ring
  let Z (k : ℕ) : ℝ := bend (fun l => α l ^ 2) k
  -- both roundings, bin by bin
  have h1 := opt_half_le c (fun i j => base α g (2*i) (2*j)) M
  have h2 := opt_ceil_le c (fun i j => base α g (2*i) (2*j)) M
  rw [show M/2 = m by omega] at h1
  rw [show (M+1)/2 = m by omega] at h2
  have cast (k : ℕ) := steps_cancel k
  have h3 : binSum c (fun i j => if i/2 = j/2 then 0 else base α g (2*(i/2)) (2*(j/2))) M +
      binSum c (fun i j => if (i+1)/2 = (j+1)/2 then 0 else
        base α g (2*((i+1)/2)) (2*((j+1)/2))) M ≤
      binSum c (fun i j => 2 * base α g i j + ((Z j - Z i) +
        (2*(MeshExcess.slope g i j * (bend g j - bend g i)) +
        ((-2)*(MeshExcess.slope α i j * (bend α j - bend α i)) +
        (12/((j:ℝ) - i) * (W i + W j) + 12*(MeshExcess.slope g i j ^ 2/((j:ℝ) - i))))))) M := by
    rw [← binSum_add]
    refine binSum_mono fun i j h _ => ?_
    have lo (k : ℕ) : (lowEven k:ℝ) + ((k%2 : ℕ):ℝ) = k := by
      have : lowEven k + k%2 = k := by unfold lowEven; omega
      exact_mod_cast this
    have md := mod_cases i
    have md' := mod_cases j
    have v1 : (((lowEven j:ℝ) - j) - ((lowEven i:ℝ) - i))^2 ≤ 1 := by
      have e : ((lowEven j:ℝ) - j) - ((lowEven i:ℝ) - i) = ((i%2 : ℕ):ℝ) - ((j%2 : ℕ):ℝ) := by
        linarith [lo i, lo j]
      rw [e]
      rcases md with h | h <;> rcases md' with h' | h' <;> rw [h, h'] <;> norm_num
    have v2 : (((highEven j:ℝ) - j) - ((highEven i:ℝ) - i))^2 ≤ 1 := by
      have e : ((highEven j:ℝ) - j) - ((highEven i:ℝ) - i) =
        -(((lowEven j:ℝ) - j) - ((lowEven i:ℝ) - i)) := by linarith [cast i, cast j]
      rw [e, neg_sq]; exact v1
    have r1 := round_bin (α := α) (g := g) lowEven h v1 (by
      by_cases e : lowEven i = lowEven j
      · left; refine ⟨e, ?_⟩; unfold lowEven at e; omega
      · right
        have : lowEven i < lowEven j := by unfold lowEven at e ⊢; omega
        refine ⟨this, ?_⟩
        have h5 : j + 3*lowEven i ≤ 3*lowEven j + i := by unfold lowEven at this ⊢; omega
        have : (j:ℝ) + 3*lowEven i ≤ 3*lowEven j + i := by exact_mod_cast h5
        linarith)
    have r2 := round_bin (α := α) (g := g) highEven h v2 (by
      by_cases e : highEven i = highEven j
      · left; refine ⟨e, ?_⟩; unfold highEven at e; omega
      · right
        have : highEven i < highEven j := by unfold highEven at e ⊢; omega
        refine ⟨this, ?_⟩
        have h5 : j + 3*highEven i ≤ 3*highEven j + i := by unfold highEven at this ⊢; omega
        have : (j:ℝ) + 3*highEven i ≤ 3*highEven j + i := by exact_mod_cast h5
        linarith)
    have q1 : (if i/2 = j/2 then 0 else base α g (2*(i/2)) (2*(j/2))) =
        if lowEven i = lowEven j then 0 else base α g (lowEven i) (lowEven j) := by
      unfold lowEven; congr 1; simp
    have q2 : (if (i+1)/2 = (j+1)/2 then 0 else base α g (2*((i+1)/2)) (2*((j+1)/2))) =
        if highEven i = highEven j then 0 else base α g (highEven i) (highEven j) := by
      unfold highEven; congr 1; simp
    rw [q1, q2]
    refine (add_le_add r1 r2).trans (le_of_eq ?_)
    have e : ((highEven j:ℝ) - j) - ((highEven i:ℝ) - i) =
        -(((lowEven j:ℝ) - j) - ((lowEven i:ℝ) - i)) := by linarith [cast i, cast j]
    simp only [extra, Z, W, bend]
    rw [e]; ring
  rw [binSum_add, binSum_add, binSum_add, binSum_add, binSum_add, binSum_mul, binSum_mul,
    binSum_mul, binSum_mul _ (fun i j => MeshExcess.slope g i j ^ 2/((j:ℝ) - i)),
    binSum_telescope, sum_by_parts _ _ _ (b0 g) (bM g), sum_by_parts _ _ _ (b0 α) (bM α),
    binSum_ends c (fun i j => 12/((j:ℝ) - i)) W W0 WM, show Z M = 0 from bM _,
    show Z 0 = 0 from b0 _] at h3
  have h4 := slopes_le (A := A) (α := α) hΞ hM0 hΞ0
  have t1 : -knotSum c (fun i k j => (MeshExcess.slope g k j - MeshExcess.slope g i k) * bend g k) M ≤
      4 * var α M + 2 * weight A α g M := by
    rw [← neg_one_mul, ← knotSum_mul]
    have h5 : knotSum c (fun i k j => -1 * ((MeshExcess.slope g k j - MeshExcess.slope g i k) *
        bend g k)) M ≤ knotSum c (fun i k j => 2 * (osc α i k + osc α k j) +
          2 * ((osc α i k + osc α k j) * cell2 g k)) M := by
      refine knotSum_mono' fun i k j a b _ ho => ?_
      have h6 := (taxed_knot a b ho).1
      have hl := pair_nonneg α i k j
      have h7 := mul_le_mul h6 (bend_le g k) (abs_nonneg _) (by positivity)
      rw [← abs_mul] at h7
      have := neg_abs_le ((MeshExcess.slope g k j - MeshExcess.slope g i k) * bend g k)
      linarith
    rw [knotSum_add c (fun i k j => 2 * (osc α i k + osc α k j)),
      knotSum_mul c (fun i k j => osc α i k + osc α k j),
      knotSum_mul c (fun i k j => (osc α i k + osc α k j) * cell2 g k)] at h5
    have := jumps_le c α M
    unfold weight; linarith
  have t2 : knotSum c (fun i k j => (MeshExcess.slope α k j - MeshExcess.slope α i k) * bend α k) M ≤
      ranges A α g M := by
    refine knotSum_mono fun i k j a b _ => ?_
    have h6 := jump_le (α := α) a b
    have hl := pair_nonneg α i k j
    have h7 : |bend α k| ≤ osc α i k + osc α k j := by
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · rw [bend_even _ h, abs_zero]; exact hl
      · rw [bend_odd _ h]
        have m1 : k ∈ Finset.Icc i k := Finset.mem_Icc.2 ⟨a.le, le_rfl⟩
        have m2 : k - 1 ∈ Finset.Icc i k := Finset.mem_Icc.2 ⟨by omega, by omega⟩
        have := sub_le_osc (α := α) m1 m2
        have := sub_le_osc (α := α) m2 m1
        have := osc_nonneg α k j
        rw [abs_le]; constructor <;> linarith
    calc _ ≤ |MeshExcess.slope α k j - MeshExcess.slope α i k| * |bend α k| := by
          rw [← abs_mul]; exact le_abs_self _
      _ ≤ (osc α i k + osc α k j) * (osc α i k + osc α k j) :=
          mul_le_mul h6 h7 (abs_nonneg _) hl
      _ = _ := by ring
  have t3 : knotSum c (fun i k j => W k * (12/((k:ℝ) - i) + 12/((j:ℝ) - k))) M ≤
      24 * weight A α g M := by
    unfold weight
    rw [← knotSum_mul]
    refine knotSum_mono' fun i k j a b _ ho => ?_
    have h6 := (taxed_knot a b ho).2
    have hl := pair_nonneg α i k j
    have hW : 0 ≤ W k := by simp only [W]; positivity
    have e : 12/((k:ℝ) - i) + 12/((j:ℝ) - k) = 12*(1/((k:ℝ) - i) + 1/((j:ℝ) - k)) := by ring
    rw [e]
    have h7 := mul_le_mul_of_nonneg_left h6 hW
    have h8 := mul_le_mul_of_nonneg_left (moves_sq g k) hl
    linarith
  unfold chainBase at h4 ⊢
  linarith

end OracleCount.MenuOrder
