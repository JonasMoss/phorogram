import Greedy.RateDescent
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# A monotone function that pays for the noise of all cuts

Let K k i bound the fourth powers of the count errors of all intervals inside the window
[i/2^k, (i+2)/2^k]. From these numbers build an increasing function `pot`. Its increment over a bin is
at least err^2/s for every interval of width s > 2^(-j-1) inside the bin. So by `rise_le` it pays
for the noise of every cut that is far from the ends, with a factor 6.

The term for windows of width 2^(-k) and bins of width near 2^(-b) uses y^2 ≤ θ + y^4/θ, where θ
grows with k - b. That is why only a few windows count for a long bin, and no logarithm appears.
-/

open MeasureTheory Set
noncomputable section
namespace GreedyStuck

variable {X : List ℝ} {f : ℝ → ℝ}

/-- x moved into [p,q]. -/
def clamp (p q x : ℝ) : ℝ := max p (min q x)

theorem clamp_mono (p q : ℝ) : Monotone (clamp p q) := fun _ _ h =>
  max_le_max le_rfl (min_le_min le_rfl h)

theorem clamp_eq {p q x : ℝ} (h1 : p ≤ x) (h2 : x ≤ q) : clamp p q x = x := by
  rw [clamp, min_eq_right h2, max_eq_right h1]

theorem clamp_le {p q : ℝ} (h : p ≤ q) (x y : ℝ) : clamp p q y - clamp p q x ≤ q - p := by
  have h1 : p ≤ clamp p q x := le_max_left _ _
  have h2 : clamp p q y ≤ q := max_le h (min_le_left _ _)
  linarith

/-- The level at which a square is compared with a fourth power. -/
def theta (n : ℝ) (k b : ℕ) : ℝ := (3/2)^(k-b) / (2^k * n)

/-- The part of the potential for windows of width 2^(-k) and bins of width near 2^(-b). -/
def term (n : ℝ) (K : ℕ → ℕ → ℝ) (k b : ℕ) (x : ℝ) : ℝ :=
  4 * 2^k * 2^b * (theta n k b * x + ∑ i ∈ Finset.range (2^k),
    K k i / (n^4 * theta n k b) * clamp (i/2^k - 1/2^b) ((i+1)/2^k + 1/2^b) x)

def pot (n : ℝ) (K : ℕ → ℕ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (j+1), ∑ b ∈ Finset.range (k+1), term n K k b x

/-- K bounds the fourth powers of n times the count errors in all windows down to width 2^(-j). -/
def Windows (f : ℝ → ℝ) (X : List ℝ) (n : ℝ) (K : ℕ → ℕ → ℝ) (j : ℕ) : Prop :=
  ∀ k ≤ j, ∀ i < 2^k, 0 ≤ K k i ∧ ∀ l r : Cut X, (i:ℝ)/2^k ≤ l.x → l.x ≤ r.x →
    r.x ≤ (i+2)/2^k → r.x ≤ 1 → (n * err f l r)^4 ≤ K k i

variable {n : ℝ} {K : ℕ → ℕ → ℝ} {j : ℕ}

theorem theta_pos (hn : 0 < n) (k b : ℕ) : 0 < theta n k b := by unfold theta; positivity

theorem term_mono (hn : 0 < n) (hK : Windows f X n K j) {k : ℕ} (hk : k ≤ j) (b : ℕ) :
    Monotone (term n K k b) := by
  intro x y h
  have := theta_pos hn k b
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h this.le)
    (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (clamp_mono _ _ h) ?_)) (by positivity)
  exact div_nonneg (hK k hk i (Finset.mem_range.mp hi)).1 (by positivity)

theorem pot_mono (hn : 0 < n) (hK : Windows f X n K j) : Monotone (pot n K j) := fun _ _ h =>
  Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun b _ =>
    term_mono hn hK (by have := Finset.mem_range.mp hk; omega) b h

theorem term_le_pot (hn : 0 < n) (hK : Windows f X n K j) {k b : ℕ} (hk : k ≤ j) (hb : b ≤ k)
    {x y : ℝ} (h : x ≤ y) : term n K k b y - term n K k b x ≤ pot n K j y - pot n K j x := by
  have h0 : ∀ k ∈ Finset.range (j+1), ∀ b, 0 ≤ term n K k b y - term n K k b x := fun k hk b =>
    sub_nonneg.mpr (term_mono hn hK (by have := Finset.mem_range.mp hk; omega) b h)
  have hk' : k ∈ Finset.range (j+1) := Finset.mem_range.mpr (by omega)
  simp only [pot, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∑ b ∈ Finset.range (k+1),
    (term n K k b y - term n K k b x)) (fun k hk => Finset.sum_nonneg fun b _ => h0 k hk b) hk')
  exact Finset.single_le_sum (f := fun b => term n K k b y - term n K k b x)
    (fun b _ => h0 k hk' b) (Finset.mem_range.mpr (by omega))

/-- Dyadic scale of a number in (0,1]. -/
theorem exists_scale {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) :
    ∃ k : ℕ, 1/2^(k+1) < s ∧ s ≤ 1/2^k := by
  obtain ⟨k, h2, h3⟩ := exists_nat_pow_near_of_lt_one (y := (1/2:ℝ)) h0 h1 (by norm_num) (by norm_num)
  exact ⟨k, by simpa using h2, by simpa using h3⟩

theorem scale_le {k m : ℕ} (h : (1:ℝ)/2^(m+1) < 1/2^k) : k ≤ m := by
  by_contra! hc
  have : (2:ℝ)^(m+1) ≤ 2^k := pow_le_pow_right₀ (by norm_num) hc
  exact h.not_ge (one_div_le_one_div_of_le (by positivity) this)

theorem sq_le_add {y θ : ℝ} (h : 0 < θ) : y^2 ≤ θ + y^4/θ := by
  rcases le_total (y^2) θ with h1 | h1
  · have : 0 ≤ y^4/θ := by positivity
    linarith
  · have : y^2 ≤ y^4/θ := by
      rw [le_div_iff₀ h]; nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg y)]
    linarith

/-- Every interval that is not too short is paid for by every bin that contains it. -/
theorem interval_paid (hn : 0 < n) (hK : Windows f X n K j) {a c : ℝ} (h0 : 0 ≤ a) (h1 : c ≤ 1)
    {l r : Cut X} (hal : a ≤ l.x) (hrc : r.x ≤ c) (hs : 1/2^(j+1) < r.x - l.x) :
    err f l r ^ 2 / (r.x - l.x) ≤ pot n K j c - pot n K j a := by
  set s := r.x - l.x with hsdef
  have hs0 : 0 < s := (by positivity : (0:ℝ) < 1/2^(j+1)).trans hs
  have hac : a < c := by linarith
  obtain ⟨k, hk1, hk2⟩ := exists_scale hs0 (by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_scale (sub_pos.mpr hac) (by linarith)
  have hkj : k ≤ j := scale_le (hs.trans_le hk2)
  have hbk : b ≤ k := scale_le ((hk1.trans_le (by linarith : s ≤ c - a)).trans_le hb2)
  refine le_trans ?_ (term_le_pot hn hK hkj hbk hac.le)
  have hP : (0:ℝ) < 2^k := by positivity
  have hQ : (0:ℝ) < 2^b := by positivity
  have hl0 : 0 ≤ l.x := h0.trans hal
  let i := ⌊l.x * 2^k⌋₊
  have hi1 : (i:ℝ)/2^k ≤ l.x := by
    rw [div_le_iff₀ hP]; exact Nat.floor_le (by positivity)
  have hi2 : l.x < (i+1)/2^k := by
    rw [lt_div_iff₀ hP]; exact Nat.lt_floor_add_one _
  have hi : i < 2^k := by
    have : (i:ℝ) < 2^k := by
      rw [div_le_iff₀ hP] at hi1
      refine hi1.trans_lt ?_
      nlinarith
    exact_mod_cast this
  obtain ⟨hK0, hK1⟩ := hK k hkj i hi
  have hKe := hK1 l r hi1 (by linarith) (by
    have : ((i:ℝ)+2)/2^k = (i+1)/2^k + 1/2^k := by ring
    rw [this]; linarith) (hrc.trans h1)
  have hθ := theta_pos hn k b
  set θ := theta n k b
  have he : err f l r ^ 2 ≤ θ + K k i / (n^4*θ) := by
    refine (sq_le_add hθ).trans (add_le_add le_rfl ?_)
    rw [div_le_div_iff₀ hθ (by positivity)]
    rw [mul_pow] at hKe
    nlinarith [mul_le_mul_of_nonneg_right hKe hθ.le]
  set E := θ + K k i / (n^4*θ)
  have hE : 0 ≤ E := by positivity
  have hc : ∀ x, a ≤ x → x ≤ c → clamp (i/2^k - 1/2^b) ((i+1)/2^k + 1/2^b) x = x := fun x hx hx' =>
    clamp_eq (by linarith) (by linarith)
  have hsum : K k i / (n^4*θ) * (c - a) ≤ ∑ i ∈ Finset.range (2^k),
      (K k i / (n^4*θ) * clamp (i/2^k - 1/2^b) ((i+1)/2^k + 1/2^b) c -
        K k i / (n^4*θ) * clamp (i/2^k - 1/2^b) ((i+1)/2^k + 1/2^b) a) := by
    refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun i' hi' => ?_) (Finset.mem_range.mpr hi))
    · rw [hc c hac.le le_rfl, hc a le_rfl hac.le]; ring
    · rw [← mul_sub]
      exact mul_nonneg (div_nonneg (hK k hkj i' (Finset.mem_range.mp hi')).1 (by positivity))
        (sub_nonneg.mpr (clamp_mono _ _ hac.le))
  have h2 : 4 * 2^k * 2^b * (E * (c-a)) ≤ term n K k b c - term n K k b a := by
    rw [Finset.sum_sub_distrib] at hsum
    unfold term
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : E * (c-a) = θ*c - θ*a + K k i / (n^4*θ) * (c - a) := by ring
    rw [this]; linarith
  refine le_trans ?_ h2
  rw [div_le_iff₀ hs0]
  have h3 : 1 ≤ 2*2^k*s := by
    rw [div_lt_iff₀ (by positivity), pow_succ] at hk1; linarith
  have h4 : 1 ≤ 2*2^b*(c-a) := by
    rw [div_lt_iff₀ (by positivity), pow_succ] at hb1; linarith
  calc err f l r ^ 2 ≤ E * 1 := by rw [mul_one]; exact he
    _ ≤ E * ((2*2^k*s) * (2*2^b*(c-a))) := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le h3 h4) hE
    _ = _ := by ring

/-- The noise of a cut, from the shorter part and the whole bin. -/
theorem rise_le (hf : Continuous f) {l r c : Cut X} (h1 : l.x < c.x) (h2 : c.x < r.x) :
    rise f l r c ≤ 4 * (err f l c ^ 2 / (c.x-l.x)) + 2 * (err f l r ^ 2 / (r.x-l.x)) ∨
    rise f l r c ≤ 4 * (err f c r ^ 2 / (r.x-c.x)) + 2 * (err f l r ^ 2 / (r.x-l.x)) := by
  have hs := sub_pos.mpr h1
  have ht := sub_pos.mpr h2
  have key (s t e g : ℝ) (hs : 0 < s) (hst : s ≤ t) :
      (s+t)/(s*t) * (e - s/(s+t)*g)^2 ≤ 4*(e^2/s) + 2*(g^2/(s+t)) := by
    have ht : 0 < t := hs.trans_le hst
    have h3 : (e - s/(s+t)*g)^2 ≤ 2*e^2 + 2*(s/(s+t)*g)^2 := by nlinarith [sq_nonneg (e + s/(s+t)*g)]
    have h4 : (s+t)/(s*t) ≤ 2/s := by
      rw [div_le_div_iff₀ (by positivity) hs]; nlinarith
    calc _ ≤ 2/s * (2*e^2 + 2*(s/(s+t)*g)^2) := mul_le_mul h4 h3 (sq_nonneg _) (by positivity)
      _ = 4*(e^2/s) + 4*(s/(s+t))*(g^2/(s+t)) := by field_simp; ring
      _ ≤ _ := by
        have h5 : s/(s+t) ≤ 1/2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have h6 : 0 ≤ g^2/(s+t) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h5 h6]
  have ew : r.x - l.x = (c.x-l.x) + (r.x-c.x) := by ring
  rcases le_total (c.x-l.x) (r.x-c.x) with h | h
  · left
    have := key _ _ (err f l c) (err f l r) hs h
    rw [← ew] at this
    exact this
  · right
    have := key _ _ (err f c r) (err f l r) ht h
    rw [add_comm, ← ew] at this
    refine le_of_eq_of_le ?_ this
    rw [rise, fac, err_add hf l c r]
    have := (sub_pos.mpr (h1.trans h2)).ne'
    rw [mul_comm (r.x-c.x) (c.x-l.x)]
    congr 1
    field_simp
    ring

theorem pot_pays (hf : Continuous f) (hn : 0 < n) (hK : Windows f X n K j) :
    Pays f X (1/2^(j+1)) (fun x => 6 * pot n K j x) := by
  intro l r c h0 h1 h2 h3 h4 h5
  have p1 := interval_paid hn hK h0 h1 (l := l) (r := c) le_rfl h3.le h4
  have p2 := interval_paid hn hK h0 h1 (l := c) (r := r) h2.le le_rfl h5
  have p3 := interval_paid hn hK h0 h1 (l := l) (r := r) le_rfl le_rfl (by linarith)
  rcases rise_le hf h2 h3 with h | h <;> linarith

end GreedyStuck
