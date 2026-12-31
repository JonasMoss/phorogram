import Greedy.FewGrid
import Greedy.FewCubes

/-!
# Good places of a sample

Take finitely many spacings g between r and 2r. At a good place the noise is close to 0 at all
multiples of these spacings, and close to a large height H away from them. Outside a window it grows
slowly. Then the greedy trees with these spacings have cuts only near the multiples (`Good.pool`).
-/

open MeasureTheory Set OracleCount GreedyStuck GreedyAffine GreedyLimits GreedyPool
noncomputable section
namespace GreedyFew

variable {n κ M : ℕ} {b A x ζ : ℝ} {X : Fin n → ℝ} {Gs : Finset ℝ}

/-- The least spacing. -/
def wid (κ : ℕ) : ℝ := 2184*(κ:ℝ)^3
/-- The height away from the multiples. -/
def high (b : ℝ) (κ : ℕ) : ℝ := 2*b*wid κ^2
/-- How closely the noise follows its shape. -/
def tol (b : ℝ) (κ : ℕ) : ℝ := 27*b*(κ:ℝ)^2
/-- The length of the stretch in which a histogram is changed. -/
def len (κ M : ℕ) : ℝ := (M+2)*wid κ

/-- The noise near x, up to a constant ζ. The window goes from x - A to x + len + A. -/
structure Good (b A : ℝ) (κ M : ℕ) (Gs : Finset ℝ) (x ζ : ℝ) (X : Fin n → ℝ) : Prop where
  low : ∀ c : Cut (List.ofFn X), 0 ≤ c.x → c.x ≤ 1 → x-A ≤ pos c → pos c ≤ x+len κ M+A →
    (∃ g ∈ Gs, ∃ m : ℤ, |pos c - g*m| ≤ 1) → |noiseAt b c - ζ| ≤ tol b κ
  up : ∀ c : Cut (List.ofFn X), 0 ≤ c.x → c.x ≤ 1 → x-A ≤ pos c → pos c ≤ x+len κ M+A →
    (∀ g ∈ Gs, ∀ m : ℤ, 2 ≤ |pos c - g*m|) → |noiseAt b c - ζ - high b κ| ≤ tol b κ
  mid : ∀ c : Cut (List.ofFn X), 0 ≤ c.x → c.x ≤ 1 → x-A ≤ pos c → pos c ≤ x+len κ M+A →
    -tol b κ ≤ noiseAt b c - ζ ∧ noiseAt b c - ζ ≤ high b κ + tol b κ
  out : ∀ (i : ℕ) (c : Cut (List.ofFn X)), 0 ≤ c.x → c.x ≤ 1 → (pos c < x-A ∨ x+len κ M+A < pos c) →
    |pos c - x| ≤ 6*wid κ*2^i → |noiseAt b c - ζ| ≤ tol b κ*(5/3)^i

theorem kap (hκ : 1 ≤ κ) : (1:ℝ) ≤ κ ∧ (κ:ℝ) ≤ (κ:ℝ)^2 ∧ (κ:ℝ)^2 ≤ (κ:ℝ)^3 := by
  have h : (1:ℝ) ≤ κ := by exact_mod_cast hκ
  exact ⟨h, by nlinarith, by nlinarith [sq_nonneg (κ:ℝ)]⟩

theorem wid_big (hκ : 1 ≤ κ) : 2184 ≤ wid κ ∧ 2184*(κ:ℝ) ≤ wid κ := by
  obtain ⟨h1, h2, h3⟩ := kap hκ
  unfold wid; constructor <;> linarith

theorem tol_pos (hb : 0 < b) (hκ : 1 ≤ κ) : 0 < tol b κ := by
  have := (kap hκ).1; unfold tol; positivity

theorem tol_high (hb : 0 < b) (hκ : 1 ≤ κ) : 80*tol b κ ≤ b*wid κ ∧ 80*tol b κ ≤ high b κ := by
  obtain ⟨h1, h2, h3⟩ := kap hκ
  have h4 := (wid_big hκ).1
  have h5 : 80*tol b κ ≤ b*wid κ := by
    unfold tol wid
    have := mul_le_mul_of_nonneg_left h3 hb.le
    have : 0 ≤ b*(κ:ℝ)^3 := by positivity
    linarith
  refine ⟨h5, h5.trans ?_⟩
  unfold high
  have : wid κ ≤ 2*wid κ^2 := by nlinarith
  have := mul_le_mul_of_nonneg_left this hb.le
  linarith

theorem len_pos (hκ : 1 ≤ κ) : 2*wid κ ≤ len κ M := by
  have := (wid_big hκ).1
  have hM : (0:ℝ) ≤ M := Nat.cast_nonneg M
  unfold len; nlinarith

theorem one_growth (i : ℕ) : (1:ℝ) ≤ (5/3)^i := one_le_pow₀ (by norm_num)

theorem Good.quiet (h : Good b A κ M Gs x ζ X) (hb : 0 < b) (hκ : 1 ≤ κ) (hA : len κ M + 4 ≤ A)
    {g y : ℝ} (hg : g ∈ Gs) (h2 : g ≤ 2*wid κ) (hy1 : x ≤ y) (hy2 : y ≤ x+len κ M) :
    Quiet b g (tol b κ) ζ y X := by
  rintro i c h0 h1 ⟨m, hm⟩ hc
  have ht := tol_pos hb hκ
  have hi := one_growth i
  by_cases hw : x-A ≤ pos c ∧ pos c ≤ x+len κ M+A
  · exact (h.low c h0 h1 hw.1 hw.2 ⟨g, hg, m, hm⟩).trans (le_mul_of_one_le_right ht.le hi)
  · have hw' : pos c < x-A ∨ x+len κ M+A < pos c := by
      by_contra hn; push Not at hn; exact hw hn
    refine h.out i c h0 h1 hw' ?_
    have h2i : (0:ℝ) < 2^i := by positivity
    have h3 := mul_le_mul_of_nonneg_left h2 h2i.le
    have hc' := abs_le.mp hc
    have h4 : A < 2^i*g+2 := by rcases hw' with h | h <;> linarith
    rw [abs_le]; constructor <;> nlinarith

/-- **The cuts of the trees near a good place are close to multiples of the spacings.** -/
theorem Good.pool (h : Good b A κ M Gs x ζ X) (hb : 0 < b) (hn : 0 < n) (hκ : 1 ≤ κ) (hA : len κ M + 4 ≤ A)
    {pick : GreedyStuck.Rule (List.ofFn X)} (hp : Greedy (line b) pick) {g : ℝ} (hg : g ∈ Gs) (h1 : wid κ ≤ g)
    (h2 : g ≤ 2*wid κ) {i j : ℕ} (hj : 0 < j) (hgj : scale n = g*(j*2^i)) {d : Cut (List.ofFn X)}
    (hd : d ∈ treeCuts pick j) (hd0 : 0 ≤ d.x) (hd1 : d.x ≤ 1) (d1 : x ≤ pos d) (d2 : pos d ≤ x+len κ M) :
    ∃ g ∈ Gs, ∃ m : ℤ, |pos d - g*m| < 2 := by
  have hw := (wid_big hκ).1
  have ht := tol_pos hb hκ
  have ht2 := (tol_high hb hκ).1
  have hl : 0 < len κ M := by have := len_pos (M := M) hκ; linarith
  rcases tree_grid hb hn hp (by linarith : 2 ≤ g) (ht2.trans (mul_le_mul_of_nonneg_left h1 hb.le))
    (h.quiet hb hκ hA hg h2 d1 d2) hj hgj hd rfl with ⟨m, hm⟩ | h3
  · exact ⟨g, hg, m, by linarith⟩
  by_contra hno
  push Not at hno
  have h4 := (abs_le.mp (h.up d hd0 hd1 (by linarith) (by linarith) hno)).1
  have h5 := (abs_le.mp h3).2
  have h6 : (g+2)^2 ≤ (2*wid κ+2)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h7 : (2*wid κ+2)^2/8 ≤ wid κ^2 := by nlinarith
  have h8 := mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right h6 (by norm_num : (0:ℝ) ≤ 8)).trans h7) hb.le
  have h9 : b*wid κ ≤ b*wid κ^2 := mul_le_mul_of_nonneg_left (by nlinarith) hb.le
  unfold high at h4
  have : b*((g+2)^2/8) = b*(g+2)^2/8 := by ring
  linarith

theorem level {w t : ℝ} (hw : 0 < w) (ht : 0 ≤ t) : ∃ i : ℕ, t ≤ 6*w*2^i ∧ (5/3:ℝ)^i ≤ 1 + t/(3*w) := by
  classical
  have hex : ∃ i : ℕ, t ≤ 6*w*2^i := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (t/(6*w)) (by norm_num : (1:ℝ) < 2)
    exact ⟨i, by rw [div_lt_iff₀ (by positivity)] at hi; linarith⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases hi : Nat.find hex with
  | zero => simp only [pow_zero]; linarith [div_nonneg ht (by positivity : 0 ≤ 3*w)]
  | succ i =>
    have h1 : ¬ t ≤ 6*w*2^i := Nat.find_min hex (by omega)
    have h2 : (5/3:ℝ)^(i+1) ≤ 2^(i+1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h3 : (2:ℝ)^(i+1) ≤ t/(3*w) := by
      rw [le_div_iff₀ (by positivity), pow_succ]; linarith
    linarith

/-- The noise of a bin that joins a high place s of the stretch to any other place. -/
theorem Good.reach (h : Good b A κ M Gs x ζ X) (hb : 0 < b) (hκ : 1 ≤ κ) (hA : len κ M + 4 ≤ A)
    {s u : Cut (List.ofFn X)} (hs0 : 0 ≤ s.x) (hs1 : s.x ≤ 1) (s1 : x ≤ pos s) (s2 : pos s ≤ x+len κ M)
    (hu0 : 0 ≤ u.x) (hu1 : u.x ≤ 1) (hd : 1 ≤ |pos s - pos u|) :
    (noiseAt b s - noiseAt b u)^2/|pos s - pos u| ≤ 8*high b κ^2 + b^2*|pos s - pos u|^2/4 := by
  have hw := (wid_big hκ).1
  have ht := tol_pos hb hκ
  have ht2 := (tol_high hb hκ).2
  have hl : 0 < len κ M := by have := len_pos (M := M) hκ; linarith
  set H := high b κ
  set d := |pos s - pos u| with hdd
  have hH : 0 ≤ H := by linarith
  have k1 := h.mid s hs0 hs1 (by linarith) (by linarith)
  have key : |noiseAt b s - noiseAt b u| ≤ 2*H + b*d/100 := by
    by_cases hw' : x-A ≤ pos u ∧ pos u ≤ x+len κ M+A
    · have k2 := h.mid u hu0 hu1 hw'.1 hw'.2
      have : 0 ≤ b*d := by positivity
      rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
    · have hw2 : pos u < x-A ∨ x+len κ M+A < pos u := by
        by_contra hn; push Not at hn; exact hw' hn
      obtain ⟨i, i1, i2⟩ := level (w := wid κ) (by linarith) (abs_nonneg (pos u - x))
      have k2 := h.out i u hu0 hu1 hw2 i1
      have hdA : |pos u - x| ≤ 2*d := by
        have e1 := le_abs_self (pos s - pos u)
        have e2 := neg_abs_le (pos s - pos u)
        rcases hw2 with h | h <;> rw [abs_le] <;> constructor <;> linarith
      have k3 : tol b κ*(5/3)^i ≤ tol b κ + b*d/120 := by
        have h3 := mul_le_mul_of_nonneg_left i2 ht.le
        have h4 : |pos u - x|/(3*wid κ) ≤ 2*d/(3*wid κ) := div_le_div_of_nonneg_right hdA (by positivity)
        have h5 : tol b κ*(2*d/(3*wid κ)) ≤ b*d/120 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_right (tol_high hb hκ).1 (by linarith : 0 ≤ d)
          linarith
        have h6 := mul_le_mul_of_nonneg_left h4 ht.le
        linarith
      have k4 := abs_le.mp (k2.trans k3)
      rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k4.1, k4.2]
  have hd0 : 0 < d := by linarith
  rw [div_le_iff₀ hd0]
  have h1 : (noiseAt b s - noiseAt b u)^2 ≤ (2*H + b*d/100)^2 := sq_le_sq' (by linarith [(abs_le.mp key).1]) (abs_le.mp key).2
  have h2 : (2*H + b*d/100)^2 ≤ 8*H^2 + b^2*d^2/4 := by nlinarith [sq_nonneg (2*H - b*d/100), sq_nonneg (b*d)]
  have h3 : 0 ≤ 8*H^2 + b^2*d^2/4 := by positivity
  nlinarith

end GreedyFew
