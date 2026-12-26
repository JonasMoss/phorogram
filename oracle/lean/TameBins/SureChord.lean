module

public import TameBins.SureEnv
public import TameBins.SureFewMain
public import TameBins.SureHit
public import TameBins.ZoneCompEvent
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic

/-!
# Equal blocks in a convex or concave piece

A flat piece is cut into `m + 2` blocks of equal length. If `f` is convex or concave, the changes of
`f` over the two neighbours bound the slope in an inner block (`chord`). These changes have a bounded
sum, and so the sizes of the envelopes of the inner blocks have the sum `ν ^ (2/3)`, up to a factor
(`sizes_sum`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace TameBins.Sure
open Zone (units unit unit_pos unit_cube)

variable {f : ℝ → ℝ} {D : Set ℝ} {n : ℕ} {u w φ θ : ℝ}

/-- `f` is convex or concave on `S`. -/
def Bent (f : ℝ → ℝ) (S : Set ℝ) : Prop := ConvexOn ℝ S f ∨ ConcaveOn ℝ S f

theorem Bent.mono {S S' : Set ℝ} (h : Bent f S) (hS : S' ⊆ S) (hS' : S'.OrdConnected) : Bent f S' :=
  h.imp (·.subset hS hS'.convex) (·.subset hS hS'.convex)

/-- The slope of a convex function between two chords. -/
theorem chord_convex {p₀ p q q₁ x y : ℝ} (h : ConvexOn ℝ (Icc p₀ q₁) f) (hp : p₀ < p) (hq : q < q₁)
    (hx : p ≤ x) (hxy : x < y) (hy : y ≤ q) :
    (f p - f p₀) / (p - p₀) ≤ (f y - f x) / (y - x) ∧
      (f y - f x) / (y - x) ≤ (f q₁ - f q) / (q₁ - q) := by
  have m0 : p₀ ∈ Icc p₀ q₁ := ⟨le_rfl, by linarith⟩
  have m1 : p ∈ Icc p₀ q₁ := ⟨by linarith, by linarith⟩
  have m2 : x ∈ Icc p₀ q₁ := ⟨by linarith, by linarith⟩
  have m3 : y ∈ Icc p₀ q₁ := ⟨by linarith, by linarith⟩
  have m4 : q ∈ Icc p₀ q₁ := ⟨by linarith, by linarith⟩
  have m5 : q₁ ∈ Icc p₀ q₁ := ⟨by linarith, le_rfl⟩
  have flip (a b : ℝ) : (f a - f b) / (a - b) = (f b - f a) / (b - a) := by
    rw [← neg_sub (f b), ← neg_sub b, neg_div_neg_eq]
  constructor
  · refine (h.secant_mono m0 m1 m3 (by linarith) (by linarith) (by linarith)).trans ?_
    rw [flip y p₀, flip y x]
    exact h.secant_mono m3 m0 m2 (by linarith) (by linarith) (by linarith)
  · refine (h.secant_mono m2 m3 m5 (by linarith) (by linarith) (by linarith)).trans ?_
    rw [flip q₁ x, flip q₁ q]
    exact h.secant_mono m5 m2 m4 (by linarith) (by linarith) (by linarith)

theorem chord {p₀ p q q₁ x y : ℝ} (h : Bent f (Icc p₀ q₁)) (hp : p₀ < p) (hq : q < q₁)
    (hx : x ∈ Icc p q) (hy : y ∈ Icc p q) :
    |f x - f y| ≤ (|f p - f p₀| / (p - p₀) + |f q₁ - f q| / (q₁ - q)) * |x - y| := by
  wlog hxy : x < y generalizing x y
  · rcases eq_or_lt_of_not_gt hxy with h1 | h1
    · simp [h1]
    · rw [abs_sub_comm, abs_sub_comm x]; exact this hy hx h1
  have h1 : (0 : ℝ) < p - p₀ := by linarith
  have h2 : (0 : ℝ) < q₁ - q := by linarith
  have h3 : 0 < y - x := by linarith
  have key : |(f y - f x) / (y - x)| ≤ |f p - f p₀| / (p - p₀) + |f q₁ - f q| / (q₁ - q) := by
    have a1 : 0 ≤ |f p - f p₀| / (p - p₀) := by positivity
    have a2 : 0 ≤ |f q₁ - f q| / (q₁ - q) := by positivity
    have b1 := abs_le.1 (abs_div (f p - f p₀) (p - p₀)).le
    have b2 := abs_le.1 (abs_div (f q₁ - f q) (q₁ - q)).le
    rw [abs_of_pos h1] at b1
    rw [abs_of_pos h2] at b2
    rw [abs_le]
    rcases h with h | h
    · have := chord_convex h hp hq hx.1 hxy hy.2
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
    · have := chord_convex h.neg hp hq hx.1 hxy hy.2
      simp only [Pi.neg_apply, neg_sub_neg] at this
      rw [← neg_sub (f p), ← neg_sub (f y), ← neg_sub (f q₁), neg_div, neg_div, neg_div] at this
      constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  rw [abs_div, abs_of_pos h3, div_le_iff₀ h3] at key
  rwa [abs_sub_comm, abs_sub_comm x, abs_of_pos h3]

/-- The size of an envelope in terms of `x ^ 3`, the number of observations, and `y ^ 3`, the change
of `f` relative to `φ`. -/
theorem esize_le (hn : 0 < n) (hφ : 0 < φ) {S a b x y : ℝ} (hS : 0 < S) (hab : a < b) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (h1 : n * φ * (b - a) = x ^ 3) (h2 : S * (b - a) = φ * y ^ 3) :
    esize n φ S a b ≤ √(x ^ 3) + x ^ 2 * y := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hU := unit_pos hn hφ hS
  have hc := unit_cube hn hφ hS
  have h3 : units n φ S a b = x * y ^ 2 := by
    refine (pow_left_inj₀ (div_nonneg (by linarith) hU.le) (mul_nonneg hx (sq_nonneg y))
      three_ne_zero).1 ?_
    · change units n φ S a b ^ 3 = (x * y ^ 2) ^ 3
      have e1 : (x * y ^ 2) ^ 3 = x ^ 3 * (y ^ 3) ^ 2 := by ring
      have e2 : y ^ 3 = S * (b - a) / φ := by rw [h2]; field_simp
      have e3 : unit n φ S ^ 3 = φ / (n * S ^ 2) := by
        rw [eq_div_iff (by positivity)]; linarith
      rw [units, div_pow, e1, e2, ← h1, e3]
      field_simp
  rw [esize, h3, h1]
  have h4 : 0 ≤ x ^ 3 := pow_nonneg hx 3
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h5 := Real.sq_sqrt h4
  have h6 : 0 ≤ √(x ^ 3) * (x ^ 2 * y) := by positivity
  nlinarith

/-- The data of the inner blocks: `μ` is twice the number of observations at the density `f u`. -/
structure Cutting (f : ℝ → ℝ) (n m : ℕ) (u w θ μ ℓ : ℝ) : Prop where
  good : Good f u w
  bent : Bent f (Icc u (u + w))
  small : |f (u + w) - f u| ≤ θ ^ 3 * f u
  pos : 0 < θ
  one : θ ≤ 1
  mu : μ = n * (2 * f u) * w
  len : ℓ = w / (m + 2)
  obs : (m : ℝ) + 2 ≤ μ

namespace Cutting

variable {m : ℕ} {μ ℓ : ℝ}

/-- The points of division. -/
def pt (u ℓ : ℝ) (j : ℕ) : ℝ := u + j * ℓ

/-- The change of `f` over a block. -/
def ch (f : ℝ → ℝ) (u ℓ : ℝ) (j : ℕ) : ℝ := |f (pt u ℓ (j + 1)) - f (pt u ℓ j)|

/-- The slope in the inner block `j`, which is the block `j + 1` of all. -/
def sl (f : ℝ → ℝ) (m : ℕ) (u θ ℓ : ℝ) (j : ℕ) : ℝ :=
  (ch f u ℓ j + ch f u ℓ (j + 2) + 2 * f u * (θ ^ 3 / (m + 2))) / ℓ

theorem len_pos (h : Cutting f n m u w θ μ ℓ) : 0 < ℓ := by
  rw [h.len]; have := h.good.pos; positivity

theorem total (h : Cutting f n m u w θ μ ℓ) : (m + 2) * ℓ = w := by
  rw [h.len]; field_simp

theorem pt_mem (h : Cutting f n m u w θ μ ℓ) {j : ℕ} (hj : j ≤ m + 2) :
    pt u ℓ j ∈ Icc u (u + w) := by
  have h1 := h.len_pos
  have h2 : (j : ℝ) ≤ m + 2 := by exact_mod_cast hj
  rw [pt, ← h.total]
  exact ⟨le_add_of_nonneg_right (by positivity), by gcongr⟩

theorem pt_succ (u ℓ : ℝ) (j : ℕ) : pt u ℓ (j + 1) = pt u ℓ j + ℓ := by
  rw [pt, pt]; push_cast; ring

theorem changes (h : Cutting f n m u w θ μ ℓ) : ∑ j ∈ Finset.range (m + 2), ch f u ℓ j =
    |f (u + w) - f u| := by
  have h1 := Finset.sum_range_sub (fun j => f (pt u ℓ j)) (m + 2)
  have h2 : pt u ℓ (m + 2) = u + w := by rw [pt, ← h.total]; push_cast; ring
  have h3 : pt u ℓ 0 = u := by simp [pt]
  rw [h2, h3] at h1
  have hs (j) (hj : j ∈ Finset.range (m + 2)) := h.pt_mem (Finset.mem_range.1 hj).le
  have hs' (j) (hj : j ∈ Finset.range (m + 2)) := h.pt_mem (Finset.mem_range.1 hj)
  have hle (j) : pt u ℓ j ≤ pt u ℓ (j + 1) := by rw [pt_succ]; linarith [h.len_pos]
  have hu : u ∈ Icc u (u + w) := ⟨le_rfl, by linarith [h.good.pos]⟩
  have hw : u + w ∈ Icc u (u + w) := ⟨by linarith [h.good.pos], le_rfl⟩
  have huw : u ≤ u + w := by linarith [h.good.pos]
  rcases h.good.flat.mono with hm | hm
  · rw [abs_of_nonneg (sub_nonneg.2 (hm hu hw huw)), ← h1]
    exact Finset.sum_congr rfl fun j hj => abs_of_nonneg
      (sub_nonneg.2 (hm (hs j hj) (hs' j hj) (hle j)))
  · rw [abs_of_nonpos (sub_nonpos.2 (hm hu hw huw)), ← h1, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj => abs_of_nonpos
      (sub_nonpos.2 (hm (hs j hj) (hs' j hj) (hle j)))

theorem changes_le (h : Cutting f n m u w θ μ ℓ) :
    ∑ j ∈ Finset.range m, (ch f u ℓ j + ch f u ℓ (j + 2)) ≤ 2 * (θ ^ 3 * f u) := by
  have h0 (j) : 0 ≤ ch f u ℓ j := abs_nonneg _
  have h1 := h.changes.trans_le h.small
  have h2 : ∑ j ∈ Finset.range m, ch f u ℓ j ≤ ∑ j ∈ Finset.range (m + 2), ch f u ℓ j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun j _ _ => h0 j
  have h3 : ∑ j ∈ Finset.range m, ch f u ℓ (j + 2) ≤ ∑ j ∈ Finset.range (m + 2), ch f u ℓ j := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    linarith [h0 0, h0 (0 + 1)]
  rw [Finset.sum_add_distrib]; linarith

/-- What `env` needs of an inner block. -/
theorem block (h : Cutting f n m u w θ μ ℓ) {j : ℕ} (hj : j < m) :
    0 < sl f m u θ ℓ j ∧ sl f m u θ ℓ j * ℓ ≤ 8 * (2 * f u) ∧
    (∀ x ∈ Icc (pt u ℓ (j + 1)) (pt u ℓ (j + 1) + ℓ), 2 * f u / 4 ≤ f x ∧ f x ≤ 2 * f u) ∧
    (∀ x ∈ Icc (pt u ℓ (j + 1)) (pt u ℓ (j + 1) + ℓ), ∀ y ∈ Icc (pt u ℓ (j + 1)) (pt u ℓ (j + 1) + ℓ),
      |f x - f y| ≤ sl f m u θ ℓ j * |x - y|) ∧
    1 ≤ n * (2 * f u) * ℓ := by
  have hℓ := h.len_pos
  have hu := h.good.at_pos
  have hθ := h.pos
  have huw : u ∈ Icc u (u + w) := ⟨le_rfl, by linarith [h.good.pos]⟩
  have c0 (i) : 0 ≤ ch f u ℓ i := abs_nonneg _
  have p1 := h.pt_mem (show j ≤ m + 2 by omega)
  have p2 := h.pt_mem (show j + 1 ≤ m + 2 by omega)
  have p3 := h.pt_mem (show j + 2 ≤ m + 2 by omega)
  have p4 := h.pt_mem (show j + 3 ≤ m + 2 by omega)
  have e3 : pt u ℓ (j + 2) = pt u ℓ (j + 1) + ℓ := pt_succ u ℓ (j + 1)
  have e2 : pt u ℓ (j + 1) = pt u ℓ j + ℓ := pt_succ u ℓ j
  have e4 : pt u ℓ (j + 3) = pt u ℓ (j + 2) + ℓ := pt_succ u ℓ (j + 2)
  have hθ3 : θ ^ 3 ≤ 1 := pow_le_one₀ hθ.le h.one
  have hq : θ ^ 3 / ((m : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have cle : ch f u ℓ j + ch f u ℓ (j + 2) ≤ 2 * f u := by
    have h1 := h.changes_le
    have h2 := Finset.single_le_sum (f := fun j => ch f u ℓ j + ch f u ℓ (j + 2))
      (fun i _ => add_nonneg (c0 i) (c0 _)) (Finset.mem_range.2 hj)
    nlinarith
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx y hy => ?_, ?_⟩
  · refine div_pos ?_ hℓ
    have : 0 < 2 * f u * (θ ^ 3 / ((m : ℝ) + 2)) := by positivity
    linarith [c0 j, c0 (j + 2)]
  · rw [sl, div_mul_cancel₀ _ hℓ.ne']; nlinarith
  · have hx' : x ∈ Icc u (u + w) := ⟨p2.1.trans hx.1, (by rw [e3]; exact hx.2 : x ≤ _).trans p3.2⟩
    exact ⟨by linarith [h.good.flat.ratio u huw x hx'], h.good.flat.ratio x hx' u huw⟩
  · have h1 : Bent f (Icc (pt u ℓ j) (pt u ℓ (j + 3))) :=
      h.bent.mono (Icc_subset_Icc p1.1 p4.2) ordConnected_Icc
    have h2 := chord (p := pt u ℓ (j + 1)) (q := pt u ℓ (j + 2)) (x := x) (y := y) h1
      (by linarith) (by linarith) (by rw [e3]; exact hx)
      (by rw [e3]; exact hy)
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [show pt u ℓ (j + 1) - pt u ℓ j = ℓ by linarith, show pt u ℓ (j + 3) - pt u ℓ (j + 2) = ℓ by
      linarith, ← add_div, sl]
    refine div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hℓ.le
  · have h1 := h.obs
    rw [h.mu, ← h.total] at h1
    have h2 : (0 : ℝ) < m + 2 := by positivity
    refine le_of_mul_le_mul_left ?_ h2
    linarith

/-- **The sizes of the envelopes.** -/
theorem sizes_sum (h : Cutting f n m u w θ μ ℓ) (hn : 0 < n) :
    (∀ j < m, esize n (2 * f u) (sl f m u θ ℓ j) (pt u ℓ (j + 1)) (pt u ℓ (j + 1) + ℓ) ≤
      3 * (μ / (m + 2)) ^ (2 / 3 : ℝ)) ∧
    ∑ j ∈ Finset.range m, esize n (2 * f u) (sl f m u θ ℓ j) (pt u ℓ (j + 1)) (pt u ℓ (j + 1) + ℓ) ≤
      √((m + 2) * μ) + 2 * θ * μ ^ (2 / 3 : ℝ) := by
  have hℓ := h.len_pos
  have hu := h.good.at_pos
  have hθ := h.pos
  have hm : (0 : ℝ) < m + 2 := by positivity
  have hμ0 : 0 < μ := hm.trans_le h.obs
  have c0 (i) : 0 ≤ ch f u ℓ i := abs_nonneg _
  set N := μ / (m + 2) with hN
  have hN1 : 1 ≤ N := by rw [hN, le_div_iff₀ hm]; linarith [h.obs]
  have hN0 : 0 < N := by linarith
  set x := N ^ (1 / 3 : ℝ) with hx
  have x0 : 0 < x := Real.rpow_pos_of_pos hN0 _
  have x3 : x ^ 3 = N := by rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have x2 : x ^ 2 = N ^ (2 / 3 : ℝ) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have x1 : 1 ≤ x := Real.one_le_rpow hN1 (by norm_num)
  set z := (1 / ((m : ℝ) + 2)) ^ (1 / 3 : ℝ) with hz
  have z0 : 0 < z := Real.rpow_pos_of_pos (by positivity) _
  have z3 : z ^ 3 = 1 / (m + 2) := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have z2 : x ^ 2 = μ ^ (2 / 3 : ℝ) * z ^ 2 := by
    rw [x2, hz, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hN, div_eq_mul_one_div,
      Real.mul_rpow hμ0.le (by positivity)]
    norm_num
  -- the relative change
  let δ (j : ℕ) : ℝ := (ch f u ℓ j + ch f u ℓ (j + 2)) / (2 * f u) + (θ * z) ^ 3
  have δ0 (j) : (θ * z) ^ 3 ≤ δ j := le_add_of_nonneg_left (div_nonneg (add_nonneg (c0 _) (c0 _))
    (by positivity))
  have δp (j) : 0 < δ j := (show 0 < (θ * z) ^ 3 by positivity).trans_le (δ0 j)
  let y (j : ℕ) : ℝ := δ j ^ (1 / 3 : ℝ)
  have y0 (j) : 0 < y j := Real.rpow_pos_of_pos (δp j) _
  have y3 (j) : y j ^ 3 = δ j := by
    simp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul (δp j).le]; norm_num
  have yz (j) : θ * z ≤ y j := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (y0 j).le ?_
    rw [y3]; exact δ0 j
  have eS (j) : sl f m u θ ℓ j * ℓ = 2 * f u * y j ^ 3 := by
    rw [y3, sl, div_mul_cancel₀ _ hℓ.ne']; simp only [δ]
    rw [mul_pow, z3]; field_simp
  have eN : n * (2 * f u) * ℓ = x ^ 3 := by rw [x3, hN, h.mu, h.len]; ring
  have key (j) (hj : j < m) : esize n (2 * f u) (sl f m u θ ℓ j) (pt u ℓ (j + 1))
      (pt u ℓ (j + 1) + ℓ) ≤ √N + x ^ 2 * y j := by
    rw [← x3]
    exact esize_le hn (by positivity) (h.block hj).1 (by linarith) x0.le (y0 j).le
      (by rw [add_sub_cancel_left, eN]) (by rw [add_sub_cancel_left, eS])
  have δsum : ∑ j ∈ Finset.range m, δ j ≤ 2 * θ ^ 3 := by
    simp only [δ]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_pow, z3]
    have h1 : (∑ j ∈ Finset.range m, (ch f u ℓ j + ch f u ℓ (j + 2))) / (2 * f u) ≤ θ ^ 3 := by
      rw [div_le_iff₀ (by positivity)]; linarith [h.changes_le]
    have h2 : (m : ℝ) * (θ ^ 3 * (1 / (m + 2))) ≤ θ ^ 3 := by
      rw [mul_one_div, mul_div_assoc', div_le_iff₀ hm]
      have : 0 < θ ^ 3 := by positivity
      nlinarith
    linarith
  constructor
  · intro j hj
    refine (key j hj).trans ?_
    have h1 : √N ≤ x ^ 2 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [← x3, ← pow_mul]; exact pow_le_pow_right₀ x1 (by norm_num)
    have h2 : y j ≤ 2 := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) ?_
      rw [y3]
      have h3 := Finset.single_le_sum (f := δ) (fun i _ => (δp i).le) (Finset.mem_range.2 hj)
      have h4 : θ ^ 3 ≤ 1 := pow_le_one₀ hθ.le h.one
      linarith
    have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg x)
    rw [← x2]; linarith
  · have h1 (j : ℕ) : x ^ 2 * y j ≤ μ ^ (2 / 3 : ℝ) / θ ^ 2 * δ j := by
      have h2 : θ ^ 2 * z ^ 2 ≤ y j ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (yz j) 2
      have h3 : 0 < μ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hμ0 _
      have := y0 j
      rw [z2, ← y3, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc _ = μ ^ (2 / 3 : ℝ) * (θ ^ 2 * z ^ 2) * y j := by ring
        _ ≤ μ ^ (2 / 3 : ℝ) * y j ^ 2 * y j := by gcongr
        _ = _ := by ring
    have h2 : (m : ℝ) * √N ≤ √((m + 2) * μ) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hN0.le, hN, mul_div_assoc', div_le_iff₀ hm]
      have : (m : ℝ) ^ 2 ≤ (m + 2) ^ 2 := by gcongr; linarith
      nlinarith
    have h3 : 0 < μ ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hμ0 _
    calc _ ≤ ∑ j ∈ Finset.range m, (√N + μ ^ (2 / 3 : ℝ) / θ ^ 2 * δ j) :=
          Finset.sum_le_sum fun j hj => (key j (Finset.mem_range.1 hj)).trans (by linarith [h1 j])
      _ = m * √N + μ ^ (2 / 3 : ℝ) / θ ^ 2 * ∑ j ∈ Finset.range m, δ j := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
      _ ≤ √((m + 2) * μ) + μ ^ (2 / 3 : ℝ) / θ ^ 2 * (2 * θ ^ 3) := by gcongr
      _ = _ := by field_simp

end Cutting

end TameBins.Sure
