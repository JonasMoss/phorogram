module

public import TameBins.ProfileStableMove
import Mathlib.Tactic

/-!
# The finite problem: local stability

`local_goal`: the only best list stays the only best list if the points move a little and `S` is
close to the model. No compactness is used. `meas_goal` follows, since the set is open.
-/

open Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Profile
namespace Move

variable {N : ℕ} {lam : ℝ}

theorem pad_eq (x : Fin (N + 1) → ℝ) {k : ℕ} (h : k ≤ N) : pad x k = x ⟨k, by omega⟩ :=
  dite_eq_left (by omega)

/-- The factor for the increments of the model. -/
def fac (lam U k : ℝ) : ℝ :=
  1 / (1 - k) * Real.exp ((k * (U + 1) + (1 / (1 - k) - 1) * U) / lam)

theorem fac_tendsto (lam U : ℝ) : Tendsto (fac lam U) (𝓝 0) (𝓝 1) := by
  have h : ContinuousAt (fac lam U) 0 := by
    unfold fac
    have : (1 : ℝ) - 0 ≠ 0 := by norm_num
    fun_prop (disch := assumption)
  have h1 := h.tendsto
  simpa [fac] using h1

/-- Two intervals with nearly the same ends and lengths, and a scale near the model. -/
theorem near_of {k U κ A l r l' r' D' : ℝ} (hl : 0 < lam) (hk : 0 ≤ k) (hk1 : k < 1)
    (hfac : fac lam U k ≤ Real.exp κ) (hκ : 0 ≤ κ) (hA : 0 < A) (hlr : l < r)
    (h0' : l' < r') (g1 : (1 - k) * (r - l) ≤ r' - l') (g2 : (1 - k) * (r' - l') ≤ r - l)
    (hd : |l' - l| ≤ k * (U + 1)) (hU : r - l ≤ U)
    (hU' : r' - l' ≤ U)
    (hD : Real.exp (-κ) * (A * (model lam r' - model lam l')) ≤ D')
    (hD' : D' ≤ Real.exp κ * (A * (model lam r' - model lam l'))) :
    Alike A (Real.exp (2 * κ)) (r - l) (model lam r - model lam l) (r' - l') D' := by
  have hk2 : 0 < 1 - k := by linarith
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have h0 : 0 < r - l := sub_pos.2 hlr
  have h0' : 0 < r' - l' := sub_pos.2 h0'
  set θ := 1 / (1 - k) with hθd
  have hθk : θ * (1 - k) = 1 := by rw [hθd]; field_simp
  have hθ : 1 ≤ θ := by rw [hθd, le_div_iff₀ hk2]; linarith
  have hU0 : 0 ≤ U := h0.le.trans hU
  have t1 : r' - l' ≤ θ * (r - l) := by
    calc r' - l' = θ * ((1 - k) * (r' - l')) := by rw [← mul_assoc, hθk, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left g2 (by linarith)
  have t2 : r - l ≤ θ * (r' - l') := by
    calc r - l = θ * ((1 - k) * (r - l)) := by rw [← mul_assoc, hθk, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left g1 (by linarith)
  have m0 : 0 < model lam r - model lam l := sub_pos.2 (model_lt hl hlr)
  have m0' : 0 < model lam r' - model lam l' := sub_pos.2 (model_lt hl (sub_pos.1 h0'))
  have m1 := model_le hl hθ hlr.le t1 d2 hU
  have m2 := model_le hl hθ (sub_pos.1 h0').le t2 (by linarith : l - l' ≤ k * (U + 1)) hU'
  have hq : Real.exp (2 * κ) = Real.exp κ * Real.exp κ := by rw [← Real.exp_add]; congr 1; ring
  have hκ1 : 1 ≤ Real.exp κ := Real.one_le_exp hκ
  have hθq : θ ≤ Real.exp κ := by
    refine le_trans ?_ hfac
    rw [fac, ← hθd]
    refine le_mul_of_one_le_right (by linarith) (Real.one_le_exp (div_nonneg ?_ hl.le))
    have := mul_nonneg hk (by linarith : 0 ≤ U + 1)
    have := mul_nonneg (sub_nonneg.2 hθ) hU0
    linarith
  have m1' := m1.trans (mul_le_mul_of_nonneg_right hfac m0.le)
  have m2' := m2.trans (mul_le_mul_of_nonneg_right hfac m0'.le)
  have hκ0 := Real.exp_pos κ
  have hθ2 : θ ≤ Real.exp (2 * κ) := by rw [hq]; nlinarith
  have hD2 : A * (model lam r' - model lam l') ≤ Real.exp κ * D' := by
    have := mul_le_mul_of_nonneg_left hD hκ0.le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
  refine ⟨⟨h0, m0, h0', ?_⟩, ?_, ?_, t2.trans (mul_le_mul_of_nonneg_right hθ2 h0'.le),
    t1.trans (mul_le_mul_of_nonneg_right hθ2 h0.le)⟩
  · have := mul_pos hA m0'; have := Real.exp_pos (-κ)
    exact (by positivity : 0 < Real.exp (-κ) * (A * (model lam r' - model lam l'))).trans_le hD
  · refine hD'.trans ?_
    rw [hq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hκ0.le
    have := mul_le_mul_of_nonneg_left m1' hA.le
    linarith
  · have h3 := mul_le_mul_of_nonneg_left m2' hA.le
    have h4 := mul_le_mul_of_nonneg_left hD2 hκ0.le
    rw [hq]; linarith

/-- `Alike` with the roles of the two intervals exchanged. -/
theorem Alike.symm {A q e D e' D' : ℝ} (h : Alike A q e D e' D') (hA : 0 < A) :
    Alike (1 / A) q e' D' e D := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := h
  refine ⟨⟨h3, h4, h1, h2⟩, ?_, ?_, h8, h7⟩
  · rw [one_div, ← mul_assoc, mul_comm q, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hA]; linarith
  · rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hA]; linarith

theorem exists_sep (x : Fin (N + 1) → ℝ) (hx : Function.Injective x) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ i j, i ≠ j → s ≤ |x i - x j| := by
  have h : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s ≤ 1 ∧ ∀ i j, i ≠ j → s ≤ |x i - x j| := by
    refine Eventually.and self_mem_nhdsWithin (Eventually.and
      (nhdsWithin_le_nhds (eventually_le_nhds one_pos)) ?_)
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds
        (abs_pos.2 (sub_ne_zero.2 (hx.ne hij))))] with s hs _ using hs
  exact h.exists

/-- A map that changes lengths by factors near 1 and carries packings to packings. -/
theorem pack₀_move {x y : Fin (N + 1) → ℝ} {φ : ℝ → ℝ} {k : ℝ} (hk : k < 1)
    (h : ∀ i, φ (x i) = y i) (hφ : ∀ a b, |(φ b - φ a) - (b - a)| ≤ k * |b - a|)
    {P : List (ℕ × ℝ × ℝ)} (hP : Pack₀ (pad x) N P) : Pack₀ (pad y) N (move φ P) := by
  have hm : StrictMono φ := fun a b hab => by
    have h1 := (abs_le.1 (hφ a b)).1
    rw [abs_of_pos (sub_pos.2 hab)] at h1
    nlinarith
  have h1 : ∀ k ≤ N, φ (pad x k) = pad y k := fun k hk => by
    rw [pad_eq x hk, pad_eq y hk, h]
  have := pack_move hm h1 hP
  rwa [h1 N le_rfl, h1 0 (Nat.zero_le _)] at this

end Move

open Move

/-- **Local stability.** -/
theorem local_goal : LocalGoal := by
  intro lam hl N cs hN x hx ⟨P, g, hg, hP, hc, hmin⟩
  obtain ⟨s, hs0, hs1, hs⟩ := exists_sep x hx.injective
  set a := x 0 with ha
  set U := x (Fin.last N) - x 0 + 1 with hU
  have hU1 : 1 ≤ U := by
    have := hx.monotone (Fin.zero_le (Fin.last N)); linarith
  set W := packCost (model lam) P
  set B : ℝ := N * (2 * (lam * Real.exp (-(a / lam)))) with hB
  -- the choice of the factor
  obtain ⟨κ, hκ, hq⟩ : ∃ κ : ℝ, 0 < κ ∧ Real.exp (2 * κ) *
      (Real.exp (2 * κ) * W + (Real.exp (2 * κ) ^ 3 - 1) * B) +
      (Real.exp (2 * κ) ^ 3 - 1) * (Real.exp (2 * κ) ^ 2 * B) < W + g / 2 := by
    have h1 : ContinuousAt (fun κ : ℝ => Real.exp (2 * κ) *
      (Real.exp (2 * κ) * W + (Real.exp (2 * κ) ^ 3 - 1) * B) +
      (Real.exp (2 * κ) ^ 3 - 1) * (Real.exp (2 * κ) ^ 2 * B)) 0 := by fun_prop
    have h2 : ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 < κ ∧ Real.exp (2 * κ) *
      (Real.exp (2 * κ) * W + (Real.exp (2 * κ) ^ 3 - 1) * B) +
      (Real.exp (2 * κ) ^ 3 - 1) * (Real.exp (2 * κ) ^ 2 * B) < W + g / 2 := by
      refine Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds ?_)
      refine h1.eventually_lt continuousAt_const ?_
      simp; linarith
    exact h2.exists
  obtain ⟨k, hk0, hk1, hfac⟩ : ∃ k : ℝ, 0 < k ∧ k ≤ 1 / 2 ∧ fac lam U k ≤ Real.exp κ := by
    have h2 : ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < k ∧ k ≤ 1 / 2 ∧ fac lam U k ≤ Real.exp κ := by
      refine Eventually.and self_mem_nhdsWithin (nhdsWithin_le_nhds (Eventually.and
        (eventually_le_nhds (by norm_num)) ?_))
      exact ((fac_tendsto lam U).eventually_lt_const (Real.one_lt_exp_iff.2 hκ)).mono
        fun _ h => h.le
    exact h2.exists
  refine ⟨κ, hκ, ?_⟩
  have hks : 0 < k * (s / 2) / 2 := by positivity
  have hks' : k * (s / 2) / 2 ≤ s / 8 := by nlinarith
  have hks2 : k * (s / 2) / 2 ≤ k := by nlinarith
  have hnear : ∀ᶠ x' in 𝓝 x, ∀ i, |x' i - x i| ≤ k * (s / 2) / 2 := by
    refine eventually_all.2 fun i => ?_
    have h1 : ContinuousAt (fun x' : Fin (N + 1) → ℝ => |x' i - x i|) x :=
      ((continuous_apply i).sub continuous_const).abs.continuousAt
    exact (h1.eventually_lt continuousAt_const (by simpa using hks)).mono fun _ h => h.le
  filter_upwards [hnear] with x' hx' S ⟨A, hA, hS⟩
  have hs' : ∀ i j, i ≠ j → s / 2 ≤ |x' i - x' j| := fun i j hij => by
    have h1 := hs i j hij
    have h2 := abs_sub_le (x i) (x' i) (x j)
    have h3 := abs_sub_le (x' i) (x' j) (x j)
    rw [abs_sub_comm (x i) (x' i)] at h2
    linarith [hx' i, hx' j]
  have hinj : Function.Injective x' := fun i j hij => by
    by_contra hne
    have := hs' i j hne
    rw [hij, sub_self, abs_zero] at this; linarith
  obtain ⟨φ, hφ, hφ'⟩ := exists_map x x' hx.injective hk0.le
    (fun i j h => by linarith [hs i j h] : ∀ i j, i ≠ j → s / 2 ≤ |x i - x j|) hx'
  obtain ⟨ψ, hψ, hψ'⟩ := exists_map x' x hinj hk0.le hs'
    (fun i => by rw [abs_sub_comm]; exact hx' i)
  have hx0 := (hx' 0).trans hks2
  have hd0 := abs_le.1 (hx' 0)
  have hdN := abs_le.1 (hx' (Fin.last N))
  have p0 : ∀ y : Fin (N + 1) → ℝ, pad y 0 = y 0 := fun y => pad_eq y (Nat.zero_le _)
  have pN : ∀ y : Fin (N + 1) → ℝ, pad y N = y (Fin.last N) := fun y => pad_eq y le_rfl
  -- a bin between two points of `x`, and its image
  have key : ∀ l r l' r' : ℝ, x 0 ≤ l → l < r → r ≤ x (Fin.last N) → x' 0 ≤ l' → l' < r' →
      r' ≤ x' (Fin.last N) → (1 - k) * (r - l) ≤ r' - l' → (1 - k) * (r' - l') ≤ r - l →
      |l' - l| ≤ k * (U + 1) →
      Alike A (Real.exp (2 * κ)) (r - l) (model lam r - model lam l) (r' - l') (S r' - S l') := by
    intro l r l' r' h1 h2 h3 h4 h8 h5 h6 h6' h7
    obtain ⟨h9, h10⟩ := hS l' ⟨h4, h8.le.trans h5⟩ r' ⟨h4.trans h8.le, h5⟩ h8
    exact near_of hl hk0.le (by linarith) hfac hκ.le hA h2 h8 h6 h6' h7 (by linarith)
      (by linarith) h9 h10
  have hmem : ∀ (y : Fin (N + 1) → ℝ) (Q : List (ℕ × ℝ × ℝ)), Pack₀ (pad y) N Q →
      ∀ e ∈ Q, y 0 ≤ e.2.1 ∧ e.2.1 < e.2.2 ∧ e.2.2 ≤ y (Fin.last N) := fun y Q hQ => by
    have := (pack_mem hQ).2
    rwa [p0, pN] at this
  have hsum : ∀ (y : Fin (N + 1) → ℝ) (Q : List (ℕ × ℝ × ℝ)), Pack₀ (pad y) N Q →
      (Q.map Prod.fst).sum = N := fun y Q hQ => by simpa using pack_sum hQ
  have hmv : ∀ (θ : ℝ → ℝ) (Q : List (ℕ × ℝ × ℝ)), ∀ e ∈ Q, (e.1, θ e.2.1, θ e.2.2) ∈ move θ Q :=
    fun θ Q e he => List.mem_map_of_mem (f := fun e : ℕ × ℝ × ℝ => (e.1, θ e.2.1, θ e.2.2)) he
  set q := Real.exp (2 * κ)
  have hq1 : 1 ≤ q := Real.one_le_exp (by linarith)
  have hq0 : 0 < q := by linarith
  have hlen : ∀ l r, x 0 ≤ l → l < r →
      2 * (r - l) ≤ 2 * (lam * Real.exp (-(a / lam))) * (model lam r - model lam l) :=
    fun l r h1 h2 => by have := model_len hl h1 h2.le; linarith
  -- the best packing moves with the points
  have hP' := pack₀_move (by linarith) hφ hφ' hP
  have up := cost_le (φ := φ) (S := model lam) (S' := S) hA hq1 P fun e he => by
    obtain ⟨h1, h2, h3⟩ := hmem x P hP e he
    obtain ⟨h4, h5, h6⟩ := hmem x' _ hP' _ (hmv φ P e he)
    have h7 := abs_le.1 (hφ' e.2.1 e.2.2)
    have h8 := abs_le.1 (hφ' (x 0) e.2.1)
    rw [abs_of_pos (sub_pos.2 h2)] at h7
    rw [abs_of_nonneg (sub_nonneg.2 h1), hφ] at h8
    have h9 : k * (e.2.1 - x 0) ≤ k * U := mul_le_mul_of_nonneg_left (by linarith) hk0.le
    refine ⟨key _ _ _ _ h1 h2 h3 h4 h5 h6 (by linarith) ?_ (abs_le.2 ⟨?_, ?_⟩), hlen _ _ h1 h2⟩
    · nlinarith [sub_pos.2 h2]
    · linarith
    · linarith
  -- the other packings come from packings of the old points
  have down : ∀ Q, Pack₀ (pad x') N Q → counts Q ≠ cs →
      W + g ≤ q * (A * packCost S Q) + (q ^ 3 - 1) * (q ^ 2 * B) := fun Q hQ hne => by
    have hQ' := pack₀_move (by linarith) hψ hψ' hQ
    refine (hmin _ hQ' (by rwa [counts_move])).trans ?_
    have h := cost_le (φ := ψ) (S := S) (S' := model lam) (one_div_pos.2 hA) hq1
      (b := q ^ 2 * (2 * (lam * Real.exp (-(a / lam)))) / A) Q fun e he => by
        obtain ⟨h1, h2, h3⟩ := hmem x' Q hQ e he
        obtain ⟨h4, h5, h6⟩ := hmem x _ hQ' _ (hmv ψ Q e he)
        have h7 := abs_le.1 (hψ' e.2.1 e.2.2)
        have h8 := abs_le.1 (hψ' (x' 0) e.2.1)
        rw [abs_of_pos (sub_pos.2 h2)] at h7
        rw [abs_of_nonneg (sub_nonneg.2 h1), hψ] at h8
        have h9 : k * (e.2.1 - x' 0) ≤ k * U := mul_le_mul_of_nonneg_left (by linarith) hk0.le
        have hal := key _ _ _ _ h4 h5 h6 h1 h2 h3 (by nlinarith [sub_pos.2 h2]) (by linarith)
          (abs_le.2 ⟨by linarith, by linarith⟩)
        refine ⟨hal.symm hA, ?_⟩
        have g1 := hal.len'
        have g2 := hlen _ _ h4 h5
        have g3 := hal.down
        rw [div_mul_eq_mul_div, le_div_iff₀ hA]
        set b := 2 * (lam * Real.exp (-(a / lam)))
        have hb0 : 0 < b := by positivity
        have k1 := mul_le_mul_of_nonneg_left g3 (mul_pos hq0 hb0).le
        have k2 := mul_le_mul_of_nonneg_left g2 (mul_pos hq0 hA).le
        have k3 := mul_le_mul_of_nonneg_left g1 hA.le
        linarith
    rw [hsum x' Q hQ] at h
    have h' := mul_le_mul_of_nonneg_left h hA.le
    have e1 : A * (1 / A * packCost (model lam) (move ψ Q)) = packCost (model lam) (move ψ Q) := by
      field_simp
    have e2 : A * (q * packCost S Q + (q ^ 3 - 1) *
        (N * (q ^ 2 * (2 * (lam * Real.exp (-(a / lam)))) / A))) =
        q * (A * packCost S Q) + (q ^ 3 - 1) * (q ^ 2 * B) := by
      rw [hB]; field_simp
    rw [e1, e2] at h'
    exact h'
  rw [hsum x P hP] at up
  refine ⟨move φ P, g / (2 * q * A), by positivity, hP', by rwa [counts_move], fun Q hQ hne => ?_⟩
  have h1 := down Q hQ hne
  have h2 := mul_le_mul_of_nonneg_left up hq0.le
  have h3 : q * (A * packCost S (move φ P)) + g / 2 ≤ q * (A * packCost S Q) := by linarith
  have e3 : q * A * (g / (2 * q * A)) = g / 2 := by field_simp
  refine le_of_mul_le_mul_left ?_ (mul_pos hq0 hA)
  linarith

/-! ### The set of the points with a given best list -/

namespace Move

theorem close_refl {κ lam : ℝ} (hκ : 0 < κ) (hl : 0 < lam) (I : Set ℝ) :
    Close κ I (model lam) (model lam) := by
  refine ⟨1, one_pos, fun s _ t _ h => ?_⟩
  have h1 : 0 < model lam t - model lam s := sub_pos.2 (model_lt hl h)
  have h2 : Real.exp (-κ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 : 1 ≤ Real.exp κ := Real.one_le_exp hκ.le
  constructor <;> nlinarith

theorem isOpen_strictMono (N : ℕ) : IsOpen {x : Fin (N + 1) → ℝ | StrictMono x} := by
  have : {x : Fin (N + 1) → ℝ | StrictMono x} = ⋂ i, ⋂ j, ⋂ _ : i < j, {x | x i < x j} := by
    ext x; simp [StrictMono]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j)

end Move

/-- The set of the points with a given best list is open, and so measurable. -/
theorem meas_goal : MeasGoal := by
  intro lam hl N cs hN
  refine IsOpen.measurableSet (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  obtain ⟨κ, hκ, H⟩ := local_goal lam hl N cs hN x hx.1 hx.2
  filter_upwards [H, (isOpen_strictMono N).mem_nhds hx.1] with x' h1 h2
  exact ⟨h2, h1 _ (close_refl hκ hl _)⟩

end TameBins.Profile
