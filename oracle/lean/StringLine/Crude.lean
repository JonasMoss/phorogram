module

public import StringLine.Ends

/-! # A bound for every sample

`Env`: the walls L, U are close to a distribution function F, with error E y z for the interval
[y,z], and R, Q bound E y z/(r-u) for y, z in [u,r], if E y z ≥ ε/2 or if r - u ≥ h.

`Drawn.crude`: slope and histogram are at most 2B + R, where B bounds the density. Both are
nonnegative with integral 1. So the integral of the square is at most 4B + ∫ R² (`Drawn.square`). -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString

variable {m : ℕ} {ε h l u x y z p B : ℝ} {L U S s H F R Q : ℝ → ℝ} {E : ℝ → ℝ → ℝ} {t w : ℕ → ℝ}
  {J A : Set ℝ}

/-- The walls, the distribution function and the noise, for points of J. The bounds hold at the
points of A. -/
structure Env (L U F : ℝ → ℝ) (E : ℝ → ℝ → ℝ) (ε h : ℝ) (J A : Set ℝ) (R Q : ℝ → ℝ) : Prop where
  monoL : Monotone L
  low : ∀ x, 0 ≤ U x
  high : ∀ x, L x ≤ 1
  order : ∀ x, U x ≤ L x
  cross : ∀ x y, x < y → L x ≤ U y
  pos : 0 < ε
  above : ∀ y ∈ J, ∀ z ∈ J, y ≤ z → L z - U y ≤ F z - F y + E y z
  below : ∀ y ∈ J, ∀ z ∈ J, y ≤ z → F z - F y - E y z ≤ U z - L y
  R0 : ∀ x, 0 ≤ R x
  Q0 : ∀ x, 0 ≤ Q x
  near : ∀ u ∈ J, ∀ r, u < r → ∀ y ∈ Icc u r, ∀ z ∈ Icc u r, ∀ x ∈ Icc u r, x ∈ A → ε/2 ≤ E y z →
    E y z ≤ R x*(r-u)
  far : ∀ u ∈ J, ∀ r, h ≤ r-u → u < r → ∀ y ∈ Icc u r, ∀ z ∈ Icc u r, ∀ x ∈ Icc u r, x ∈ A →
    E y z ≤ Q x*(r-u)

namespace Drawn

/-- The right end of a bin. -/
theorem right_cases (hD : Drawn L U ε l u s H S m t w) {i : ℕ} (hi : i < m) :
    (i+1 = m ∧ topR w m i = 0 ∧ S (t (i+1)) = L (t (i+1))) ∨
    (i+1 < m ∧ topR w m i = 1 ∧ w (i+1) < w i ∧ S (t (i+1)) = L (t (i+1)) - ε) ∨
    (i+1 < m ∧ topR w m i = -1 ∧ w i < w (i+1) ∧ S (t (i+1)) = U (t (i+1)) + ε) := by
  rcases (show i+1 ≤ m from hi).eq_or_lt with h1 | h1
  · exact .inl ⟨h1, by simp [topR, h1], by rw [h1, hD.taut.one, hD.right]⟩
  · rcases hD.taut.turn i h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact .inr (.inr ⟨h1, by simp [topR, h1.ne, h2.not_gt], h2, h3⟩)
    · exact .inr (.inl ⟨h1, by simp [topR, h1.ne, h2], h2, h3⟩)

/-- The left end of a bin. -/
theorem left_cases (hD : Drawn L U ε l u s H S m t w) {i : ℕ} (hi : i < m) :
    (i = 0 ∧ topL w i = 0 ∧ S (t i) = U (t i)) ∨
    (0 < i ∧ topL w i = 1 ∧ w (i-1) < w i ∧ S (t i) = U (t i) + ε) ∨
    (0 < i ∧ topL w i = -1 ∧ w i < w (i-1) ∧ S (t i) = L (t i) - ε) := by
  rcases Nat.eq_zero_or_pos i with rfl | h1
  · exact .inl ⟨rfl, by simp [topL], by rw [hD.taut.zero, hD.left]⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
    rcases hD.taut.turn j hi with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact .inr (.inl ⟨h1, by simp [topL, h2], h2, h3⟩)
    · exact .inr (.inr ⟨h1, by simp [topL, h2.not_gt], h2, h3⟩)

theorem len_pos (hD : Drawn L U ε l u s H S m t w) {i : ℕ} (hi : i < m) : 0 < t (i+1) - t i :=
  sub_pos.mpr (hD.taut.lt i hi)

theorem rise (hD : Drawn L U ε l u s H S m t w) {i : ℕ} (hi : i < m) :
    w i*(t (i+1) - t i) = S (t (i+1)) - S (t i) := by
  have h1 := (hD.taut.lt i hi).le
  exact (hD.taut.lin_sub hi (x := t i) (y := t (i+1)) ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩).symm

/-- The height of the histogram is between the open and the closed mass of the bin. -/
theorem height (hD : Drawn L U ε l u s H S m t w) (hE : Env L U F E ε h J A R Q) {i : ℕ} (hi : i < m) :
    0 ≤ (w i + excess ε m t w i)*(t (i+1) - t i) ∧
    (w i + excess ε m t w i)*(t (i+1) - t i) ≤ L (t (i+1)) - U (t i) := by
  have h1 := (hD.len_pos hi).ne'
  have e : (w i + excess ε m t w i)*(t (i+1) - t i) =
      (S (t (i+1)) + topR w m i*ε) - (S (t i) - topL w i*ε) := by
    rw [add_mul, hD.rise hi, excess, div_mul_cancel₀ _ h1]; ring
  have o := hE.order
  have hc := hE.cross _ _ (hD.taut.lt i hi)
  rw [e]
  rcases hD.right_cases hi with ⟨_, h2, h3⟩ | ⟨_, h2, _, h3⟩ | ⟨_, h2, _, h3⟩ <;>
  rcases hD.left_cases hi with ⟨_, h4, h5⟩ | ⟨_, h4, _, h5⟩ | ⟨_, h4, _, h5⟩ <;>
  rw [h2, h3, h4, h5] <;> constructor <;> linarith [o (t i), o (t (i+1))]

theorem slopes_nonneg (hD : Drawn L U ε l u s H S m t w) (hE : Env L U F E ε h J A R Q) {i : ℕ}
    (hi : i < m) : 0 ≤ w i :=
  hD.taut.slope_nonneg hD.left hD.right hE.pos.le hE.monoL hE.cross hE.order hi

/-- **Slope and histogram are at most 2B + R.** -/
theorem crude (hD : Drawn L U ε l u s H S m t w) (hE : Env L U F E ε h univ A R Q) (hB : 0 ≤ B)
    (hF : ∀ y z, y ≤ z → F z - F y ≤ B*(z-y)) (hε : ε ≤ 1) (hu : L u = 1) (hl : U l = 0)
    (hx : x ∈ A) : s x ∈ Icc 0 (2*B + R x) ∧ H x ∈ Icc 0 (2*B + R x) := by
  have hR := hE.R0 x
  by_cases hxI : x ∈ Ico l u
  swap
  · rw [hD.slope_out x hxI, hD.hist_out x hxI]; constructor <;> constructor <;> linarith
  obtain ⟨i, hi, hxi⟩ := hD.bin hxI
  have hT := hD.taut
  have hε0 := hE.pos
  rw [hD.slope i hi x hxi, hD.hist i hi x hxi]
  have hw0 := hD.slopes_nonneg hE hi
  have hle : w i ≤ 2*B + R x := by
    obtain ⟨a, b, h1, h2, h3, h4, h5, h6⟩ := hT.component hi
    have hab : t a < t b := hT.strict (by omega) (by omega)
    have hxab : x ∈ Icc (t a) (t b) :=
      ⟨(hT.mono h1).trans hxi.1, hxi.2.le.trans (hT.mono h2)⟩
    have hc := hT.chord h3 h4 le_rfl hab.le le_rfl
    have hab' := hE.above _ (mem_univ (t a)) _ (mem_univ (t b)) hab.le
    have hFb := hF _ _ hab.le
    have hlen : 0 < t b - t a := sub_pos.mpr hab
    have hS1 : S (t b) = L (t b) ∨ S (t b) = L (t b) - ε := by
      rcases h6 with h6 | h6
      · left; rw [h6, hT.one, hD.right]
      · exact .inr h6.2.2
    have hS2 : S (t a) = U (t a) ∨ S (t a) = U (t a) + ε := by
      rcases h5 with h5 | h5
      · left; rw [h5, hT.zero, hD.left]
      · exact .inr h5.2.2
    refine le_of_mul_le_mul_right ?_ hlen
    rcases le_or_gt (ε/2) (E (t a) (t b)) with h7 | h7
    · have h8 := hE.near _ (mem_univ (t a)) _ hab _ (left_mem_Icc.mpr hab.le) _
        (right_mem_Icc.mpr hab.le) x hxab hx h7
      have h9 : 0 ≤ B*(t b - t a) := by positivity
      have h10 : S (t b) - S (t a) ≤ L (t b) - U (t a) := by
        rcases hS1 with h11 | h11 <;> rcases hS2 with h12 | h12 <;> linarith
      nlinarith
    · have h9 : 0 ≤ R x*(t b - t a) := by positivity
      have h10 : 0 ≤ B*(t b - t a) := by positivity
      by_cases h11 : a = 0 ∧ b = m
      · obtain ⟨rfl, rfl⟩ := h11
        have e1 : L (t b) - U (t 0) = 1 := by rw [hT.zero, hT.one, hu, hl]; ring
        have e2 : S (t b) - S (t 0) = 1 := by
          rw [hT.zero, hT.one, hD.right, hD.left, hu, hl]; ring
        nlinarith
      · have h12 : S (t b) - S (t a) ≤ L (t b) - U (t a) - ε := by
          rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6
          · exact (h11 ⟨h5, h6⟩).elim
          · have : S (t a) = U (t a) := by rw [h5, hT.zero, hD.left]
            linarith [h6.2.2]
          · have : S (t b) = L (t b) := by rw [h6, hT.one, hD.right]
            linarith [h5.2.2]
          · linarith [h5.2.2, h6.2.2]
        nlinarith
  refine ⟨⟨hw0, hle⟩, ?_⟩
  have hlen := hD.len_pos hi
  obtain ⟨g1, g2⟩ := hD.height hE hi
  refine ⟨nonneg_of_mul_nonneg_left g1 hlen, ?_⟩
  rcases le_or_gt (topR w m i + topL w i) 0 with h1 | h1
  · have : excess ε m t w i ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h1 hε0.le) hlen.le
    linarith
  have hab := (hT.lt i hi).le
  have hab' := hE.above _ (mem_univ (t i)) _ (mem_univ (t (i+1))) hab
  have hFb := hF _ _ hab
  have hk : ε ≤ L (t (i+1)) - U (t i) := by
    have h2 := hD.rise hi
    have h3 : 0 ≤ w i*(t (i+1) - t i) := by positivity
    rcases hD.right_cases hi with ⟨_, e2, e3⟩ | ⟨_, e2, _, e3⟩ | ⟨_, e2, _, e3⟩ <;>
    rcases hD.left_cases hi with ⟨_, e4, e5⟩ | ⟨_, e4, _, e5⟩ | ⟨_, e4, _, e5⟩ <;>
    rw [e2, e4] at h1 <;> first | (exfalso; norm_num at h1; done) | linarith
  refine le_of_mul_le_mul_right ?_ hlen
  rcases le_or_gt (ε/2) (E (t i) (t (i+1))) with h7 | h7
  · have h8 := hE.near _ (mem_univ (t i)) _ (hT.lt i hi) _ (left_mem_Icc.mpr hab) _
      (right_mem_Icc.mpr hab) x ⟨hxi.1, hxi.2.le⟩ hx h7
    have h9 : 0 ≤ B*(t (i+1) - t i) := by positivity
    nlinarith
  · have h9 : 0 ≤ R x*(t (i+1) - t i) := by positivity
    nlinarith

/-! ### Integrals -/

/-- A function that is constant on the bins is a sum of indicators. -/
theorem steps_eq {M : Type*} [AddCommMonoid M] (hD : Drawn L U ε l u s H S m t w) {φ : ℝ → M}
    {c : ℕ → M} (h1 : ∀ i < m, ∀ x ∈ Ico (t i) (t (i+1)), φ x = c i) (h0 : ∀ x ∉ Ico l u, φ x = 0) :
    φ = fun x => ∑ i ∈ Finset.range m, (Ico (t i) (t (i+1))).indicator (fun _ => c i) x := by
  funext x
  by_cases hx : x ∈ Ico l u
  · obtain ⟨i, hi, hxi⟩ := hD.bin hx
    rw [h1 i hi x hxi, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi) fun j hj hij => ?_,
      indicator_of_mem hxi]
    refine indicator_of_notMem (fun hxj => ?_) _
    rcases lt_or_gt_of_ne hij with h2 | h2
    · linarith [hD.taut.mono (show j+1 ≤ i by omega), hxj.2, hxi.1]
    · linarith [hD.taut.mono (show i+1 ≤ j by omega), hxj.1, hxi.2]
  · rw [h0 x hx]
    refine (Finset.sum_eq_zero fun i hi => indicator_of_notMem (fun hxi => hx ?_) _).symm
    have hi := Finset.mem_range.mp hi
    exact ⟨(hD.taut.mem i hi.le).1.trans hxi.1, hxi.2.trans_le (hD.taut.mem (i+1) hi).2⟩

/-- Its integral. -/
theorem steps_lintegral (hD : Drawn L U ε l u s H S m t w) {φ : ℝ → ℝ≥0∞} {c : ℕ → ℝ≥0∞}
    (h1 : ∀ i < m, ∀ x ∈ Ico (t i) (t (i+1)), φ x = c i) (h0 : ∀ x ∉ Ico l u, φ x = 0) :
    ∫⁻ x, φ x = ∑ i ∈ Finset.range m, c i*ENNReal.ofReal (t (i+1) - t i) := by
  rw [hD.steps_eq h1 h0, lintegral_finsetSum _ fun i _ => measurable_const.indicator measurableSet_Ico]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_indicator_const measurableSet_Ico, Real.volume_Ico]

/-- Slope and histogram are measurable. -/
theorem steps_measurable (hD : Drawn L U ε l u s H S m t w) : Measurable s ∧ Measurable H := by
  rw [hD.steps_eq hD.slope hD.slope_out, hD.steps_eq hD.hist hD.hist_out]
  exact ⟨Finset.measurable_sum _ fun i _ => measurable_const.indicator measurableSet_Ico,
    Finset.measurable_sum _ fun i _ => measurable_const.indicator measurableSet_Ico⟩

theorem tops_sum (hD : Drawn L U ε l u s H S m t w) :
    ∑ i ∈ Finset.range m, (topR w m i + topL w i) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by have := hD.taut.pos; omega⟩
  rw [Finset.sum_add_distrib, Finset.sum_range_succ, Finset.sum_range_succ' (topL w)]
  have h1 : topR w (k+1) k = 0 := by simp [topR]
  have h2 : topL w 0 = 0 := by simp [topL]
  rw [h1, h2, add_zero, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi := Finset.mem_range.mp hi
  rcases hD.taut.turn i (by omega) with ⟨h3, _⟩ | ⟨h3, _⟩
  · simp [topR, topL, hi.ne, h3, h3.not_gt]
  · simp [topR, topL, hi.ne, h3, h3.not_gt]

/-- **Slope and histogram have integral 1.** -/
theorem mass (hD : Drawn L U ε l u s H S m t w) (hE : Env L U F E ε h J A R Q) (hu : L u = 1)
    (hl : U l = 0) : ∫⁻ x, ENNReal.ofReal (s x) = 1 ∧ ∫⁻ x, ENNReal.ofReal (H x) = 1 := by
  have h1 : ∑ i ∈ Finset.range m, w i*(t (i+1) - t i) = 1 := by
    rw [Finset.sum_congr rfl (g := fun i => S (t (i+1)) - S (t i))
      fun i hi => hD.rise (Finset.mem_range.mp hi), Finset.sum_range_sub (fun i => S (t i)),
      hD.taut.one, hD.taut.zero, hD.left, hD.right, hu, hl, sub_zero]
  have key {φ : ℝ → ℝ} {c : ℕ → ℝ} (h2 : ∀ i < m, ∀ x ∈ Ico (t i) (t (i+1)), φ x = c i)
      (h0 : ∀ x ∉ Ico l u, φ x = 0) (hc : ∀ i < m, 0 ≤ c i*(t (i+1) - t i))
      (hs : ∑ i ∈ Finset.range m, c i*(t (i+1) - t i) = 1) : ∫⁻ x, ENNReal.ofReal (φ x) = 1 := by
    rw [hD.steps_lintegral (c := fun i => ENNReal.ofReal (c i)) (fun i hi x hx => by rw [h2 i hi x hx])
      (fun x hx => by rw [h0 x hx, ENNReal.ofReal_zero]), ← ENNReal.ofReal_one, ← hs,
      ENNReal.ofReal_sum_of_nonneg fun i hi => hc i (Finset.mem_range.mp hi)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    rw [ENNReal.ofReal_mul (nonneg_of_mul_nonneg_left (hc i hi) (hD.len_pos hi))]
  refine ⟨key hD.slope hD.slope_out (fun i hi => mul_nonneg (hD.slopes_nonneg hE hi) (hD.len_pos hi).le)
    h1, key hD.hist hD.hist_out (fun i hi => (hD.height hE hi).1) ?_⟩
  rw [Finset.sum_congr rfl (g := fun i => w i*(t (i+1) - t i) + (topR w m i + topL w i)*ε)
    fun i hi => by
      rw [add_mul, excess, div_mul_cancel₀ _ (hD.len_pos (Finset.mem_range.mp hi)).ne'],
    Finset.sum_add_distrib, h1, ← Finset.sum_mul, hD.tops_sum, zero_mul, add_zero]

/-- **The integral of the square**, for every sample. -/
theorem square (hD : Drawn L U ε l u s H S m t w) (hE : Env L U F E ε h univ A R Q) (hB : 0 ≤ B)
    (hF : ∀ y z, y ≤ z → F z - F y ≤ B*(z-y)) (hε : ε ≤ 1) (hu : L u = 1) (hl : U l = 0)
    (hA : ∀ᵐ x, x ∈ A) {T : ℝ → ℝ} (hT : T = s ∨ T = H) :
    ∫⁻ x, ENNReal.ofReal (T x^2) ≤ ENNReal.ofReal (4*B) + ∫⁻ x, ENNReal.ofReal (R x^2) := by
  have h1 : ∀ᵐ x, ENNReal.ofReal (T x^2) ≤
      ENNReal.ofReal (4*B)*ENNReal.ofReal (T x) + ENNReal.ofReal (R x^2) := by
    filter_upwards [hA] with x hx
    have h2 : T x ∈ Icc 0 (2*B + R x) := by
      rcases hT with rfl | rfl
      · exact (hD.crude hE hB hF hε hu hl hx).1
      · exact (hD.crude hE hB hF hε hu hl hx).2
    have h3 := h2.1
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_le_mul_of_nonneg_left h2.2 h3, sq_nonneg (T x - R x)]
  have hm : Measurable fun x => ENNReal.ofReal (T x) := by
    rcases hT with rfl | rfl
    · exact hD.steps_measurable.1.ennreal_ofReal
    · exact hD.steps_measurable.2.ennreal_ofReal
  have hI : ∫⁻ x, ENNReal.ofReal (T x) = 1 := by
    rcases hT with rfl | rfl
    · exact (hD.mass hE hu hl).1
    · exact (hD.mass hE hu hl).2
  refine (lintegral_mono_ae h1).trans ?_
  rw [lintegral_add_left (hm.const_mul _), lintegral_const_mul _ hm, hI, mul_one]

end Drawn
end OracleCount.StringLine
