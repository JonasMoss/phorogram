module

public import StringLine.Unit

/-! # Noise on the line

G is a distribution function on the line, or the part of one to the right of a point, with total
increase q. V is a uniform sample. The error of an interval [y,z] is `gapErr one V (G y) (G z)`.

`rho` is the sum of 4D²/ℓ² over the dyadic windows [jℓ,(j+2)ℓ), ℓ = 2^k, that contain x, where D is
the largest error in the window. For windows of length at least h the mean of ∫ ρ is at most
C q/(nh) (`far_mean`). For windows with D ≥ ε/2 it is at most C/(nε)² (`near_mean`). The first bound
is proportional to the mass q. So a tail contributes little. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString GeneralPilot

/-- G is nondecreasing with values in [0,1], slope at most B and total increase at most q. -/
structure Clock (G : ℝ → ℝ) (B q : ℝ) : Prop where
  mono : Monotone G
  mem : ∀ x, G x ∈ Icc (0:ℝ) 1
  pos : 0 < B
  lip : ∀ x y, x ≤ y → G y - G x ≤ B*(y-x)
  total : ∀ x y, G y - G x ≤ q

variable {n : ℕ} {G : ℝ → ℝ} {B q x y z u r : ℝ} {V : Fin n → ℝ}

/-- The window [j 2^k, (j+2) 2^k). -/
def win (k j : ℤ) : Set ℝ := Ico (j*(2:ℝ)^k) ((j+2)*(2:ℝ)^k)

/-- The increase of G over a window. -/
def share (G : ℝ → ℝ) (k j : ℤ) : ℝ := G ((j+2)*(2:ℝ)^k) - G (j*(2:ℝ)^k)

/-- The largest error over the intervals in a window. -/
def winDev (G : ℝ → ℝ) (V : Fin n → ℝ) (k j : ℤ) : ℝ := dev one V (share G k j) (G (j*(2:ℝ)^k))

open Classical in
/-- The term of one window. -/
def bit (c : ℝ → ℝ → Prop) (G : ℝ → ℝ) (V : Fin n → ℝ) (k j : ℤ) : ℝ≥0∞ :=
  if 0 < share G k j ∧ c ((2:ℝ)^k) (winDev G V k j) then
    ENNReal.ofReal (4/((2:ℝ)^k)^2) * ENNReal.ofReal (winDev G V k j ^ 2) else 0

/-- The noise at x: the sum over the windows that contain x and satisfy the condition c. -/
def rho (c : ℝ → ℝ → Prop) (G : ℝ → ℝ) (V : Fin n → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∑' k : ℤ, ∑' j : ℤ, (win k j).indicator (fun _ => bit c G V k j) x

/-- Windows of length at least h. -/
def far (h : ℝ) (l _ : ℝ) : Prop := h ≤ l
/-- Windows with an error of at least ε/2. -/
def near (ε : ℝ) (_ D : ℝ) : Prop := ε/2 ≤ D

/-- No observation is at one of the countably many ends of windows. -/
def Clean (G : ℝ → ℝ) (V : Fin n → ℝ) : Prop := ∀ (k j : ℤ) i, V i ≠ G (j*(2:ℝ)^k)

theorem win_meas (k j : ℤ) : MeasurableSet (win k j) := measurableSet_Ico

theorem two_pos' (k : ℤ) : (0:ℝ) < (2:ℝ)^k := zpow_pos two_pos k

theorem gapErr_self (h : ∀ i, V i ≠ x) : gapErr one V x x = 0 := by
  have h1 : upCdf V x = loCdf V x := by
    unfold upCdf loCdf; congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [le_iff_lt_or_eq, h i]
  refine le_antisymm (gapErr_le fun b c => ?_) gapErr_nonneg
  cases b <;> cases c <;> simp [gam, h1]

/-- **The noise dominates the errors.** -/
theorem rho_dom (hG : Clock G B q) (hV : Clean G V) {c : ℝ → ℝ → Prop} (hur : u < r)
    (hx : x ∈ Icc u r) (hy : y ∈ Icc u r) (hz : z ∈ Icc u r)
    (hc : ∀ l D, r - u ≤ l → gapErr one V (G y) (G z) ≤ D → c l D) :
    ENNReal.ofReal ((gapErr one V (G y) (G z)/(r-u))^2) ≤ rho c G V x := by
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ioc_zpow (sub_pos.mpr hur) (one_lt_two (α := ℝ))
  set l : ℝ := (2:ℝ)^(k+1) with hl
  have hl0 : 0 < l := two_pos' _
  have hl2 : l < 2*(r-u) := by rw [hl, zpow_add_one₀ two_ne_zero]; linarith
  set j : ℤ := ⌊u/l⌋ with hj
  have h1 : j*l ≤ u := (le_div_iff₀ hl0).mp (Int.floor_le _)
  have h2 : u < (j+1)*l := (div_lt_iff₀ hl0).mp (Int.lt_floor_add_one _)
  have hin {t : ℝ} (ht : t ∈ Icc u r) : t ∈ win (k+1) j := by
    constructor <;> simp only [← hl] <;> nlinarith [ht.1, ht.2]
  have hs : 0 ≤ share G (k+1) j := sub_nonneg.mpr (hG.mono (by nlinarith))
  have hG1 {t : ℝ} (ht : t ∈ Icc u r) :
      G (j*l) ≤ G t ∧ G t ≤ G (j*l) + share G (k+1) j := by
    have := hin ht
    exact ⟨hG.mono this.1, by unfold share; linarith [hG.mono this.2.le]⟩
  rcases hs.eq_or_lt with h0 | h0
  · have e (t : ℝ) (ht : t ∈ Icc u r) : G t = G (j*l) :=
      le_antisymm (by linarith [(hG1 ht).2]) (hG1 ht).1
    rw [e y hy, e z hz, gapErr_self fun i => hV (k+1) j i]; simp
  have h3 : gapErr one V (G y) (G z) ≤ winDev G V (k+1) j :=
    gapErr_le_dev one_h1 (hG.mem _) h0 ⟨by linarith [(hG1 hy).1], (hG1 hy).2⟩ (hG.mem _)
      ⟨by linarith [(hG1 hz).1], (hG1 hz).2⟩ (hG.mem _)
  have h4 : ENNReal.ofReal ((gapErr one V (G y) (G z)/(r-u))^2) ≤ bit c G V (k+1) j := by
    unfold bit
    rw [ite_eq_left ⟨h0, hc _ _ hk2 h3⟩, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 := gapErr_nonneg (f := one) (X := V) (y := G y) (z := G z)
    rw [← hl, show 4/l^2 * winDev G V (k+1) j ^ 2 = (winDev G V (k+1) j/(l/2))^2 by field_simp; ring]
    have h6 : 0 < l/2 := by positivity
    have h7 : l/2 ≤ r-u := by linarith
    have h8 := h5.trans h3
    gcongr
  refine h4.trans ?_
  calc bit c G V (k+1) j = (win (k+1) j).indicator (fun _ => bit c G V (k+1) j) x := by
        rw [indicator_of_mem (hin hx)]
    _ ≤ ∑' j : ℤ, (win (k+1) j).indicator (fun _ => bit c G V (k+1) j) x :=
        le_tsum (fun j : ℤ => (win (k+1) j).indicator (fun _ => bit c G V (k+1) j) x) j
    _ ≤ _ := le_tsum (fun k : ℤ => ∑' j : ℤ, (win k j).indicator (fun _ => bit c G V k j) x) (k+1)

/-! ### Sums over the windows -/

theorem steps_sum {g : ℕ → ℝ} (hg : Monotone g) (hq : ∀ i j, g i - g j ≤ q) :
    ∑' i : ℕ, ENNReal.ofReal (g (i+2) - g i) ≤ ENNReal.ofReal (2*q) := by
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => sub_nonneg.mpr (hg (by omega))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := Finset.sum_range_sub (fun i => g i + g (i+1)) N
  rw [Finset.sum_congr rfl (g := fun i => g (i+1) + g (i+1+1) - (g i + g (i+1)))
    fun i _ => by ring_nf, h1]
  linarith [hq N 0, hq (N+1) (0+1)]

theorem share_sum (hG : Clock G B q) (k : ℤ) :
    ∑' j : ℤ, ENNReal.ofReal (share G k j) ≤ ENNReal.ofReal (4*q) := by
  have hl := two_pos' k
  have hq0 : 0 ≤ q := by simpa using hG.total 0 0
  rw [tsum_of_nat_of_neg_add_one CompleteLattice.summable CompleteLattice.summable,
    show 4*q = 2*q + 2*q by ring, ENNReal.ofReal_add (by linarith) (by linarith)]
  refine add_le_add ?_ ?_
  · refine le_trans (le_of_eq (tsum_congr fun i => ?_)) (steps_sum (g := fun i : ℕ => G (i*(2:ℝ)^k))
      (fun a b h => hG.mono (by gcongr)) fun i j => hG.total _ _)
    simp [share]
  · refine le_trans (le_of_eq (tsum_congr fun i => ?_)) (steps_sum
      (g := fun i : ℕ => -G ((1-i)*(2:ℝ)^k))
      (fun a b h => neg_le_neg (hG.mono (by gcongr))) fun i j => by linarith [hG.total ((1-i)*(2:ℝ)^k) ((1-j)*(2:ℝ)^k)])
    simp only [share]
    congr 1
    push_cast
    rw [show (-((i:ℝ)+1)+2) = 1-i by ring, show (-((i:ℝ)+1)) = 1-(i+2) by ring]; ring

theorem tent_int {t : ℝ} (ht : 0 < t) : ∑' k : ℤ, ENNReal.ofReal (tent (t*(2:ℝ)^k)) ≤ 8 := by
  have h1 {s : ℝ} (hs : 0 < s) := tent_tsum zero_le_one hs
  simp only [one_mul, mul_one] at h1
  rw [tsum_of_nat_of_neg_add_one CompleteLattice.summable CompleteLattice.summable,
    show (8:ℝ≥0∞) = ENNReal.ofReal 4 + ENNReal.ofReal 4 by
      rw [← ENNReal.ofReal_add] <;> norm_num]
  refine add_le_add ?_ ?_
  · refine le_trans (le_of_eq (tsum_congr fun i => ?_)) (h1 (inv_pos.mpr ht))
    congr 1
    have h2 : t⁻¹*(1/2)^i = 1/(t*(2:ℝ)^(i:ℤ)) := by
      rw [zpow_natCast, one_div_pow]; field_simp
    rw [h2, tent, tent, one_div_one_div, min_comm]
  · refine le_trans (le_of_eq (tsum_congr fun i => ?_)) (h1 (half_pos ht))
    congr 2
    rw [zpow_neg, zpow_add_one₀ two_ne_zero, zpow_natCast, one_div_pow]; field_simp

theorem bit_measurable {c : ℝ → ℝ → Prop} (hc : ∀ l, MeasurableSet {D | c l D}) (G : ℝ → ℝ) (k j : ℤ) :
    Measurable fun V : Fin n → ℝ => bit c G V k j := by
  classical
  have h1 : Measurable fun V : Fin n → ℝ => winDev G V k j := dev_measurable_left one_h1 _ _
  unfold bit
  by_cases h0 : 0 < share G k j
  · simp only [h0, true_and]
    exact Measurable.ite (h1 (hc _)) (measurable_const.mul (h1.pow_const 2).ennreal_ofReal)
      measurable_const
  · simp only [h0, false_and, ite_false]; exact measurable_const

theorem rho_measurable (c : ℝ → ℝ → Prop) (G : ℝ → ℝ) (V : Fin n → ℝ) : Measurable (rho c G V) :=
  Measurable.tsum fun _ => Measurable.tsum fun _ =>
    measurable_const.indicator (win_meas _ _)

theorem rho_int (c : ℝ → ℝ → Prop) (G : ℝ → ℝ) (V : Fin n → ℝ) : ∫⁻ x, rho c G V x =
    ∑' k : ℤ, ∑' j : ℤ, bit c G V k j * ENNReal.ofReal (2*(2:ℝ)^k) := by
  unfold rho
  rw [lintegral_tsum fun k => (Measurable.tsum fun j =>
    measurable_const.indicator (win_meas _ _)).aemeasurable]
  refine tsum_congr fun k => ?_
  rw [lintegral_tsum fun j => (measurable_const.indicator (win_meas _ _)).aemeasurable]
  refine tsum_congr fun j => ?_
  rw [lintegral_indicator_const (win_meas _ _), win, Real.volume_Ico]
  congr 2; ring

theorem rho_int_measurable {c : ℝ → ℝ → Prop} (hc : ∀ l, MeasurableSet {D | c l D}) (G : ℝ → ℝ) :
    Measurable fun V : Fin n → ℝ => ∫⁻ x, rho c G V x := by
  simp only [rho_int]
  exact Measurable.tsum fun k => Measurable.tsum fun j =>
    (bit_measurable hc G k j).mul_const _

open Classical in
/-- The mean of ∫ ρ from a bound for each window. -/
theorem rho_mean (hG : Clock G B q) {c : ℝ → ℝ → Prop} (hc : ∀ l, MeasurableSet {D | c l D})
    {a : ℤ → ℝ} (ha : ∀ k, 0 ≤ a k) (h : ∀ k j, 0 < share G k j → ∫⁻ V : Fin n → ℝ, ENNReal.ofReal
      (if c ((2:ℝ)^k) (winDev G V k j) then winDev G V k j ^ 2 else 0) ∂sampleLaw one n ≤
        ENNReal.ofReal (share G k j * a k)) :
    ∫⁻ V : Fin n → ℝ, (∫⁻ x, rho c G V x) ∂sampleLaw one n ≤
      ENNReal.ofReal (32*q) * ∑' k : ℤ, ENNReal.ofReal (a k/(2:ℝ)^k) := by
  have hq0 : 0 ≤ q := by simpa using hG.total 0 0
  simp only [rho_int]
  rw [lintegral_tsum fun k => (Measurable.tsum fun j =>
    (bit_measurable hc G k j).mul_const _).aemeasurable, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k => ?_
  have hl := two_pos' k
  rw [lintegral_tsum fun j => ((bit_measurable hc G k j).mul_const _).aemeasurable]
  have h1 (j : ℤ) : ∫⁻ V : Fin n → ℝ, bit c G V k j * ENNReal.ofReal (2*(2:ℝ)^k) ∂sampleLaw one n ≤
      ENNReal.ofReal (share G k j) * ENNReal.ofReal (8*(a k/(2:ℝ)^k)) := by
    by_cases h0 : 0 < share G k j
    · have e (V : Fin n → ℝ) : bit c G V k j * ENNReal.ofReal (2*(2:ℝ)^k) =
          ENNReal.ofReal (8/(2:ℝ)^k) * ENNReal.ofReal
            (if c ((2:ℝ)^k) (winDev G V k j) then winDev G V k j ^ 2 else 0) := by
        unfold bit
        by_cases h2 : c ((2:ℝ)^k) (winDev G V k j)
        · simp only [h0, h2, true_and, ite_true]
          rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; field_simp; norm_num
        · simp [h2]
      simp only [e]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (h k j h0) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul h0.le]
      congr 1; field_simp
    · have e (V : Fin n → ℝ) : bit c G V k j = 0 := by simp [bit, h0]
      simp [e]
  refine (tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_right]
  refine (mul_le_mul_left (share_sum hG k) _).trans_eq ?_
  have := ha k
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

theorem far_meas (h l : ℝ) : MeasurableSet {D | far h l D} := by unfold far; exact MeasurableSet.const _
theorem near_meas (ε l : ℝ) : MeasurableSet {D | near ε l D} := measurableSet_Ici

/-- **Long windows.** E ∫ ρ ≤ C q/(nh), where q is the mass. -/
theorem far_mean : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ h : ℝ, 0 < h → ∀ (G : ℝ → ℝ) (B q : ℝ),
    Clock G B q → ∫⁻ V : Fin n → ℝ, (∫⁻ x, rho (far h) G V x) ∂sampleLaw one n ≤
      ENNReal.ofReal (C*(q/(n*h))) := by
  classical
  obtain ⟨C, hC, h2⟩ := unit_second
  refine ⟨256*C, by positivity, fun n hn h hh G B q hG => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq0 : 0 ≤ q := by simpa using hG.total 0 0
  refine (rho_mean hG (far_meas h) (a := fun k => if h ≤ (2:ℝ)^k then C/n else 0)
    (fun k => by split_ifs <;> positivity) fun k j h0 => ?_).trans ?_
  · by_cases h3 : h ≤ (2:ℝ)^k
    · simp only [far, h3, ite_true]
      refine (h2 n hn _ h0 _ (hG.mem _)).trans_eq ?_
      congr 1; ring
    · simp [far, h3]
  · have h4 (k : ℤ) : ENNReal.ofReal ((if h ≤ (2:ℝ)^k then C/n else 0)/(2:ℝ)^k) ≤
        ENNReal.ofReal (C/(n*h)) * ENNReal.ofReal (tent (h⁻¹*(2:ℝ)^k)) := by
      have hl := two_pos' k
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      split_ifs with h3
      · have h5 : 1 ≤ h⁻¹*(2:ℝ)^k := by rw [inv_mul_eq_div, one_le_div hh]; exact h3
        rw [tent, min_eq_right ((div_le_one (by linarith)).mpr h5 |>.trans h5)]
        exact le_of_eq (by field_simp)
      · rw [zero_div]
        have := tent_nonneg (t := h⁻¹*(2:ℝ)^k) (by positivity)
        positivity
    refine (mul_le_mul_right (tsum_le_tsum h4) _).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right (mul_le_mul_right (tent_int (inv_pos.mpr hh)) _) _).trans_eq ?_
    rw [show (8:ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp; ring

/-- min(t,1)²/ℓ for t = βℓ. -/
theorem min_tent {b l : ℝ} (hb : 0 < b) (hl : 0 < l) : min (b*l) 1 ^ 2/l = b*tent (b*l) := by
  have ht : 0 < b*l := by positivity
  rcases le_total (b*l) 1 with h | h
  · rw [min_eq_left h, tent, min_eq_left (h.trans ((one_le_div ht).mpr h))]; field_simp
  · rw [min_eq_right h, tent, min_eq_right (((div_le_one ht).mpr h).trans h)]; field_simp

/-- **Windows with a large error.** E ∫ ρ ≤ C B/(nε)². -/
theorem near_mean : ∃ C N₀ : ℝ, 0 ≤ C ∧ 1 ≤ N₀ ∧ ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, N₀ ≤ n*ε →
    ∀ (G : ℝ → ℝ) (B q : ℝ), Clock G B q → q ≤ 1 →
      ∫⁻ V : Fin n → ℝ, (∫⁻ x, rho (near ε) G V x) ∂sampleLaw one n ≤
        ENNReal.ofReal (C*B*(1/(n*ε))^2) := by
  classical
  obtain ⟨C, N₀, hC, hN, h2⟩ := unit_cut
  refine ⟨1024*C, N₀, by positivity, hN, fun n hn ε hε G B q hG hq => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hε0 : 0 < ε := pos_of_mul_pos_right (by linarith) hn0.le
  have hB := hG.pos
  have hq0 : 0 ≤ q := by simpa using hG.total 0 0
  let b₁ := 2*B/(n*ε^2)
  let b₂ := 2*n*B
  have hb₁ : 0 < b₁ := by positivity
  have hb₂ : 0 < b₂ := by positivity
  refine (rho_mean hG (near_meas ε) (a := fun k => C/n*(min (b₁*(2:ℝ)^k) 1 ^ 2 +
    (1/(n*ε))^2*min (b₂*(2:ℝ)^k) 1 ^ 2)) (fun k => by positivity) fun k j h0 => ?_).trans ?_
  · refine (h2 n hn ε hε _ h0 _ (hG.mem _)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hl := two_pos' k
    have h3 : share G k j ≤ 2*B*(2:ℝ)^k := by
      refine (hG.lip _ _ (by nlinarith)).trans_eq ?_; ring
    have h4 : share G k j/(n*ε^2) ≤ b₁*(2:ℝ)^k := by
      simp only [b₁]; rw [div_mul_eq_mul_div]; gcongr
    have h5 : n*share G k j ≤ b₂*(2:ℝ)^k := by
      simp only [b₂]; nlinarith
    have h6 : 0 ≤ min (share G k j/(n*ε^2)) 1 := le_min (by positivity) zero_le_one
    have h7 : 0 ≤ min (n*share G k j) 1 := le_min (by positivity) zero_le_one
    calc _ = share G k j*(C/n*(min (share G k j/(n*ε^2)) 1 ^ 2 +
          (1/(n*ε))^2*min (n*share G k j) 1 ^ 2)) := by ring
      _ ≤ _ := by gcongr
  · have h4 (k : ℤ) : ENNReal.ofReal (C/n*(min (b₁*(2:ℝ)^k) 1 ^ 2 +
        (1/(n*ε))^2*min (b₂*(2:ℝ)^k) 1 ^ 2)/(2:ℝ)^k) =
        ENNReal.ofReal (C/n*b₁) * ENNReal.ofReal (tent (b₁*(2:ℝ)^k)) +
        ENNReal.ofReal (C/n*((1/(n*ε))^2*b₂)) * ENNReal.ofReal (tent (b₂*(2:ℝ)^k)) := by
      have hl := two_pos' k
      have t1 := tent_nonneg (t := b₁*(2:ℝ)^k) (by positivity)
      have t2 := tent_nonneg (t := b₂*(2:ℝ)^k) (by positivity)
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      have e1 := min_tent hb₁ hl
      have e2 := min_tent hb₂ hl
      calc _ = C/n*(min (b₁*(2:ℝ)^k) 1 ^ 2/(2:ℝ)^k) +
            C/n*((1/(n*ε))^2*(min (b₂*(2:ℝ)^k) 1 ^ 2/(2:ℝ)^k)) := by ring
        _ = _ := by rw [e1, e2]; ring
    simp only [h4]
    rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    refine (mul_le_mul_right (add_le_add (mul_le_mul_right (tent_int hb₁) _)
      (mul_le_mul_right (tent_int hb₂) _)) _).trans ?_
    rw [show (8:ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : 32*q*(C/n*b₁*8 + C/n*((1/(n*ε))^2*b₂)*8) = q*(1024*C*B*(1/(n*ε))^2) := by
      simp only [b₁, b₂]; field_simp; ring
    rw [e]
    exact mul_le_of_le_one_left (by positivity) hq

end OracleCount.StringLine
