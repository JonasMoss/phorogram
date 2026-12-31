import Greedy.RatePieces
import Greedy.RateSlope
import Mathlib.Topology.Order.ExtendFrom
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Tame densities

`Tame f` is the class of oracle/entries/greedy.md without its last condition: at a point between two
pieces that are not flat, the two exponents may differ. Tame densities are Lipschitz and have
finitely many regular pieces, so one cut is good in every bin, and greedy splitting has the rate
n^(-2/3).
-/

open MeasureTheory Set Filter OracleCount
open scoped Topology
noncomputable section
namespace GreedyStuck

variable {f : ℝ → ℝ} {a b : ℝ}

/-- f is constant on [a,b], or it is C^1 with f' ≠ 0 on (a,b), and near each end |f'| behaves like a
positive multiple of a power of the distance, with exponent at least zero. -/
def TamePiece (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ x ∈ Icc a b, f x = f a) ∨
  ((∀ x ∈ Ioo a b, DifferentiableAt ℝ f x) ∧ ContinuousOn (deriv f) (Ioo a b) ∧
    (∀ x ∈ Ioo a b, deriv f x ≠ 0) ∧
    (∃ A α : ℝ, 0 < A ∧ 1 ≤ α ∧
      Tendsto (fun x => |deriv f x| / (x-a)^(α-1)) (𝓝[>] a) (𝓝 A)) ∧
    ∃ B β : ℝ, 0 < B ∧ 1 ≤ β ∧
      Tendsto (fun x => |deriv f x| / (b-x)^(β-1)) (𝓝[<] b) (𝓝 B))

/-- A continuous density on [0,1] with finitely many tame pieces between the points e 0 < … < e m. -/
structure Tame (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Icc 0 1)
  nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x
  mass : ∫ x in (0:ℝ)..1, f x = 1
  pieces : ∃ (m : ℕ) (e : ℕ → ℝ), e 0 = 0 ∧ e m = 1 ∧ (∀ i < m, e i < e (i+1)) ∧
    ∀ i < m, TamePiece f (e i) (e (i+1))

/-- A continuous positive function on (a,b) with positive limits at both ends stays between two
positive numbers. -/
theorem bounds_of_limits {φ : ℝ → ℝ} (hab : a < b) (hc : ContinuousOn φ (Ioo a b))
    (hp : ∀ x ∈ Ioo a b, 0 < φ x) {A B : ℝ} (hA0 : 0 < A) (hB0 : 0 < B)
    (hA : Tendsto φ (𝓝[>] a) (𝓝 A)) (hB : Tendsto φ (𝓝[<] b) (𝓝 B)) :
    ∃ c C : ℝ, 0 < c ∧ ∀ x ∈ Ioo a b, c ≤ φ x ∧ φ x ≤ C := by
  set ψ := extendFrom (Ioo a b) φ with hψ
  have h1 : ContinuousOn ψ (Icc a b) := continuousOn_Icc_extendFrom_Ioo hc hA hB
  have h2 : ∀ x ∈ Ioo a b, ψ x = φ x := fun x hx =>
    extendFrom_extends hc x hx
  have h3 : ∀ x ∈ Icc a b, 0 < ψ x := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | h4
    · rw [hψ, eq_lim_at_left_extendFrom_Ioo hab hA]; exact hA0
    rcases hx.2.eq_or_lt with rfl | h5
    · rw [hψ, eq_lim_at_right_extendFrom_Ioo hab hB]; exact hB0
    · rw [h2 x ⟨h4, h5⟩]; exact hp x ⟨h4, h5⟩
  obtain ⟨y, hy, hy'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) h1
  obtain ⟨z, _, hz'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) h1
  refine ⟨ψ y, ψ z, h3 y hy, fun x hx => ?_⟩
  rw [← h2 x hx]
  exact ⟨hy' (Ioo_subset_Icc_self hx), hz' (Ioo_subset_Icc_self hx)⟩

/-- On a tame piece f' is bounded, has one sign, and is not smaller in the middle of a bin. -/
theorem TamePiece.regular (h : TamePiece f a b) (hab : a < b) :
    ∃ K, 0 < K ∧ (∀ x ∈ Ioo a b, DifferentiableAt ℝ f x ∧ |deriv f x| ≤ K) ∧ Regular f K a b := by
  rcases h with h | ⟨hd, hc, h0, ⟨A, α, hA0, hα, hA⟩, B, β, hB0, hβ, hB⟩
  · have hz : ∀ x ∈ Ioo a b, HasDerivAt f 0 x := fun x hx => by
      refine (hasDerivAt_const x (f a)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using h y (Ioo_subset_Icc_self hy)
    refine ⟨1, one_pos, fun x hx => ⟨(hz x hx).differentiableAt, by rw [(hz x hx).deriv]; simp⟩,
      1, by norm_num, fun x hx => by rw [(hz x hx).deriv]; simp, ?_⟩
    intro p q hp hpq hq y hy x hx
    rw [(hz y ⟨hp.trans_lt hy.1, hy.2.trans_le hq⟩).deriv,
      (hz x ⟨by linarith [hx.1], by linarith [hx.2]⟩).deriv]
    simp
  · -- one sign
    obtain ⟨s, hs, hsp⟩ : ∃ s : ℝ, s^2 = 1 ∧ ∀ x ∈ Ioo a b, s * deriv f x = |deriv f x| := by
      by_cases hpos : ∀ x ∈ Ioo a b, 0 < deriv f x
      · exact ⟨1, by norm_num, fun x hx => by rw [one_mul, abs_of_pos (hpos x hx)]⟩
      · push Not at hpos
        obtain ⟨x, hx, hx'⟩ := hpos
        refine ⟨-1, by norm_num, fun y hy => ?_⟩
        have : deriv f y < 0 := by
          by_contra! hy'
          obtain ⟨z, hz, hz'⟩ := isPreconnected_Ioo.intermediate_value hx hy hc ⟨hx', hy'⟩
          exact h0 z hz hz'
        rw [abs_of_neg this]; ring
    have hw : 0 < b - a := sub_pos.mpr hab
    let w (x : ℝ) : ℝ := (x-a)^(α-1) * (b-x)^(β-1)
    have hwp : ∀ x ∈ Ioo a b, 0 < w x := fun x hx =>
      mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hx.1) _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)
    have c1 : Continuous fun x => (x-a)^(α-1) :=
      (continuous_id.sub continuous_const).rpow_const fun _ => .inr (by linarith)
    have c2 : Continuous fun x => (b-x)^(β-1) :=
      (continuous_const.sub continuous_id).rpow_const fun _ => .inr (by linarith)
    obtain ⟨c, C, hc0, hcC⟩ := bounds_of_limits (φ := fun x => |deriv f x| / w x) hab
      (hc.abs.div (c1.mul c2).continuousOn fun x hx => (hwp x hx).ne')
      (fun x hx => div_pos (abs_pos.mpr (h0 x hx)) (hwp x hx))
      (show 0 < A / (b-a)^(β-1) by positivity) (show 0 < B / (b-a)^(α-1) by positivity)
      (by
        have := hA.div (c2.continuousAt (x := a)).continuousWithinAt.tendsto (by positivity)
        exact this.congr fun x => by simp only [w, Pi.div_apply]; rw [div_div])
      (by
        have := hB.div (c1.continuousAt (x := b)).continuousWithinAt.tendsto (by positivity)
        exact this.congr fun x => by simp only [w, Pi.div_apply]; rw [div_div, mul_comm])
    have hC0 : 0 < C := by
      have := hcC ((a+b)/2) ⟨by linarith, by linarith⟩; linarith [this.1, this.2]
    have hup : ∀ x ∈ Ioo a b, |deriv f x| ≤ C * w x := fun x hx =>
      (div_le_iff₀ (hwp x hx)).mp (hcC x hx).2
    have hlo : ∀ x ∈ Ioo a b, c * w x ≤ |deriv f x| := fun x hx =>
      (le_div_iff₀ (hwp x hx)).mp (hcC x hx).1
    set K₁ := C * ((b-a)^(α-1) * (b-a)^(β-1)) with hK₁
    set K₂ := C/c * (3^(α-1) * 3^(β-1)) with hK₂
    have hK₁0 : 0 < K₁ := by positivity
    have hK₂0 : 0 < K₂ := by positivity
    refine ⟨max K₁ K₂, lt_max_of_lt_left hK₁0, fun x hx => ⟨hd x hx, ?_⟩, s, hs,
      fun x hx => by rw [hsp x hx]; exact abs_nonneg _, ?_⟩
    · refine le_trans ?_ (le_max_left _ _)
      have h1 := sub_pos.mpr hx.1
      have h2 := sub_pos.mpr hx.2
      refine (hup x hx).trans (mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (by positivity)
        (by positivity)) hC0.le)
      · exact Real.rpow_le_rpow h1.le (by linarith [hx.2]) (by linarith)
      · exact Real.rpow_le_rpow h2.le (by linarith [hx.1]) (by linarith)
    · intro p q hp hpq hq y hy x hx
      have hy' : y ∈ Ioo a b := ⟨hp.trans_lt hy.1, hy.2.trans_le hq⟩
      have hx' : x ∈ Ioo a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [hsp y hy', hsp x hx']
      have h1 := sub_pos.mpr hy'.1
      have h2 := sub_pos.mpr hy'.2
      have h3 := sub_pos.mpr hx'.1
      have h4 := sub_pos.mpr hx'.2
      have hw' : w y ≤ 3^(α-1) * 3^(β-1) * w x := by
        have k1 : (y-a)^(α-1) ≤ 3^(α-1) * (x-a)^(α-1) := by
          rw [← Real.mul_rpow (by norm_num) h3.le]
          exact Real.rpow_le_rpow h1.le (by linarith [hx.1, hy.2]) (by linarith)
        have k2 : (b-y)^(β-1) ≤ 3^(β-1) * (b-x)^(β-1) := by
          rw [← Real.mul_rpow (by norm_num) h4.le]
          exact Real.rpow_le_rpow h2.le (by linarith [hx.2, hy.1]) (by linarith)
        refine (mul_le_mul k1 k2 (by positivity) (by positivity)).trans_eq ?_
        simp only [w]; ring
      calc |deriv f y| ≤ C * (3^(α-1) * 3^(β-1) * w x) :=
            (hup y hy').trans (mul_le_mul_of_nonneg_left hw' hC0.le)
        _ = K₂ * (c * w x) := by rw [hK₂]; field_simp
        _ ≤ K₂ * |deriv f x| := mul_le_mul_of_nonneg_left (hlo x hx') hK₂0.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

theorem Regular.mono {K K' : ℝ} (h : Regular f K a b) (hK : K ≤ K') : Regular f K' a b := by
  obtain ⟨s, hs, h0, h1⟩ := h
  refine ⟨s, hs, h0, fun p q hp hpq hq y hy x hx => (h1 p q hp hpq hq y hy x hx).trans
    (mul_le_mul_of_nonneg_right hK (h0 x ⟨?_, ?_⟩))⟩
  · linarith [hx.1]
  · linarith [hx.2]

/-- Bounds on finitely many pieces give one bound. -/
theorem exists_common {P : ℕ → ℝ → Prop} {m : ℕ} (h : ∀ i < m, ∃ K, 0 < K ∧ P i K)
    (hP : ∀ i K K', K ≤ K' → P i K → P i K') : ∃ K, 0 < K ∧ ∀ i < m, P i K := by
  induction m with
  | zero => exact ⟨1, one_pos, by simp⟩
  | succ m ih =>
    obtain ⟨K, hK, h1⟩ := ih fun i hi => h i (hi.trans (Nat.lt_succ_self m))
    obtain ⟨K', _, h2⟩ := h m (Nat.lt_succ_self m)
    refine ⟨max K K', lt_max_of_lt_left hK, fun i hi => ?_⟩
    rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with h3 | rfl
    · exact hP i _ _ (le_max_left _ _) (h1 i h3)
    · exact hP i _ _ (le_max_right _ _) h2

/-- Widths of finitely many pieces are bounded below. -/
theorem exists_width {m : ℕ} {e : ℕ → ℝ} (h : ∀ i < m, e i < e (i+1)) :
    ∃ μ, 0 < μ ∧ μ ≤ 1 ∧ ∀ i < m, μ ≤ e (i+1) - e i := by
  obtain ⟨K, hK, h1⟩ := exists_common (P := fun i K => 1/K ≤ e (i+1) - e i ∧ 0 < K)
    (m := m) (fun i hi => ⟨1/(e (i+1) - e i), one_div_pos.mpr (sub_pos.mpr (h i hi)),
      by rw [one_div_one_div], one_div_pos.mpr (sub_pos.mpr (h i hi))⟩)
    fun i K K' hK h2 => ⟨(one_div_le_one_div_of_le h2.2 hK).trans h2.1, h2.2.trans_le hK⟩
  exact ⟨min (1/K) 1, lt_min (by positivity) one_pos, min_le_right _ _,
    fun i hi => (min_le_left _ _).trans (h1 i hi).1⟩

theorem Tame.lipschitz (h : Tame f) : ∃ (L : ℝ) (m : ℕ) (e : ℕ → ℝ) (μ : ℝ), 0 < L ∧ 0 < μ ∧ μ ≤ 1 ∧
    0 < m ∧ LipDensity f L ∧ Pieces f L μ m e := by
  obtain ⟨m, e, h0, h1, he, hp⟩ := h.pieces
  obtain ⟨L, hL, hr⟩ := exists_common (fun i hi => (hp i hi).regular (he i hi)) fun i K K' hK h2 =>
    ⟨fun x hx => ⟨(h2.1 x hx).1, (h2.1 x hx).2.trans hK⟩, h2.2.mono hK⟩
  obtain ⟨μ, hμ, hμ1, hw⟩ := exists_width he
  have hmono : ∀ i j, i ≤ j → j ≤ m → e i ≤ e j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j _ ih => intro hj; exact (ih (by omega)).trans (he j (by omega)).le
  have key : ∀ i ≤ m, ∀ x y, 0 ≤ x → x ≤ y → y ≤ e i → |f y - f x| ≤ L * (y - x) := by
    intro i
    induction i with
    | zero =>
      intro _ x y hx hxy hy
      obtain rfl : x = y := by rw [h0] at hy; linarith
      simp
    | succ i ih =>
      intro hi x y hx hxy hy
      have hone : ∀ x y, 0 ≤ x → e i ≤ x → x ≤ y → y ≤ e (i+1) → |f y - f x| ≤ L * (y-x) := by
        intro x y hx0 hx hxy hy
        rcases hxy.eq_or_lt with rfl | hlt
        · simp
        have hy1 : y ≤ 1 := hy.trans ((hmono _ m hi le_rfl).trans_eq h1)
        obtain ⟨z, hz, hz'⟩ := exists_deriv_eq_slope f hlt
          (h.cont.mono (Icc_subset_Icc hx0 hy1)) fun z hz =>
          ((hr i (by omega)).1 z ⟨hx.trans_lt hz.1, hz.2.trans_le hy⟩).1.differentiableWithinAt
        have h2 := ((hr i (by omega)).1 z ⟨hx.trans_lt hz.1, hz.2.trans_le hy⟩).2
        rwa [hz', abs_div, abs_of_pos (sub_pos.mpr hlt), div_le_iff₀ (sub_pos.mpr hlt)] at h2
      rcases le_total y (e i) with h2 | h2
      · exact ih (by omega) x y hx hxy h2
      rcases le_total (e i) x with h3 | h3
      · exact hone x y hx h3 hxy hy
      · have h4 := ih (by omega) x (e i) hx h3 le_rfl
        have h5 := hone (e i) y (hx.trans h3) le_rfl h2 hy
        calc |f y - f x| ≤ |f y - f (e i)| + |f (e i) - f x| := abs_sub_le _ _ _
          _ ≤ _ := by linarith
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [h0] at h1; norm_num at h1
    · exact hm
  refine ⟨L, m, e, μ, hL, hμ, hμ1, hm, ⟨h.nonneg, h.mass, fun x hx y hy => ?_⟩,
    ⟨h0, h1, hw, fun i hi => (hr i hi).2⟩⟩
  rcases le_total x y with hxy | hxy
  · rw [abs_sub_comm (f x), abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact key m le_rfl x y hx.1 hxy (hy.2.trans_eq h1.symm)
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact key m le_rfl y x hy.1 hxy (hx.2.trans_eq h1.symm)

/-- Regular pieces depend only on the values of f inside. -/
theorem Regular.congr {g : ℝ → ℝ} {K : ℝ} (h : Regular f K a b) (hfg : ∀ x ∈ Ioo a b, f x = g x) :
    Regular g K a b := by
  have hd : ∀ x ∈ Ioo a b, deriv g x = deriv f x := fun x hx => by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (hfg y hy).symm
  obtain ⟨s, hs, h0, h1⟩ := h
  refine ⟨s, hs, fun x hx => by rw [hd x hx]; exact h0 x hx, fun p q hp hpq hq y hy x hx => ?_⟩
  rw [hd y ⟨hp.trans_lt hy.1, hy.2.trans_le hq⟩, hd x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  exact h1 p q hp hpq hq y hy x hx

theorem Pieces.mono {K μ : ℝ} {m : ℕ} {e : ℕ → ℝ} (h : Pieces f K μ m e) (hμ : 0 < μ) :
    ∀ i < m, 0 ≤ e i ∧ e (i+1) ≤ 1 := by
  have hstep : ∀ i j, i ≤ j → j ≤ m → e i ≤ e j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j _ ih => intro hj; linarith [ih (by omega), h.wide j (by omega)]
  exact fun i hi => ⟨h.first.symm.trans_le (hstep 0 i (Nat.zero_le _) hi.le),
    (hstep (i+1) m hi le_rfl).trans_eq h.last⟩

/-- In every bin one noiseless cut takes a fixed share of the bias of a tame density. -/
theorem Tame.oneCut (h : Tame f) : ∃ κ, 0 < κ ∧ OneCut f κ := by
  obtain ⟨L, m, e, μ, hL, hμ, hμ1, hm, hd, hp⟩ := h.lipschitz
  have hp' : Pieces (ext f) L μ m e := ⟨hp.first, hp.last, hp.wide, fun i hi =>
    (hp.regular i hi).congr fun x hx => (ext_eq ⟨(hp.mono hμ i hi).1.trans hx.1.le,
      hx.2.le.trans (hp.mono hμ i hi).2⟩).symm⟩
  exact ⟨_, by positivity, (hp'.oneCut hd.h1.dens.cont hd.ext_lip hL hμ hμ1 hm).congr
    fun x hx => ext_eq hx⟩

/-- **The rate from one bin.** For every tame density the expected loss of greedy splitting from
the single bin [0,1] is at most C n^(-2/3). The bound K in `MeanBound` holds for all greedy rules
at the same time, so ties may be broken in any way, also with the help of the sample. -/
theorem greedy_rate (h : Tame f) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → MeanBound f n (C * (n:ℝ)^(-(2/3):ℝ)) := by
  obtain ⟨L, _, _, _, _, _, _, _, hd, _⟩ := h.lipschitz
  obtain ⟨κ, hκ, hO⟩ := h.oneCut
  exact hd.rate hκ hO

end GreedyStuck
