module

public import TameBins.SparseDetMoves
public import TameBins.SparseDetGreedy
import Mathlib.Tactic

/-!
# The sparse law, deterministic part: both rules in a window

`Ctx` has the hypothesis (H) of `oracle/notes/sparse-lean.md` and the constants. Lemma D4: in a
window with not too many points a near fit ends its bins neither late (`Ctx.end_late`) nor early
(`Ctx.end_early`).
-/

open Set
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Det
open OracleCount (Bins LineFit IsKnot insideBins)

/-- A near fit `P` of the sample `X` on the scale `V`, with the constants of the note. -/
structure Ctx {n : ℕ} (V : ℝ → ℝ) (D : Set ℝ) (X : Fin n → ℝ) (P : Bins) (Ξ : Set ℝ)
    (δ z r₀ Y ε : ℝ) (B M T K : ℕ) (μ₀ ν μ q : ℝ) : Prop where
  chart : Chart V D n δ z r₀ Y
  near : Near V D X q P
  inj : Function.Injective X
  marks : Ξ = V '' (range X ∩ {x | 0 < V x ∧ V x < Y})
  cross : ∀ l r, (l, r) ∈ P → l < r₀ → V r < ε * Y
  eps : 0 < ε
  start : 0 < ε * Y
  half : δ ≤ 1 / 2
  tol : ∀ x, r₀ < x → V x ≤ (1 - ε) * Y → q * (x - z) < μ / 2 ∧ q * (x - z) < ν
  late : ∀ u, ν ≤ u → (K + 4 * T + 2 * u) ^ 2 * decay δ u ^ 2 +
    2 * decay δ u * (3 * u + (K + 4 * T) + 1) ≤ μ / 2
  early : ∀ u, ν ≤ u → (K + 4 * T + 2 * u) ^ 2 * decay δ u + 2 * u ^ 2 * decay δ u ≤ ν
  late' : (n * decay δ (ε * Y)) ^ 2 + 2 * decay δ (ε * Y) * (2 * n + 1) ≤ μ / 2
  early' : 3 * n ^ 2 * decay δ (ε * Y) ≤ ν
  double : 2 ≤ Real.exp (ε * Y / δ)
  guard : 3 ≤ B
  block : 4 * ((B + 3) * M) ≤ T
  apart : 0 < μ₀ ∧ μ₀ ≤ 1 / 4
  nu : ν * (2 * (K + 4 * T) + 6) = μ₀
  mu : μ * (T + 1) = ν

variable {n : ℕ} {V : ℝ → ℝ} {D : Set ℝ} {X : Fin n → ℝ} {P : Bins} {Ξ I : Set ℝ}
  {δ z r₀ Y ε : ℝ} {B M T K : ℕ} {μ₀ ν μ q : ℝ} {a b w l r ξ : ℝ}

namespace Ctx

variable (h : Ctx V D X P Ξ δ z r₀ Y ε B M T K μ₀ ν μ q)
include h

theorem Y_pos : 0 < Y := (mul_pos_iff_of_pos_left h.eps).1 h.start

theorem nu_pos : 0 < ν := by
  by_contra h1
  have h2 := h.nu
  have h3 := h.apart.1
  have : (0 : ℝ) ≤ 2 * (K + 4 * T) + 6 := by positivity
  nlinarith

theorem mu_pos : 0 < μ := by
  by_contra h1
  have h2 := h.mu
  have h3 := h.nu_pos
  have : (0 : ℝ) ≤ T + 1 := by positivity
  nlinarith

/-- The sizes of the small constants. -/
theorem small : 6 * ν ≤ μ₀ ∧ μ ≤ ν ∧ μ ≤ 1 / 4 ∧ ν ≤ 1 / 24 := by
  have h1 := h.nu_pos
  have h2 := h.mu_pos
  have h3 := h.nu
  have h4 := h.mu
  have h5 : 0 ≤ ν * (2 * (K + 4 * T)) := by positivity
  have h6 : 0 ≤ μ * T := by positivity
  have h7 := h.apart.2
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem finite : Ξ.Finite := by
  rw [h.marks]; exact ((finite_range X).subset inter_subset_left).image _

theorem mem_iff : ξ ∈ Ξ ↔ ∃ i, V (X i) = ξ ∧ 0 < ξ ∧ ξ < Y := by
  rw [h.marks]
  constructor
  · rintro ⟨_, ⟨⟨i, rfl⟩, h1, h2⟩, rfl⟩; exact ⟨i, rfl, h1, h2⟩
  · rintro ⟨i, rfl, h1, h2⟩; exact ⟨_, ⟨⟨i, rfl⟩, h1, h2⟩, rfl⟩

theorem mem {i : Fin n} (h1 : 0 < V (X i)) (h2 : V (X i) < Y) : V (X i) ∈ Ξ :=
  h.mem_iff.2 ⟨i, rfl, h1, h2⟩

/-! ### Counts of observations and of points -/

open scoped Classical in
theorem num_eq (hI : I ⊆ Ioo 0 Y) :
    num Ξ I = (Finset.univ.filter fun i => V (X i) ∈ I).card := by
  have h1 : Ξ ∩ I = (fun i => V (X i)) ''
      (Finset.univ.filter fun i => V (X i) ∈ I : Finset (Fin n)) := by
    ext ξ
    simp only [mem_inter_iff, h.mem_iff, mem_image, Finset.coe_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl, -⟩, h2⟩; exact ⟨i, h2, rfl⟩
    · rintro ⟨i, h2, rfl⟩; exact ⟨⟨i, rfl, hI h2⟩, h2⟩
  rw [num, h1, InjOn.ncard_image, ncard_coe_finset]
  intro i hi j _ hij
  have h2 := hI (Finset.mem_filter.1 hi).2
  exact h.inj (h.chart.inj h2.1 h2.2 hij)

theorem obs_num (hI : I ⊆ Ioo 0 Y) (h1 : ∀ i, X i ∈ Ico a b ↔ V (X i) ∈ I) :
    obs X a b = num Ξ I := by
  classical
  rw [h.num_eq hI, obs]
  exact congrArg Finset.card (Finset.filter_congr fun i _ => h1 i)

theorem obs_le_num (hI : I ⊆ Ioo 0 Y) (h1 : ∀ i, X i ∈ Ico a b → V (X i) ∈ I) :
    obs X a b ≤ num Ξ I := by
  classical
  rw [h.num_eq hI, obs]
  exact Finset.card_le_card fun i hi =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 i (Finset.mem_filter.1 hi).2⟩

theorem num_le_obs (hI : I ⊆ Ioo 0 Y) (h1 : ∀ i, V (X i) ∈ I → X i ∈ Ico a b) :
    num Ξ I ≤ obs X a b := by
  classical
  rw [h.num_eq hI, obs]
  exact Finset.card_le_card fun i hi =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 i (Finset.mem_filter.1 hi).2⟩

/-- One observation may be exactly at `r₀`. -/
theorem obs_le_succ (hI : I ⊆ Ioo 0 Y) (h1 : ∀ i, X i ∈ Ico a b → X i = r₀ ∨ V (X i) ∈ I) :
    obs X a b ≤ num Ξ I + 1 := by
  classical
  rw [h.num_eq hI, obs]
  have h2 : (Finset.univ.filter fun i => X i ∈ Ico a b) ⊆
      (Finset.univ.filter fun i => V (X i) ∈ I) ∪ (Finset.univ.filter fun i => X i = r₀) := by
    intro i hi
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (h1 i hi).symm
  have h3 : (Finset.univ.filter fun i => X i = r₀).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj => h.inj
      ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact (Finset.card_le_card h2).trans ((Finset.card_union_le _ _).trans (by omega))

/-- Observations in `[a, b)` have places in `[V a, V b)`. -/
theorem place_Ico {i : Fin n} (hb : 0 < V b) (hbY : V b < Y) (hi : X i ∈ Ico a b) :
    V (X i) ∈ Ico (V a) (V b) := ⟨h.chart.mono hi.1, h.chart.lt hb hbY hi.2⟩

/-- The bound (G3) for a window. -/
theorem obs_window (hf : ∀ u : ℝ, 0 ≤ u → (num Ξ (Icc b (b + u)) : ℝ) ≤ K + 2 * u) (hb : 0 < b)
    (ha : b ≤ V a) (hrY : V r < Y) {u : ℝ} (hu : 0 ≤ u) (hr : V r ≤ b + 2 * T + u) :
    (obs X a r : ℝ) ≤ K + 4 * T + 2 * u := by
  have h1 : obs X a r ≤ num Ξ (Ico b (V r)) := by
    refine h.obs_le_num (fun x hx => ⟨hb.trans_le hx.1, hx.2.trans hrY⟩) fun i hi => ?_
    have h0 : 0 < V r := (hb.trans_le ha).trans_le (h.chart.mono (hi.1.trans hi.2.le))
    have h2 := h.place_Ico h0 hrY hi
    exact ⟨ha.trans h2.1, h2.2⟩
  have h3 : num Ξ (Ico b (V r)) ≤ num Ξ (Icc b (b + (2 * T + u))) :=
    num_mono h.finite fun x _ hx => ⟨hx.1, by linarith [hx.2]⟩
  have h4 := hf (2 * T + u) (by positivity)
  have h5 : (obs X a r : ℝ) ≤ num Ξ (Icc b (b + (2 * T + u))) := by exact_mod_cast h1.trans h3
  linarith

/-! ### Lemma D4 -/

/-- **Lemma D4(1).** If a bin from the knot `a` could end at `w`, then it ends before
`V w + ν`. -/
theorem end_late (hf : ∀ u : ℝ, 0 ≤ u → (num Ξ (Icc b (b + u)) : ℝ) ≤ K + 2 * u)
    (hb : ε * Y ≤ b) (hbT : b + 2 * T ≤ (1 - ε) * Y) (ha : IsKnot P a) (haD : a ∈ D)
    (hra : r₀ ≤ a) (haw : a < w) (hw : b ≤ V w) (hwT : V w ≤ b + 2 * T)
    (hF : First X P a l r) (hc : 1 ≤ obs X a w)
    (hcA : (obs X a w : ℝ) ≤ 2 * (V w - V a) - μ * (1 + (V w - V a))) : V r < V w + ν := by
  by_contra! hr
  have hν := h.nu_pos
  have hY := h.start
  have hrw : r₀ < w := hra.trans_lt haw
  have hwY : V w < Y := by linarith
  have hwr : w < r := h.chart.lt_of_lt (by linarith)
  have hV := h.chart.mono
  have hcn : (0 : ℝ) ≤ obs X w r := Nat.cast_nonneg _
  have key : ∃ ρ, 0 ≤ ρ ∧ w - z ≤ ρ * (r - w) ∧
      (obs X w r : ℝ) ^ 2 * ρ ^ 2 + 2 * ρ * ((V r - V w) + obs X w r + 1) ≤ μ / 2 := by
    rcases lt_or_ge (V r) Y with h1 | h1
    · obtain ⟨-, -, h2, h3⟩ := h.chart.ratio (y := r) (u := V r - V w) hrw hwY (by linarith)
        (by rw [min_eq_left h1.le])
      refine ⟨_, h2.le, h3, le_trans ?_ (h.late (V r - V w) (by linarith))⟩
      have h4 := h.obs_window hf (by linarith) hw h1 (u := V r - V w) (by linarith) (by linarith)
      have h5 := pow_le_pow_left₀ hcn h4 2
      have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (decay δ (V r - V w)))
      have h7 : 2 * decay δ (V r - V w) * ((V r - V w) + obs X w r + 1) ≤
          2 * decay δ (V r - V w) * (3 * (V r - V w) + (K + 4 * T) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · obtain ⟨-, -, h2, h3⟩ := h.chart.ratio (y := r) (u := ε * Y) hrw hwY hY
        (by rw [min_eq_right h1]; linarith)
      refine ⟨_, h2.le, h3, le_trans ?_ h.late'⟩
      have h4 : (obs X w r : ℝ) ≤ n := by exact_mod_cast obs_le X w r
      have h5 := pow_le_pow_left₀ hcn h4 2
      have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (decay δ (ε * Y)))
      have h7 : 2 * decay δ (ε * Y) * ((V r - V w) + obs X w r + 1) ≤
          2 * decay δ (ε * Y) * (2 * n + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [h.chart.total w r]) (by positivity)
      rw [mul_pow]; linarith
  obtain ⟨ρ, h1, h2, h3⟩ := key
  have h4 := Det.not_late hV h.near haD ha (h.chart.left.trans hra) haw hF hwr hc hcA h.mu_pos h1
    h2 h3
  linarith [(h.tol w hrw (by linarith)).1]

/-- **Lemma D4(2).** An occupied bin has less than twice its mass plus `2 ν` observations, if
there is a point in the window that is not too close to its right end. -/
theorem end_early (hf : ∀ u : ℝ, 0 ≤ u → (num Ξ (Icc b (b + u)) : ℝ) ≤ K + 2 * u)
    (hb : ε * Y ≤ b) (hbT : b + 2 * T ≤ (1 - ε) * Y) (hlr : (l, r) ∈ P) (hl : b ≤ V l)
    (hc : 1 ≤ obs X l r) (hξ : ξ ∈ Ξ) (hrξ : V r + ν ≤ ξ) (hξT : ξ ≤ b + 2 * T) :
    (obs X l r : ℝ) < 2 * (V r - V l) + 2 * ν := by
  classical
  by_contra! hge
  have hν := h.nu_pos
  have hY := h.start
  have hV := h.chart.mono
  have hr₀l : r₀ < l := h.chart.lt_place (by linarith)
  have hlr' : l < r := h.near.fit.proper _ hlr
  have hVr : V l ≤ V r := hV hlr'.le
  have hr₀r : r₀ < r := hr₀l.trans hlr'
  have hkr := (h.near.fit.isKnot hlr).2
  obtain ⟨i, rfl, -, -⟩ := h.mem_iff.1 hξ
  obtain ⟨e₀, he₀, hi⟩ := h.near.fit.covers i
  have hri : r < X i := h.chart.lt_of_lt (by linarith)
  -- the first bin after `r` that ends at least `ν` later
  obtain ⟨⟨g, e⟩, hge', hmin⟩ := Finset.exists_min_image
    (P.filter fun d => r ≤ d.1 ∧ V r + ν ≤ V d.2) Prod.fst ⟨e₀, Finset.mem_filter.2 ⟨he₀,
      not_lt.1 fun h1 => (hi.2.trans_le (hkr e₀ he₀ h1)).not_gt hri,
      hrξ.trans (hV hi.2.le)⟩⟩
  obtain ⟨hgeP, hrg, hVe⟩ := Finset.mem_filter.1 hge'
  have hgi : g ≤ X i := (hmin e₀ (Finset.mem_filter.2 ⟨he₀,
      not_lt.1 fun h1 => (hi.2.trans_le (hkr e₀ he₀ h1)).not_gt hri,
      hrξ.trans (hV hi.2.le)⟩)).trans hi.1
  dsimp only at hrg hVe
  have hgξ : V g ≤ b + 2 * T := (hV hgi).trans hξT
  have hr₀g : r₀ < g := hr₀r.trans_le hrg
  have hge'' : g < e := h.near.fit.proper _ hgeP
  have hre : r < e := hrg.trans_lt hge''
  have hother : ∀ d ∈ P, r ≤ d.1 → d.2 ≤ g → 1 ≤ obs X d.1 d.2 → 2 * (V d.2 - V d.1) ≤ 1 := by
    intro d hd h1 h2 _
    have h3 := h.near.fit.proper d hd
    have h4 : V d.2 < V r + ν := by
      by_contra! h5
      exact ((hmin d (Finset.mem_filter.2 ⟨hd, h1, h5⟩)).trans_lt h3).not_ge h2
    linarith [hV h1, h.small.2.2.2]
  have hcn : (0 : ℝ) ≤ obs X l e := Nat.cast_nonneg _
  have hδ := h.chart.pos
  have hrT : V r ≤ (1 - ε) * Y := by linarith
  have hzg : 0 ≤ g - z := by linarith [h.chart.left]
  have hrg' : r₀ < r ∧ V r < Y := ⟨hr₀r, by linarith⟩
  have key : (2 * (V e - V g) ≤ 1 ∨ 2 * (g - z) ≤ e - z) ∧ ∃ ρ, 0 ≤ ρ ∧ r - z ≤ ρ * (e - r) ∧
      (obs X l e : ℝ) ^ 2 * ρ + 2 * (V e - V r) ^ 2 * ρ ≤ ν := by
    rcases lt_or_ge (V e) Y with h1 | h1
    · refine ⟨?_, ?_⟩
      · rcases le_or_gt (2 * (V e - V g)) 1 with h2 | h2
        · exact .inl h2
        · right
          have h3 := h.chart.grow g e hr₀g (by linarith) hge''.le
          rw [min_eq_left h1.le] at h3
          have h4 : 1 ≤ (V e - V g) / δ := by rw [le_div_iff₀ hδ]; linarith [h.half]
          have h5 := Real.add_one_le_exp ((V e - V g) / δ)
          nlinarith
      · obtain ⟨-, -, h2, h3⟩ := h.chart.ratio (y := e) (u := V e - V r) hrg'.1 hrg'.2
          (by linarith) (by rw [min_eq_left h1.le])
        refine ⟨_, h2.le, h3, le_trans ?_ (h.early (V e - V r) (by linarith))⟩
        have h4 := h.obs_window hf (by linarith) hl h1 (u := V e - V r) (by linarith) (by linarith)
        have h5 := pow_le_pow_left₀ hcn h4 2
        linarith [mul_le_mul_of_nonneg_right h5 h2.le]
    · refine ⟨.inr ?_, ?_⟩
      · have h3 := h.chart.grow g e hr₀g (by linarith) hge''.le
        rw [min_eq_right h1] at h3
        have h4 : Real.exp (ε * Y / δ) ≤ Real.exp ((Y - V g) / δ) :=
          Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hδ.le)
        nlinarith [h.double]
      · obtain ⟨-, -, h2, h3⟩ := h.chart.ratio (y := e) (u := ε * Y) hrg'.1 hrg'.2 hY
          (by rw [min_eq_right h1]; linarith)
        refine ⟨_, h2.le, h3, le_trans ?_ h.early'⟩
        have h4 : (obs X l e : ℝ) ≤ n := by exact_mod_cast obs_le X l e
        have h5 := pow_le_pow_left₀ hcn h4 2
        have h6 := pow_le_pow_left₀ (sub_nonneg.2 (hV hre.le)) (h.chart.total r e) 2
        linarith [mul_le_mul_of_nonneg_right h5 h2.le, mul_le_mul_of_nonneg_right h6 h2.le]
  obtain ⟨h1, ρ, h2, h3, h4⟩ := key
  have h5 := Det.not_early hV h.near (by linarith [h.chart.left]) hlr hgeP hrg hc hge hν hother h1
    h2 h3 h4
  linarith [(h.tol r hr₀r hrT).2]

end Ctx

end TameBins.Sparse.Det
