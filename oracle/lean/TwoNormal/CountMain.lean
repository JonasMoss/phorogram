module

public import TwoNormal.CountGood
public import TwoNormal.JoinFlat
public import TwoNormal.BumpFlat
import Mathlib.Tactic

/-!
# The number of bins along a line

`lineCount`: if the knots in one half of a flat interval follow the chord of the data in this half,
or the chord in the whole interval, the number of bins there is the number of crossings of this
chord. The density is constant in each half, so `Count.good` applies there. The long chord misses
the data in the middle by the count errors of three intervals, which are of order `√n` by Chebyshev.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal
namespace Count
open TameBins CantorBins
open TameBins.FlatPiece
open FreeCuts (Knot below upto)
open Gap (IsCore)
open OracleCount.CLT (aff)
open Bump

variable {h : ℝ → ℝ} {n K : ℕ} {J : Fin K → Set ℝ} {X : Fin n → ℝ} {k : Fin K}
  {a b l r q w x y E p t : ℝ}

/-- Off the bump the density is constant in the flat interval. -/
theorem half_flat (R : Ready h J n) (hh : Level h) (hJ : Flats h J) (hlr : l < r)
    (hl : sInf (J k) ≤ l) (hr : r ≤ sSup (J k))
    (ho : r ≤ mid (J k) ∨ mid (J k) + 1 / (h (mid (J k)) / θ n) ≤ l) :
    IsFlat (bumped h J n) (Ioo l r) ∧
      (law (bumped h J n)).real (Ico l r) = h (mid (J k)) * (r - l) := by
  have hc := height hh hJ k
  have e : ∀ x ∈ Ioo l r, bumped h J n x = h (mid (J k)) := by
    intro x hx
    rw [R.on_flat hh hJ k ⟨hl.trans hx.1.le, hx.2.le.trans hr⟩,
      at_zero (R.rate_pos hh hJ k) fun h1 => ?_, zero_div, add_zero, mul_one]
    rcases ho with h2 | h2
    · linarith [h1.1, hx.2]
    · linarith [h1.2, hx.1]
  refine ⟨⟨isOpen_Ioo, nonempty_Ioo.2 hlr, ordConnected_Ioo, _, by linarith, ?_⟩, ?_⟩
  · rw [show {x ∈ Ioo l r | bumped h J n x ≠ h (mid (J k))} = ∅ from
      eq_empty_of_forall_notMem fun x hx => hx.2 (e x hx.1)]
    exact finite_empty
  · rw [real_int (R.twin hh hJ).density measurableSet_Ico, integral_Ico_eq_integral_Ioo,
      setIntegral_congr_fun (g := fun _ => h (mid (J k))) measurableSet_Ioo e]
    simp [hlr.le, mul_comm]

/-- A chord of the scaled data is a chord of the data. -/
theorem lam_part (hab : a < b) (X : Fin n → ℝ) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 1) (t : ℝ) :
    lam (smp a b X) x y t + below X a = lam X (aff a b x) (aff a b y) (aff a b t) := by
  have h1 : (below (smp a b X) x : ℝ) + below X a = below X (aff a b x) := by
    exact_mod_cast below_part hab X ⟨hx, hxy.le.trans hy⟩
  have h2 : (below (smp a b X) y : ℝ) + below X a = below X (aff a b y) := by
    exact_mod_cast below_part hab X ⟨hx.trans hxy.le, hy⟩
  have g1 := (sub_pos.2 hab).ne'
  have g2 := (sub_pos.2 hxy).ne'
  have g3 : aff a b y - aff a b x = (b - a) * (y - x) := by unfold aff; ring
  rw [lam, lam, ← h1, ← h2, g3]
  unfold aff
  field_simp
  ring

theorem lam_line (X : Fin n → ℝ) (a b : ℝ) : ∃ u g, lam X a b = line u g :=
  ⟨below X a - ((below X b : ℝ) - below X a) / (b - a) * a,
    ((below X b : ℝ) - below X a) / (b - a), by funext x; unfold lam line; ring⟩

/-- The long chord at the inner end of the left half. -/
theorem chord_left (hab : a < b) (hq : 0 < q) (hq1 : q ≤ 1)
    (h1 : |(num a b X : ℝ) - n * p| ≤ E) (h2 : |(num a (aff a b q) X : ℝ) - n * (p * q)| ≤ E) :
    |lam X a b (aff a b q) - below X (aff a b q)| ≤ 2 * E := by
  have h3 : a < aff a b q := by unfold aff; nlinarith
  have h4 : (num a (aff a b q) X : ℝ) + below X a = below X (aff a b q) := by
    exact_mod_cast num_eq h3 X
  have h5 : lam X a b (aff a b q) = num a b X * q + below X a := lam_aff hab X q
  have h6 : |((num a b X : ℝ) - n * p) * q| ≤ E := by
    rw [abs_mul, abs_of_pos hq]
    exact (mul_le_of_le_one_right (abs_nonneg _) hq1).trans h1
  rw [h5, ← h4]
  rw [abs_le] at *
  constructor <;> linarith [h6.1, h6.2, h2.1, h2.2]

/-- The long chord at the inner end of the right half. -/
theorem chord_right (hab : a < b) (hq : 0 ≤ q) (hq1 : q < 1)
    (h1 : |(num a b X : ℝ) - n * p| ≤ E)
    (h2 : |(num (aff a b q) b X : ℝ) - n * (p * (1 - q))| ≤ E) :
    |lam X a b (aff a b q) - below X (aff a b q)| ≤ 2 * E := by
  have h3 : aff a b q < b := by unfold aff; nlinarith
  have h4 : (num (aff a b q) b X : ℝ) + below X (aff a b q) = below X b := by
    exact_mod_cast num_eq h3 X
  have h7 : (num a b X : ℝ) + below X a = below X b := by exact_mod_cast num_eq hab X
  have h5 : lam X a b (aff a b q) = num a b X * q + below X a := lam_aff hab X q
  have h6 : |((num a b X : ℝ) - n * p) * (1 - q)| ≤ E := by
    have h8 : 0 < 1 - q := by linarith
    have h9 : 1 - q ≤ 1 := by linarith
    rw [abs_mul, abs_of_pos h8]
    exact (mul_le_of_le_one_right (abs_nonneg _) h9).trans h1
  rw [h5]
  rw [abs_le] at *
  constructor <;> linarith [h6.1, h6.2, h2.1, h2.2]

/-- A bad event for each interval gives one for all, for statements on cores. -/
theorem usually_core {η : ℝ} (hη : 0 ≤ η)
    {P : ∀ n : ℕ, (Fin n → ℝ) → List Knot → Set ℝ → ℝ → Prop}
    (h1 : ∀ k, ∀ᶠ n : ℕ in atTop, ∃ S : Set (Fin n → ℝ), MeasurableSet S ∧
      (samples (bumped h J n) n).real S ≤ η / (K + 1) ∧
      ∀ X ∉ S, ∀ s, IsCore (Icc 0 1) X s → P n X s (J k) ((law h).real (J k))) :
    Usually h J η P :=
  (usually_of_each (P := fun n X s S p => IsCore (Icc 0 1) X s → P n X s S p) hη h1).mono le_rfl
    (.of_forall fun _ _ _ hs _ h2 => h2 hs.1)

/-- The zone contains the bump, and the halves are not small. -/
theorem zones (hh : Level h) (hJ : Flats h J) (k : Fin K) : ∀ᶠ n : ℕ in atTop,
    0 < reach n ((law h).real (J k)) ∧ reach n ((law h).real (J k)) < 1 / 4 ∧
      mid (J k) + 1 / (h (mid (J k)) / θ n) ≤ zoneR (J k) n ((law h).real (J k)) := by
  obtain ⟨hp, -, hlt, -⟩ := flat_facts hh hJ k
  have h1 : Tendsto (fun n : ℕ => reach n ((law h).real (J k))) atTop (𝓝 0) := by
    have h2 := (tendsto_θ.rpow_const (p := 1 / 4) (.inr (by norm_num))).div_const
      ((law h).real (J k))
    simpa [reach, Real.zero_rpow] using h2
  filter_upwards [h1.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num),
    eventually_gt_atTop 1, tendsto_θ.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)]
    with n h3 h4 h5
  have h0 := θ_pos h4
  refine ⟨by unfold reach; positivity, h3, ?_⟩
  have hc : 0 < h (mid (J k)) := by linarith [height hh hJ k]
  have g := sub_pos.2 hlt
  have h6 : θ n ≤ θ n ^ (1 / 4 : ℝ) := by
    calc θ n = θ n ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h0 h5.le (by norm_num)
  have h7 : (sSup (J k) - sInf (J k)) * reach n ((law h).real (J k)) =
      θ n ^ (1 / 4 : ℝ) / h (mid (J k)) := by
    rw [reach, mass hh hJ k]; field_simp
  have h8 : 1 / (h (mid (J k)) / θ n) ≤ θ n ^ (1 / 4 : ℝ) / h (mid (J k)) := by
    rw [one_div_div]; gcongr
  have h9 : zoneR (J k) n ((law h).real (J k)) = mid (J k) +
      (sSup (J k) - sInf (J k)) * reach n ((law h).real (J k)) := by unfold zoneR mid; ring
  rw [h9, h7]; linarith

end Count
open TwoNormal.Count TameBins CantorBins TameBins.FlatPiece
open FreeCuts (below)
open OracleCount.CLT (aff)
open Bump (ready mass)

/-- **The bins along a line.** -/
theorem lineCount : LineCount := by
  intro h K J hh hJ η hη
  set ζ := η / (K + 1) / 5 with hζ
  have z0 : 0 < ζ := by positivity
  have z1 : ζ ≤ η := by
    rw [hζ, div_div, div_le_iff₀ (by positivity)]
    nlinarith [show (0 : ℝ) ≤ K from K.cast_nonneg]
  have z5 : ζ + (ζ + (ζ + (ζ + ζ))) = η / (K + 1) := by rw [hζ]; ring
  set B := √(1 / ζ)
  have hB : 0 < B := by positivity
  have hB2 : 1 / B ^ 2 = ζ := by rw [Real.sq_sqrt (by positivity)]; simp
  obtain ⟨p₀, hp₀, hp⟩ := exists_below (fun k => (law h).real (J k) / 4)
    fun k => by have := (flat_facts hh hJ k).1; positivity
  obtain ⟨γ, hγ, hG⟩ := good (A := 2 * B) (by positivity) z0 hp₀
  refine ⟨γ, hγ, usually_core hη.le fun k => ?_⟩
  filter_upwards [hG, ready hh hJ, zones hh hJ k, eventually_gt_atTop 0]
    with n hG R ⟨w0, w1, hz⟩ hn
  obtain ⟨-, -, hab, -⟩ := flat_facts hh hJ k
  have hd := (R.twin hh hJ).density
  have hm := mass hh hJ k
  have hpk := hp k
  set p := (law h).real (J k)
  set c := h (mid (J k))
  set w := reach n p
  have e0 := aff_zero (sInf (J k)) (sSup (J k))
  have e1 := aff_one (sInf (J k)) (sSup (J k))
  have eL : zoneL (J k) n p = aff (sInf (J k)) (sSup (J k)) (1 / 2 - w) := rfl
  have eR : zoneR (J k) n p = aff (sInf (J k)) (sSup (J k)) (1 / 2 + w) := rfl
  have hmid : mid (J k) = aff (sInf (J k)) (sSup (J k)) (1 / 2) := by unfold mid aff; ring
  rw [eR] at hz
  simp only [eL, eR]
  unfold part
  set a := sInf (J k)
  set b := sSup (J k)
  have mono {x y : ℝ} (h : x < y) : aff a b x < aff a b y := by
    unfold aff; nlinarith [sub_pos.2 hab]
  have hp0 : 0 < p := by linarith
  have hc : 0 < c := by linarith [Bump.height hh hJ k]
  have hL : a < aff a b (1 / 2 - w) := e0.symm.trans_lt (mono (by linarith))
  have hR : aff a b (1 / 2 + w) < b := (mono (by linarith)).trans_eq e1
  have hL' : aff a b (1 / 2 - w) ≤ aff a b (1 / 2) := (mono (by linarith)).le
  have hR' : a ≤ aff a b (1 / 2 + w) := (hL.trans (mono (by linarith))).le
  obtain ⟨fL, mL⟩ := half_flat (k := k) R hh hJ hL le_rfl (hL'.trans
    ((mono (by norm_num)).trans_eq e1).le) (.inl (hL'.trans_eq hmid.symm))
  obtain ⟨fR, mR⟩ := half_flat (k := k) R hh hJ hR hR' le_rfl (.inr hz)
  have mL : (law (bumped h J n)).real (Ico a (aff a b (1 / 2 - w))) = p * (1 / 2 - w) := by
    rw [mL, hm]; unfold aff; ring
  have mR : (law (bumped h J n)).real (Ico (aff a b (1 / 2 + w)) b) = p * (1 - (1 / 2 + w)) := by
    rw [mR, hm]; unfold aff; ring
  have mM : (law (bumped h J n)).real (Ico a b) = p :=
    (real_ico (flat_facts hh hJ k).2.2.2).trans ((R.twin hh hJ).mass k)
  obtain ⟨S₁, a1, a2, a3⟩ := hG _ _ _ hd hL fL (by rw [mL]; nlinarith)
  obtain ⟨S₂, b1, b2, b3⟩ := hG _ _ _ hd hR fR (by rw [mR]; nlinarith)
  -- the count errors
  have far (l r m : ℝ) (hm : (law (bumped h J n)).real (Ico l r) = m) :
      ∃ S : Set (Fin n → ℝ), MeasurableSet S ∧ (samples (bumped h J n) n).real S ≤ ζ ∧
        ∀ X ∉ S, |(num l r X : ℝ) - n * m| ≤ B * √n := by
    refine ⟨toMeasurable (samples (bumped h J n) n)
      {X | B * √n ≤ |(num l r X : ℝ) - n * m|}, measurableSet_toMeasurable _ _, ?_,
      fun X hX => ?_⟩
    · rw [measureReal_def, measure_toMeasurable, ← hB2, ← hm]
      exact num_far hd l r hn hB
    · by_contra h1
      exact hX (subset_toMeasurable _ _ (not_le.1 h1).le)
  obtain ⟨S₃, c1, c2, c3⟩ := far _ _ _ mL
  obtain ⟨S₄, d1, d2, d3⟩ := far _ _ _ mR
  obtain ⟨S₅, f1, f2, f3⟩ := far _ _ _ mM
  refine ⟨S₁ ∪ (S₂ ∪ (S₃ ∪ (S₄ ∪ S₅))), a1.union (b1.union (c1.union (d1.union f1))), ?_, ?_⟩
  · rw [← z5]
    refine (measureReal_union_le _ _).trans (add_le_add a2 ?_)
    refine (measureReal_union_le _ _).trans (add_le_add b2 ?_)
    refine (measureReal_union_le _ _).trans (add_le_add c2 ?_)
    exact (measureReal_union_le _ _).trans (add_le_add d2 f2)
  intro X hX s hs C hC
  simp only [mem_union, not_or] at hX
  obtain ⟨x1, x2, x3, x4, x5⟩ := hX
  have G1 := (a3 X x1).2 _ s hs
  obtain ⟨hb, G2⟩ := b3 X x2
  have G2 := G2 _ s hs
  have t1 := chord_left hab (by linarith) (by linarith) (f3 X x5) (c3 X x3)
  have t2 := chord_right hab (by linarith) (by linarith) (f3 X x5) (d3 X x4)
  have hs0 : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg _
  have r0 : 0 ≤ 2 * B * √n := by positivity
  rw [← mul_assoc] at t1 t2
  have fin {m m' : ℝ} (h1 : |m - m'| ≤ ζ * √n + C) : |m - m'| ≤ η * √n + C :=
    h1.trans (by gcongr)
  have z (l r : ℝ) : |lam X l r l - below X l| ≤ 2 * B * √n := by
    rw [lam_left, sub_self, abs_zero]; exact r0
  have z' {l r : ℝ} (h : l < r) : |lam X l r r - below X r| ≤ 2 * B * √n := by
    rw [lam_right X h, sub_self, abs_zero]; exact r0
  have U (x y x' y' : ℝ) (h1 : 0 ≤ x) (h2 : x < y) (h3 : y ≤ 1) (h4 : 0 ≤ x') (h5 : y' ≤ 1) :
      ups (lam (smp a b X) x y) (smp a b X) (Ioc x' y') =
        ups (lam X (aff a b x) (aff a b y)) X (Ioc (aff a b x') (aff a b y')) :=
    ups_part hab hb h4 h5 (lam_part hab X h1 h2 h3)
  refine ⟨fun hF => fin ?_, fun hF => fin ?_, fun hF => fin ?_, fun hF => fin ?_⟩
  · rw [U _ _ _ _ le_rfl (by linarith) (by linarith) le_rfl (by linarith), e0]
    have g1 := z a (aff a b (1 / 2 - w))
    have g2 := z' hL
    obtain ⟨u, g, e⟩ := lam_line X a (aff a b (1 / 2 - w))
    rw [e] at hF g1 g2 ⊢
    exact G1 u g C g1 g2 hF hC
  · rw [U _ _ _ _ le_rfl (by linarith) le_rfl le_rfl (by linarith), e0, e1]
    have g1 := z a b
    obtain ⟨u, g, e⟩ := lam_line X a b
    rw [e] at hF g1 t1 ⊢
    exact G1 u g C g1 t1 hF hC
  · rw [U _ _ _ _ (by linarith) (by linarith) le_rfl (by linarith) le_rfl, e1]
    have g1 := z (aff a b (1 / 2 + w)) b
    have g2 := z' hR
    obtain ⟨u, g, e⟩ := lam_line X (aff a b (1 / 2 + w)) b
    rw [e] at hF g1 g2 ⊢
    exact G2 u g C g1 g2 hF hC
  · rw [U _ _ _ _ le_rfl (by linarith) le_rfl (by linarith) le_rfl, e0, e1]
    have g2 := z' hab
    obtain ⟨u, g, e⟩ := lam_line X a b
    rw [e] at hF g2 t2 ⊢
    exact G2 u g C t2 g2 hF hC

end TwoNormal
