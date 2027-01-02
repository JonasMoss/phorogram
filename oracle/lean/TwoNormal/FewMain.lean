module

public import TwoNormal.FewPart
public import TwoNormal.JoinTools
import Mathlib.Tactic

/-!
# The number of bins in the flat intervals and near the bumps

`flatFew : FlatFew`. An interval around the bump has three parts: the two sides, on which the
density is constant, and the bump. On each part `zoneEnvelope` applies with a bounded number of
units (`around`). The third moment gives both statements, since the zone has the mass `2 θ^(1/4)`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal.Few
open TameBins CantorBins
open Bump (Ready)
open Lines (mean_flat le_two half zone_eq tendsto_θ tendsto_half Likely exists_event)

variable {h : ℝ → ℝ} {K n : ℕ} {J : Fin K → Set ℝ} {x y a b B C : ℝ} {k : Fin K}

/-- The bins between the ends of the bump. -/
theorem Part.spot (H : Part C B n (bumped h J n) (h (mid (J k)))) (hh : Level h) (hJ : Flats h J)
    (hR : Ready h J n) (hB : 1 ≤ B) (hL : ∀ u v, |Bumps.bump u - Bumps.bump v| ≤ B * |u - v|)
    (hn : 2 * B ≤ √(n * θ n)) (hθ : θ n ≤ 1 / 4) :
    Bounds (bumped h J n) n (mid (J k)) (mid (J k) + θ n / h (mid (J k)))
      ((C * (1 + B) * (n * (2 * h (mid (J k))) * (mid (J k) + θ n / h (mid (J k)) - mid (J k)))) ^
        (3 / 2 : ℝ)) := by
  have hc : 0 < h (mid (J k)) := by linarith [Bump.height hh hJ k]
  obtain ⟨l1, -, l3⟩ := Bump.flat_level hh hJ k
  have hm : mid (J k) = (sInf (J k) + sSup (J k)) / 2 := rfl
  have hr := hR.room k
  rw [one_div_div] at hr
  have ht := hR.θ_pos
  have hsub {t : ℝ} (ht : t ∈ Icc (mid (J k)) (mid (J k) + θ n / h (mid (J k)))) :
      t ∈ shut (J k) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hf {t : ℝ} (ht : t ∈ Icc (mid (J k)) (mid (J k) + θ n / h (mid (J k)))) :=
    hR.on_flat hh hJ k (hsub ht)
  generalize mid (J k) = m at *
  generalize h m = c at *
  have hw : 0 < θ n / c := by positivity
  have hq : 0 < √(n * θ n) := by linarith
  have hq2 : √(n * θ n) ^ 2 = n * θ n := Real.sq_sqrt (Real.sqrt_pos.1 hq).le
  set q := √(n * θ n)
  have hfb {t : ℝ} (ht : t ∈ Icc m (m + θ n / c)) :
      |Bump.at' m (c / θ n) t / q| ≤ 1 / 2 := by
    have h1 := hL ((t - m) * (c / θ n)) 0
    rw [Bumps.bump_zero (x := 0) (by simp), sub_zero, sub_zero] at h1
    have h2 : |(t - m) * (c / θ n)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (by linarith [ht.1]) (by positivity))]
      calc _ ≤ θ n / c * (c / θ n) := by gcongr; linarith [ht.2]
        _ = 1 := by field_simp
    rw [abs_div, abs_of_pos hq, div_le_iff₀ hq]
    unfold Bump.at'
    nlinarith
  have hfc {t : ℝ} (ht : t ∈ Icc m (m + θ n / c)) :
      c / 2 ≤ bumped h J n t ∧ bumped h J n t ≤ 2 * c := by
    rw [hf ht]
    have := abs_le.1 (hfb ht)
    constructor <;> nlinarith
  have hn1 : 1 ≤ q := by linarith
  refine H _ _ (B * c ^ 2 / (θ n * q)) (by linarith) (fun t ht => (l3 t (hsub ht)).1) ?_
    (by positivity) ?_ ?_ (fun t ht => hfc ht) (fun t ht u hu => ?_) ?_
  · have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := m) (b := m + θ n / c)
      (f := bumped h J n) (C := 2 * c) fun t ht => by
        rw [uIoc_of_le (by linarith)] at ht
        have := hfc (Ioc_subset_Icc_self ht)
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    rw [add_sub_cancel_left, abs_of_pos hw] at h1
    have h2 : 2 * c * (θ n / c) = 2 * θ n := by field_simp
    linarith [(abs_le.1 h1).2]
  · rw [add_sub_cancel_left]
    calc _ = c * (B / q) := by field_simp
      _ ≤ c * 1 := by gcongr; rw [div_le_one hq]; linarith
      _ ≤ _ := by linarith
  · rw [add_sub_cancel_left]
    calc _ = n * θ n * (B ^ 2 * c) / q ^ 2 := by field_simp
      _ = B ^ 2 * c := by rw [← hq2]; field_simp
      _ ≤ 2 * c * B ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ B ^ 2 * c),
          (by positivity : 0 ≤ B ^ 2 * c)]
  · rw [hf ht, hf hu]
    have h1 := hL ((t - m) * (c / θ n)) ((u - m) * (c / θ n))
    have h2 : |(t - m) * (c / θ n) - (u - m) * (c / θ n)| = |t - u| * (c / θ n) := by
      rw [← sub_mul, abs_mul, abs_of_pos (show 0 < c / θ n by positivity)]; congr 2; ring
    rw [h2] at h1
    have e : c * (1 + Bump.at' m (c / θ n) t / q) - c * (1 + Bump.at' m (c / θ n) u / q) =
      c / q * (Bumps.bump ((t - m) * (c / θ n)) - Bumps.bump ((u - m) * (c / θ n))) := by
      unfold Bump.at'; ring
    rw [e, abs_mul, abs_of_pos (show 0 < c / q by positivity)]
    calc _ ≤ c / q * (B * (|t - u| * (c / θ n))) := by gcongr
      _ = _ := by field_simp
  · rw [add_sub_cancel_left]
    calc (1 : ℝ) ≤ 2 * q ^ 2 := by nlinarith
      _ = _ := by rw [hq2]; field_simp

/-- **An interval around the bump.** -/
theorem around (H : Part C B n (bumped h J n) (h (mid (J k)))) (hC : 0 < C) (hh : Level h)
    (hJ : Flats h J) (hR : Ready h J n) (hB : 1 ≤ B)
    (hL : ∀ u v, |Bumps.bump u - Bumps.bump v| ≤ B * |u - v|) (hn : 2 * B ≤ √(n * θ n))
    (hθ : θ n ≤ 1 / 4) (h1 : sInf (J k) ≤ a) (h2 : b ≤ sSup (J k))
    (h3 : θ n / h (mid (J k)) ≤ mid (J k) - a) (h4 : 2 * (θ n / h (mid (J k))) ≤ b - mid (J k)) :
    Bounds (bumped h J n) n a b
      (144 * (C * (1 + B) * (n * (2 * h (mid (J k))) * (b - a))) ^ (3 / 2 : ℝ) + 32) := by
  have hS := H.spot hh hJ hR hB hL hn hθ
  have hc : 0 < h (mid (J k)) := by linarith [Bump.height hh hJ k]
  have ht := hR.θ_pos
  have := (hR.twin hh hJ).density.prob_samples n
  have := hh.shape.density.prob
  obtain ⟨-, -, l3⟩ := Bump.flat_level hh hJ k
  have hM : h (mid (J k)) * (sSup (J k) - sInf (J k)) ≤ 1 := by
    rw [← Bump.mass hh hJ k]; exact measureReal_le_one
  have hm : mid (J k) = (sInf (J k) + sSup (J k)) / 2 := rfl
  have hR' := hR.rate_pos hh hJ k
  have hoff {t : ℝ} (ht : t ∈ shut (J k)) (h5 : t ≤ mid (J k) ∨
      mid (J k) + θ n / h (mid (J k)) ≤ t) : bumped h J n t = h (mid (J k)) := by
    rw [hR.on_flat hh hJ k ht, Bump.at_zero hR' fun h6 => ?_]
    · ring
    · rw [one_div_div] at h6
      rcases h5 with h5 | h5 <;> linarith [h6.1, h6.2]
  have hn0 : 0 < n := zero_lt_one.trans hR.one
  have hq2 : √(n * θ n) ^ 2 = n * θ n := Real.sq_sqrt (Real.sqrt_pos.1 (by linarith)).le
  have hnt : 1 ≤ n * θ n := by rw [← hq2]; nlinarith
  generalize mid (J k) = m at *
  generalize h m = c at *
  have hw : 0 < θ n / c := by positivity
  have hbig {l : ℝ} (hl : θ n / c ≤ l) : 1 ≤ n * (2 * c) * l := by
    calc (1 : ℝ) ≤ 2 * (n * θ n) := by linarith
      _ = n * (2 * c) * (θ n / c) := by field_simp
      _ ≤ _ := by gcongr
  have hin {t : ℝ} (g1 : a ≤ t) (g2 : t ≤ b) : t ∈ shut (J k) := ⟨by linarith, by linarith⟩
  obtain ⟨Y₁, p1, p2⟩ := H.flat hB hc hn0 (x := a) (y := m) (by linarith)
    (fun t ht => (l3 t (hin ht.1 (by linarith [ht.2]))).1) (by nlinarith)
    (fun t ht => hoff (hin ht.1 (by linarith [ht.2])) (.inl ht.2)) (hbig h3)
  obtain ⟨Y₂, q1, q2⟩ := hS
  obtain ⟨Y₃, r1, r2⟩ := H.flat hB hc hn0 (x := m + θ n / c) (y := b) (by linarith)
    (fun t ht => (l3 t (hin (by linarith [ht.1]) ht.2)).1) (by nlinarith)
    (fun t ht => hoff (hin (by linarith [ht.1]) ht.2) (.inr ht.1)) (hbig (by linarith))
  have mono {l : ℝ} (g0 : 0 ≤ l) (g : l ≤ b - a) : (C * (1 + B) * (n * (2 * c) * l)) ^ (3 / 2 : ℝ) ≤
      (C * (1 + B) * (n * (2 * c) * (b - a))) ^ (3 / 2 : ℝ) := by gcongr
  have T := (((p1.mono (mono (by linarith) (by linarith))).add
    (q1.mono (mono (by linarith) (by linarith)))).add
      (r1.mono (mono (by linarith) (by linarith)))).add (Third.const (A := 2) (by norm_num))
  refine ⟨_, T.mono (by linarith), ?_⟩
  filter_upwards [p2, q2, r2] with X p2 q2 r2 s hs
  have h5 := (inside_three (FlatPiece.core_iff.1 hs.1).2.1.isChain (a := a) (b := m)
    (c := m + θ n / c) (d := b) (by linarith) (by linarith) (by linarith)).2
  have h6 : (Rest.inside (Icc a b) s : ℝ) ≤ Rest.inside (Icc a m) s +
    Rest.inside (Icc m (m + θ n / c)) s + Rest.inside (Icc (m + θ n / c) b) s + 2 := by
    exact_mod_cast h5
  linarith [p2 s hs, q2 s hs, r2 s hs]

end TwoNormal.Few
