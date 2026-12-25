module

public import TameBins.SparseDetCost
import Mathlib.Tactic

/-!
# The sparse law, deterministic part: three replacements

Lemmas D1, D2 and D3 of `oracle/notes/sparse-lean.md`: no bin from outside reaches deep into the
region, no bin ends late, and no bin ends early. Each is an inequality between real numbers and one
use of `Near.best`.
-/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace TameBins.Sparse.Det
open OracleCount (Bins LineFit IsKnot insideBins)

variable {n : ℕ} {X : Fin n → ℝ} {V : ℝ → ℝ} {D : Set ℝ} {P : Bins}
  {a b l r w g e z q δ r₀ Y h E μ ν ρ t : ℝ}

/-- A lower bound for the cost of a bin. -/
theorem cost_ge (hab : a < b) : -(V b - V a) ^ 2 / (b - a) ≤ cost V X a b :=
  div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ((obs X a b : ℝ) - (V b - V a))])
    (sub_pos.2 hab).le

/-- An upper bound for the cost of a bin. -/
theorem cost_le (hV : Monotone V) (hab : a < b) : cost V X a b ≤ (obs X a b : ℝ) ^ 2 / (b - a) := by
  refine div_le_div_of_nonneg_right ?_ (sub_pos.2 hab).le
  have h1 := hV hab.le
  have h2 : (0 : ℝ) ≤ obs X a b := Nat.cast_nonneg _
  nlinarith

/-- Bounds with the denominator `t` in place of the length. -/
theorem div_le_ratio {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) (ht : 0 < t) (h1 : t ≤ ρ * d) :
    x / d ≤ x * ρ / t := by
  rw [div_le_div_iff₀ hd ht]
  nlinarith [mul_le_mul_of_nonneg_left h1 hx]

/-- A bin with about the right number of observations and much mass is worth a lot. -/
theorem cost_heavy (hab : a < b) (ht : b - a ≤ t) (hh : 0 < h) (hy : h ≤ V b - V a) (hE : E ≤ h / 3)
    (hc : |(obs X a b : ℝ) - (V b - V a)| ≤ E) : cost V X a b ≤ -(h ^ 2 / 4) / t := by
  have h0 := sub_pos.2 hab
  obtain ⟨h1, h2⟩ := abs_le.1 hc
  rw [cost, div_le_div_iff₀ h0 (h0.trans_le ht)]
  have h3 : (obs X a b : ℝ) * (obs X a b - 2 * (V b - V a)) ≤ -(h ^ 2 / 4) := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ (obs X a b : ℝ) - 2 / 3 * h)
      (by linarith : 0 ≤ 2 * (V b - V a) - obs X a b - 2 / 3 * h)]
  nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ h ^ 2 / 4)]

/-- **Lemma D1.** No bin of a near fit that starts to the left of the region reaches `V = 2 h`. -/
theorem no_cross (hV : Chart V D n δ z r₀ Y) (hP : Near V D X q P) (hh : 0 < h) (hY : 2 * h ≤ Y)
    (hc : ∀ a b, a < b → |(obs X a b : ℝ) - (V b - V a)| ≤ E) (hE : E ≤ h / 3)
    (hdeep : 2 * n ^ 2 * decay δ h ≤ h ^ 2 / 16) (hw : V w = h) (hq : q * (w - z) < h ^ 2 / 16)
    (hlr : (l, r) ∈ P) (hl : l < r₀) : V r < 2 * h := by
  by_contra! hr
  have hrw : r₀ < w := hV.lt_place (hw ▸ hh)
  have hlw := hl.trans hrw
  obtain ⟨h1, h2, h3, h4⟩ := hV.ratio (y := r) (u := h) hrw (by linarith) hh
    (by rw [hw]; linarith [le_min hr hY])
  obtain ⟨hlD, hrD⟩ := hP.dom _ hlr
  obtain ⟨hkl, hkr⟩ := hP.fit.isKnot hlr
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hd := sub_pos.2 h2
  have h5 : (n : ℝ) ^ 2 / (r - w) ≤ n ^ 2 * decay δ h / (w - z) := div_le_ratio (by positivity) hd h1 h4
  have h6 : cost V X w r ≤ n ^ 2 / (r - w) := (cost_le hV.mono h2).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast obs_le X w r) 2) hd.le)
  have h7 : -((n : ℝ) ^ 2 / (r - w)) ≤ cost V X l r := by
    refine le_trans ?_ (cost_ge (hlw.trans h2))
    have h8 : (V r - V l) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀
      (sub_nonneg.2 (hV.mono (hlw.trans h2).le)) (hV.total l r) 2
    rw [neg_div, neg_le_neg_iff]
    exact div_le_div₀ (by positivity) h8 hd (by linarith)
  have h8 : 2 * (n ^ 2 * decay δ h / (w - z)) ≤ h ^ 2 / 16 / (w - z) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) h1.le
  have h9 : q < h ^ 2 / 16 / (w - z) := by rwa [lt_div_iff₀ h1]
  have hVl : V l ≤ 0 := hV.zero ▸ hV.mono hl.le
  have key : cost V X l r ≤ -(h ^ 2 / 8) / (w - z) + cost V X w r + q := by
    rw [← hP.inside_self (V := V) (q := q) hlr]
    rcases le_or_gt (z - (w - z)) l with hz | hz
    · refine (hP.best_two hlD hrD hkl hkr hlw h2).trans ?_
      have := cost_heavy (V := V) (t := 2 * (w - z)) hlw (by linarith) hh (by linarith) hE
        (hc l w hlw)
      have e1 : -(h ^ 2 / 4) / (2 * (w - z)) = -(h ^ 2 / 8) / (w - z) := by field_simp; ring
      linarith
    · have hzw : z < w := by linarith
      have hlz : l < z := by linarith
      refine (hP.best_three hlD hrD hkl hkr hlz hzw h2).trans ?_
      have hVz : V z ≤ 0 := hV.zero ▸ hV.mono hV.left
      have k1 := cost_heavy (V := V) (t := w - z) hzw le_rfl hh (by linarith) hE (hc z w hzw)
      have k2 : cost V X l z ≤ h ^ 2 / 9 / (w - z) := by
        rw [cost, div_le_div_iff₀ (by linarith) h1]
        have m1 := (abs_le.1 (hc l z hlz)).2
        have m2 : 0 ≤ V z - V l := sub_nonneg.2 (hV.mono hlz.le)
        have m3 : (0 : ℝ) ≤ obs X l z := Nat.cast_nonneg _
        have m4 : (obs X l z : ℝ) * (obs X l z - 2 * (V z - V l)) ≤ h ^ 2 / 9 := by
          rcases le_or_gt ((obs X l z : ℝ) - 2 * (V z - V l)) 0 with m5 | m5
          · nlinarith [mul_nonneg m3 (neg_nonneg.2 m5)]
          · nlinarith [mul_le_mul (by linarith : (obs X l z : ℝ) ≤ h / 3 + (V z - V l))
              (by linarith : (obs X l z : ℝ) - 2 * (V z - V l) ≤ h / 3 - (V z - V l)) m5.le
              (by linarith)]
        have m6 : 0 ≤ h ^ 2 / 9 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right m4 h1.le, mul_le_mul_of_nonneg_left
          (by linarith : w - z ≤ z - l) m6]
      have e1 : -(h ^ 2 / 4) / (w - z) + h ^ 2 / 9 / (w - z) ≤ -(h ^ 2 / 8) / (w - z) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg h]) h1.le
      linarith
  have e2 : -(h ^ 2 / 8) / (w - z) = -(2 * (h ^ 2 / 16 / (w - z))) := by ring
  linarith

/-- The inequality of Lemma D2. -/
theorem late_real {c c' A y y₁ d L Δ : ℝ} (hc : 1 ≤ c) (hcA : c ≤ 2 * A - μ * (1 + A)) (hA : 0 ≤ A)
    (hy1 : y₁ ≤ A) (hc' : 0 ≤ c') (hy : 0 ≤ y) (hL : 0 < L) (hLt : L ≤ t) (hΔ : 0 < Δ)
    (hd : 0 ≤ d) (hdt : d ≤ t) (hμ : 0 < μ) (hρ : 0 ≤ ρ) (htρ : t ≤ ρ * Δ)
    (hs : c' ^ 2 * ρ ^ 2 + 2 * ρ * (y + c' + 1) ≤ μ / 2) :
    c * (c - 2 * A) / L + c' * (c' - 2 * y) / Δ + μ / 2 / t ≤
      (c + c') * ((c + c') - 2 * (y + y₁)) / (Δ + d) := by
  have ht : 0 < t := hL.trans_le hLt
  have h1 : c * (c - 2 * A) / L ≤ -(c * (μ * (1 + A))) / t := by
    rw [div_le_div_iff₀ hL ht]
    have k1 : c * (c - 2 * A) ≤ -(c * (μ * (1 + A))) := by nlinarith
    have k2 : 0 ≤ c * (μ * (1 + A)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right k1 ht.le, mul_le_mul_of_nonneg_left hLt k2]
  have h2 : c' * (c' - 2 * y) / Δ - c' * (c' - 2 * y) / (Δ + d) ≤ c' ^ 2 * ρ ^ 2 / t := by
    have k1 : c' * (c' - 2 * y) / Δ - c' * (c' - 2 * y) / (Δ + d) =
        c' * (c' - 2 * y) * d / (Δ * (Δ + d)) := by field_simp; ring
    rw [k1]
    have k2 : c' * (c' - 2 * y) * d / (Δ * (Δ + d)) ≤ c' ^ 2 * t / (Δ * Δ) := by
      have k3 : c' * (c' - 2 * y) * d ≤ c' ^ 2 * t := by
        have : c' * (c' - 2 * y) ≤ c' ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this hd,
          mul_le_mul_of_nonneg_left hdt (sq_nonneg c')]
      exact div_le_div₀ (by positivity) k3 (by positivity) (by nlinarith)
    refine k2.trans ?_
    rw [div_le_div_iff₀ (by positivity) ht]
    have k4 : t * t ≤ (ρ * Δ) * (ρ * Δ) := mul_le_mul htρ htρ ht.le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left k4 (sq_nonneg c')]
  have h3 : (c' * (c' - 2 * y) - (c + c') * ((c + c') - 2 * (y + y₁))) / (Δ + d) ≤
      2 * c * (1 + A) * (y + c' + 1) * ρ / t := by
    have k1 : c' * (c' - 2 * y) - (c + c') * ((c + c') - 2 * (y + y₁)) ≤
        2 * c * (1 + A) * (y + c' + 1) := by
      have k2 : (c + c') * y₁ ≤ (c + c') * A := mul_le_mul_of_nonneg_left hy1 (by linarith)
      have k3 : c' * A ≤ c * (c' * A) := le_mul_of_one_le_left (by positivity) hc
      have k4 : 0 ≤ c * (A * y) := by positivity
      have k5 : 0 ≤ c * c' := by positivity
      nlinarith [sq_nonneg c]
    refine le_trans ?_ (div_le_ratio (by positivity) hΔ ht htρ)
    exact div_le_div₀ (by positivity) k1 hΔ (by linarith)
  have h4 : c' ^ 2 * ρ ^ 2 / t + 2 * c * (1 + A) * (y + c' + 1) * ρ / t ≤
      c * (μ * (1 + A)) / t - μ / 2 / t := by
    rw [← add_div, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ ht.le
    have k1 : 1 ≤ c * (1 + A) := by nlinarith
    have k2 := mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ c * (1 + A))
    have k3 : c' ^ 2 * ρ ^ 2 ≤ c * (1 + A) * (c' ^ 2 * ρ ^ 2) :=
      le_mul_of_one_le_left (by positivity) k1
    nlinarith [mul_le_mul_of_nonneg_right k1 hμ.le]
  have h5 : c' * (c' - 2 * y) / (Δ + d) - (c + c') * ((c + c') - 2 * (y + y₁)) / (Δ + d) =
      (c' * (c' - 2 * y) - (c + c') * ((c + c') - 2 * (y + y₁))) / (Δ + d) := by rw [← sub_div]
  have h6 : -(c * (μ * (1 + A))) / t = -(c * (μ * (1 + A)) / t) := neg_div _ _
  linarith

/-- **Lemma D2.** A near fit does not end a bin after `w` if one could end it at `w`. -/
theorem not_late (hV : Monotone V) (hP : Near V D X q P) (haD : a ∈ D)
    (ha : IsKnot P a) (hza : z ≤ a) (haw : a < w) (hF : First X P a l r) (hwr : w < r)
    (hc : 1 ≤ obs X a w) (hcA : (obs X a w : ℝ) ≤ 2 * (V w - V a) - μ * (1 + (V w - V a)))
    (hμ : 0 < μ) (hρ : 0 ≤ ρ) (htρ : w - z ≤ ρ * (r - w))
    (hs : (obs X w r : ℝ) ^ 2 * ρ ^ 2 + 2 * ρ * ((V r - V w) + obs X w r + 1) ≤ μ / 2) :
    μ / 2 ≤ q * (w - z) := by
  obtain ⟨i, hi⟩ := obs_pos.1 hc
  have hlw : l < w := (hF.empty i hi.1).trans_lt hi.2
  have ht : 0 < w - z := by linarith
  have hrD := (hP.dom _ hF.mem).2
  have h1 := hP.best_two haD hrD ha (hP.fit.isKnot hF.mem).2 haw hwr
  rw [hF.inside hP] at h1
  have h2 := late_real (t := w - z) (c := obs X a w) (c' := obs X w r) (A := V w - V a)
    (y := V r - V w) (y₁ := V w - V l) (d := w - l) (L := w - a) (Δ := r - w)
    (by exact_mod_cast hc) hcA (sub_nonneg.2 (hV haw.le)) (by linarith [hV hF.le])
    (Nat.cast_nonneg _) (sub_nonneg.2 (hV hwr.le)) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith [hF.le]) hμ hρ htρ hs
  have h3 : (obs X l r : ℝ) = obs X a w + obs X w r := by
    rw [hF.obs_eq w]; exact_mod_cast (obs_split hlw.le hwr.le).symm
  have h4 : cost V X l r = (obs X a w + obs X w r : ℝ) * ((obs X a w + obs X w r : ℝ) -
      2 * ((V r - V w) + (V w - V l))) / (r - w + (w - l)) := by
    rw [cost, h3]; congr 1 <;> ring
  rw [h4] at h1
  unfold cost at h1
  have h5 : μ / 2 / (w - z) ≤ q := by linarith
  rwa [div_le_iff₀ ht] at h5

/-- **Lemma D3.** A bin of a near fit does not have more observations than twice its mass. -/
theorem not_early (hV : Monotone V) (hP : Near V D X q P) (hzl : z ≤ l) (hlr : (l, r) ∈ P)
    (hge : (g, e) ∈ P) (hrg : r ≤ g) (hc : 1 ≤ obs X l r)
    (hc2 : 2 * (V r - V l) + 2 * ν ≤ obs X l r) (hν : 0 < ν)
    (hother : ∀ d ∈ P, r ≤ d.1 → d.2 ≤ g → 1 ≤ obs X d.1 d.2 → 2 * (V d.2 - V d.1) ≤ 1)
    (hlast : 2 * (V e - V g) ≤ 1 ∨ 2 * (g - z) ≤ e - z) (hρ : 0 ≤ ρ) (htρ : r - z ≤ ρ * (e - r))
    (hs : (obs X l e : ℝ) ^ 2 * ρ + 2 * (V e - V r) ^ 2 * ρ ≤ ν) : ν ≤ q * (r - z) := by
  have hlr' : l < r := hP.fit.proper _ hlr
  have hge' : g < e := hP.fit.proper _ hge
  have ht : 0 < r - z := by linarith
  have hre : r < e := by linarith
  have h1 := hP.best_one (hP.dom _ hlr).1 (hP.dom _ hge).2 (hP.fit.isKnot hlr).1
    (hP.fit.isKnot hge).2 (by linarith : l < e)
  have k1 : 2 * ν / (r - z) ≤ cost V X l r := by
    have m1 : (1 : ℝ) ≤ obs X l r := by exact_mod_cast hc
    exact div_le_div₀ (by nlinarith) (by nlinarith) (by linarith) (by linarith)
  have k2 : -(2 * (V e - V r) ^ 2 * ρ / (r - z)) ≤ cost V X g e := by
    rcases hlast with h2 | h2
    · refine le_trans ?_ (cost_nonneg hge' fun _ => h2)
      rw [neg_nonpos]; positivity
    · refine le_trans ?_ (cost_ge hge')
      rw [neg_div, neg_le_neg_iff]
      have m1 : (V e - V g) ^ 2 ≤ (V e - V r) ^ 2 :=
        pow_le_pow_left₀ (sub_nonneg.2 (hV hge'.le)) (by linarith [hV hrg]) 2
      refine le_trans ?_ (div_le_ratio (by positivity) (by linarith : 0 < e - r) ht htρ)
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have m2 : 0 ≤ (V e - V g) ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right m1 (by linarith : 0 ≤ e - g),
        mul_le_mul_of_nonneg_left (by linarith : e - r ≤ 2 * (e - g)) m2]
  have k3 : cost V X l e ≤ (obs X l e : ℝ) ^ 2 * ρ / (r - z) := by
    refine (cost_le hV (by linarith)).trans ?_
    refine le_trans ?_ (div_le_ratio (by positivity) (by linarith : 0 < e - r) ht htρ)
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have k4 : cost V X l r + cost V X g e ≤ ∑ d ∈ insideBins P l e, cost V X d.1 d.2 := by
    have hne : ((l, r) : ℝ × ℝ) ≠ (g, e) := fun h => by
      have := congrArg Prod.fst h; dsimp only at this; linarith
    have m1 : ({(l, r), (g, e)} : Bins) ⊆ insideBins P l e := by
      intro d hd
      rw [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Finset.mem_filter.2 ⟨hlr, le_rfl, hre.le⟩
      · exact Finset.mem_filter.2 ⟨hge, by dsimp only; linarith, le_rfl⟩
    rw [← Finset.sum_sdiff m1, Finset.sum_pair hne]
    refine le_add_of_nonneg_left (Finset.sum_nonneg fun d hd => ?_)
    obtain ⟨hd1, hd2⟩ := Finset.mem_sdiff.1 hd
    obtain ⟨hd3, hd4, hd5⟩ := Finset.mem_filter.1 hd1
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hd2
    have hd6 := hP.fit.proper d hd3
    refine cost_nonneg hd6 fun h2 => hother d hd3 ?_ ?_ h2
    · rcases hP.fit.sep d hd3 _ hlr with h3 | h3 | h3
      · exact (hd2.1 h3).elim
      · dsimp only at h3; linarith
      · exact h3
    · rcases hP.fit.sep d hd3 _ hge with h3 | h3 | h3
      · exact (hd2.2 h3).elim
      · exact h3
      · dsimp only at h3; linarith
  have k5 : (obs X l e : ℝ) ^ 2 * ρ / (r - z) + 2 * (V e - V r) ^ 2 * ρ / (r - z) ≤ ν / (r - z) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hs ht.le
  have k6 : 2 * ν / (r - z) = ν / (r - z) + ν / (r - z) := by ring
  have h5 : ν / (r - z) ≤ q := by linarith
  rwa [div_le_iff₀ ht] at h5

end TameBins.Sparse.Det
