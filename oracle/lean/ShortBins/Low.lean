import ShortBins.Facts
import ShortBins.Windows
import Mathlib.Tactic

/-! # Partitions with a low score, in natural units -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.ShortBins
open SharpRisk GeneralPilot

variable {f : ℝ → ℝ} {κ : ℝ} {w : ℕ → ℝ}

/-- The hypotheses on the density. -/
structure Good (f : ℝ → ℝ) : Prop where
  h1 : H1Density f
  pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x
  uneven : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1

theorem Good.bounds (h : Good f) : ∃ c₀ > 0, ∃ F > 0, ∀ x ∈ Icc (0:ℝ) 1, c₀ ≤ f x ∧ f x ≤ F := by
  have hC : ContinuousOn (ext f) (Icc (0:ℝ) 1) := h.h1.dens.cont.continuousOn
  obtain ⟨a, ha, ha2⟩ := isCompact_Icc.exists_isMinOn ⟨0, by simp⟩ hC
  obtain ⟨b, hb, hb2⟩ := isCompact_Icc.exists_isMaxOn ⟨0, by simp⟩ hC
  refine ⟨f a, h.pos a ha, f b, h.pos b hb, fun x hx => ?_⟩
  have h1 := isMinOn_iff.mp ha2 x hx
  have h2 := isMaxOn_iff.mp hb2 x hx
  rw [ext_eq hx, ext_eq ha] at h1
  rw [ext_eq hx, ext_eq hb] at h2
  exact ⟨h1, h2⟩

theorem Good.cst (h : Good f) : 0 < cst f := cst_pos h.h1 h.uneven

/-- The abbreviation for the unit and the best number at sample size n. -/
def bb (f : ℝ → ℝ) (w : ℕ → ℝ) (n : ℕ) : ℝ := best f (uu w n)
def rr (f : ℝ → ℝ) (w : ℕ → ℝ) (n : ℕ) : ℝ := unit f (uu w n)

theorem Good.scale (h : Good f) (hr : InRange κ w) : ∀ᶠ n in atTop, 0 < bb f w n ∧ 0 < rr f w n := by
  filter_upwards [hr.u_one] with n hu
  exact ⟨best_pos h.cst (by linarith), unit_pos h.cst (by linarith)⟩

theorem Good.best_small (h : Good f) (hr : InRange κ w) (M : ℝ) :
    ∀ᶠ n in atTop, M*bb f w n ≤ uu w n := by
  have hc := h.cst
  have hbt : Tendsto (bb f w) atTop atTop := hr.best_top hc
  filter_upwards [hbt.eventually_ge_atTop 1, hbt.eventually_ge_atTop (M*ShortBins.cst f/2), hr.u_one]
    with n h1 h2 hu
  have h3 : bb f w n^3 = ShortBins.cst f*uu w n/2 := best_cube hc (by linarith)
  have h4 : M*bb f w n*ShortBins.cst f ≤ uu w n*ShortBins.cst f := by
    have h5 : M*ShortBins.cst f/2*bb f w n ≤ bb f w n^3 := by
      calc _ ≤ bb f w n*bb f w n := by gcongr
        _ ≤ bb f w n*bb f w n*bb f w n := le_mul_of_one_le_right (by positivity) h1
        _ = _ := by ring
    linarith
  exact le_of_mul_le_mul_right h4 hc

theorem trial_unit (h : Good f) (hr : InRange κ w) {η : ℝ} (hη : 0 < η) :
    ∃ j₀ : ℕ, 0 < j₀ ∧ ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j₀ ≤ j → (j:ℝ) ≤ δ*uu w n →
      ∃ Z : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Z X) ∧ Integrable Z (sampleLaw f n) ∧
        ∫ X, Z X ∂sampleLaw f n ≤ η*j ∧ ∀ X, ∀ a < j, ∃ l, Chain (w n) 0 1 l ∧ l.length = j + a ∧
          risk f X l/rr f w n ≤ (1+η)*(bb f w n/j)^2 - 2/bb f w n*((1-η)*a - Z X) +
            |2*total (cross (ext f) X) l/rr f w n| := by
  have hc := h.cst
  obtain ⟨c₀, hc₀, F, hF, hb⟩ := h.bounds
  obtain ⟨j₀, hj₀, δ, hδ, ht⟩ := good_trial h.h1 (fun x hx => (hb x hx).2) hc₀ (fun x hx => (hb x hx).1)
    (ε := min η (η*ShortBins.cst f)) (by positivity)
  refine ⟨j₀, hj₀, δ, hδ, ?_⟩
  have n1 := hr.nw.const_mul F
  rw [mul_zero] at n1
  filter_upwards [hr.nw.eventually (gt_mem_nhds one_pos), n1.eventually (gt_mem_nhds one_pos),
    n1.eventually (gt_mem_nhds hη), hr.w_pos, hr.u_one, eventually_ge_atTop 2, h.scale hr]
    with n h1 h2 h3 hw hu hn ⟨hB, hR⟩ j hj hjδ
  have hu0 : 0 < uu w n := by linarith
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hj' : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  obtain ⟨Z, Z0, Zi, Zm, Zt⟩ := ht n (w n) hn hw h1.le h2.le j hj hjδ
  refine ⟨Z, Z0, Zi, Zm.trans (by gcongr; exact min_le_left _ _), fun X a ha => ?_⟩
  obtain ⟨l, l1, l2, l3, l4⟩ := Zt X a ha
  refine ⟨l, l1, l2, ?_⟩
  have e : risk f X l/rr f w n = total (bias (ext f)) l/rr f w n - total (noise (ext f) X) l/rr f w n -
      2*total (cross (ext f) X) l/rr f w n := by rw [risk_eq h.h1 l1 hw]; ring
  have g1 : total (bias (ext f)) l/rr f w n ≤ (1+η)*(bb f w n/j)^2 := by
    rw [div_le_iff₀ hR]
    have e1 : (1+η)*(bb f w n/j)^2*rr f w n = (ShortBins.cst f + η*ShortBins.cst f)/j^2 := by
      change (1+η)*(bb f w n/j)^2*(ShortBins.cst f/bb f w n^2) = _
      field_simp
    rw [e1]
    refine l3.trans ?_
    change (ShortBins.cst f + _)/_ ≤ _
    gcongr; exact min_le_right _ _
  have g2 : 2/bb f w n*((1-η)*a - Z X) ≤ total (noise (ext f) X) l/rr f w n := by
    rw [le_div_iff₀ hR]
    refine le_trans ?_ l4
    have e2 : 4/((n:ℝ)^2*w n) - 4*F/n = rr f w n*(2/bb f w n)*(1-F*(n*w n)) := by
      have := price hc hu0
      change _ = rr f w n*(2/bb f w n) at this
      rw [← this, uu]; field_simp
    rw [e2]
    have h4 : (1-η)*a - Z X ≤ (1-F*(n*w n))*(a - Z X) := by
      have : 0 ≤ F*(n*w n) := by positivity
      have ha0 : (0:ℝ) ≤ a := by positivity
      nlinarith [Z0 X, mul_nonneg this (Z0 X), mul_nonneg (sub_nonneg.mpr h3.le) ha0]
    calc _ = rr f w n*(2/bb f w n)*((1-η)*a - Z X) := by ring
      _ ≤ rr f w n*(2/bb f w n)*((1-F*(n*w n))*(a - Z X)) := by gcongr
      _ = _ := by ring
  have g3 := neg_abs_le (2*total (cross (ext f) X) l/rr f w n)
  rw [e]; linarith

/-- Between once and twice the best number of bins. -/
theorem near_low (h : Good f) (hr : InRange κ w) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ Z : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Z X) ∧ Integrable Z (sampleLaw f n) ∧
      ∫ X, Z X ∂sampleLaw f n ≤ η ∧ ∀ X, ∀ k : ℕ, 1 ≤ k/bb f w n → k/bb f w n < 2 →
        ∃ l, Chain (w n) 0 1 l ∧ l.length = k ∧ risk f X l/rr f w n ≤
          3 - 2*(k/bb f w n) + η + Z X + |2*total (cross (ext f) X) l/rr f w n| := by
  obtain ⟨j₀, hj₀, δ, hδ, ht⟩ := trial_unit h hr (η := η/8) (by positivity)
  have hbt : Tendsto (bb f w) atTop atTop := hr.best_top h.cst
  have hsm : ∀ᶠ n in atTop, bb f w n + 1 ≤ δ*uu w n := by
    filter_upwards [h.best_small hr (2/δ), hbt.eventually_ge_atTop 1] with n h1 h2
    rw [div_mul_eq_mul_div, div_le_iff₀ hδ] at h1; linarith
  filter_upwards [ht, hbt.eventually_ge_atTop (j₀:ℝ), hbt.eventually_ge_atTop (8/η), hbt.eventually_ge_atTop 1,
    hsm, h.scale hr] with n ht h1 h2 h3 h4 ⟨hB, hR⟩
  set b := bb f w n
  have c1 := Nat.le_ceil b
  have c2 := Nat.ceil_lt_add_one hB.le
  set J := ⌈b⌉₊
  have hJ : (0:ℝ) < J := by linarith
  obtain ⟨Z, Z0, Zi, Zm, Zt⟩ := ht J (by exact_mod_cast h1.trans c1) (by linarith)
  have h5 : 2/b ≤ η/4 := by
    rw [div_le_iff₀ hB]; rw [div_le_iff₀ hη] at h2; linarith
  refine ⟨fun X => 2/b*Z X, fun X => mul_nonneg (by positivity) (Z0 X), Zi.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul]
    calc _ ≤ 2/b*(η/8*J) := by gcongr
      _ ≤ 2/b*(η/8*(2*b)) := by gcongr; linarith
      _ = η/2 := by field_simp; ring
      _ ≤ η := by linarith
  · intro X k k1 k2
    rw [le_div_iff₀ hB, one_mul] at k1
    rw [div_lt_iff₀ hB] at k2
    have hk : J ≤ k := Nat.ceil_le.mpr k1
    have hk2 : k - J < J := by
      have : (k:ℝ) < 2*J := by linarith
      have : k < 2*J := by exact_mod_cast this
      omega
    obtain ⟨l, l1, l2, l3⟩ := Zt X (k-J) hk2
    refine ⟨l, l1, by omega, l3.trans ?_⟩
    rw [Nat.cast_sub hk]
    have g1 : (1+η/8)*(b/J)^2 ≤ 1+η/8 := by
      refine mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) ?_)
      rw [div_le_one hJ]; exact c1
    have g2 : 2*(k/b) - 2 - 2/b ≤ 2/b*(k-J) := by
      have : 2/b*(k-J) - (2*(k/b) - 2 - 2/b) = 2/b*(b+1-J) := by field_simp; ring
      have : 0 ≤ 2/b*(b+1-J) := by apply mul_nonneg (by positivity); linarith
      linarith
    have g3 : 2/b*(k-J:ℝ) ≤ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hB]; linarith
    nlinarith

/-- With at least twice the best number of bins, up to a small multiple of u. -/
theorem far_low (h : Good f) (hr : InRange κ w) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 2 ≤ k/bb f w n → (k:ℝ) ≤ δ*uu w n →
      ∃ Z : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Z X) ∧ Integrable Z (sampleLaw f n) ∧
      ∫ X, Z X ∂sampleLaw f n ≤ η*(k/bb f w n) ∧ ∀ X,
        ∃ l, Chain (w n) 0 1 l ∧ l.length = k ∧ risk f X l/rr f w n ≤
          4/(k/bb f w n)^2 - k/bb f w n + η*(k/bb f w n) + Z X +
            |2*total (cross (ext f) X) l/rr f w n| := by
  obtain ⟨j₀, hj₀, δ, hδ, ht⟩ := trial_unit h hr (η := η/4) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  have hbt : Tendsto (bb f w) atTop atTop := hr.best_top h.cst
  filter_upwards [ht, hbt.eventually_ge_atTop (j₀:ℝ), hbt.eventually_ge_atTop (8/η), hbt.eventually_ge_atTop 1,
    h.scale hr] with n ht h1 h2 h3 ⟨hB, hR⟩ k hk hkδ
  set b := bb f w n
  set x := k/b with hx
  have hkb : (k:ℝ) = x*b := by rw [hx]; field_simp
  have hk2 : 2*b ≤ k := by rw [hkb]; gcongr
  have hkn : 2 ≤ k := by
    have : (2:ℝ) ≤ k := by linarith
    exact_mod_cast this
  set j := k/2+1 with hj
  have j1 : (k:ℝ) ≤ 2*j := by exact_mod_cast (show k ≤ 2*j by omega)
  have j2 : 2*(j:ℝ) ≤ k+2 := by exact_mod_cast (show 2*j ≤ k+2 by omega)
  have hj0 : (0:ℝ) < j := by linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨Z, Z0, Zi, Zm, Zt⟩ := ht j (by
    have : (j₀:ℝ) ≤ j := by linarith
    exact_mod_cast this) (by
    have : (j:ℝ) ≤ k := by exact_mod_cast (show j ≤ k by omega)
    linarith)
  have h5 : 2/b ≤ η/4 := by
    rw [div_le_iff₀ hB]; rw [div_le_iff₀ hη] at h2; linarith
  refine ⟨fun X => 2/b*Z X, fun X => mul_nonneg (by positivity) (Z0 X), Zi.const_mul _, ?_, fun X => ?_⟩
  · rw [integral_const_mul]
    calc _ ≤ 2/b*(η/4*j) := by gcongr
      _ ≤ 2/b*(η/4*(2*k)) := by gcongr; linarith
      _ = _ := by rw [hx]; field_simp; ring
  · obtain ⟨l, l1, l2, l3⟩ := Zt X (k-j) (by omega)
    refine ⟨l, l1, by omega, l3.trans ?_⟩
    have hjk : j ≤ k := by omega
    rw [Nat.cast_sub hjk]
    have g1 : (b/j)^2 ≤ 4/x^2 := by
      have : b/j ≤ 2/x := by
        rw [div_le_div_iff₀ hj0 hx0, mul_comm b x, ← hkb]; exact j1
      calc _ ≤ (2/x)^2 := by gcongr
        _ = _ := by ring
    have g2 : 4/x^2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have g3 : x - 2/b ≤ 2/b*(k-j) := by
      have : 2/b*(k-j) - (x - 2/b) = 1/b*(k+2-2*j) := by rw [hkb]; field_simp; ring
      have : 0 ≤ 1/b*(k+2-2*j) := by apply mul_nonneg (by positivity); linarith
      linarith
    have g4 : 2/b*(k-j:ℝ) ≤ x := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hB, ← hkb]; linarith
    nlinarith

end OracleCount.ShortBins
