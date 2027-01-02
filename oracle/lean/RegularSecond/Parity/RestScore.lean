module
public import RegularSecond.Parity.Rest

/-! # The plain criterion on a sample

The centered diagonal fluctuates by less than the gap scale, uniformly
over the menu. Its mean may be large. Subtracting exactly that mean
lets us use the same deterministic exceptional set as for the drift. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Parity
open LineSpline

variable {Ω U : Set ℝ} {f f' v p : ℝ → ℝ} {C c η h δ : ℝ} {n m : ℕ} {k : ℕ → ℝ → ℝ → ℝ}
open Spline (Ord ord_small mean_tail mean_abs)

private theorem diag_likely (D : LineSpline.Dens U f v C) (hc : 0 < c)
    (K : ∀ n, 0 < n → Ker U (gap4 c n) (k n)) :
    Likely f fun n X => ∀ m ∈ menu n,
      |(∑ i, dq (k n) (1 / m) (X i) (X i)) / (n:ℝ)^2 -
        (∫ x, f x * dq (k n) (1 / m) x x) / n| ≤ (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ) := by
  have hp := D.prob
  refine menu_likely (K := 16) ?_
  filter_upwards [nums D hc, ord_small ((7 * 1 * c⁻¹ ^ 2) ^ 4)
    (a := (1 / 6 + 1 / 100) * 4) (b := 1) (ε := 1) (by norm_num) one_pos]
    with n O hB m hm
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast O.one
  have hn : (0:ℝ) < n := by linarith
  obtain ⟨hm0, hmi⟩ := O.menu m hm
  let h := 1 / (m:ℝ)
  have hh : 0 < h := by unfold h; positivity
  let b := 7 * h / gap4 c n ^ 2
  have ob : Ord n b (7 * 1 * c⁻¹ ^ 2) (1 / 6 + 1 / 100) := by
    unfold b h
    rw [one_div, div_eq_mul_inv, ← inv_pow]
    exact (((Ord.const (by norm_num : (0:ℝ) ≤ 7)).mul hn hmi).mul hn
      (O.di.pow hn 2)).mono hn1 (by norm_num)
  have hb : b ^ 4 ≤ n := by simpa using hB _ (ob.pow hn 4)
  let q := fun x => dq (k n) h x x
  have hq : Measurable q := (dq_meas (K n O.one) D.dom O.pos).comp (measurable_id.prodMk measurable_id)
  have hqb : ∀ x, |q x| ≤ b := fun x => dq_sup (K n O.one) D.dom O.pos hh x x
  have hV : ∫ x, q x ^ 2 ∂law f ≤ b ^ 2 := (le_abs_self _).trans <| mean_abs fun x => by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hqb x) 2
  let t := (n:ℝ) ^ (-(5 / 6 + 1 / 100) : ℝ)
  have ht : 1 ≤ n * t := by
    unfold t
    rw [← rpow_one_add' hn.le (by norm_num)]
    exact one_le_rpow hn1 (by norm_num)
  have h1 := mean_tail (P := law f) hq hqb hV O.one (show 0 < n * t by linarith)
  refine (measure_mono ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro X hX
    have e : (∑ i, q (X i)) / (n:ℝ)^2 - (∫ x, f x * q x) / n =
        ((∑ i, q (X i)) / n - ∫ x, q x ∂law f) / n := by
      rw [D.int_law]; field_simp
    change ¬ |(∑ i, q (X i)) / (n:ℝ)^2 - (∫ x, f x * q x) / n| ≤ t at hX
    rw [e, abs_div, abs_of_pos hn, not_le, lt_div_iff₀ hn, mul_comm] at hX
    exact hX
  · have h2 : (n:ℝ)^2 ≤ (n:ℝ)^3 := pow_le_pow_right₀ hn1 (by norm_num)
    calc _ ≤ 4 * (b ^ 2) ^ 2 / n ^ 2 + 12 * b ^ 2 * b ^ 2 / n ^ 3 :=
            div_le_self (by positivity) (one_le_pow₀ ht)
         _ ≤ 4 * (b ^ 2) ^ 2 / n ^ 2 + 12 * b ^ 2 * b ^ 2 / n ^ 2 := by gcongr
         _ = 16 * b ^ 4 / n ^ 2 := by ring
         _ ≤ 16 * n / n ^ 2 := by gcongr
         _ = 16 * (n:ℝ)^(-(1:ℝ)) := by rw [rpow_neg hn.le, rpow_one]; field_simp
         _ ≤ _ := by gcongr; norm_num

/-- The same bound for the actual sample score minus loss, up to a
common sample-dependent constant. The exceptional sets are deterministic
and may be chosen before the gap tolerance and the kernel family. -/
theorem score_remainder (P : Pair Ω U) (hf : LineH1 Ω f f') (hs : HalfSmooth Ω f') (hc : 0 < c) :
    ∃ S : ℕ → Finset ℕ, (∀ᶠ n : ℕ in atTop, ((S n).card : ℝ) ≤ lineCount f' n ^ (51 / 100 : ℝ)) ∧
    ∀ k : ℕ → ℝ → ℝ → ℝ, (∀ n, 0 < n → SplineKernel Ω (gap4 c n) (k n)) →
      ∀ η : ℝ, 0 < η → Likely f fun n X => ∃ a : ℝ,
        ∀ m : ℕ, |(m:ℝ) - lineCount f' n| ≤ lineCount f' n ^ (3 / 4 + 1 / 100 : ℝ) → m ∉ S n →
          |lineCrit (k n) m X - lossAt f m X -
            2 * ((∫ x, f x * dq (cut U (k n)) (1 / m) x x) / n) - a| ≤
              η * LineGap.gapScale f' n := by
  obtain ⟨v, C, D, hv⟩ := exists_dens P hf hs
  let g := U.indicator f
  have hg : g =ᵐ[volume] f := P.ae_eq fun x hx => (hf.outside x hx).1
  have hM (n : ℕ) := (pr_count v n).trans (LineSpline.count_congr hv n)
  refine ⟨exceptional v C c, ?_, fun k H η hη => ?_⟩
  · filter_upwards [exceptional_card D hc] with n h
    rwa [← hM]
  let q := fun n => cut U (k n)
  have K (n : ℕ) (hn : 0 < n) : Ker U (gap4 c n) (q n) :=
    ker_cut P (by unfold gap4; positivity) (H n hn)
  have hmU : Likely g fun _ X => ∀ i, X i ∈ U := by
    have h (n : ℕ) : sampleLaw g n {X | ¬ ∀ i, X i ∈ U} = 0 := ae_iff.mp (D.ae_mem n)
    simp only [Likely, h]
    exact tendsto_const_nhds
  unfold Likely
  simp_rw [← LineSpline.law_congr hg]
  refine (((rho_likely D P hc K).and (diag_likely D hc K)).and ((slim_likely D P hc K).and hmU)).mono ?_
  filter_upwards [nums D hc, off_exceptional D hc hη,
    window_near D.energy_pos (by norm_num : (1 / 100 : ℝ) < 1 / 4)]
    with n O hE hW X ⟨⟨hr, hd⟩, ⟨d, E, hd'⟩, hX⟩
  let p := linePilot (q n) X
  let e := fun x => p x - g x
  let r := fun m : ℕ => rho g (1 / m) e X - (∫ x, g x * dq (q n) (1 / m) x x) / n
  have F : Fine U g v c 0 n p d r := by
    refine ⟨E, hd', fun m hm => ?_⟩
    have er : r m = rhoOut g (1 / m) (q n) X +
        ((∑ i, dq (q n) (1 / m) (X i) (X i)) / (n:ℝ)^2 -
          (∫ x, g x * dq (q n) (1 / m) x x) / n) := by
      unfold r rhoOut e p
      ring
    rw [er, zero_mul, add_zero, two_mul]
    exact (abs_add_le _ _).trans (add_le_add (hr m hm).1 (hd m hm))
  refine ⟨base g p X + sig v d (gap4 c n) / (6 * bestCount (LineSpline.pr v) n ^ 2), fun m hm he => ?_⟩
  have hw : m ∈ window (LineSpline.pr v) (1 / 100) n := mem_window.mpr (by rwa [hM])
  have hm0 := (O.menu m (O.close m (hW m hw)).1).1
  have hp : MemLp p 2 volume := (pilot_spl (K n O.one) X).sq
  have h1 : lineCrit (k n) m X = lossAt g m X + base g p X +
      2 * cross g (1 / m) e + 2 * rho g (1 / m) e X := by
    rw [crit_cut P (H n O.one) hX]
    exact crit_eq (by positivity) D.h1.sq hp X
  have h2 : (∫ x, f x * dq (cut U (k n)) (1 / m) x x) = ∫ x, g x * dq (q n) (1 / m) x x :=
    integral_congr_ae (hg.mono fun x hx => by simp only [hx, q])
  have h3 : LineGap.gapScale f' n = Gap.gapScale (LineSpline.pr v) n := by
    rw [LineGap.gapScale, Gap.gapScale, hM]
  rw [h1, h2, h3, ← LineSpline.loss_congr hg]
  have h4 : |exc g v d c e r n m| ≤ η * Gap.gapScale (LineSpline.pr v) n := hE _ _ _ F m hw he
  unfold exc r at h4
  convert h4 using 2
  ring

end OracleCount.RegularSecond.Parity
