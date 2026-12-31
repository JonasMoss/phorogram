module

public import WeakTrend.GapLaw
public import Mathlib.Order.Filter.AtTopBot.Floor
import Mathlib.Tactic

/-! # The limit of a mean over the gaps

`gaps_tendsto`: the mean of the sum of length times ψ over the gaps between the zeros tends to the
integral of ψ(s, s+x) against `thirds`. -/

open MeasureTheory Set Finset Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

variable {n : ℕ}

/-- n² times the mean number of gaps, weighted by their length. -/
def gapD (n i L : ℕ) : ℝ := if 1 ≤ L ∧ i + L ≤ n then n^2 * (gapN n i L * ((L:ℝ)/n)) else 0

theorem gapD_eq {i L : ℕ} (hL : 1 ≤ L) (h : i + L ≤ n) :
    gapD n i L = n * (u i * u L * u (n-i-L)) / u n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hu := u_pos n
  have e : Real.exp n = Real.exp i * Real.exp L * Real.exp ((n-i-L : ℕ):ℝ) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
  rw [gapD, ite_eq_left ⟨hL, h⟩, gapN, W_u i, W_u L, W_u (n-i-L), W_u n, e]
  field_simp

/-- u(m) is about 1/√(2π m). -/
theorem u_scaled {m : ℕ → ℕ} {s : ℝ} (hs : 0 < s)
    (hm : Tendsto (fun n : ℕ => (m n:ℝ)/n) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ => √(n:ℝ) * u (m n)) atTop (𝓝 (1/(√(2*Real.pi) * √s))) := by
  have h1 : Tendsto (fun n : ℕ => (m n:ℝ)) atTop atTop := by
    have := hm.pos_mul_atTop hs tendsto_natCast_atTop_atTop
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0:ℝ) < n := by exact_mod_cast hn
    field_simp
  have h2 : Tendsto m atTop atTop := tendsto_natCast_atTop_iff.mp h1
  have h3 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp h2
  have hpi := Real.sqrt_pos.mpr Real.pi_pos
  have hs0 := Real.sqrt_pos.mpr hs
  have h4 : Tendsto (fun n : ℕ => 1/(√2 * √((m n:ℝ)/n) * Stirling.stirlingSeq (m n))) atTop
      (𝓝 (1/(√2 * √s * √Real.pi))) :=
    tendsto_const_nhds.div ((hm.sqrt.const_mul _).mul h3) (by positivity)
  have e : 1/(√2 * √s * √Real.pi) = 1/(√(2*Real.pi) * √s) := by
    rw [Real.sqrt_mul (by norm_num)]; ring
  rw [e] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0, h2.eventually_gt_atTop 0] with n hn hmn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hm0 : (0:ℝ) < m n := by exact_mod_cast hmn
  have := stir_pos hmn
  rw [u_stirling hmn, Real.sqrt_mul (by norm_num), Real.sqrt_div hm0.le]
  field_simp

theorem gapD_tendsto {s x : ℝ} (hs : 0 < s) (hx : 0 < x) (hsx : s + x < 1) :
    Tendsto (fun n : ℕ => gapD n ⌊(n:ℝ)*s⌋₊ ⌊(n:ℝ)*x⌋₊) atTop (𝓝 (thirds (s, x))) ∧
    ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊(n:ℝ)*x⌋₊ ∧ ⌊(n:ℝ)*s⌋₊ + ⌊(n:ℝ)*x⌋₊ ≤ n := by
  have fl (y : ℝ) (hy : 0 ≤ y) : Tendsto (fun n : ℕ => (⌊(n:ℝ)*y⌋₊:ℝ)/n) atTop (𝓝 y) := by
    have := (tendsto_nat_floor_mul_div_atTop hy).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    refine this.congr fun n => ?_
    simp only [Function.comp, mul_comm]
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊(n:ℝ)*x⌋₊ ∧ ⌊(n:ℝ)*s⌋₊ + ⌊(n:ℝ)*x⌋₊ ≤ n := by
    have h1 : Tendsto (fun n : ℕ => (n:ℝ)*x) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hx
    filter_upwards [h1.eventually_ge_atTop 1] with n hn
    refine ⟨Nat.le_floor (by simpa using hn), ?_⟩
    have a1 := Nat.floor_le (show 0 ≤ (n:ℝ)*s by positivity)
    have a2 := Nat.floor_le (show 0 ≤ (n:ℝ)*x by positivity)
    have : ((⌊(n:ℝ)*s⌋₊ + ⌊(n:ℝ)*x⌋₊ : ℕ):ℝ) ≤ n := by
      push_cast
      nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    exact_mod_cast this
  refine ⟨?_, hev⟩
  have hz : 0 < 1-s-x := by linarith
  have hk : Tendsto (fun n : ℕ => ((n - ⌊(n:ℝ)*s⌋₊ - ⌊(n:ℝ)*x⌋₊ : ℕ):ℝ)/n) atTop (𝓝 (1-s-x)) := by
    refine (((fl s hs.le).const_sub 1).sub (fl x hx.le)).congr' ?_
    filter_upwards [hev, eventually_gt_atTop 0] with n hn h0
    have : (0:ℝ) < n := by exact_mod_cast h0
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    field_simp
  have h1 := ((u_scaled hs (fl s hs.le)).mul (u_scaled hx (fl x hx.le))).mul (u_scaled hz hk)
  have h2 := u_scaled (m := fun n => n) one_pos (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_self (by positivity)]))
  have hpi := Real.sqrt_pos.mpr (show 0 < 2*Real.pi by have := Real.pi_pos; positivity)
  have h3 := h1.div h2 (by rw [Real.sqrt_one]; positivity)
  have e : 1/(√(2*Real.pi) * √s) * (1/(√(2*Real.pi) * √x)) * (1/(√(2*Real.pi) * √(1-s-x))) /
      (1/(√(2*Real.pi) * √1)) = thirds (s, x) := by
    rw [thirds, indicator_of_mem (show (s,x) ∈ tri from ⟨hs, hx, hsx⟩)]
    simp only
    rw [Real.sqrt_mul (mul_nonneg hs.le hx.le), Real.sqrt_mul hs.le, Real.sqrt_one]
    have := Real.sqrt_pos.mpr hs
    have := Real.sqrt_pos.mpr hx
    have := Real.sqrt_pos.mpr hz
    have h4 : √(2*Real.pi) * √(2*Real.pi) = 2*Real.pi :=
      Real.mul_self_sqrt (by have := Real.pi_pos; positivity)
    have := Real.pi_pos
    generalize √(2*Real.pi) = c at *
    field_simp
    linear_combination -h4
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [hev, eventually_gt_atTop 0] with n hn h0
  have h0' : (0:ℝ) < n := by exact_mod_cast h0
  have h4 := Real.mul_self_sqrt h0'.le
  have h5 := Real.sqrt_pos.mpr h0'
  have := u_pos n
  simp only [Pi.div_apply]
  rw [gapD_eq hn.1 hn.2]
  field_simp
  rw [sq, h4]

/-- **A mean over the gaps tends to an integral.** The gaps have ends i/n and (i+L)/n. -/
theorem gaps_tendsto {ψ : ℕ → ℝ → ℝ → ℝ} {ψ0 : ℝ → ℝ → ℝ} {C : ℝ}
    (hC : ∀ n s t, 0 ≤ s → s < t → t ≤ 1 → |ψ n s t| ≤ C)
    (hm : Measurable fun p : ℝ × ℝ => ψ0 p.1 p.2)
    (hl : ∀ s t, 0 < s → s < t → t < 1 → ∀ a b : ℕ → ℝ, Tendsto a atTop (𝓝 s) →
      Tendsto b atTop (𝓝 t) → Tendsto (fun n => ψ n (a n) (b n)) atTop (𝓝 (ψ0 s t))) :
    Tendsto (fun n : ℕ => ∑ p ∈ spots n, gapN n p.2 p.1 *
      ((p.1:ℝ)/n * ψ n ((p.2:ℝ)/n) (((p.2+p.1:ℕ):ℝ)/n))) atTop
      (𝓝 (∫ p, thirds p * ψ0 p.1 (p.1+p.2))) := by
  let A (n i L : ℕ) : ℝ := if 1 ≤ L ∧ i + L ≤ n then ψ n ((i:ℝ)/n) (((i+L:ℕ):ℝ)/n) else 0
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0 1 le_rfl one_pos le_rfl)
  have hA (n i L) : |A n i L| ≤ C := by
    simp only [A]; split_ifs with h
    · have hL : (1:ℝ) ≤ L := by exact_mod_cast h.1
      have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      refine hC _ _ _ (by positivity) ?_ ((div_le_one hn0).mpr (by exact_mod_cast h.2))
      push_cast; gcongr; linarith
    · simpa using hC0
  have fl (y : ℝ) (hy : 0 ≤ y) : Tendsto (fun n : ℕ => (⌊(n:ℝ)*y⌋₊:ℝ)/n) atTop (𝓝 y) := by
    have := (tendsto_nat_floor_mul_div_atTop hy).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    refine this.congr fun n => ?_
    simp only [Function.comp, mul_comm]
  have hz (n i L) (h : ¬ (1 ≤ L ∧ i + L ≤ n)) : gapD n i L = 0 := ite_eq_right h
  have hG0 (n i L) : 0 ≤ gapD n i L := by
    unfold gapD; have := gapN_nonneg n i L; split_ifs <;> positivity
  have key := scheffe (μ := volume) (g := thirds) (G := fun n => steps n (gapD n))
    (ψ := fun n => steps n (A n)) (ψ0 := fun p => ψ0 p.1 (p.1+p.2)) (C := C) (T := tri)
    (fun p hp => indicator_of_notMem hp _) thirds_nonneg thirds_integrable
    (fun n p => by unfold steps; split_ifs <;> simp [hG0])
    (fun n => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have : steps 0 (gapD 0) = fun _ => 0 := by
          funext p; unfold steps; split_ifs
          · exact hz _ _ _ (by simp)
          · rfl
        rw [this]; exact integrable_zero _ _ _
      · exact (steps_int hn (hz n)).1)
    (by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (0:ℝ) < n := by exact_mod_cast hn
      rw [(steps_int hn (hz n)).2, thirds_int, sum_div]
      refine le_trans (le_of_eq (sum_congr rfl fun q hq => ?_)) (gapN_sum hn)
      rw [gapD, ite_eq_left (mem_spots.mp hq)]; field_simp)
    (fun p hp => by
      refine (gapD_tendsto hp.1 hp.2.1 hp.2.2).1.congr fun n => ?_
      simp only [steps, hp.1.le, hp.2.1.le, and_self, ite_true])
    (fun n => steps_meas n _)
    (hm.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd)))
    (fun n p => by unfold steps; split_ifs <;> simp [hA, hC0])
    (fun p hp => by
      have h1 := hl p.1 (p.1+p.2) hp.1 (by linarith [hp.2.1]) hp.2.2 _ _ (fl p.1 hp.1.le)
        ((fl p.1 hp.1.le).add (fl p.2 hp.2.1.le))
      refine h1.congr' ?_
      filter_upwards [(gapD_tendsto hp.1 hp.2.1 hp.2.2).2] with n hn
      simp only [steps, hp.1.le, hp.2.1.le, and_self, ite_true, A, hn]
      congr 1; push_cast; ring)
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have e : (fun p => steps n (gapD n) p * steps n (A n) p) =
      steps n fun i L => gapD n i L * A n i L := by
    funext p; unfold steps; split_ifs <;> simp
  rw [e, (steps_int hn fun i L h => by rw [hz n i L h, zero_mul]).2, sum_div]
  refine sum_congr rfl fun q hq => ?_
  have h := mem_spots.mp hq
  simp only [A]
  rw [gapD, ite_eq_left h, ite_eq_left h]
  field_simp

end OracleCount.WeakTrend
