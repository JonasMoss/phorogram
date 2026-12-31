module

public import H1Counts.Blocks
import Mathlib.Tactic

/-! # The path of the counts follows a given curve

`path_tube`: with a probability that is bounded from below the centered count path stays close to a
given Lipschitz curve over a stretch of fixed length. The bound depends on the curve only through its
Lipschitz constant. `track_law` adds linear growth on both sides. `zig` is a curve with peaks of
given heights at given times. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.SlopeNeeded
variable {n : ℕ} {T a b p d κ Λ H R : ℝ} {z Z : ℝ → ℝ}

theorem zone_mono {a' b' q : ℝ} {P Q : Batch → Prop} (h : ZoneSuccess n T a b q P) (hT : 0 < T)
    (h1 : a' ≤ a) (h2 : b ≤ b') (hPQ : ∀ w, P w → Q w) : ZoneSuccess n T a' b' q Q := by
  obtain ⟨E, he, hm, hE⟩ := h
  exact ⟨E, region_mono measurableSet_Ioc measurableSet_Ioc
    (Ioc_subset_Ioc (div_le_div_of_nonneg_right h1 hT.le) (div_le_div_of_nonneg_right h2 hT.le)) _ he,
    hm, fun w hw => hPQ w (hE w hw)⟩

/-- **The path follows a curve.** -/
theorem path_tube (hd : 0 < d) (hκ : 0 < κ) (hΛ : 0 < Λ) :
    ∃ q N : ℝ, 0 < q ∧ ∀ (n : ℕ) (T p : ℝ), 1 ≤ T → N ≤ T → (n:ℝ) = T^3 → 0 ≤ p → p+d ≤ T →
      ∀ z : ℝ → ℝ, (∀ s t, |z s - z t| ≤ Λ*|s-t|) → z p = 0 →
      ZoneSuccess n T p (p+d) q fun w => ∀ t ∈ Icc p (p+d),
        |batchZ n T w t - batchZ n T w p - z t| ≤ κ := by
  obtain ⟨K, hK⟩ := exists_nat_ge (4*Λ*d/κ)
  have hK0 : (0:ℝ) < K := lt_of_lt_of_le (by positivity) hK
  set b := d/K with hb
  have hb0 : 0 < b := by positivity
  have hbK : K*b = d := by rw [hb]; field_simp
  have hbκ : 2*(Λ*b) ≤ κ/2 := by
    rw [div_le_iff₀ hκ] at hK
    rw [hb, show 2*(Λ*(d/K)) = 2*Λ*d/K by ring, div_le_iff₀ hK0]; linarith
  obtain ⟨q, N, hq, h⟩ := linear_tube hb0 (show 0 < κ/2/K by positivity)
    (show 0 < Λ*b by positivity)
  refine ⟨q^K, N, by positivity, fun n T p hT1 hN hn hp hpd z hz hz0 => ?_⟩
  have hT : 0 < T := by linarith
  have key (j : ℕ) (hj : j ≤ K) : ZoneSuccess n T p (p+j*b) (q^j) fun w =>
      (∀ t ∈ Icc p (p+j*b), |batchZ n T w t - batchZ n T w p - z t| ≤ j*(κ/2/K) + 2*(Λ*b)) ∧
        |batchZ n T w (p+j*b) - batchZ n T w p - z (p+j*b)| ≤ j*(κ/2/K) := by
    induction j with
    | zero =>
      refine ⟨univ, @MeasurableSet.univ _ (_), by simp, fun w _ => ⟨fun t ht => ?_, by simp [hz0]⟩⟩
      have : t = p := le_antisymm (by simpa using ht.2) ht.1
      rw [this, hz0]; simp; positivity
    | succ j ih =>
      have hj1 : ((j+1:ℕ):ℝ) ≤ K := by exact_mod_cast hj
      have hj2 := mul_le_mul_of_nonneg_right hj1 hb0.le
      have hj0 : 0 ≤ (j:ℝ)*b := by positivity
      push_cast at hj2
      set s := p+j*b with hs
      have e : p+(j+1:ℕ)*b = s+b := by push_cast; ring
      have hy : |z (s+b) - z s| ≤ Λ*b := by
        refine (hz _ _).trans_eq ?_
        rw [add_sub_cancel_left, abs_of_pos hb0]
      have h1 : ZoneSuccess n T s (s+b) q _ :=
        h n T s (z (s+b) - z s) hT1 hN hn (by linarith) (by linarith) hy
      have h2 := (ih (by omega)).append h1 hT (by linarith) (by linarith) (by positivity)
      rw [e, pow_succ]
      refine zone_mono h2 hT le_rfl le_rfl fun w hw => ?_
      obtain ⟨⟨g1, g2⟩, g3⟩ := hw
      have e2 : ((j+1:ℕ):ℝ)*(κ/2/K) = j*(κ/2/K) + κ/2/K := by push_cast; ring
      have hc : 0 ≤ κ/2/K := by positivity
      rw [e2]
      constructor
      · intro t ht
        rcases le_total t s with hts | hts
        · linarith [g1 t ⟨ht.1, hts⟩]
        have k1 := g3.at_time hb0 ⟨hts, ht.2⟩
        have k2 : |z t - z s| ≤ Λ*b := (hz _ _).trans (mul_le_mul_of_nonneg_left (by
          rw [abs_of_nonneg (by linarith)]; linarith [ht.2]) hΛ.le)
        have k3 : |(t-s)/b*(z (s+b) - z s)| ≤ Λ*b := by
          rw [abs_mul, abs_of_nonneg (div_nonneg (by linarith) hb0.le)]
          refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans hy
          rw [div_le_one hb0]; linarith [ht.2]
        rw [abs_le] at k1 k2 k3 g2 ⊢
        constructor <;> linarith
      · have k1 := g3.at_time hb0 (t := s+b) ⟨by linarith, le_rfl⟩
        rw [add_sub_cancel_left, div_self hb0.ne', one_mul] at k1
        rw [abs_le] at k1 g2 ⊢
        constructor <;> linarith
  have h1 := key K le_rfl
  rw [hbK] at h1
  refine zone_mono h1 hT le_rfl le_rfl fun w hw t ht => (hw.1 t ht).trans ?_
  rw [mul_div_cancel₀ _ hK0.ne']; linarith

/-- The path Z follows the curve z from p to p+d and grows at most linearly outside. -/
structure Track (Z z : ℝ → ℝ) (p d κ H u v : ℝ) : Prop where
  tube : ∀ t ∈ Icc p (p+d), |Z t - Z p - z t| ≤ κ
  left : ∀ t ∈ Icc u p, |Z t - Z p| ≤ H + (p-t)
  right : ∀ t ∈ Icc (p+d) v, |Z t - Z (p+d)| ≤ H + (t-(p+d))

/-- With a global bound for the increments the linear growth holds everywhere. -/
theorem Track.extend (h : Track Z z p d κ H (p-R) (p+d+R)) (hH : 0 ≤ H) (hp : 0 ≤ p) (hd : 0 ≤ d)
    (hpd : p+d ≤ T) (hg : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T, |Z s - Z t| ≤ R) :
    Track Z z p d κ H 0 T := by
  refine ⟨h.tube, fun t ht => ?_, fun t ht => ?_⟩
  · rcases le_total (p-R) t with h1 | h1
    · exact h.left t ⟨h1, ht.2⟩
    · linarith [hg t ⟨ht.1, by linarith [ht.2]⟩ p ⟨hp, by linarith⟩]
  · rcases le_total t (p+d+R) with h1 | h1
    · exact h.right t ⟨ht.1, h1⟩
    · linarith [hg t ⟨by linarith [ht.1], ht.2⟩ (p+d) ⟨by linarith, hpd⟩]

/-- **The law of one window.** -/
theorem track_law : ∃ H : ℝ, 0 ≤ H ∧ ∀ d κ Λ : ℝ, 0 < d → 0 < κ → 0 < Λ →
    ∃ q N : ℝ, 0 < q ∧ q ≤ 1 ∧ ∀ (n : ℕ) (T R p : ℝ), 1 ≤ T → N ≤ T → (n:ℝ) = T^3 → 0 < R →
      0 ≤ p-R → p+d+R ≤ T → ∀ z : ℝ → ℝ, (∀ s t, |z s - z t| ≤ Λ*|s-t|) → z p = 0 →
      ZoneSuccess n T (p-R) (p+d+R) q fun w => Track (batchZ n T w) z p d κ H (p-R) (p+d+R) := by
  obtain ⟨H, hH, hg⟩ := zone_guard
  refine ⟨H, hH, fun d κ Λ hd hκ hΛ => ?_⟩
  obtain ⟨q, N, hq, h⟩ := path_tube hd hκ hΛ
  refine ⟨min 1 (1/2*q*(1/2)), N, by positivity, min_le_left _ _,
    fun n T R p hT1 hN hn hR hl hr z hz hz0 => ?_⟩
  have hT : 0 < T := by linarith
  have h1 : ZoneSuccess n T (p-R) p (1/2) _ := hg n T (p-R) p p hT1 hn hl (by linarith)
    (by linarith) ⟨by linarith, le_rfl⟩
  have h3 : ZoneSuccess n T (p+d) (p+d+R) (1/2) _ := hg n T (p+d) (p+d+R) (p+d) hT1 hn
    (by linarith) (by linarith) hr ⟨le_rfl, by linarith⟩
  have h2 := h n T p hT1 hN hn (by linarith) (by linarith) z hz hz0
  obtain ⟨E, e1, e2, e3⟩ := (h1.append h2 hT (by linarith) (by linarith) (by norm_num)).append h3 hT
    (by linarith) (by linarith) (by positivity)
  refine ⟨E, e1, (min_le_right _ _).trans e2, fun w hw => ?_⟩
  obtain ⟨⟨g1, g2⟩, g3⟩ := e3 w hw
  refine ⟨g2, fun t ht => (g1 t ht).trans_eq ?_, fun t ht => (g3 t ht).trans_eq ?_⟩
  · rw [abs_of_nonpos (by linarith [ht.2])]; ring
  · rw [abs_of_nonneg (by linarith [ht.1])]

/-! ### A curve with given peaks -/

def hat (u : ℝ) : ℝ := max 0 (1-|u|)

theorem hat_nonneg (u : ℝ) : 0 ≤ hat u := le_max_left _ _

theorem hat_le (u : ℝ) : hat u ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg u])

theorem hat_zero {u : ℝ} (h : 1 ≤ |u|) : hat u = 0 := max_eq_left (by linarith)

theorem hat_lip (u v : ℝ) : |hat u - hat v| ≤ |u-v| := by
  unfold hat
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_ |>.trans (abs_abs_sub_abs_le_abs_sub u v)
  rw [abs_sub_comm, show 1-|v| - (1-|u|) = |u|-|v| by ring]

/-- Peaks of heights c j and half width ω at the times s j. -/
def zig (M : ℕ) (s c : ℕ → ℝ) (ω t : ℝ) : ℝ := ∑ j ∈ Finset.range M, c j*hat ((t-s j)/ω)

variable {M : ℕ} {s c : ℕ → ℝ} {ω Γ t : ℝ}

theorem zig_lip (hω : 0 < ω) (hc : ∀ j < M, |c j| ≤ Γ) (t u : ℝ) :
    |zig M s c ω t - zig M s c ω u| ≤ M*Γ/ω*|t-u| := by
  rw [zig, zig, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h (j) (hj : j ∈ Finset.range M) :
      |c j*hat ((t-s j)/ω) - c j*hat ((u-s j)/ω)| ≤ Γ*(|t-u|/ω) := by
    have hj' := hc j (Finset.mem_range.mp hj)
    rw [← mul_sub, abs_mul]
    refine mul_le_mul hj' ((hat_lip _ _).trans_eq ?_) (abs_nonneg _) ((abs_nonneg _).trans hj')
    rw [← sub_div, abs_div, abs_of_pos hω]; congr 2; ring
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private theorem hat_far {x : ℝ} (hω : 0 < ω) (h : ω ≤ |x|) : hat (x/ω) = 0 :=
  hat_zero (by rwa [abs_div, abs_of_pos hω, one_le_div hω])

theorem zig_zero (hω : 0 < ω) (h : ∀ j < M, ω ≤ |t-s j|) : zig M s c ω t = 0 :=
  Finset.sum_eq_zero fun j hj => by rw [hat_far hω (h j (Finset.mem_range.mp hj)), mul_zero]

theorem zig_one (hω : 0 < ω) {j : ℕ} (hj : j < M) (h : ∀ i < M, i ≠ j → ω ≤ |t-s i|) :
    zig M s c ω t = c j*hat ((t-s j)/ω) :=
  Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj) fun i hi hij => by
    rw [hat_far hω (h i (Finset.mem_range.mp hi) hij), mul_zero]

theorem zig_peak (hω : 0 < ω) (hs : ∀ i < M, ∀ j < M, i ≠ j → 2*ω ≤ |s i-s j|) {j : ℕ}
    (hj : j < M) : zig M s c ω (s j) = c j := by
  rw [zig_one hω hj fun i hi hij => by
    rw [abs_sub_comm]; linarith [hs i hi j hj hij]]
  simp [hat]

theorem zig_bound (hω : 0 < ω) (hΓ : 0 ≤ Γ) (hc : ∀ j < M, |c j| ≤ Γ)
    (hs : ∀ i < M, ∀ j < M, i ≠ j → 2*ω ≤ |s i-s j|) (t : ℝ) : |zig M s c ω t| ≤ Γ := by
  by_cases h : ∃ j < M, |t-s j| < ω
  · obtain ⟨j, hj, h1⟩ := h
    rw [zig_one hω hj fun i hi hij => ?_, abs_mul, abs_of_nonneg (hat_nonneg _)]
    · exact (mul_le_of_le_one_right (abs_nonneg _) (hat_le _)).trans (hc j hj)
    · have := hs i hi j hj hij
      have h2 := abs_sub_le (s i) t (s j)
      rw [abs_sub_comm (s i) t] at h2
      linarith
  · push Not at h
    rw [zig_zero hω h, abs_zero]; exact hΓ

end OracleCount.SlopeNeeded
