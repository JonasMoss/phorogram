module

public import TameBins.ZoneMapFit
import Mathlib.Tactic

/-!
# A zone is a part of a density of one class

`zoneMap`: with `a₀ = f b` and `n' = ⌊384 n a₀²/s⌋` the map `x ↦ σ (x - a)`, `σ = n a₀/n'`, takes the
zone `[a,b]` to `[0,v]` with `v ≤ 1/64`, and `f / a₀` to a function with values in `[1/4,4]`, slopes
between 192 and 3072, and the value 1 at `v`. `exists_fit` continues it to a density on `[0,1]`.
-/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace TameBins.Zone
open OracleCount (H1Density)
open OracleCount.CLT
namespace Map

variable {f : ℝ → ℝ} {φ s a b : ℝ}

/-- A zone has the Lipschitz constant `8s`. -/
theorem zone_lip (h : IsZone f φ s a b) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hxy : x ≤ y) : s * (y - x) ≤ |f y - f x| ∧ |f y - f x| ≤ 8 * s * (y - x) := by
  have h0 := mul_nonneg h.slope_pos.le (sub_nonneg.2 hxy)
  rcases h.slope with k | k
  · obtain ⟨k1, k2⟩ := k x hx y hy hxy
    rw [abs_of_nonneg (by linarith)]; exact ⟨k1, k2⟩
  · obtain ⟨k1, k2⟩ := k x hx y hy hxy
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact ⟨k1, k2⟩

theorem zone_cont (h : IsZone f φ s a b) : ContinuousOn f (Icc a b) := by
  have h0 := h.slope_pos
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨8 * s, by positivity⟩) fun x hx y hy => ?_).continuousOn
  change |f x - f y| ≤ 8 * s * |x - y|
  rcases le_total x y with k | k
  · rw [abs_sub_comm, abs_sub_comm x, abs_of_nonneg (sub_nonneg.2 k)]
    exact (zone_lip h hx hy k).2
  · rw [abs_of_nonneg (sub_nonneg.2 k)]; exact (zone_lip h hy hx k).2

/-- The numbers `n'` and `σ`. -/
theorem exists_size {n : ℕ} {a₀ : ℝ} (hn : 0 < n) (hs : 0 < s) (h0 : 0 < a₀) (h1 : φ / 4 ≤ a₀)
    (h2 : a₀ ≤ φ) (hQ : s ≤ n * φ ^ 2) : ∃ (n' : ℕ) (σ : ℝ), 0 < n' ∧ 0 < σ ∧ n' * σ = n * a₀ ∧
      192 * (n * a₀ ^ 2) ≤ n' * s ∧ n' * s ≤ 384 * (n * a₀ ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set x := 384 * (n * a₀ ^ 2) / s with hx
  have h3 : 24 ≤ x := by
    rw [hx, le_div_iff₀ hs]
    have : (φ / 4) ^ 2 ≤ a₀ ^ 2 := by
      have : 0 < φ := by linarith
      gcongr
    nlinarith
  have h4 : x * s = 384 * (n * a₀ ^ 2) := div_mul_cancel₀ _ hs.ne'
  have h5 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have h6 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have h7 : (0 : ℝ) < ⌊x⌋₊ := by linarith
  refine ⟨⌊x⌋₊, n * a₀ / ⌊x⌋₊, by exact_mod_cast h7, by positivity, by field_simp, ?_, ?_⟩
  · nlinarith
  · nlinarith

end Map

/-- **A zone is a part of a density of one class.** -/
theorem zoneMap : ZoneMap := by
  refine ⟨1 / 4, 4, 3072, 1 / 8, 1 / 64, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun f φ s a b n hn h hK => ?_⟩
  have hs := h.slope_pos
  have hφ := h.pos
  have hab := h.lt
  have ma : a ∈ Icc a b := left_mem_Icc.2 hab.le
  have mb : b ∈ Icc a b := right_mem_Icc.2 hab.le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have a1 := h.low b mb
  have a2 := h.top b mb
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = f b := ⟨_, rfl⟩
  rw [← ha₀] at a1 a2
  have h0 : 0 < a₀ := by linarith
  -- the length of the zone
  have k1 : s * (b - a) ≤ 3 / 4 * φ := by
    refine (Map.zone_lip h ma mb hab.le).1.trans (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [h.low a ma, h.top a ma, h.low b mb, h.top b mb]
  have hU := unit_pos hn hφ hs
  have k2 := cube_eq hn hφ hs a b
  rw [Long.cube] at k2
  have hK0 : 0 < units n φ s a b := by linarith
  have k3 : units n φ s a b ^ 3 * s ≤ n * φ ^ 2 := by
    rw [← k2]
    have e : n * s ^ 2 * (b - a) ^ 3 / φ * s = n * (s * (b - a)) ^ 3 / φ := by ring
    rw [e, div_le_iff₀ hφ]
    have : (s * (b - a)) ^ 3 ≤ (3 / 4 * φ) ^ 3 :=
      pow_le_pow_left₀ (mul_nonneg hs.le (sub_pos.2 hab).le) k1 3
    have h3 : (3 / 4 * φ) ^ 3 ≤ φ ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    calc _ ≤ n * φ ^ 3 := mul_le_mul_of_nonneg_left (this.trans h3) hn'.le
      _ = _ := by ring
  have hQ : s ≤ n * φ ^ 2 := by
    refine le_trans ?_ k3
    have : 1 ≤ units n φ s a b ^ 3 := one_le_pow₀ hK
    nlinarith
  obtain ⟨n', σ, m0, hσ, m1, m2, m3⟩ := Map.exists_size hn hs h0 a1 a2 hQ
  have m0' : (0 : ℝ) < n' := by exact_mod_cast m0
  obtain ⟨v, hv⟩ : ∃ v, v = σ * (b - a) := ⟨_, rfl⟩
  have hv0 : 0 < v := hv ▸ mul_pos hσ (sub_pos.2 hab)
  -- the slopes in the new units
  have s1 : 192 * (a₀ * σ) ≤ s := by
    refine le_of_mul_le_mul_left ?_ m0'
    calc n' * (192 * (a₀ * σ)) = 192 * a₀ * (n' * σ) := by ring
      _ = 192 * (n * a₀ ^ 2) := by rw [m1]; ring
      _ ≤ _ := m2
  have s2 : s ≤ 384 * (a₀ * σ) := by
    refine le_of_mul_le_mul_left ?_ m0'
    calc n' * s ≤ _ := m3
      _ = 384 * a₀ * (n * a₀) := by ring
      _ = _ := by rw [← m1]; ring
  have hv1 : v ≤ 1 / 64 := by
    have h3 : s * (b - a) ≤ 3 * a₀ := by linarith
    have h4 : 192 * (a₀ * σ) * (b - a) ≤ s * (b - a) :=
      mul_le_mul_of_nonneg_right s1 (sub_pos.2 hab).le
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 192 * a₀)
    rw [hv]; linarith
  -- the function on `[0,v]`
  let G (y : ℝ) : ℝ := f (max a (min b (a + y / σ))) / a₀
  have hG : Continuous G := by
    refine Continuous.div_const ((Map.zone_cont h).comp_continuous (by fun_prop) fun y => ?_) _
    exact ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hy (y : ℝ) (hy : y ∈ Icc 0 v) : a + y / σ ∈ Icc a b := by
    have h3 : y / σ ≤ b - a := by rw [div_le_iff₀ hσ, mul_comm, ← hv]; exact hy.2
    exact ⟨le_add_of_nonneg_right (div_nonneg hy.1 hσ.le), by linarith⟩
  have hGe (y : ℝ) (hy' : y ∈ Icc 0 v) : G y = f (a + y / σ) / a₀ := by
    simp only [G]; rw [min_eq_right (hy y hy').2, max_eq_right (hy y hy').1]
  have hst : SteepOn 3072 G 0 v := by
    have key {x y X : ℝ} (hxy : x ≤ y) (h3 : s * (a + y / σ - (a + x / σ)) ≤ X)
        (h4 : X ≤ 8 * s * (a + y / σ - (a + x / σ))) :
        (y - x) / 3072 ≤ X / a₀ ∧ X / a₀ ≤ 3072 * (y - x) := by
      obtain ⟨d, hd⟩ : ∃ d, d = (y - x) / σ := ⟨_, rfl⟩
      have e : a + y / σ - (a + x / σ) = d := by rw [hd]; ring
      have e' : y - x = d * σ := by rw [hd]; field_simp
      have hd0 : 0 ≤ d := hd ▸ div_nonneg (sub_nonneg.2 hxy) hσ.le
      have p1 := mul_le_mul_of_nonneg_right s1 hd0
      have p2 := mul_le_mul_of_nonneg_right s2 hd0
      have p3 : 0 ≤ a₀ * σ * d := by positivity
      rw [e] at h3 h4
      rw [e', le_div_iff₀ h0, div_le_iff₀ h0]
      constructor <;> linarith
    refine h.slope.imp (fun k x y hx hxy hy' => ?_) fun k x y hx hxy hy' => ?_
    all_goals
      have hx' : x ∈ Icc 0 v := ⟨hx, hxy.trans hy'⟩
      have hy' : y ∈ Icc 0 v := ⟨hx.trans hxy, hy'⟩
      have k1 := k _ (hy x hx') _ (hy y hy') (by gcongr)
      simp only [hGe x hx', hGe y hy']
    · rw [← sub_div]; exact key hxy k1.1 k1.2
    · rw [show -(f (a + y / σ) / a₀) - -(f (a + x / σ) / a₀) =
        (f (a + x / σ) - f (a + y / σ)) / a₀ by ring]
      exact key hxy k1.1 k1.2
  obtain ⟨g, g1, g2, g3, g4, g5⟩ := Map.exists_fit hG hv0 hv1 (fun x hx => by
      rw [hGe x hx, le_div_iff₀ h0, div_le_iff₀ h0]
      constructor <;> linarith [h.low _ (hy x hx), h.top _ (hy x hx)])
    (by rw [hGe v ⟨hv0.le, le_rfl⟩, hv, mul_div_cancel_left₀ _ hσ.ne', add_sub_cancel, ← ha₀,
      div_self h0.ne']) hst
  have hT : 0 < (n' : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos m0' _
  have eT : ((n' : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = n' := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul m0'.le]; norm_num
  have eU : unit n φ s ^ 3 = φ / (n * s ^ 2) := by
    rw [unit, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  -- the unit in the new units
  have eq3 : (σ * unit n φ s * (n' : ℝ) ^ (1 / 3 : ℝ)) ^ 3 * (a₀ * (n' * s) ^ 2) =
      φ * (n * a₀ ^ 2) ^ 2 := by
    rw [mul_pow, mul_pow, eT, eU]
    have : σ = n * a₀ / n' := by rw [← m1]; field_simp
    rw [this]; field_simp
  have hx0 : 0 < n * a₀ ^ 2 := by positivity
  refine ⟨g, n', -(σ * a), σ, g2, g1, g3, g4, m0, hσ, by linarith, ?_, fun x hx => ?_, ?_, ?_, ?_⟩
  · rw [show -(σ * a) + σ * b = v by rw [hv]; ring]; linarith
  · have e : -(σ * a) + σ * x = σ * (x - a) := by ring
    have hx' : σ * (x - a) ∈ Icc 0 v := by
      rw [hv]
      exact ⟨mul_nonneg hσ.le (by linarith [hx.1]), by gcongr; exact hx.2⟩
    rw [e, g5 _ hx', hGe _ hx', mul_div_cancel_left₀ _ hσ.ne', add_sub_cancel, m1]
    field_simp
  · refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < a₀ * (n' * s) ^ 2)
    rw [eq3]
    calc _ ≤ (1 / 64) ^ 3 * (a₀ * (384 * (n * a₀ ^ 2)) ^ 2) := by gcongr
      _ = 9 / 16 * (a₀ * (n * a₀ ^ 2) ^ 2) := by ring
      _ ≤ 1 * (φ * (n * a₀ ^ 2) ^ 2) := by gcongr; norm_num
      _ = _ := one_mul _
  · refine le_of_pow_le_pow_left₀ three_ne_zero zero_le_one ?_
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < a₀ * (n' * s) ^ 2)
    rw [eq3]
    calc _ ≤ (4 * a₀) * (n * a₀ ^ 2) ^ 2 := by gcongr; linarith
      _ ≤ 1 ^ 3 * (a₀ * (192 * (n * a₀ ^ 2)) ^ 2) := by
        have : 0 ≤ a₀ * (n * a₀ ^ 2) ^ 2 := by positivity
        linarith
      _ ≤ _ := by gcongr
  · refine le_of_pow_le_pow_left₀ three_ne_zero hT.le ?_
    rw [eT, mul_pow]
    refine le_of_mul_le_mul_right ?_ hs
    have : φ ^ 2 ≤ (4 * a₀) ^ 2 := by gcongr; linarith
    have h5 : n * φ ^ 2 ≤ n * (4 * a₀) ^ 2 := by gcongr
    linarith

end TameBins.Zone
