module

public import RegularSecond.Sharp.Rate

/-! # The gain for all large samples -/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond

theorem grids_shrink {𝒢 : Set (ℝ × ℝ)} (h𝒢 : 𝒢 ∈ ({freeGrids, fixedGrids} : Set (Set (ℝ × ℝ))))
    {h a : ℝ} (hG : (h, a) ∈ 𝒢) : 0 < h ∧ ∀ t, 0 ≤ t →
      (h / (1 + t * h), a / (1 + t * h)) ∈ 𝒢 := by
  rcases h𝒢 with h1 | h1
  · subst h1
    have hh : 0 < h := hG
    exact ⟨hh, fun t ht => (by positivity : 0 < h / (1 + t * h))⟩
  · rw [mem_singleton_iff.mp h1] at hG ⊢
    obtain ⟨hh, ha⟩ := hG
    have hh : 0 < h := hh
    have ha : a = 0 := ha
    exact ⟨hh, fun t ht => ⟨(by positivity : 0 < h / (1 + t * h)), by simp [ha]⟩⟩

theorem exists_near_min {𝒢 : Set (ℝ × ℝ)}
    (h𝒢 : 𝒢 ∈ ({freeGrids, fixedGrids} : Set (Set (ℝ × ℝ)))) (f : ℝ → ℝ) (n : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ h a, (h, a) ∈ 𝒢 ∧ risk f n h a ≤ bestRisk 𝒢 f n + ε := by
  have : Nonempty 𝒢 := ⟨⟨(1, 0), one_mem_grids h𝒢 one_pos⟩⟩
  obtain ⟨⟨⟨h, a⟩, hG⟩, h1⟩ := exists_lt_of_ciInf_lt
    (show (⨅ G : 𝒢, risk f n G.1.1 G.1.2) < bestRisk 𝒢 f n + ε by unfold bestRisk; linarith)
  exact ⟨h, a, hG, h1.le⟩

/-- Two to the power of a power beats every power. -/
theorem tiny {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℝ in atTop, (1/2 : ℝ) ^ ⌊m ^ δ⌋₊ * m ^ 35 ≤ 1 := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (35 / δ) (log 2)
    (log_pos one_lt_two)).comp (tendsto_rpow_atTop hδ)
  filter_upwards [h1.eventually_lt_const (by norm_num : (0:ℝ) < 1/2), eventually_gt_atTop 0]
    with m hm m0
  simp only [Function.comp] at hm
  rw [← rpow_mul m0.le, show δ * (35 / δ) = (35:ℕ) by field_simp; norm_num, rpow_natCast] at hm
  have h2 : (1/2 : ℝ) ^ ⌊m ^ δ⌋₊ ≤ 2 * exp (-log 2 * m ^ δ) := by
    have h3 : m ^ δ - 1 ≤ ⌊m ^ δ⌋₊ := (Nat.sub_one_lt_floor _).le
    calc (1/2 : ℝ) ^ ⌊m ^ δ⌋₊ = (1/2 : ℝ) ^ ((⌊m ^ δ⌋₊ : ℕ) : ℝ) := (rpow_natCast _ _).symm
      _ ≤ (1/2 : ℝ) ^ (m ^ δ - 1) :=
        rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h3
      _ = _ := by
        rw [rpow_sub (by norm_num), rpow_one, rpow_def_of_pos (by norm_num), one_div, log_inv]
        ring
  have h4 : 0 < m ^ 35 := by positivity
  nlinarith

theorem Layout.gain_eventually (L : Layout) {c₀ γ δ : ℝ} (H : L.Growth c₀ γ δ) :
    ∀ 𝒢 ∈ ({freeGrids, fixedGrids} : Set (Set (ℝ × ℝ))),
      ∀ᶠ n : ℕ in atTop, (n:ℝ) ^ (-(5/6) + γ / 24) ≤ gain 𝒢 L.f n := by
  intro 𝒢 h𝒢
  obtain ⟨c₁, C, hc, hC, hloc⟩ := L.localize
  have hγ := H.γ_pos
  have hm : Tendsto (fun n : ℕ => (n:ℝ) ^ (1/12 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hC0 : 0 < √C := sqrt_pos.mpr hC
  have hc0 := H.c_pos
  set A := c₀ / (4800 * √C) with hA
  have hA0 : 0 < A := by positivity
  set B := 7200 * C ^ 3 + 2 with hB
  have hp0 : ∀ᶠ j in atTop, L.p j ≤ 1/2 :=
    (L.mass.summable.tendsto_atTop_zero.eventually_lt_const (by norm_num)).mono fun _ h => h.le
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hp0
  have hγ2 := tendsto_rpow_atTop (half_pos hγ)
  filter_upwards [hloc, eventually_ge_atTop 1, hm.eventually (tiny H.δ_pos),
    hm.eventually_ge_atTop 200, hm.eventually_ge_atTop (1 / c₁), hm.eventually_ge_atTop C,
    hm.eventually_ge_atTop (1 / c₀), hm.eventually_ge_atTop (J:ℝ), hm.eventually_ge_atTop B,
    (hγ2.comp hm).eventually_ge_atTop (2 / A)] with n h1 hn h2 h3 h4 h5 h6 h7 h8 h9
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set m := (n:ℝ) ^ (1/12 : ℝ) with hmd
  have m0 : 0 < m := by positivity
  have hnm : (n:ℝ) = m ^ 12 := by rw [hmd, ← rpow_natCast, ← rpow_mul hn0.le]; norm_num
  have ht : (n:ℝ) ^ (-(1/3) : ℝ) = (m ^ 4)⁻¹ := by
    rw [hmd, ← rpow_natCast, ← rpow_mul hn0.le, ← rpow_neg hn0.le]; norm_num
  obtain ⟨h, a, hG, hr⟩ := exists_near_min h𝒢 L.f n (by positivity : 0 < 1 / (n:ℝ))
  obtain ⟨hh, hshr⟩ := grids_shrink h𝒢 hG
  obtain ⟨b1, b2⟩ := h1 𝒢 h𝒢 h a hh hr
  rw [ht] at b1 b2
  have key := L.gain_at H (K := ⌈m⌉₊) (g := ⌊m ^ δ⌋₊) hshr hnm h3 (Nat.le_ceil m)
    ((Nat.ceil_lt_add_one m0.le).le.trans (by linarith)) (Nat.floor_le (by positivity)) h2
    (fun j hj => hJ j ((Nat.cast_le (α := ℝ)).mp
      (h7.trans ((Nat.le_ceil m).trans (Nat.cast_le.mpr hj)))))
    hc hC b1 b2 h4 h5 h6 hr
  refine le_trans ?_ key
  have e1 : (n:ℝ) ^ (-(5/6) + γ / 24) = m ^ (γ / 2) * (m ^ 10)⁻¹ := by
    rw [← rpow_natCast, ← rpow_neg m0.le, ← rpow_add m0, hmd, ← rpow_mul hn0.le]
    congr 1; push_cast; ring
  have e2 : m ^ γ = m ^ (γ / 2) * m ^ (γ / 2) := by rw [← rpow_add m0]; congr 1; ring
  have e3 : B * (m ^ 11)⁻¹ ≤ (m ^ 10)⁻¹ := by
    calc _ ≤ m * (m ^ 11)⁻¹ := by gcongr
      _ = _ := by field_simp
  have h9 : 2 / A ≤ m ^ (γ / 2) := h9
  have e4 : 2 ≤ A * m ^ (γ / 2) := by rw [div_le_iff₀ hA0] at h9; linarith
  have e5 : 1 ≤ m ^ (γ / 2) := one_le_rpow (by linarith) (by positivity)
  have e6 : 0 < (m ^ 10)⁻¹ := by positivity
  rw [e1, e2]
  have e7 : m ^ (γ / 2) + 1 ≤ A * (m ^ (γ / 2) * m ^ (γ / 2)) := by nlinarith
  nlinarith

end OracleCount.RegularSecond
