module

public import CountClt.PiecesFill
public import CountClt.LimitZoom
import CountClt.Envelope
import Mathlib.Tactic

/-! # The density near a critical point, in other units

Let x₀ be a critical point of order α, and let ϑ_j = ϑ₀/2^j. In units s_j = f(x₀)/⌈2^(αj)⌉ the zone
of radius ϑ_j around x₀ is a part of a density g_j on [0,1] (`exists_shell_density`). All g_j have
the same bounds, and every bin with a point of distance at least s_j ϑ_{j+2} from the centre has a
steep part, with constants that do not depend on j. The two parts of the zone at distance at least
ϑ_{j+1} are parts of densities that are steep in this sense everywhere. The rest of [0,1] is filled
with `exists_fill` (`exists_patch`). -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open SharpRisk

variable {f g : ℝ → ℝ} {a b c d p q s t v S Λ κ α ϑ ϑ₀ x₀ : ℝ}

/-- **A part of a density in other units.** The part of f/v on [c,d] is moved by x ↦ t + s x, and
the rest of [0,1] is filled. -/
theorem exists_patch (hf : Continuous f) (hs : 0 < s) (hcd : c < d) (hc : 1/4 ≤ t + s*c)
    (hd : t + s*d ≤ 3/4) (hlen : s*(d-c) ≤ 1/4) (hv : ∀ x ∈ Icc c d, |f x/v - 1| ≤ 1/32) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x ∈ Icc c d, g (t + s*x) = f x/v) ∧
      (∀ y ∈ Icc (0:ℝ) 1, 1/4 ≤ g y ∧ g y ≤ 7/4) ∧ (∫ y in (0:ℝ)..1, g y) = 1 ∧
      LipOn 6 g 0 (t + s*c) ∧ LipOn 6 g (t + s*d) 1 ∧ ∃ P : Finset ℝ, P.card ≤ 6 ∧
        ∀ p q, 0 ≤ p → p < q → q ≤ 1 → (∀ a ∈ P, a ∉ Ioo p q) →
          SteepOn 6 g p q ∨ t + s*c ≤ p ∧ q ≤ t + s*d := by
  obtain ⟨u, hu⟩ : ∃ u, u = t + s*c := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = t + s*d := ⟨_, rfl⟩
  rw [← hu] at hc
  rw [← hw] at hd
  have huw : u < w := by
    have := mul_lt_mul_of_pos_left hcd hs; linarith
  have hlen' : w - u ≤ 1/4 := by rw [hu, hw]; linarith
  let g0 (y : ℝ) : ℝ := f ((y-t)/s)/v
  have h0 : Continuous g0 := by fun_prop
  have back (y : ℝ) (hy : y ∈ Icc u w) : (y-t)/s ∈ Icc c d := by
    constructor
    · rw [le_div_iff₀ hs]; linarith [hy.1]
    · rw [div_le_iff₀ hs]; linarith [hy.2]
  have near (y : ℝ) (hy : y ∈ Icc u w) : |g0 y - 1| ≤ 1/32 := hv _ (back y hy)
  set I := ∫ y in u..w, g0 y
  have hI : |I/(w-u) - 1| ≤ 1/32 := mean_near h0 huw near
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (1-I)/(1-(w-u)) := ⟨_, rfl⟩
  have hμ1 : |μ - 1| ≤ 1/32 := by
    have h1 : 0 < w - u := by linarith
    have h2 : 0 < 1 - (w-u) := by linarith
    have h3 := abs_le.mp hI
    have h4 : (-(1/32)+1)*(w-u) ≤ I := by rw [← le_div_iff₀ h1]; linarith [h3.1]
    have h5 : I ≤ (1/32+1)*(w-u) := by rw [← div_le_iff₀ h1]; linarith [h3.2]
    rw [hμ, abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ h2]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ h2]; linarith
  have end' (y : ℝ) (hy : y ∈ Icc u w) : |g0 y - μ| ≤ 1/4/4 := by
    have h1 := abs_le.mp (near y hy)
    have h2 := abs_le.mp hμ1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hz : |μ - μ| ≤ 1/4/4 := by rw [sub_self, abs_zero]; norm_num
  obtain ⟨φ, a1, -, a3, a4, a5, a6⟩ := exists_fill (u := 0) (v := u) (by linarith)
    (show (0:ℝ) < 1/4 by norm_num) hz (end' u ⟨le_rfl, huw.le⟩)
  obtain ⟨ψ, b1, b2, -, b4, b5, b6⟩ := exists_fill (u := w) (v := 1) (by linarith)
    (show (0:ℝ) < 1/4 by norm_num) (end' w ⟨huw.le, le_rfl⟩) hz
  obtain ⟨a7, a8⟩ := a6 6 (by rw [div_le_iff₀ (by linarith)]; linarith)
    (by rw [div_le_iff₀ (by norm_num)]; linarith)
  obtain ⟨b7, b8⟩ := b6 6 (by rw [div_le_iff₀ (by linarith)]; linarith)
    (by rw [div_le_iff₀ (by norm_num)]; linarith)
  let g := splice φ (splice g0 ψ w) u
  have e2 : φ u = splice g0 ψ w u := by rw [splice_left huw.le, a3]
  have g1 (x : ℝ) (hx : x ≤ u) : g x = φ x := splice_left hx
  have g2 (x : ℝ) (hx : x ∈ Icc u w) : g x = g0 x := by
    simp only [g]; rw [splice_right e2 hx.1, splice_left hx.2]
  have g3 (x : ℝ) (hx : w ≤ x) : g x = ψ x := by
    simp only [g]; rw [splice_right e2 (huw.le.trans hx), splice_right b2.symm hx]
  have hg : Continuous g := splice_cont a1 (splice_cont h0 b1 b2.symm) e2
  have hμ2 := abs_le.mp hμ1
  rw [← hu, ← hw]
  refine ⟨g, hg, fun x hx => ?_, fun y hy => ?_, ?_, a7.congr fun x hx => g1 x hx.2,
    b7.congr fun x hx => g3 x hx.1, {u, w, 0 + (u-0)/3, 0 + 2*((u-0)/3), w + (1-w)/3,
      w + 2*((1-w)/3)}, Finset.card_le_six, fun p q hp hpq hq h => ?_⟩
  · have hx' : t + s*x ∈ Icc u w := by
      have h1 := mul_le_mul_of_nonneg_left hx.1 hs.le
      have h2 := mul_le_mul_of_nonneg_left hx.2 hs.le
      exact ⟨by linarith, by linarith⟩
    rw [g2 _ hx']
    simp only [g0]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hs.ne']
  · rcases le_total y u with h1 | h1
    · rw [g1 y h1]
      have := abs_le.mp (a5 y ⟨hy.1, h1⟩)
      exact ⟨by linarith, by linarith⟩
    rcases le_total w y with h2 | h2
    · rw [g3 y h2]
      have := abs_le.mp (b5 y ⟨h2, hy.2⟩)
      exact ⟨by linarith, by linarith⟩
    · rw [g2 y ⟨h1, h2⟩]
      have := abs_le.mp (near y ⟨h1, h2⟩)
      exact ⟨by linarith, by linarith⟩
  · have i1 : ∫ x in (0:ℝ)..u, g x = μ*(u-0) := by
      rw [← a4]
      exact intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le (by linarith)] at hx; exact g1 x hx.2
    have i2 : ∫ x in u..w, g x = I :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le huw.le] at hx; exact g2 x hx
    have i3 : ∫ x in w..1, g x = μ*(1-w) := by
      rw [← b4]
      exact intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le (by linarith)] at hx; exact g3 x hx.1
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 u)
      (hg.intervalIntegrable u 1), ← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable u w) (hg.intervalIntegrable w 1), i1, i2, i3]
    have h2 : 1 - (w-u) ≠ 0 := by linarith
    have : μ*(1-(w-u)) = 1 - I := by rw [hμ]; field_simp
    linarith
  · rcases le_or_gt q u with h1 | h1
    · exact .inl ((a8 p q hp hpq h1 (h _ (by simp)) (h _ (by simp))).congr fun x hx =>
        g1 x (hx.2.trans h1))
    have h2 : u ≤ p := by by_contra! h2; exact h u (by simp) ⟨h2, h1⟩
    rcases le_or_gt w p with h3 | h3
    · exact .inl ((b8 p q h3 hpq hq (h _ (by simp)) (h _ (by simp))).congr fun x hx =>
        g3 x (h3.trans hx.1))
    · refine .inr ⟨h2, ?_⟩
      by_contra! h4; exact h w (by simp) ⟨h3, h4⟩

/-! ### Slopes in other units -/

theorem PowerUp.sub (h : PowerUp Λ α x₀ f c d) (h1 : c ≤ p) (h2 : q ≤ d) :
    PowerUp Λ α x₀ f p q := fun x y hx hxy hy => h x y (h1.trans hx) hxy (hy.trans h2)

theorem PowerOn.sub (h : PowerOn Λ α x₀ f c d) (h1 : c ≤ p) (h2 : q ≤ d) :
    PowerOn Λ α x₀ f p q := h.imp (fun h => h.sub h1 h2) fun h => h.sub h1 h2

/-- The increments of f where the distance from x₀ is between a and b. -/
theorem PowerUp.size (h : PowerUp Λ α x₀ f c d) (hΛ : 0 < Λ) (hα : 0 < α) (ha : 0 ≤ a)
    (hs : ∀ x ∈ Icc c d, a ≤ |x - x₀| ∧ |x - x₀| ≤ b) {x y : ℝ} (hx : c ≤ x) (hxy : x ≤ y)
    (hy : y ≤ d) : a^α/Λ*(y-x) ≤ f y - f x ∧ f y - f x ≤ Λ*b^α*(y-x) := by
  have hI (c : ℝ) : ∫ _ in x..y, c = c*(y-x) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hc : Continuous fun t : ℝ => |t - x₀|^α :=
    (by fun_prop : Continuous fun t : ℝ => |t - x₀|).rpow_const fun _ => .inr hα.le
  have h1 := intervalIntegral.integral_mono_on (μ := volume) hxy
    (intervalIntegrable_const (c := a^α)) (hc.intervalIntegrable x y) fun t ht =>
      Real.rpow_le_rpow ha (hs t ⟨hx.trans ht.1, ht.2.trans hy⟩).1 hα.le
  have h2 := intervalIntegral.integral_mono_on (μ := volume) hxy (hc.intervalIntegrable x y)
    (intervalIntegrable_const (c := b^α)) fun t ht =>
      Real.rpow_le_rpow (abs_nonneg _) (hs t ⟨hx.trans ht.1, ht.2.trans hy⟩).2 hα.le
  rw [hI] at h1 h2
  obtain ⟨h3, h4⟩ := h x y hx hxy hy
  constructor
  · refine le_trans ?_ h3
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h1 hΛ.le
  · calc _ ≤ Λ*∫ t in x..y, |t - x₀|^α := h4
      _ ≤ Λ*(b^α*(y-x)) := mul_le_mul_of_nonneg_left h2 hΛ.le
      _ = _ := by ring

/-- The part of f in units s has the slopes of f divided by v s. -/
theorem steep_zoom {M : ℝ} (h : PowerOn Λ α x₀ f c d) (hΛ : 0 < Λ) (hα : 0 < α) (hs : 0 < s)
    (hv : 0 < v) (hg : ∀ x ∈ Icc c d, g (t + s*x) = f x/v) (ha : 0 ≤ a)
    (hsize : ∀ x ∈ Icc c d, a ≤ |x - x₀| ∧ |x - x₀| ≤ b) (h1 : 1/M ≤ a^α/(Λ*(v*s)))
    (h2 : Λ*b^α/(v*s) ≤ M) : SteepOn M g (t + s*c) (t + s*d) := by
  have key {F G : ℝ → ℝ} (hF : PowerUp Λ α x₀ F c d) (hG : ∀ x ∈ Icc c d, G (t + s*x) = F x/v) :
      UpOn M G (t + s*c) (t + s*d) := by
    intro x y hx hxy hy
    obtain ⟨x', rfl⟩ : ∃ x', x = t + s*x' := ⟨(x-t)/s, by field_simp; ring⟩
    obtain ⟨y', rfl⟩ : ∃ y', y = t + s*y' := ⟨(y-t)/s, by field_simp; ring⟩
    have hx' : c ≤ x' := le_of_mul_le_mul_left (by linarith) hs
    have hxy' : x' ≤ y' := le_of_mul_le_mul_left (by linarith) hs
    have hy' : y' ≤ d := le_of_mul_le_mul_left (by linarith) hs
    obtain ⟨h3, h4⟩ := hF.size hΛ hα ha hsize hx' hxy' hy'
    rw [hG x' ⟨hx', hxy'.trans hy'⟩, hG y' ⟨hx'.trans hxy', hy'⟩, ← sub_div,
      show t + s*y' - (t + s*x') = s*(y'-x') by ring]
    have h0 : 0 ≤ s*(y'-x') := mul_nonneg hs.le (by linarith)
    constructor
    · calc s*(y'-x')/M = 1/M*(s*(y'-x')) := by ring
        _ ≤ a^α/(Λ*(v*s))*(s*(y'-x')) := by gcongr
        _ = a^α/Λ*(y'-x')/v := by field_simp
        _ ≤ _ := by gcongr
    · calc (F y' - F x')/v ≤ Λ*b^α*(y'-x')/v := by gcongr
        _ = Λ*b^α/(v*s)*(s*(y'-x')) := by field_simp
        _ ≤ _ := by gcongr
  rcases h with h | h
  · exact .inl (key h hg)
  · exact .inr (key h fun x hx => by rw [hg x hx, neg_div])

/-- The Lipschitz constant in units s. -/
theorem lip_zoom {M : ℝ} (h : PowerOn Λ α x₀ f c d) (hΛ : 0 < Λ) (hα : 0 < α) (hs : 0 < s)
    (hv : 0 < v) (hg : ∀ x ∈ Icc c d, g (t + s*x) = f x/v)
    (hsize : ∀ x ∈ Icc c d, |x - x₀| ≤ b) (h2 : Λ*b^α/(v*s) ≤ M) :
    LipOn M g (t + s*c) (t + s*d) := by
  intro x y hx hxy hy
  obtain ⟨x', rfl⟩ : ∃ x', x = t + s*x' := ⟨(x-t)/s, by field_simp; ring⟩
  obtain ⟨y', rfl⟩ : ∃ y', y = t + s*y' := ⟨(y-t)/s, by field_simp; ring⟩
  have hx' : c ≤ x' := le_of_mul_le_mul_left (by linarith) hs
  have hxy' : x' ≤ y' := le_of_mul_le_mul_left (by linarith) hs
  have hy' : y' ≤ d := le_of_mul_le_mul_left (by linarith) hs
  have h0 : 0 ≤ s*(y'-x') := mul_nonneg hs.le (by linarith)
  have key : |f y' - f x'| ≤ Λ*b^α*(y'-x') := by
    have low : 0 ≤ (0:ℝ)^α/Λ*(y'-x') := by
      rw [Real.zero_rpow hα.ne']; simp
    rcases h with h | h
    · obtain ⟨h3, h4⟩ := h.size hΛ hα le_rfl (fun x hx => ⟨abs_nonneg _, hsize x hx⟩) hx' hxy' hy'
      exact abs_le.mpr ⟨by linarith, h4⟩
    · obtain ⟨h3, h4⟩ := h.size hΛ hα le_rfl (fun x hx => ⟨abs_nonneg _, hsize x hx⟩) hx' hxy' hy'
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hg x' ⟨hx', hxy'.trans hy'⟩, hg y' ⟨hx'.trans hxy', hy'⟩, ← sub_div,
    show t + s*y' - (t + s*x') = s*(y'-x') by ring, abs_div, abs_of_pos hv]
  calc |f y' - f x'|/v ≤ Λ*b^α*(y'-x')/v := by gcongr
    _ = Λ*b^α/(v*s)*(s*(y'-x')) := by field_simp
    _ ≤ _ := by gcongr

/-! ### The shells -/

/-- The factor of the sample size in shell j. -/
def shellM (α : ℝ) (j : ℕ) : ℕ := ⌈(2:ℝ)^(α*j)⌉₊

theorem shellM_pos (α : ℝ) (j : ℕ) : 0 < shellM α j := Nat.ceil_pos.mpr (by positivity)

theorem shellM_low (α : ℝ) (j : ℕ) : (2:ℝ)^(α*j) ≤ shellM α j := Nat.le_ceil _

theorem shellM_high (hα : 0 < α) (j : ℕ) : (shellM α j : ℝ) ≤ 2*(2:ℝ)^(α*j) := by
  have h1 := (Nat.ceil_lt_add_one (show 0 ≤ (2:ℝ)^(α*j) by positivity)).le
  have h2 : (1:ℝ) ≤ (2:ℝ)^(α*j) := Real.one_le_rpow one_le_two (by positivity)
  change (shellM α j : ℝ) ≤ _ at h1
  linarith

theorem radius_pow (hϑ : 0 < ϑ₀) (j : ℕ) : (ϑ₀/2^j)^α = ϑ₀^α/(2:ℝ)^(α*j) := by
  rw [Real.div_rpow hϑ.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
    mul_comm α]

/-- A density with fixed bounds. -/
structure Tame (g : ℝ → ℝ) (S : ℝ) : Prop where
  bounds : Bounds g (1/4) (7/4) S
  cont : Continuous g
  h1 : H1Density g

/-- Bins with a point far from the centre have a steep part outside of the hole at the centre. -/
theorem kinkedAt_hole {ρ : ℝ} {P : Finset ℝ} {N : ℕ} (hρ : 0 < ρ) (hP : P.card ≤ N)
    (h : ∀ p q, 0 ≤ p → p < q → q ≤ 1 → (q ≤ 1/2 - ρ/2 ∨ 1/2 + ρ/2 ≤ p) →
      (∀ a ∈ P, a ∉ Ioo p q) → SteepOn Λ g p q) :
    KinkedAt g (1/2^N/4) Λ {y | ρ ≤ |y - 1/2|} := by
  intro l r hl hlr hr ⟨z, hz, hlz, hzr⟩
  have hz : ρ ≤ |z - 1/2| := hz
  obtain ⟨l', r', h1, h2, h3, h4, h5⟩ : ∃ l' r', l ≤ l' ∧ l' < r' ∧ r' ≤ r ∧
      (r-l)/4 ≤ r' - l' ∧ (r' ≤ 1/2 - ρ/2 ∨ 1/2 + ρ/2 ≤ l') := by
    rcases le_or_gt r (1/2 - ρ/2) with k1 | k1
    · exact ⟨l, r, le_rfl, hlr, le_rfl, by linarith, .inl k1⟩
    rcases le_or_gt (1/2 + ρ/2) l with k2 | k2
    · exact ⟨l, r, le_rfl, hlr, le_rfl, by linarith, .inr k2⟩
    have k3 : ρ/2 ≤ 1/2 - ρ/2 - l ∨ ρ/2 ≤ r - (1/2 + ρ/2) := by
      rcases le_abs'.mp hz with k | k
      · exact .inl (by linarith)
      · exact .inr (by linarith)
    rcases le_total (1/2 - ρ/2 - l) (r - (1/2 + ρ/2)) with k4 | k4
    · have k5 : ρ/2 ≤ r - (1/2 + ρ/2) := k3.elim (fun k => k.trans k4) id
      exact ⟨1/2 + ρ/2, r, k2.le, by linarith, le_rfl, by linarith, .inr le_rfl⟩
    · have k5 : ρ/2 ≤ 1/2 - ρ/2 - l := k3.elim id fun k => k.trans k4
      exact ⟨l, 1/2 - ρ/2, le_rfl, by linarith, k1.le, by linarith, .inl le_rfl⟩
  obtain ⟨p, q, h6, h7, h8, h9⟩ := steep_of_marks (f := g) (Λ := Λ) P one_pos (hl.trans h1) h2
    (h3.trans hr) fun p q hp hp' hpq hq' hq hm => ⟨p, q, le_rfl, le_rfl, by rw [one_mul],
      h p q hp hpq hq (h5.imp (fun k => hq'.trans k) fun k => k.trans hp') hm⟩
  refine ⟨p, q, h1.trans h6, h7.trans h3, le_trans ?_ h8, h9⟩
  have k1 : (1:ℝ)/2^N ≤ 1/2^P.card := by gcongr; exact one_le_two
  calc 1/2^N/4*(r-l) = 1/2^N*((r-l)/4) := by ring
    _ ≤ 1/2^P.card*(r'-l') := mul_le_mul k1 h4 (by linarith) (by positivity)

/-- **The densities of the shells.** The centre is at 1/2. No constant depends on j. -/
theorem exists_shell_density (hr : Regular f) (hx : CritAt f x₀ α) :
    ∃ ϑ₁ : ℝ, 0 < ϑ₁ ∧ ∀ ϑ₀, 0 < ϑ₀ → ϑ₀ ≤ ϑ₁ → ∃ S κ Λ : ℝ, 0 < κ ∧ 1 ≤ Λ ∧ ∀ j : ℕ,
      let s := f x₀/shellM α j
      let t := 1/2 - s*x₀
      (∃ g, Tame g S ∧ KinkedAt g κ Λ {y | s*(ϑ₀/2^(j+2)) ≤ |y - 1/2|} ∧ ∀ n : ℕ, 0 < n →
        Zoomed f g n (shellM α j*n) t s (zl x₀ (ϑ₀/2^j)) (zr x₀ (ϑ₀/2^j))) ∧
      (zl x₀ (ϑ₀/2^j) < zl x₀ (ϑ₀/2^(j+1)) → ∃ g, Tame g S ∧ KinkedAt g κ Λ univ ∧
        ∀ n : ℕ, 0 < n →
          Zoomed f g n (shellM α j*n) t s (zl x₀ (ϑ₀/2^j)) (zl x₀ (ϑ₀/2^(j+1)))) ∧
      (zr x₀ (ϑ₀/2^(j+1)) < zr x₀ (ϑ₀/2^j) → ∃ g, Tame g S ∧ KinkedAt g κ Λ univ ∧
        ∀ n : ℕ, 0 < n →
          Zoomed f g n (shellM α j*n) t s (zr x₀ (ϑ₀/2^(j+1))) (zr x₀ (ϑ₀/2^j))) := by
  classical
  obtain ⟨hx0, hα, R, Λ, hR, hΛ, hL, hRt⟩ := hx
  obtain ⟨m, _, S₁, hB⟩ := exists_bounds hr.cont hr.pos hr.lip
  obtain ⟨S, hS, hlip⟩ : ∃ S, 0 < S ∧ LipOn S f 0 1 :=
    ⟨max S₁ 1, by positivity, LipOn.mono hB.lip (le_max_left _ _)⟩
  have hv := hr.pos x₀ hx0
  set v := f x₀ with hvd
  refine ⟨min R (min (1/(8*v)) (v/(32*S))), by positivity, fun ϑ₀ hϑ hϑ1 => ?_⟩
  have t1 : ϑ₀ ≤ R := hϑ1.trans (min_le_left _ _)
  have t2 : v*ϑ₀ ≤ 1/8 := by
    have := hϑ1.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have t3 : S*ϑ₀/v ≤ 1/32 := by
    have := hϑ1.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    rw [div_le_iff₀ hv]; linarith
  set A := max (2*Λ*ϑ₀^α/v^2) (8^α*Λ*v^2/ϑ₀^α)
  set M := max 6 A
  have hM6 : (6:ℝ) ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  have hp : 0 < ϑ₀^α := by positivity
  refine ⟨M, 1/2^7/4, M, by positivity, by linarith, fun j => ?_⟩
  intro s t
  -- the units
  have hMj : (0:ℝ) < shellM α j := by exact_mod_cast shellM_pos α j
  have hs : 0 < s := div_pos hv hMj
  have hsv : s ≤ v := div_le_self hv.le (by exact_mod_cast shellM_pos α j)
  have h2j : (1:ℝ) ≤ 2^j := one_le_pow₀ one_le_two
  have hj0 : 0 < ϑ₀/2^j := by positivity
  have hj1 : ϑ₀/2^j ≤ ϑ₀ := div_le_self hϑ.le h2j
  have half : ϑ₀/2^(j+1) = ϑ₀/2^j/2 := by rw [pow_succ]; field_simp
  have quarter : ϑ₀/2^(j+2) = ϑ₀/2^j/4 := by rw [pow_add]; field_simp; norm_num
  rw [half, quarter]
  have hrad := radius_pow (α := α) hϑ j
  have h2p : (0:ℝ) < (2:ℝ)^(α*j) := by positivity
  set r := ϑ₀/2^j
  have hsr : s*r ≤ 1/8 := (mul_le_mul hsv hj1 hj0.le hv.le).trans t2
  -- the slopes
  have hi : Λ*r^α/(v*s) ≤ M := by
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    rw [hrad]
    calc Λ*(ϑ₀^α/(2:ℝ)^(α*j))/(v*s) = Λ*ϑ₀^α/v^2*(shellM α j/(2:ℝ)^(α*j)) := by
          simp only [s]; field_simp
      _ ≤ Λ*ϑ₀^α/v^2*2 := by
          gcongr; rw [div_le_iff₀ h2p]; exact shellM_high hα j
      _ = _ := by ring
  have lo : 1/M ≤ (r/8)^α/(Λ*(v*s)) := by
    have h8 : (0:ℝ) < 8^α := by positivity
    have h1 : 1/M ≤ 1/(8^α*Λ*v^2/ϑ₀^α) :=
      one_div_le_one_div_of_le (by positivity) ((le_max_right _ _).trans (le_max_right _ _))
    refine h1.trans ?_
    rw [Real.div_rpow hj0.le (by norm_num), hrad]
    calc 1/(8^α*Λ*v^2/ϑ₀^α) = ϑ₀^α/(8^α*Λ*v^2)*1 := by field_simp
      _ ≤ ϑ₀^α/(8^α*Λ*v^2)*(shellM α j/(2:ℝ)^(α*j)) := by
          gcongr; rw [one_le_div h2p]; exact shellM_low α j
      _ = _ := by simp only [s]; field_simp
  -- the values
  have near (x : ℝ) (hx : x ∈ Icc (zl x₀ r) (zr x₀ r)) : |f x/v - 1| ≤ 1/32 := by
    have h1 := zone_near hx
    have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
    have h2 : |f x - v| ≤ S*ϑ₀ := by
      have h3 : S*|x - x₀| ≤ S*ϑ₀ := by gcongr; exact h1.trans hj1
      refine le_trans ?_ h3
      rcases le_total x x₀ with h | h
      · rw [abs_sub_comm (f x), abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr h)]
        exact hlip x x₀ hx1.1 h hx0.2
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        exact hlip x₀ x hx0.1 h hx1.2
    rw [show f x/v - 1 = (f x - v)/v by field_simp, abs_div, abs_of_pos hv]
    exact (div_le_div_of_nonneg_right h2 hv.le).trans t3
  have zl1 : zl x₀ r ≤ x₀ := max_le hx0.1 (by linarith)
  have zr1 : x₀ ≤ zr x₀ r := le_min hx0.2 (by linarith)
  have zl0 : x₀ - r ≤ zl x₀ r := le_max_right _ _
  have zr0 : zr x₀ r ≤ x₀ + r := min_le_right _ _
  have zlr : zl x₀ r < zr x₀ r := max_lt (lt_min one_pos (by linarith [hx0.1]))
    (lt_min (by linarith [hx0.2]) (by linarith))
  have zlm : zl x₀ r ≤ zl x₀ (r/2) := max_le_max le_rfl (by linarith)
  have zrm : zr x₀ (r/2) ≤ zr x₀ r := min_le_min le_rfl (by linarith)
  have zl2 : zl x₀ (r/2) ≤ x₀ := max_le hx0.1 (by linarith)
  have zr2 : x₀ ≤ zr x₀ (r/2) := le_min hx0.2 (by linarith)
  have hpL : PowerOn Λ α x₀ f (zl x₀ r) x₀ :=
    hL.sub (max_le_max le_rfl (by linarith)) le_rfl
  have hpR : PowerOn Λ α x₀ f x₀ (zr x₀ r) :=
    hRt.sub le_rfl (min_le_min le_rfl (by linarith))
  have ctr : t + s*x₀ = 1/2 := by simp only [t]; ring
  have pos1 (x : ℝ) (hx : x ∈ Icc (zl x₀ r) (zr x₀ r)) : 1/4 ≤ t + s*x ∧ t + s*x ≤ 3/4 := by
    have h1 := abs_le.mp (zone_near hx)
    have h2 : s*(x₀ - r) ≤ s*x := mul_le_mul_of_nonneg_left (by linarith) hs.le
    have h3 : s*x ≤ s*(x₀ + r) := mul_le_mul_of_nonneg_left (by linarith) hs.le
    constructor <;> linarith
  have len {c d : ℝ} (hc : zl x₀ r ≤ c) (hd : d ≤ zr x₀ r) : s*(d-c) ≤ 1/4 := by
    have : s*(d-c) ≤ s*(2*r) := mul_le_mul_of_nonneg_left (by linarith) hs.le
    linarith
  -- the problem in other units
  have zoomed {g : ℝ → ℝ} {c d : ℝ} (hc : zl x₀ r ≤ c) (hcd : c ≤ d) (hd : d ≤ zr x₀ r)
      (hg : ∀ x ∈ Icc c d, g (t + s*x) = f x/v) (n : ℕ) (hn : 0 < n) :
      Zoomed f g n (shellM α j*n) t s c d := by
    refine ⟨hn, Nat.mul_pos (shellM_pos α j) hn, hs, (le_max_left _ _).trans hc,
      hd.trans (min_le_left _ _), ?_, ?_, fun x hx => ?_⟩
    · linarith [(pos1 c ⟨hc, hcd.trans hd⟩).1]
    · linarith [(pos1 d ⟨hc.trans hcd, hd⟩).2]
    · rw [hg x hx]; push_cast; simp only [s]; field_simp
  have tame {g : ℝ → ℝ} (h1 : Continuous g) (h2 : ∀ y ∈ Icc (0:ℝ) 1, 1/4 ≤ g y ∧ g y ≤ 7/4)
      (h3 : (∫ y in (0:ℝ)..1, g y) = 1) (h4 : LipOn M g 0 1) : Tame g M := by
    obtain ⟨K, hK⟩ := lipOn_of (f := g) ⟨M, hM0, h4⟩
    exact ⟨⟨by norm_num, fun y hy => (h2 y hy).1, fun y hy => (h2 y hy).2, h4⟩, h1,
      h1_of_lip (fun y hy => by linarith [(h2 y hy).1]) hK h3⟩
  -- a part on which f is steep
  have side {c d : ℝ} (hc : zl x₀ r ≤ c) (hcd : c < d) (hd : d ≤ zr x₀ r)
      (hpw : PowerOn Λ α x₀ f c d) (hfar : ∀ x ∈ Icc c d, r/8 ≤ |x - x₀|) :
      ∃ g, Tame g M ∧ KinkedAt g (1/2^7/4) M univ ∧ ∀ n : ℕ, 0 < n →
        Zoomed f g n (shellM α j*n) t s c d := by
    have sub (x : ℝ) (hx : x ∈ Icc c d) : x ∈ Icc (zl x₀ r) (zr x₀ r) :=
      ⟨hc.trans hx.1, hx.2.trans hd⟩
    obtain ⟨g, g1, g2, g3, g4, g5, g6, P, hP, g7⟩ := exists_patch (t := t) (v := v) hr.cont hs hcd
      (pos1 c (sub c ⟨le_rfl, hcd.le⟩)).1 (pos1 d (sub d ⟨hcd.le, le_rfl⟩)).2 (len hc hd)
      fun x hx => near x (sub x hx)
    have st : SteepOn M g (t + s*c) (t + s*d) := steep_zoom hpw hΛ hα hs hv g2 (by positivity)
      (fun x hx => ⟨hfar x hx, zone_near (sub x hx)⟩) lo hi
    refine ⟨g, tame g1 g3 g4 (LipOn.join (g5.mono hM6) (LipOn.join (u := t + s*d)
      (fun x y hx hxy hy => st.lip hM0 hx hxy hy) (g6.mono hM6))), ?_, zoomed hc hcd.le hd g2⟩
    intro l r hl hlr hr _
    obtain ⟨p, q, h6, h7, h8, h9⟩ := steep_of_marks (f := g) (Λ := M) P one_pos hl hlr hr
      fun p q hp _ hpq _ hq hm => ⟨p, q, le_rfl, le_rfl, by rw [one_mul], by
        rcases g7 p q hp hpq hq hm with h | h
        · exact h.mono (by norm_num) hM6
        · exact st.sub h.1 h.2⟩
    refine ⟨p, q, h6, h7, le_trans ?_ h8, h9⟩
    have k1 : (1:ℝ)/2^7/4 ≤ 1/2^P.card := by
      calc (1:ℝ)/2^7/4 ≤ 1/2^6 := by norm_num
        _ ≤ _ := by gcongr; exact one_le_two
    exact mul_le_mul_of_nonneg_right k1 (by linarith)
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · -- the whole zone
    obtain ⟨g, g1, g2, g3, g4, g5, g6, P, hP, g7⟩ := exists_patch (t := t) (v := v) hr.cont hs zlr
      (pos1 _ ⟨le_rfl, zlr.le⟩).1 (pos1 _ ⟨zlr.le, le_rfl⟩).2 (len le_rfl le_rfl) near
    have lL : LipOn M g (t + s*zl x₀ r) (t + s*x₀) := lip_zoom hpL hΛ hα hs hv
      (fun x hx => g2 x ⟨hx.1, hx.2.trans zr1⟩) (fun x hx => zone_near ⟨hx.1, hx.2.trans zr1⟩) hi
    have lR : LipOn M g (t + s*x₀) (t + s*zr x₀ r) := lip_zoom hpR hΛ hα hs hv
      (fun x hx => g2 x ⟨zl1.trans hx.1, hx.2⟩) (fun x hx => zone_near ⟨zl1.trans hx.1, hx.2⟩) hi
    refine ⟨g, tame g1 g3 g4 (LipOn.join (g5.mono hM6) (LipOn.join (LipOn.join lL lR)
      (g6.mono hM6))), ?_, zoomed le_rfl zlr.le le_rfl g2⟩
    refine kinkedAt_hole (P := P) (N := 7) (by positivity) (by omega)
      fun p q hp hpq hq hside hm => ?_
    rcases g7 p q hp hpq hq hm with h | ⟨h1, h2⟩
    · exact h.mono (by norm_num) hM6
    rcases hside with h3 | h3
    · have stL : SteepOn M g (t + s*zl x₀ r) (t + s*(x₀ - r/8)) :=
        steep_zoom (hpL.sub le_rfl (by linarith)) hΛ hα hs hv
          (fun x hx => g2 x ⟨hx.1, by linarith [hx.2]⟩) (by positivity) (fun x hx =>
            ⟨by rw [abs_sub_comm]; exact le_abs.mpr (.inl (by linarith [hx.2])),
              zone_near ⟨hx.1, by linarith [hx.2]⟩⟩) lo hi
      refine stL.sub h1 (h3.trans (le_of_eq ?_))
      linear_combination -ctr
    · have stR : SteepOn M g (t + s*(x₀ + r/8)) (t + s*zr x₀ r) :=
        steep_zoom (hpR.sub (by linarith) le_rfl) hΛ hα hs hv
          (fun x hx => g2 x ⟨by linarith [hx.1], hx.2⟩) (by positivity) (fun x hx =>
            ⟨le_abs.mpr (.inl (by linarith [hx.1])),
              zone_near ⟨by linarith [hx.1], hx.2⟩⟩) lo hi
      refine stR.sub (le_trans (le_of_eq ?_) h3) h2
      linear_combination ctr
  · have e : zl x₀ (r/2) = x₀ - r/2 := max_eq_right (by
      by_contra! h3
      have h4 : zl x₀ (r/2) = 0 := max_eq_left h3.le
      have h5 : 0 ≤ zl x₀ r := le_max_left _ _
      linarith)
    exact side le_rfl h (zl2.trans zr1) (hpL.sub le_rfl zl2) fun x hx => by
      rw [abs_sub_comm]; exact le_abs.mpr (.inl (by linarith [hx.2]))
  · have e : zr x₀ (r/2) = x₀ + r/2 := min_eq_right (by
      by_contra! h3
      have h4 : zr x₀ (r/2) = 1 := min_eq_left h3.le
      have h5 : zr x₀ r ≤ 1 := min_le_left _ _
      linarith)
    exact side (zl1.trans zr2) h le_rfl (hpR.sub zr2 le_rfl) fun x hx =>
      le_abs.mpr (.inl (by linarith [hx.1]))

end OracleCount.CLT
