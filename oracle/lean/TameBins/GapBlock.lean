module

public import TameBins.GapTail
public import TameBins.GapShared
public import TameBins.ZoneCompEvent
import Mathlib.Tactic

/-!
# A shared knot in a short part of a zone

A zone has a part `[x,x+64g]`, where `g` is at least one unit and `f` varies little on this part. Off
an event with a probability of at most `C (1 + log⁺ (1/(φℓ))) exp (-c √(g/ℓ))` all best histograms
share a knot in it (`block`). They have knots in `[x,x+g]` and `[x+63g,x+64g]` by `Long.NoLongBin`,
and there is a cut between by `ZoneCuts`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Gap
open FreeCuts (Knot below upto)
open Zone (IsZone unit units logs)

variable {f : ℝ → ℝ} {n : ℕ} {lo hi p₀ q₀ c : ℝ}

theorem Cuts.mono {D : Set ℝ} {X : Fin n → ℝ} {lo' hi' τ : ℝ} (h : Cuts f D X lo hi p₀ q₀ τ)
    (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : Cuts f D X lo' hi' p₀ q₀ τ :=
  ⟨h.1, fun a b k1 k2 k3 k4 => h.2 a b (h1.trans k1) k2 k3 (k4.trans h2)⟩

/-- The largest part of an interval has most of the mass. -/
theorem mass_mid (hf : Density f) (hc : c ≤ 1 / 100)
    (osc : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, |f x - f y| ≤ c * f y) (h1 : lo ≤ p₀) (h2 : p₀ ≤ q₀)
    (h3 : q₀ ≤ hi) (h4 : 24 / 25 * (hi - lo) ≤ q₀ - p₀) :
    15 / 16 * ∫ x in lo..hi, f x ≤ ∫ x in p₀..q₀, f x := by
  have h : lo ≤ hi := h1.trans (h2.trans h3)
  have hm := left_mem_Icc.2 h
  have hI (x y : ℝ) : IntervalIntegrable f volume x y := hf.integrable.intervalIntegrable
  have f0 := hf.nonneg lo
  have k1 : ∫ x in lo..hi, f x ≤ ∫ _ in lo..hi, 101 / 100 * f lo :=
    intervalIntegral.integral_mono_on h (hI _ _) intervalIntegrable_const fun x hx => by
      have := (abs_le.1 (osc x hx lo hm)).2
      nlinarith
  have k2 : ∫ _ in p₀..q₀, 99 / 100 * f lo ≤ ∫ x in p₀..q₀, f x :=
    intervalIntegral.integral_mono_on h2 intervalIntegrable_const (hI _ _) fun x hx => by
      have := (abs_le.1 (osc x ⟨h1.trans hx.1, hx.2.trans h3⟩ lo hm)).1
      nlinarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at k1 k2
  nlinarith [mul_le_mul_of_nonneg_right h4 f0, mul_nonneg (sub_nonneg.2 h) f0]

/-- The numbers of observations between knots, from the number between them in the middle. -/
theorem count_mid (hf : Density f) {X : Fin n → ℝ} (hc : c ≤ 1 / 100)
    (osc : ∀ x ∈ Icc lo hi, ∀ y ∈ Icc lo hi, |f x - f y| ≤ c * f y) (h1 : lo ≤ p₀) (h2 : p₀ ≤ q₀)
    (h3 : q₀ ≤ hi) (h4 : 24 / 25 * (hi - lo) ≤ q₀ - p₀)
    (h5 : 4 / 5 * (n * ∫ x in p₀..q₀, f x) ≤ (upto X q₀ : ℝ) - below X p₀) {p q : Knot}
    (k1 : lo ≤ p.1) (k2 : p.1 < p₀) (k3 : q₀ < q.1) (k4 : q.1 ≤ hi) (k5 : p.2 ≤ upto X p.1)
    (k6 : below X q.1 ≤ q.2) : 3 / 4 * (n * ∫ x in p.1..q.1, f x) ≤ (q.2 : ℝ) - p.2 := by
  have hI (x y : ℝ) : IntervalIntegrable f volume x y := hf.integrable.intervalIntegrable
  have m1 := mass_mid hf hc osc h1 h2 h3 h4
  have m2 : ∫ x in p.1..q.1, f x ≤ ∫ x in lo..hi, f x := by
    have i1 := intervalIntegral.integral_add_adjacent_intervals (hI lo p.1) (hI p.1 q.1)
    have i2 := intervalIntegral.integral_add_adjacent_intervals (hI lo q.1) (hI q.1 hi)
    have := hf.mass_nonneg k1
    have := hf.mass_nonneg k4
    linarith
  have a1 : (p.2 : ℝ) ≤ below X p₀ := by exact_mod_cast k5.trans (FreeCuts.upto_le_below X k2)
  have a2 : (upto X q₀ : ℝ) ≤ q.2 := by exact_mod_cast (FreeCuts.upto_le_below X k3).trans k6
  have m3 : 15 / 16 * ∫ x in p.1..q.1, f x ≤ ∫ x in p₀..q₀, f x := by linarith
  have m4 := mul_le_mul_of_nonneg_left m3 (Nat.cast_nonneg (α := ℝ) n)
  linarith

/-- In a zone the function varies little on short parts. -/
theorem zone_osc {φ s a b x y : ℝ} (hZ : IsZone f φ s a b) (hx : a ≤ x) (hy : y ≤ b)
    (h : 32 * (s * (y - x)) ≤ c * φ) :
    ∀ u ∈ Icc x y, ∀ v ∈ Icc x y, |f u - f v| ≤ c * f v := by
  intro u hu v hv
  have hs := hZ.slope_pos
  have hφ := hZ.pos
  have sub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx hy
  have k1 := hZ.low v (sub hv)
  have key : ∀ u ∈ Icc x y, ∀ v ∈ Icc x y, u ≤ v → |f u - f v| ≤ 8 * s * (y - x) := by
    intro u hu v hv huv
    have h1 := mul_nonneg hs.le (sub_nonneg.2 huv)
    have h2 : s * (v - u) ≤ s * (y - x) := by gcongr; exacts [hv.2, hu.1]
    rw [abs_le]
    rcases hZ.slope with k | k <;> obtain ⟨k1, k2⟩ := k u (sub hu) v (sub hv) huv <;>
      constructor <;> linarith
  have h1 : |f u - f v| ≤ 8 * s * (y - x) := by
    rcases le_total u v with huv | huv
    · exact key u hu v hv huv
    · rw [abs_sub_comm]; exact key v hv u hu huv
  have h2 : 0 ≤ s * (y - x) := mul_nonneg hs.le (sub_nonneg.2 (hu.1.trans hu.2))
  have h3 : 0 ≤ c := by by_contra! h4; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left k1 h3]

/-- The expected number of observations in a part of a zone. -/
theorem zone_mass (hf : Density f) {φ s a b x y : ℝ} (hZ : IsZone f φ s a b) (hx : a ≤ x)
    (hxy : x ≤ y) (hy : y ≤ b) : φ / 4 * (y - x) ≤ ∫ u in x..y, f u := by
  have k2 : ∫ _ in x..y, φ / 4 ≤ ∫ u in x..y, f u :=
    intervalIntegral.integral_mono_on hxy intervalIntegrable_const
      hf.integrable.intervalIntegrable fun u hu => hZ.low u ⟨hx.trans hu.1, hu.2.trans hy⟩
  rw [intervalIntegral.integral_const, smul_eq_mul] at k2
  linarith

/-- **A shared knot in a part of a zone.** -/
theorem block (hL : Long.NoLongBin) (hC : Zone.ZoneCuts) : ∃ c₀ C c K₀ : ℝ,
    0 < c₀ ∧ 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ (f : ℝ → ℝ) (φ s a b : ℝ), Density f →
      IsZone f φ s a b → (law f).real (Icc a b) ≤ 1 / 2 → K₀ ≤ units n φ s a b → Curved f a b →
      ∀ x g : ℝ, a < x → x + 64 * g < b → unit n φ s ≤ g → 2048 * (s * g) ≤ c₀ * φ →
      ∃ Bad : Set (Fin n → ℝ), MeasurableSet Bad ∧
        (samples f n).real Bad ≤ C * logs n φ s * Real.exp (-(c * √(g / unit n φ s))) ∧
        ∀ X ∉ Bad, Function.Injective X → ∀ D : Set ℝ, IsClosed D → D.OrdConnected → Icc a b ⊆ D →
          Common f D X → ∃ τ ∈ Ioo (x + g) (x + 63 * g), ∀ t, IsBest f D X t →
            (τ, below X τ) ∈ t := by
  obtain ⟨C₁, c₁, hC₁, hc₁, H₁⟩ := hL
  obtain ⟨C₂, c₂, K₂, hC₂, hc₂, H₂⟩ := hC
  obtain ⟨c₃, hc₃, H₃⟩ := cut_shared
  set c := min (min c₁ c₂) (1 / 200) with hc
  have hc0 : 0 < c := lt_min (lt_min hc₁ hc₂) (by norm_num)
  have l1 : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have l2 : c ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
  have l3 : c ≤ 1 / 200 := min_le_right _ _
  refine ⟨min c₃ (1 / 100), 2 * C₁ + C₂ + 1, c, max K₂ 256, lt_min hc₃ (by norm_num),
    by positivity, hc0, ?_⟩
  filter_upwards [H₂, eventually_gt_atTop 0] with n H₂ hn f φ s a b hf hZ hm hK hcv x g hx hx' hg hosc
  have := hf.prob_samples n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have N := hZ.numbers hn ((le_max_right _ _).trans hK)
  have hφ := hZ.pos
  have hs := hZ.slope_pos
  have hl := N.unit_pos
  set ℓ := unit n φ s
  have h0 : 0 < g := hl.trans_le hg
  set G := g / ℓ with hG
  have hG1 : 1 ≤ G := (one_le_div hl).2 hg
  have hr1 : √G ≤ G := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hr3 : √G ≤ G ^ 3 := hr1.trans (le_self_pow₀ hG1 (by norm_num))
  have hlog1 := Zone.one_le_logs (n := n) (φ := φ) (s := s)
  have hlog : 1 + Real.posLog (1 / (φ * g)) ≤ logs n φ s := by
    refine add_le_add le_rfl (Real.posLog_le_posLog
      (le_trans (by simp) (one_div_pos.2 (mul_pos hφ h0)).le) ?_)
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  -- no long bins
  have long (α : ℝ) (h1 : a ≤ α) (h2 : α + g ≤ b) : ∃ Bad : Set (Fin n → ℝ), MeasurableSet Bad ∧
      (samples f n).real Bad ≤ C₁ * logs n φ s * Real.exp (-(c * √G)) ∧
      ∀ X ∉ Bad, ∀ D : Set ℝ, D.OrdConnected → Icc a b ⊆ D → ∀ t, IsBest f D X t →
        Long.Hits α (α + g) t := by
    have hS := hZ.stretch h1 (lt_add_of_pos_right α h0) h2
    obtain ⟨Bad, k1, k2, k3⟩ := H₁ f α (α + g) φ s hf hS n
    have hu : units n φ s α (α + g) = G := by rw [units, add_sub_cancel_left]
    rw [Zone.cube_eq hn hφ hs, hu, add_sub_cancel_left] at k2
    refine ⟨Bad, k1, ?_, fun X hX D hD hI t ht => (k3 X hX).best ?_ hD
      ((Icc_subset_Icc h1 h2).trans hI) ht⟩
    · refine (ENNReal.toReal_le_of_le_ofReal ?_ k2).trans ?_
      · have := Real.posLog_nonneg (x := 1 / (φ * g)); positivity
      · gcongr
    · rw [Long.room, add_sub_cancel_left]; positivity
  obtain ⟨B₁, a1, a2, a3⟩ := long x hx.le (by linarith)
  obtain ⟨B₂, b1, b2, b3⟩ := long (x + 63 * g) (by linarith) (by linarith)
  obtain ⟨B₃, c1, c2, c3⟩ := H₂ f φ s a b hf hZ hm ((le_max_left _ _).trans hK) (x + g) (x + 63 * g)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨B₄, d1, d2, d3⟩ := few_obs hf n (show x + g ≤ x + 63 * g by linarith)
  have hE := Real.exp_pos (-(c * √G))
  have c2' : (samples f n).real B₃ ≤ C₂ * logs n φ s * Real.exp (-(c * √G)) := by
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) c2).trans ?_
    have hu : units n φ s (x + g) (x + 63 * g) = 62 * G := by rw [units, hG]; ring
    rw [hu]
    refine mul_le_mul (le_mul_of_one_le_right hC₂.le hlog1) (Real.exp_le_exp.2 (neg_le_neg ?_))
      (Real.exp_pos _).le (by positivity)
    exact mul_le_mul l2 (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _) hc₂.le
  have d2' : (samples f n).real B₄ ≤ 1 * logs n φ s * Real.exp (-(c * √G)) := by
    rw [one_mul]
    refine d2.trans ((Real.exp_le_exp.2 (neg_le_neg ?_)).trans (le_mul_of_one_le_left hE.le hlog1))
    refine mul_le_mul l3 ?_ (Real.sqrt_nonneg _) (by norm_num)
    have k1 := zone_mass hf hZ (show a ≤ x + g by linarith) (show x + g ≤ x + 63 * g by linarith)
      (by linarith)
    have k2 : 1 ≤ n * φ * ℓ := by
      have : 1 ≤ units n φ s a b := by linarith [(le_max_right K₂ (256 : ℝ)).trans hK]
      exact (one_le_pow₀ this).trans N.obs
    have k3 : g = G * ℓ := by rw [hG]; field_simp
    calc √G ≤ G := hr1
      _ ≤ G * (n * φ * ℓ) := le_mul_of_one_le_right (by linarith) k2
      _ = n * (φ * g) := by rw [k3]; ring
      _ ≤ n * (φ / 4 * (x + 63 * g - (x + g))) := by
          refine mul_le_mul_of_nonneg_left ?_ hn'.le; nlinarith [mul_pos hφ h0]
      _ ≤ _ := by gcongr
  refine ⟨B₁ ∪ B₂ ∪ (B₃ ∪ B₄), (a1.union b1).union (c1.union d1), ?_,
    fun X hX hinj D hD hDo hI hCo => ?_⟩
  · refine (measureReal_union_le _ _).trans ((add_le_add (measureReal_union_le _ _)
      (measureReal_union_le _ _)).trans ?_)
    linarith
  · simp only [mem_union, not_or] at hX
    obtain ⟨τ, hτ⟩ := c3 X hX.2.1 D hI
    have osc := zone_osc (c := min c₃ (1 / 100)) hZ hx.le hx'.le
      (by rw [add_sub_cancel_left]; linarith)
    refine ⟨τ, hτ.1, fun t ht => ?_⟩
    obtain ⟨p, hp, p1, p2⟩ := a3 X hX.1.1 D hDo hI t ht
    obtain ⟨q, hq, q1, q2⟩ := b3 X hX.1.2 D hDo hI t ht
    refine H₃ f D n X a b x (x + 64 * g) _ _ τ hf hD hn hinj hCo hcv hx hx'
      ((Icc_subset_Icc hx.le hx'.le).trans hI) ⟨fun u hu v hv => (osc u hu v hv).trans ?_,
        fun p q r1 r2 r3 r4 r5 r6 => count_mid hf (min_le_right _ _) osc (by linarith)
          (by linarith) (by linarith) (by linarith) (d3 X hX.2.2) r1 r2 r3 r4 r5.2 r6.1⟩
      (hτ.mono hx.le hx'.le) t ht ⟨p, hp, p1.le, p2⟩ ⟨q, hq, q1, by linarith⟩
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hf.nonneg v)

end TameBins.Gap
