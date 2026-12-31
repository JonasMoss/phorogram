module

public import StringLine.Crude

/-! # The slope in a tail of the density

f is nonincreasing on [c,∞), and the string starts to the left of c.

* `slope_lower`: s(x) ≥ f(x+h) - R(x) - Q(x) - 2ε/(x-c).
* `slope_upper`: s(x) ≤ f(x-h) + R(x) + Q(x), unless the slopes are at least s(x) on the whole of
  [x-h,u). In that case s(x) ≤ f(x) + R(x) + 2ε/(u-x).
* `zone_upper`: beyond a point d at which f falls enough before u, s(x) is also at most K + R + Q,
  where K is an average over [d-h,d]. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringLine
open TautString

variable {m : ℕ} {ε h l u x y z p c d K : ℝ} {L U S s H F f R Q : ℝ → ℝ} {E : ℝ → ℝ → ℝ}
  {t w : ℕ → ℝ} {A : Set ℝ}

/-- f is nonnegative, nonincreasing on [c,∞) and has the distribution function F there. -/
structure Falls (f F : ℝ → ℝ) (c : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  anti : AntitoneOn f (Ici c)
  lo : ∀ y z, c ≤ y → y ≤ z → f z*(z-y) ≤ F z - F y
  hi : ∀ y z, c ≤ y → y ≤ z → F z - F y ≤ f y*(z-y)

/-- An error is at most ε/2 or at most R(x) times the length. -/
theorem Env.split (hE : Env L U F E ε h (Ici c) A R Q) {u r : ℝ} (hu : c ≤ u) (hur : u < r)
    (hx : x ∈ Icc u r) (hA : x ∈ A) (hy : y ∈ Icc u r) (hz : z ∈ Icc u r) :
    E y z ≤ ε/2 ∨ E y z ≤ R x*(r-u) := by
  rcases le_total (E y z) (ε/2) with h1 | h1
  · exact .inl h1
  · exact .inr (hE.near u hu r hur y hy z hz x hx hA h1)

namespace Drawn

/-- **The run of slopes at most s(x) around x**, to the right of c. It starts at a lower vertex or
covers c, and it ends at an upper vertex or at u. -/
theorem run_down (hD : Drawn L U ε l u s H S m t w) (hl : l ≤ c) {i : ℕ} (hi : i < m)
    (hxi : x ∈ Ico (t i) (t (i+1))) (hc : c < x) : ∃ y r, y ∈ Icc c x ∧ x < r ∧ r ≤ u ∧ t (i+1) ≤ r ∧
      (∀ y₁ z, y ≤ y₁ → y₁ ≤ z → z ≤ r → S z - S y₁ ≤ w i*(z-y₁)) ∧
      (S y = L y - ε ∨ (y = c ∧ S y ≤ U y + ε)) ∧ ((r = u ∧ S r = L r) ∨ S r = U r + ε) := by
  have hT := hD.taut
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6⟩ := hT.neg.component hi
  have hax : t a ≤ x := (hT.mono h1).trans hxi.1
  have hr : x < t b := hxi.2.trans_le (hT.mono h2)
  have hbu := (hT.mem b h3).2
  have hch (y₁ z : ℝ) (h7 : t a ≤ y₁) (h8 : y₁ ≤ z) (h9 : z ≤ t b) : S z - S y₁ ≤ w i*(z-y₁) := by
    linarith [hT.neg.chord h3 h4 h7 h8 h9]
  have hend : (t b = u ∧ S (t b) = L (t b)) ∨ S (t b) = U (t b) + ε := by
    rcases h6 with h6 | h6
    · left; rw [h6, hT.one]; exact ⟨rfl, hD.right⟩
    · right; linarith [h6.2.2]
  have hhi := hT.high c ⟨hl, (hc.trans hr).le.trans hbu⟩
  rcases lt_or_ge c (t a) with h7 | h7
  · refine ⟨t a, t b, ⟨h7.le, hax⟩, hr, hbu, hT.mono h2, fun y₁ z h8 => hch y₁ z h8, .inl ?_, hend⟩
    rcases h5 with h5 | h5
    · rw [h5, hT.zero] at h7; linarith
    · linarith [h5.2.2]
  · exact ⟨c, t b, ⟨le_rfl, hc.le⟩, hr, hbu, hT.mono h2, fun y₁ z h8 => hch y₁ z (h7.trans h8), .inr ⟨rfl, hhi⟩, hend⟩

/-- **The run of slopes at least s(x) around x**, to the right of c. It starts at an upper vertex or
covers c, and it ends at a lower vertex or at u. -/
theorem run_up (hD : Drawn L U ε l u s H S m t w) (hl : l ≤ c) {i : ℕ} (hi : i < m)
    (hxi : x ∈ Ico (t i) (t (i+1))) (hc : c < x) : ∃ y r, y ∈ Icc c x ∧ x < r ∧ r ≤ u ∧ t (i+1) ≤ r ∧
      (∀ y₁ z, y ≤ y₁ → y₁ ≤ z → z ≤ r → w i*(z-y₁) ≤ S z - S y₁) ∧ (∀ y₁ ∈ Ico y r, w i ≤ s y₁) ∧
      (S y = U y + ε ∨ y = c) ∧ ((r = u ∧ S r = L r) ∨ S r = L r - ε) := by
  have hT := hD.taut
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6⟩ := hT.component hi
  have hax : t a ≤ x := (hT.mono h1).trans hxi.1
  have hr : x < t b := hxi.2.trans_le (hT.mono h2)
  have hbu := (hT.mem b h3).2
  have hsl (y₁ : ℝ) (h7 : t a ≤ y₁) (h8 : y₁ < t b) : w i ≤ s y₁ := by
    obtain ⟨k, hk, h9⟩ := hD.bin (x := y₁) ⟨(hT.mem a (by omega)).1.trans h7, h8.trans_le hbu⟩
    rw [hD.slope k hk y₁ h9]
    refine h4 k ?_ ?_
    · by_contra! h10; linarith [hT.mono (show k+1 ≤ a by omega), h9.2]
    · by_contra! h10; linarith [hT.mono h10, h9.1]
  have hend : (t b = u ∧ S (t b) = L (t b)) ∨ S (t b) = L (t b) - ε := by
    rcases h6 with h6 | h6
    · left; rw [h6, hT.one]; exact ⟨rfl, hD.right⟩
    · right; linarith [h6.2.2]
  rcases lt_or_ge c (t a) with h7 | h7
  · refine ⟨t a, t b, ⟨h7.le, hax⟩, hr, hbu, hT.mono h2, fun y₁ z h8 h9 h10 => hT.chord h3 h4 h8 h9 h10,
      fun y₁ h8 => hsl y₁ h8.1 h8.2, .inl ?_, hend⟩
    rcases h5 with h5 | h5
    · rw [h5, hT.zero] at h7; linarith
    · linarith [h5.2.2]
  · exact ⟨c, t b, ⟨le_rfl, hc.le⟩, hr, hbu, hT.mono h2, fun y₁ z h8 h9 h10 => hT.chord h3 h4 (h7.trans h8) h9 h10,
      fun y₁ h8 => hsl y₁ (h7.trans h8.1) h8.2, .inr rfl, hend⟩

/-- **Lower bound for the slope.** -/
theorem slope_lower (hD : Drawn L U ε l u s H S m t w) (hE : Env L U F E ε h (Ici c) A R Q)
    (hf : Falls f F c) (hl : l ≤ c) (hh : 0 < h) (hx : x ∈ Ioo c u) (hA : x ∈ A) :
    f (x+h) ≤ s x + R x + Q x + 2*ε/(x-c) := by
  have hε := hE.pos
  have hxc : 0 < x-c := sub_pos.mpr hx.1
  obtain ⟨i, hi, hxi⟩ := hD.bin (x := x) ⟨hl.trans hx.1.le, hx.2⟩
  rw [hD.slope i hi x hxi]
  obtain ⟨y, r, hy, hxr, hru, -, hch, h1, h2⟩ := hD.run_down hl hi hxi hx.1
  have hR := hE.R0 x
  have hQ := hE.Q0 x
  -- it is enough to find z
  suffices hz : ∃ z e, x < z ∧ z ≤ x+h ∧ z ≤ r ∧ E y z ≤ e + (R x + Q x)*(z-y) ∧
      U z - L y + e - 2*ε/(x-c)*(z-y) ≤ S z - S y by
    obtain ⟨z, e, h3, h4, h5, h6, h7⟩ := hz
    have hyz : 0 < z-y := by linarith [hy.2]
    have h8 := hE.below y hy.1 z (hy.1.trans (by linarith)) (by linarith)
    have h9 := hf.lo y z hy.1 (by linarith)
    have h10 : f (x+h) ≤ f z := hf.anti (hx.1.le.trans h3.le) (hx.1.le.trans (by linarith)) h4
    have h11 := hch y z le_rfl (by linarith) h5
    refine h10.trans (le_of_mul_le_mul_right ?_ hyz)
    linarith
  have hloss (z : ℝ) (hz : x < z) (h : y = c) : 2*ε ≤ 2*ε/(x-c)*(z-y) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hxc, h]; gcongr
  have hloss' (z : ℝ) (hz : x < z) : 0 ≤ 2*ε/(x-c)*(z-y) := by
    have : 0 < z-y := by linarith [hy.2]
    positivity
  rcases le_or_gt (x+h) r with h3 | h3
  · have hyz : 0 < x+h-y := by linarith [hy.2]
    refine ⟨x+h, 0, by linarith, le_rfl, h3, ?_, ?_⟩
    · have := hE.far y hy.1 (x+h) (by linarith [hy.2]) (by linarith) y ⟨le_rfl, by linarith⟩ (x+h)
        ⟨by linarith, le_rfl⟩ x ⟨hy.2, by linarith⟩ hA
      nlinarith
    · have h4 := hD.taut.low (x+h) ⟨by linarith [hx.1], h3.trans hru⟩
      have h5 := hloss' (x+h) (by linarith)
      rcases h1 with h1 | ⟨h1, h1'⟩
      · linarith [hE.order (x+h)]
      · linarith [hE.order (x+h), hE.order y, hloss (x+h) (by linarith) h1]
  · have hyz : 0 < r-y := by linarith [hy.2]
    refine ⟨r, ε/2, hxr, h3.le, le_rfl, ?_, ?_⟩
    · rcases hE.split (u := y) (r := r) hy.1 (by linarith) ⟨hy.2, hxr.le⟩ hA ⟨le_rfl, by linarith⟩
        ⟨by linarith, le_rfl⟩ with h4 | h4 <;> nlinarith
    · have h5 := hloss' r hxr
      have h6 : U r ≤ S r := by
        rcases h2 with h2 | h2
        · rw [h2.2]; exact hE.order r
        · linarith
      rcases h1 with h1 | ⟨h1, h1'⟩
      · linarith
      · linarith [hE.order y, hloss r hxr h1]

/-- **Upper bound for the slope.** The second case is a run of slopes that covers [x-h,u). -/
theorem slope_upper (hD : Drawn L U ε l u s H S m t w) (hE : Env L U F E ε h (Ici c) A R Q)
    (hf : Falls f F c) (hl : l ≤ c) (hh : 0 < h) (hx : c+h ≤ x) (hxu : x < u) (hA : x ∈ A) :
    s x ≤ f (x-h) + R x + Q x ∨ (s x ≤ f x + R x + 2*ε/(u-x) ∧
      s x*(u-(x-h)) ≤ F u - F (x-h) + ε + Q x*(u-(x-h)) ∧
      ∀ e ∈ Icc c (x-h), (∀ y ∈ Ico e u, s x ≤ s y) ∨ s x ≤ f e + R x) := by
  have hε := hE.pos
  have hcx : c < x := by linarith
  obtain ⟨i, hi, hxi⟩ := hD.bin (x := x) ⟨hl.trans hcx.le, hxu⟩
  rw [hD.slope i hi x hxi]
  obtain ⟨p, r, hp, hxr, hru, -, hch, hsl, h1, h2⟩ := hD.run_up hl hi hxi hcx
  have hR := hE.R0 x
  have hQ := hE.Q0 x
  -- a run that starts at an upper vertex
  have hstart (h3 : S p = U p + ε) : w i ≤ f p + R x := by
    have hpr : 0 < r-p := by linarith [hp.2]
    have h4 := hch p r le_rfl (by linarith) le_rfl
    have h5 := hE.above p hp.1 r (hp.1.trans (by linarith)) (by linarith)
    have h6 := hf.hi p r hp.1 (by linarith)
    have h7 : S r ≤ L r := by
      rcases h2 with h2 | h2
      · exact h2.2.le
      · linarith
    refine le_of_mul_le_mul_right ?_ hpr
    rcases hE.split (u := p) (r := r) hp.1 (by linarith) ⟨hp.2, hxr.le⟩ hA ⟨le_rfl, by linarith⟩
      ⟨by linarith, le_rfl⟩ with h8 | h8 <;> nlinarith
  rcases lt_or_ge (x-h) p with h3 | h3
  · left
    have h4 : S p = U p + ε := h1.resolve_right fun h4 => by linarith
    have h5 : f p ≤ f (x-h) := hf.anti (by exact (by linarith : c ≤ x-h)) hp.1 h3.le
    linarith [hstart h4]
  have hyr : 0 < r-(x-h) := by linarith
  have hcy : c ≤ x-h := by linarith
  have h4 := hch (x-h) r h3 (by linarith) le_rfl
  have h5 := hE.above (x-h) hcy r (hcy.trans (by linarith)) (by linarith)
  have h6 := hE.far (x-h) hcy r (by linarith) (by linarith) (x-h) ⟨le_rfl, by linarith⟩ r
    ⟨by linarith, le_rfl⟩ x ⟨by linarith, hxr.le⟩ hA
  have h7 := hD.taut.low (x-h) ⟨by linarith, by linarith⟩
  have ho := hE.order (x-h)
  rcases h2 with ⟨rfl, h2⟩ | h2
  swap
  · left
    have h8 := hf.hi (x-h) r hcy (by linarith)
    refine le_of_mul_le_mul_right ?_ hyr
    nlinarith
  right
  refine ⟨?_, by linarith, fun e he => ?_⟩
  · have hxr' : 0 < r-x := by linarith
    have g1 := hch x r hp.2 hxr.le le_rfl
    have g2 := hE.above x hcx.le r (hcx.le.trans hxr.le) hxr.le
    have g3 := hf.hi x r hcx.le hxr.le
    have g4 := hD.taut.low x ⟨by linarith, hxr.le⟩
    have g5 := hE.order x
    have g6 : 2*ε/(r-x)*(r-x) = 2*ε := div_mul_cancel₀ _ hxr'.ne'
    refine le_of_mul_le_mul_right ?_ hxr'
    rcases hE.split (u := x) (r := r) hcx.le hxr ⟨le_rfl, hxr.le⟩ hA ⟨le_rfl, hxr.le⟩
      ⟨hxr.le, le_rfl⟩ with h8 | h8 <;> nlinarith
  · rcases le_or_gt p e with g1 | g1
    · exact .inl fun y hy => hsl y ⟨g1.trans hy.1, hy.2⟩
    · right
      have g2 : S p = U p + ε := h1.resolve_right fun g2 => by linarith [he.1]
      linarith [hstart g2, hf.anti (a := e) (b := p) he.1 hp.1 g1.le]

end Drawn

/-- d is a point at which the end zone begins, and K is a bound for the average over [d-h,d]. -/
structure ZoneAt (f F : ℝ → ℝ) (ε h c d u K : ℝ) (A : Set ℝ) (R Q : ℝ → ℝ) : Prop where
  room : c ≤ d-2*h
  drop : ∀ y ∈ Icc c d, F u - F y + ε ≤ f y*(u-y)
  avg : ∀ v, (∀ y ∈ Icc (d-h) d, y ∈ A → v ≤ f (d-2*h) + R y + Q y) → v ≤ K

theorem ZoneAt.level (hZ : ZoneAt f F ε h c d u K A R Q) (hR : ∀ x, 0 ≤ R x) (hQ : ∀ x, 0 ≤ Q x) :
    f (d-2*h) ≤ K := hZ.avg _ fun y _ _ => by linarith [hR y, hQ y]

namespace Drawn
variable (hD : Drawn L U ε l u s H S m t w) (hE : Env L U F E ε h (Ici c) A R Q)
  (hf : Falls f F c) (hl : l ≤ c) (hh : 0 < h) (hZ : ZoneAt f F ε h c d u K A R Q)
include hD hE hf hl hh hZ

/-- Before d there is no zone. -/
theorem early (hx : c+h ≤ x) (hxd : x ≤ d) (hxu : x < u) (hA : x ∈ A) :
    s x ≤ f (x-h) + R x + Q x := by
  rcases hD.slope_upper hE hf hl hh hx hxu hA with h1 | ⟨-, h1, -⟩
  · exact h1
  · have h2 := hZ.drop (x-h) ⟨by linarith, by linarith⟩
    have h3 : 0 < u-(x-h) := by linarith
    have h4 := hE.R0 x
    refine le_of_mul_le_mul_right ?_ h3
    nlinarith



/-- From d-h on the slope is at most K + R + Q. -/
theorem late (hx : d-h ≤ x) (hxu : x < u) (hA : x ∈ A) : s x ≤ K + R x + Q x := by
  have hK := hZ.level hE.R0 hE.Q0
  have hr := hZ.room
  have hR := hE.R0 x
  have hQ := hE.Q0 x
  have hfm {y : ℝ} (hy : d-2*h ≤ y) : f y ≤ f (d-2*h) := hf.anti hr (hr.trans hy) hy
  rcases le_or_gt x d with h0 | h0
  · linarith [hD.early hE hf hl hh hZ (by linarith) h0 hxu hA, hfm (y := x-h) (by linarith)]
  rcases hD.slope_upper hE hf hl hh (by linarith) hxu hA with h1 | ⟨-, -, h1⟩
  · linarith [hfm (y := x-h) (by linarith)]
  · rcases h1 (d-h) ⟨by linarith, by linarith⟩ with h2 | h2
    · have := hZ.avg (s x) fun y hy hyA => by
        have h3 := h2 y ⟨hy.1, by linarith [hy.2]⟩
        have h4 := hD.early hE hf hl hh hZ (x := y) (by linarith [hy.1]) hy.2 (by linarith [hy.2]) hyA
        linarith [hfm (y := y-h) (by linarith [hy.1])]
      linarith
    · linarith [hfm (y := d-h) (by linarith)]

/-- **Upper bound for the slope, with the end zone.** -/
theorem zone_upper (hx : c+h ≤ x) (hxu : x < u) (hA : x ∈ A) : s x ≤ f (x-h) + R x + Q x +
    if d ≤ x then min K (2*ε/(u-x)) else 0 := by
  have hr := hZ.room
  split_ifs with h0
  swap
  · linarith [hD.early hE hf hl hh hZ hx (not_le.mp h0).le hxu hA]
  have hR := hE.R0 x
  have hQ := hE.Q0 x
  have hK := (hf.nonneg _).trans (hZ.level hE.R0 hE.Q0)
  have h1 := hf.nonneg (x-h)
  have hε := hE.pos
  have h2 : 0 ≤ 2*ε/(u-x) := div_nonneg (by linarith) (by linarith)
  rcases min_cases K (2*ε/(u-x)) with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3]
  · linarith [hD.late hE hf hl hh hZ (by linarith) hxu hA]
  · rcases hD.slope_upper hE hf hl hh hx hxu hA with h4 | ⟨h4, -, -⟩
    · linarith
    · linarith [hf.anti (a := x-h) (b := x) (by exact (by linarith : c ≤ x-h))
        (by exact (by linarith : c ≤ x)) (by linarith)]

end Drawn
end OracleCount.StringLine
