module

public import CountClt.PiecesCrit
public import CountClt.Stops
import CountClt.Envelope
import Mathlib.Tactic

/-! # Densities that agree on a part

A part [u,v] of a density is replaced by a function with the same end values and the same integral
that is linear and steep on each third of [u,v] (`exists_fill`). `splice` joins two functions at a
point. A function with finitely many marks, such that every interval without a mark in its interior
has a steep part, has a steep part in every interval (`steep_of_marks`). `exists_outer`: for a
density with finitely many critical points there is a density with kinks that is equal to it at
distance at least ϑ from the critical points. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CLT

variable {f g φ : ℝ → ℝ} {a b c d u v p q l r μ h S Λ κ ϑ : ℝ} {Z P : Finset ℝ}

/-! ### Lipschitz bounds on an interval -/

/-- f has the Lipschitz constant S on [c,d]. -/
def LipOn (S : ℝ) (f : ℝ → ℝ) (c d : ℝ) : Prop :=
  ∀ x y, c ≤ x → x ≤ y → y ≤ d → |f y - f x| ≤ S*(y - x)

theorem LipOn.congr (h : LipOn S f c d) (hg : ∀ x ∈ Icc c d, g x = f x) : LipOn S g c d :=
  fun x y hx hxy hy => by
    rw [hg x ⟨hx, hxy.trans hy⟩, hg y ⟨hx.trans hxy, hy⟩]; exact h x y hx hxy hy

theorem LipOn.mono (h : LipOn S f c d) (hS : S ≤ Λ) : LipOn Λ f c d := fun x y hx hxy hy =>
  (h x y hx hxy hy).trans (mul_le_mul_of_nonneg_right hS (sub_nonneg.mpr hxy))

theorem LipOn.sub (h : LipOn S f c d) (h1 : c ≤ p) (h2 : q ≤ d) : LipOn S f p q :=
  fun x y hx hxy hy => h x y (h1.trans hx) hxy (hy.trans h2)

/-- Two adjacent intervals. -/
theorem LipOn.join (h1 : LipOn S f c u) (h2 : LipOn S f u d) : LipOn S f c d :=
  fun x y hx hxy hy => by
    rcases le_total y u with h3 | h3
    · exact h1 x y hx hxy h3
    rcases le_total u x with h4 | h4
    · exact h2 x y h4 hxy hy
    have h5 := h1 x u hx h4 le_rfl
    have h6 := h2 u y le_rfl h3 hy
    calc |f y - f x| ≤ |f y - f u| + |f u - f x| := abs_sub_le _ _ _
      _ ≤ S*(y-u) + S*(u-x) := add_le_add h6 h5
      _ = _ := by ring

/-! ### Two functions joined at a point -/

/-- f up to u, and g from u on. -/
def splice (f g : ℝ → ℝ) (u : ℝ) (x : ℝ) : ℝ := if x ≤ u then f x else g x

theorem splice_left (h : a ≤ u) : splice f g u a = f a := ite_eq_left h

theorem splice_right (he : f u = g u) (h : u ≤ a) : splice f g u a = g a := by
  rcases h.eq_or_lt with rfl | h
  · rw [splice_left le_rfl, he]
  · exact ite_eq_right h.not_ge

theorem splice_cont (hf : Continuous f) (hg : Continuous g) (he : f u = g u) :
    Continuous (splice f g u) :=
  Continuous.if_le hf hg continuous_id continuous_const fun x hx => by
    rw [show x = u from hx]; exact he

/-! ### The mean -/

theorem mean_near (hf : Continuous f) (huv : u < v) (h : ∀ x ∈ Icc u v, |f x - a| ≤ b) :
    |(∫ x in u..v, f x)/(v-u) - a| ≤ b := by
  have h0 : 0 < v - u := sub_pos.mpr huv
  have hI (c : ℝ) : ∫ _ in u..v, c = c*(v-u) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have h1 := intervalIntegral.integral_mono_on (μ := volume) huv.le
    (intervalIntegrable_const (c := a-b))
    (hf.intervalIntegrable u v) fun x hx => by linarith [(abs_le.mp (h x hx)).1]
  have h2 := intervalIntegral.integral_mono_on (μ := volume) huv.le (hf.intervalIntegrable u v)
    (intervalIntegrable_const (c := a+b)) fun x hx => by linarith [(abs_le.mp (h x hx)).2]
  rw [hI] at h1 h2
  rw [← le_div_iff₀ h0] at h1
  rw [← div_le_iff₀ h0] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Filling -/

theorem affine_integral (a m p q : ℝ) : ∫ x in p..q, (a + m*(x-p)) = a*(q-p) + m*(q-p)^2/2 := by
  have h (x : ℝ) : HasDerivAt (fun x => a*(x-p) + m*(x-p)^2/2) (a + m*(x-p)) x := by
    have h1 : HasDerivAt (fun x : ℝ => x-p) 1 x := (hasDerivAt_id x).sub_const p
    have h2 : HasDerivAt (fun x : ℝ => (x-p)^2) (2*(x-p)) x := by simpa using h1.fun_pow 2
    exact ((h1.const_mul a).fun_add ((h2.const_mul m).div_const 2)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- An affine function with a slope that is not too small and not too large. -/
theorem steep_affine {m : ℝ} (hφ : ∀ x ∈ Icc c d, φ x = a + m*(x-p))
    (h1 : 1/Λ ≤ |m|) (h2 : |m| ≤ Λ) : SteepOn Λ φ c d := by
  have key (x y : ℝ) (hxy : x ≤ y) (k : ℝ) (h1 : 1/Λ ≤ k) (h2 : k ≤ Λ) :
      (y-x)/Λ ≤ k*(y-x) ∧ k*(y-x) ≤ Λ*(y-x) := by
    have h0 := sub_nonneg.mpr hxy
    refine ⟨?_, mul_le_mul_of_nonneg_right h2 h0⟩
    calc (y-x)/Λ = 1/Λ*(y-x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 h0
  rcases le_total 0 m with hm | hm
  · rw [abs_of_nonneg hm] at h1 h2
    refine .inl fun x y hx hxy hy => ?_
    rw [hφ x ⟨hx, hxy.trans hy⟩, hφ y ⟨hx.trans hxy, hy⟩,
      show a + m*(y-p) - (a + m*(x-p)) = m*(y-x) by ring]
    exact key x y hxy m h1 h2
  · rw [abs_of_nonpos hm] at h1 h2
    refine .inr fun x y hx hxy hy => ?_
    simp only
    rw [hφ x ⟨hx, hxy.trans hy⟩, hφ y ⟨hx.trans hxy, hy⟩,
      show -(a + m*(y-p)) - -(a + m*(x-p)) = -m*(y-x) by ring]
    exact key x y hxy (-m) h1 h2

/-- A value between two values. -/
theorem affine_near {A B w x : ℝ} (hw : 0 < w) (hA : |A - μ| ≤ b) (hB : |B - μ| ≤ b) (h0 : p ≤ x)
    (h1 : x ≤ p + w) : |A + (B-A)/w*(x-p) - μ| ≤ b := by
  obtain ⟨t, ht⟩ : ∃ t, t = (x-p)/w := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by linarith) hw.le
  have t1 : t ≤ 1 := by rw [ht, div_le_one hw]; linarith
  have e : A + (B-A)/w*(x-p) - μ = (1-t)*(A-μ) + t*(B-μ) := by rw [ht]; field_simp; ring
  rw [e]
  have h2 := abs_le.mp hA
  have h3 := abs_le.mp hB
  have h4 : 0 ≤ 1 - t := by linarith
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- **Filling.** A continuous function on [u,v] with given end values and a given mean, linear and
steep on each third. -/
theorem exists_fill (huv : u < v) (hh : 0 < h) (ha : |a-μ| ≤ h/4) (hb : |b-μ| ≤ h/4) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ φ u = a ∧ φ v = b ∧ (∫ x in u..v, φ x) = μ*(v-u) ∧
      (∀ x ∈ Icc u v, |φ x - μ| ≤ 2*h) ∧ ∀ Λ, 6*h/(v-u) ≤ Λ → (v-u)/h ≤ Λ →
        LipOn Λ φ u v ∧ ∀ p q, u ≤ p → p < q → q ≤ v → u + (v-u)/3 ∉ Ioo p q →
          u + 2*((v-u)/3) ∉ Ioo p q → SteepOn Λ φ p q := by
  obtain ⟨w, hw⟩ : ∃ w, w = (v-u)/3 := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; linarith
  have hv : v = u + 3*w := by rw [hw]; ring
  obtain ⟨ν, hν⟩ : ∃ ν, ν = μ + (2*μ-a-b)/4 := ⟨_, rfl⟩
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  let f1 (x : ℝ) : ℝ := a + (ν+h-a)/w*(x-u)
  let f2 (x : ℝ) : ℝ := ν + h + (ν-h-(ν+h))/w*(x-(u+w))
  let f3 (x : ℝ) : ℝ := ν - h + (b-(ν-h))/w*(x-(u+2*w))
  have e1 : f1 (u+w) = f2 (u+w) := by simp only [f1, f2]; field_simp; ring
  have e2 : f2 (u+2*w) = f3 (u+2*w) := by simp only [f2, f3]; field_simp; ring
  let φ := splice f1 (splice f2 f3 (u+2*w)) (u+w)
  have e1' : f1 (u+w) = splice f2 f3 (u+2*w) (u+w) := by rw [splice_left (by linarith), e1]
  have p1 (x : ℝ) (hx : x ≤ u+w) : φ x = f1 x := splice_left hx
  have p2 (x : ℝ) (hx : u+w ≤ x) (hx' : x ≤ u+2*w) : φ x = f2 x := by
    simp only [φ]; rw [splice_right e1' hx, splice_left hx']
  have p3 (x : ℝ) (hx : u+2*w ≤ x) : φ x = f3 x := by
    simp only [φ]; rw [splice_right e1' (by linarith), splice_right e2 hx]
  have hc : Continuous φ := splice_cont (by fun_prop) (splice_cont (by fun_prop) (by fun_prop) e2)
    e1'
  refine ⟨φ, hc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p1 u (by linarith)]; simp [f1]
  · rw [p3 v (by linarith), hv]; simp only [f3]; field_simp; ring
  · have i1 : ∫ x in u..u+w, φ x = ∫ x in u..u+w, (a + (ν+h-a)/w*(x-u)) :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le (by linarith)] at hx; exact p1 x hx.2
    have i2 : ∫ x in u+w..u+2*w, φ x =
        ∫ x in u+w..u+2*w, (ν + h + (ν-h-(ν+h))/w*(x-(u+w))) :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le (by linarith)] at hx; exact p2 x hx.1 hx.2
    have i3 : ∫ x in u+2*w..v, φ x = ∫ x in u+2*w..v, (ν - h + (b-(ν-h))/w*(x-(u+2*w))) :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le (by linarith)] at hx; exact p3 x hx.1
    rw [affine_integral] at i1 i2 i3
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable u (u+w))
        (hc.intervalIntegrable (u+w) v),
      ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (u+w) (u+2*w))
        (hc.intervalIntegrable (u+2*w) v), i1, i2, i3, hv, hν]
    field_simp
    ring
  · intro x hx
    have k1 : |a - μ| ≤ 2*h := by linarith
    have k2 : |ν + h - μ| ≤ 2*h := abs_le.mpr ⟨by linarith, by linarith⟩
    have k3 : |ν - h - μ| ≤ 2*h := abs_le.mpr ⟨by linarith, by linarith⟩
    have k4 : |b - μ| ≤ 2*h := by linarith
    rcases le_total x (u+w) with h1 | h1
    · rw [p1 x h1]; exact affine_near hw0 k1 k2 hx.1 h1
    rcases le_total x (u+2*w) with h2 | h2
    · rw [p2 x h1 h2]; exact affine_near hw0 k2 k3 h1 (by linarith)
    · rw [p3 x h2]; exact affine_near hw0 k3 k4 h2 (by linarith [hx.2])
  · intro Λ hΛ1 hΛ2
    have hvu : v - u = 3*w := by linarith
    rw [hvu] at hΛ1 hΛ2 ⊢
    have hΛ : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ1
    have size {m : ℝ} (h1 : h/3 ≤ m) (h2 : m ≤ 2*h) : 1/Λ ≤ m/w ∧ m/w ≤ Λ := by
      constructor
      · rw [div_le_div_iff₀ hΛ hw0]
        rw [div_le_iff₀ hh] at hΛ2
        nlinarith
      · refine le_trans ?_ hΛ1
        rw [div_le_div_iff₀ hw0 (by positivity)]
        nlinarith
    have s1 : SteepOn Λ φ u (u+w) := by
      have := size (m := ν+h-a) (by linarith) (by linarith)
      refine steep_affine (fun x hx => p1 x hx.2) ?_ ?_ <;>
        rw [abs_of_pos (div_pos (by linarith) hw0)]
      exacts [this.1, this.2]
    have s2 : SteepOn Λ φ (u+w) (u+2*w) := by
      have := size (m := 2*h) (by linarith) le_rfl
      have e : |(ν-h-(ν+h))/w| = 2*h/w := by
        rw [show (ν-h-(ν+h))/w = -(2*h/w) by ring, abs_neg, abs_of_pos (by positivity)]
      refine steep_affine (fun x hx => p2 x hx.1 hx.2) ?_ ?_ <;> rw [e]
      exacts [this.1, this.2]
    have s3 : SteepOn Λ φ (u+2*w) v := by
      have := size (m := b-(ν-h)) (by linarith) (by linarith)
      refine steep_affine (fun x hx => p3 x hx.1) ?_ ?_ <;>
        rw [abs_of_pos (div_pos (by linarith) hw0)]
      exacts [this.1, this.2]
    refine ⟨LipOn.join (u := u+w) (fun x y hx hxy hy => s1.lip hΛ hx hxy hy)
      (LipOn.join (u := u+2*w) (fun x y hx hxy hy => s2.lip hΛ hx hxy hy)
        fun x y hx hxy hy => s3.lip hΛ hx hxy hy), fun p q hp hpq hq h1 h2 => ?_⟩
    rw [show u + 3*w/3 = u+w by ring] at h1
    rw [show u + 2*(3*w/3) = u+2*w by ring] at h2
    rcases le_or_gt q (u+w) with h3 | h3
    · exact s1.sub hp h3
    have h4 : u+w ≤ p := by by_contra! h4; exact h1 ⟨h4, h3⟩
    rcases le_or_gt q (u+2*w) with h5 | h5
    · exact s2.sub h4 h5
    have h6 : u+2*w ≤ p := by by_contra! h6; exact h2 ⟨h6, h5⟩
    exact s3.sub h6 hq

/-! ### Marks -/

/-- An interval has a part without a mark in its interior. -/
theorem exists_gap (P : Finset ℝ) : ∀ {l r : ℝ}, l < r → ∃ p q, l ≤ p ∧ p < q ∧ q ≤ r ∧
    (r-l)/2^P.card ≤ q - p ∧ ∀ a ∈ P, a ∉ Ioo p q := by
  classical
  induction P using Finset.induction_on with
  | empty => exact fun {l r} h => ⟨l, r, le_rfl, h, le_rfl, by simp, by simp⟩
  | insert a P ha ih =>
    intro l r hlr
    obtain ⟨l', r', h1, h2, h3, h4, h5⟩ : ∃ l' r', l ≤ l' ∧ l' < r' ∧ r' ≤ r ∧
        (r-l)/2 ≤ r' - l' ∧ a ∉ Ioo l' r' := by
      by_cases h : a ∈ Ioo l r
      · rcases le_total (a-l) (r-a) with h1 | h1
        · exact ⟨a, r, h.1.le, h.2, le_rfl, by linarith, fun h => h.1.false⟩
        · exact ⟨l, a, le_rfl, h.1, h.2.le, by linarith, fun h => h.2.false⟩
      · exact ⟨l, r, le_rfl, hlr, le_rfl, by linarith, h⟩
    obtain ⟨p, q, h6, h7, h8, h9, h10⟩ := ih h2
    refine ⟨p, q, h1.trans h6, h7, h8.trans h3, le_trans ?_ h9, fun x hx => ?_⟩
    · rw [Finset.card_insert_of_notMem ha, pow_succ, mul_comm, ← div_div]
      gcongr
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact fun h => h5 ⟨h6.trans_lt h.1, h.2.trans_le h8⟩
      · exact h10 x hx

/-- Steep parts between the marks give steep parts everywhere. -/
theorem steep_of_marks (P : Finset ℝ) (hκ : 0 < κ) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (h : ∀ p q, 0 ≤ p → l ≤ p → p < q → q ≤ r → q ≤ 1 → (∀ a ∈ P, a ∉ Ioo p q) →
      ∃ p' q', p ≤ p' ∧ q' ≤ q ∧ κ*(q-p) ≤ q' - p' ∧ SteepOn Λ f p' q') :
    ∃ p q, l ≤ p ∧ q ≤ r ∧ κ/2^P.card*(r-l) ≤ q - p ∧ SteepOn Λ f p q := by
  obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := exists_gap P hlr
  obtain ⟨p', q', h6, h7, h8, h9⟩ := h p q (hl.trans h1) h1 h2 h3 (h3.trans hr) h5
  refine ⟨p', q', h1.trans h6, h7.trans h3, le_trans ?_ h8, h9⟩
  calc κ/2^P.card*(r-l) = κ*((r-l)/2^P.card) := by ring
    _ ≤ _ := by gcongr

/-! ### The density away from the critical points -/

/-- The left end of the zone around z. -/
def zl (z ϑ : ℝ) : ℝ := max 0 (z-ϑ)

/-- The right end of the zone around z. -/
def zr (z ϑ : ℝ) : ℝ := min 1 (z+ϑ)

theorem zone_near {x z : ℝ} (hx : x ∈ Icc (zl z ϑ) (zr z ϑ)) : |x - z| ≤ ϑ :=
  abs_le.mpr ⟨by linarith [(le_max_right 0 (z-ϑ)).trans hx.1],
    by linarith [hx.2.trans (min_le_right 1 (z+ϑ))]⟩

/-- Distinct points of a finite set have a positive distance. -/
theorem exists_sep (Z : Finset ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → δ ≤ |z - z'| := by
  classical
  rcases Z.offDiag.eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun z hz z' hz' hne => ?_⟩
    have : (z, z') ∈ Z.offDiag := Finset.mem_offDiag.mpr ⟨hz, hz', hne⟩
    rw [h] at this; simp at this
  · obtain ⟨e, he, hmin⟩ := Z.offDiag.exists_min_image (fun e => |e.1 - e.2|) h
    refine ⟨|e.1 - e.2|, abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp he).2.2),
      fun z hz z' hz' hne => hmin (z, z') (Finset.mem_offDiag.mpr ⟨hz, hz', hne⟩)⟩

/-- One zone is filled. All other values stay. -/
theorem fill_zone {m z : ℝ} (hf : Continuous f) (hg : Continuous g) (hz : z ∈ Icc (0:ℝ) 1)
    (hϑ : 0 < ϑ) (hS : 0 < S) (hlip : LipOn S f 0 1) (hm : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x)
    (hϑm : 32*S*ϑ ≤ m) (hgf : ∀ x ∈ Icc (zl z ϑ) (zr z ϑ), g x = f x)
    (hgl : ∃ S, LipOn S g 0 1) :
    ∃ G : ℝ → ℝ, Continuous G ∧ (∀ x, x ≤ zl z ϑ → G x = g x) ∧ (∀ x, zr z ϑ ≤ x → G x = g x) ∧
      (∀ x ∈ Icc (zl z ϑ) (zr z ϑ), m/2 ≤ G x) ∧ (∫ x in (0:ℝ)..1, G x) = ∫ x in (0:ℝ)..1, g x ∧
      (∃ S, LipOn S G 0 1) ∧ ∃ (P : Finset ℝ) (Λ : ℝ), 0 < Λ ∧ zl z ϑ ∈ P ∧ zr z ϑ ∈ P ∧
        ∀ p q, zl z ϑ ≤ p → p < q → q ≤ zr z ϑ → (∀ a ∈ P, a ∉ Ioo p q) → SteepOn Λ G p q := by
  have hlen : zr z ϑ - zl z ϑ ≤ 2*ϑ := by
    have h1 : z - ϑ ≤ zl z ϑ := le_max_right _ _
    have h2 : zr z ϑ ≤ z + ϑ := min_le_right _ _
    linarith
  have hu : 0 ≤ zl z ϑ := le_max_left _ _
  have hv : zr z ϑ ≤ 1 := min_le_left _ _
  have huv : zl z ϑ < zr z ϑ := max_lt (lt_min one_pos (by linarith [hz.1]))
    (lt_min (by linarith [hz.2]) (by linarith))
  generalize zl z ϑ = u at *
  generalize zr z ϑ = v at *
  set μ := (∫ x in u..v, f x)/(v-u)
  have hμ : μ*(v-u) = ∫ x in u..v, f x := div_mul_cancel₀ _ (by linarith)
  have near (y : ℝ) (hy : y ∈ Icc u v) : |f y - μ| ≤ 8*S*ϑ/4 := by
    rw [abs_sub_comm]
    refine mean_near hf huv fun x hx => ?_
    have key {x y : ℝ} (hx : x ∈ Icc u v) (hy : y ∈ Icc u v) (hxy : x ≤ y) :
        |f y - f x| ≤ 8*S*ϑ/4 := by
      refine (hlip x y (hu.trans hx.1) hxy (hy.2.trans hv)).trans ?_
      nlinarith [hx.1, hy.2]
    rcases le_total x y with h | h
    · rw [abs_sub_comm]; exact key hx hy h
    · exact key hy hx h
  have hμm : m ≤ μ := by
    rw [le_div_iff₀ (by linarith)]
    have := intervalIntegral.integral_mono_on (μ := volume) huv.le
      (intervalIntegrable_const (c := m)) (hf.intervalIntegrable u v)
      fun x hx => hm x ⟨hu.trans hx.1, hx.2.trans hv⟩
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
  obtain ⟨φ, h1, h2, h3, h4, h5, h6⟩ := exists_fill huv (h := 8*S*ϑ) (by positivity)
    (near u ⟨le_rfl, huv.le⟩) (near v ⟨huv.le, le_rfl⟩)
  rw [← hgf u ⟨le_rfl, huv.le⟩] at h2
  rw [← hgf v ⟨huv.le, le_rfl⟩] at h3
  set Λ := max (6*(8*S*ϑ)/(v-u)) ((v-u)/(8*S*ϑ))
  obtain ⟨h7, h8⟩ := h6 Λ (le_max_left _ _) (le_max_right _ _)
  have hΛ : 0 < Λ := lt_max_of_lt_left (div_pos (by positivity) (by linarith))
  let G := splice g (splice φ g v) u
  have e2 : g u = splice φ g v u := by rw [splice_left huv.le, h2]
  have g1 (x : ℝ) (hx : x ≤ u) : G x = g x := splice_left hx
  have g2 (x : ℝ) (hx : x ∈ Icc u v) : G x = φ x := by
    simp only [G]; rw [splice_right e2 hx.1, splice_left hx.2]
  have g3 (x : ℝ) (hx : v ≤ x) : G x = g x := by
    simp only [G]; rw [splice_right e2 (huv.le.trans hx), splice_right h3 hx]
  have hG : Continuous G := splice_cont hg (splice_cont h1 hg h3) e2
  refine ⟨G, hG, g1, g3, fun x hx => ?_, ?_, ?_, {u, v, u + (v-u)/3, u + 2*((v-u)/3)}, Λ, hΛ,
    by simp, by simp, fun p q hp hpq hq h => ?_⟩
  · rw [g2 x hx]
    linarith [(abs_le.mp (h5 x hx)).1]
  · have i1 : ∫ x in (0:ℝ)..u, G x = ∫ x in (0:ℝ)..u, g x :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le hu] at hx; exact g1 x hx.2
    have i2 : ∫ x in u..v, G x = ∫ x in u..v, g x := by
      rw [intervalIntegral.integral_congr (g := φ) fun x hx => by
        rw [uIcc_of_le huv.le] at hx; exact g2 x hx, h4, hμ]
      exact intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le huv.le] at hx; exact (hgf x hx).symm
    have i3 : ∫ x in v..1, G x = ∫ x in v..1, g x :=
      intervalIntegral.integral_congr fun x hx => by
        rw [uIcc_of_le hv] at hx; exact g3 x hx.1
    have split (F : ℝ → ℝ) (hF : Continuous F) : ∫ x in (0:ℝ)..1, F x =
        (∫ x in (0:ℝ)..u, F x) + ((∫ x in u..v, F x) + ∫ x in v..1, F x) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _)
        (hF.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
        (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]
    rw [split G hG, split g hg, i1, i2, i3]
  · obtain ⟨S', hS'⟩ := hgl
    refine ⟨max S' Λ, LipOn.join (u := u) ?_ (LipOn.join (u := v) ?_ ?_)⟩
    · exact ((hS'.sub le_rfl (huv.le.trans hv)).congr fun x hx => g1 x hx.2).mono (le_max_left _ _)
    · exact (h7.congr g2).mono (le_max_right _ _)
    · exact ((hS'.sub (hu.trans huv.le) le_rfl).congr fun x hx => g3 x hx.1).mono (le_max_left _ _)
  · exact (h8 p q hp hpq hq (h _ (by simp)) (h _ (by simp))).congr fun x hx =>
      g2 x ⟨hp.trans hx.1, hx.2.trans hq⟩

/-- **The density away from the critical points.** G is a density with kinks, and G = f at distance
at least ϑ from Z. -/
theorem exists_outer (hr : Regular f) {Z : Finset ℝ} (hZ : ∀ z ∈ Z, z ∈ Icc (0:ℝ) 1)
    (hK : ∀ ϑ : ℝ, 0 < ϑ → ∃ κ Λ : ℝ, 0 < κ ∧ 1 ≤ Λ ∧ KinkedAt f κ Λ (off Z ϑ)) :
    ∃ ϑ₀ : ℝ, 0 < ϑ₀ ∧ ∀ ϑ, 0 < ϑ → ϑ ≤ ϑ₀ → ∃ G : ℝ → ℝ, Kinked G ∧ Continuous G ∧
      ∀ x ∈ Icc (0:ℝ) 1, x ∈ off Z ϑ → G x = f x := by
  classical
  obtain ⟨m, _, S₁, hB⟩ := exists_bounds hr.cont hr.pos hr.lip
  have hm := hB.lo_pos
  obtain ⟨S, hS, hlip⟩ : ∃ S, 0 < S ∧ LipOn S f 0 1 :=
    ⟨max S₁ 1, by positivity, LipOn.mono hB.lip (le_max_left _ _)⟩
  obtain ⟨δ, hδ, hsep⟩ := exists_sep Z
  refine ⟨min (m/(32*S)) (δ/2), by positivity, fun ϑ hϑ hϑ0 => ?_⟩
  have t1 : 32*S*ϑ ≤ m := by
    have := hϑ0.trans (min_le_left _ _); rwa [le_div_iff₀' (by positivity)] at this
  have t2 : 2*ϑ ≤ δ := by linarith [hϑ0.trans (min_le_right _ _)]
  have key (Z' : Finset ℝ) (hZ' : Z' ⊆ Z) : ∃ G : ℝ → ℝ, Continuous G ∧
      (∀ x ∈ Icc (0:ℝ) 1, x ∈ off Z' ϑ → G x = f x) ∧ (∀ x ∈ Icc (0:ℝ) 1, m/2 ≤ G x) ∧
      (∫ x in (0:ℝ)..1, G x) = 1 ∧ (∃ S, LipOn S G 0 1) ∧ ∃ (P : Finset ℝ) (Λ : ℝ), 0 < Λ ∧
        ∀ p q, 0 ≤ p → p < q → q ≤ 1 → (∀ a ∈ P, a ∉ Ioo p q) →
          SteepOn Λ G p q ∨ Icc p q ⊆ off Z' ϑ := by
    induction Z' using Finset.induction_on with
    | empty => exact ⟨f, hr.cont, fun _ _ _ => rfl, fun x hx => by linarith [hB.low x hx],
        hr.h1.mass, ⟨S, hlip⟩, ∅, 1, one_pos, fun p q _ _ _ _ => .inr fun x _ => by simp [off]⟩
    | insert z Z' hz ih =>
      obtain ⟨g, g1, g2, g3, g4, g5, P, Λ, hΛ, g6⟩ := ih ((Finset.subset_insert _ _).trans hZ')
      have hz' : z ∈ Z := hZ' (Finset.mem_insert_self _ _)
      have inI (x : ℝ) (hx : x ∈ Icc (zl z ϑ) (zr z ϑ)) : x ∈ Icc (0:ℝ) 1 :=
        ⟨(le_max_left _ _).trans hx.1, hx.2.trans (min_le_left _ _)⟩
      have hgf : ∀ x ∈ Icc (zl z ϑ) (zr z ϑ), g x = f x := fun x hx => by
        refine g2 x (inI x hx) fun z' h' => ?_
        have h1 := hsep z hz' z' (hZ' (Finset.mem_insert_of_mem h')) (by rintro rfl; exact hz h')
        have h2 := zone_near hx
        have h3 : |z - z'| ≤ |x - z| + |x - z'| := by
          rw [abs_sub_comm x z]; exact abs_sub_le _ _ _
        linarith
      obtain ⟨G, k1, k2, k3, k4, k5, k6, P', Λ', hΛ', k7, k8, k9⟩ := fill_zone hr.cont g1 (hZ z hz')
        hϑ hS hlip hB.low t1 hgf g5
      have out (x : ℝ) (h : ϑ ≤ |x - z|) : x ≤ zl z ϑ ∨ zr z ϑ ≤ x := by
        rcases le_abs'.mp h with h | h
        · exact .inl (le_max_of_le_right (by linarith))
        · exact .inr (min_le_of_right_le (by linarith))
      have same (x : ℝ) (h : x ≤ zl z ϑ ∨ zr z ϑ ≤ x) : G x = g x := h.elim (k2 x) (k3 x)
      refine ⟨G, k1, fun x hx ho => ?_, fun x hx => ?_, k5.trans g4, k6, P ∪ P', max Λ Λ',
        by positivity, fun p q hp hpq hq h => ?_⟩
      · rw [same x (out x (ho z (Finset.mem_insert_self _ _)))]
        exact g2 x hx fun z' h' => ho z' (Finset.mem_insert_of_mem h')
      · rcases le_total x (zl z ϑ) with h | h
        · rw [k2 x h]; exact g3 x hx
        rcases le_total (zr z ϑ) x with h' | h'
        · rw [k3 x h']; exact g3 x hx
        · exact k4 x ⟨h, h'⟩
      · have hP (a : ℝ) (ha : a ∈ P) := h a (Finset.mem_union_left _ ha)
        have hP' (a : ℝ) (ha : a ∈ P') := h a (Finset.mem_union_right _ ha)
        have outer (hs : ∀ x ∈ Icc p q, x ≤ zl z ϑ ∨ zr z ϑ ≤ x)
            (hfar : ∀ x ∈ Icc p q, ϑ ≤ |x - z|) :
            SteepOn (max Λ Λ') G p q ∨ Icc p q ⊆ off (insert z Z') ϑ := by
          rcases g6 p q hp hpq hq hP with h1 | h1
          · exact .inl ((h1.congr fun x hx => same x (hs x hx)).mono hΛ (le_max_left _ _))
          · refine .inr fun x hx z' h' => ?_
            rcases Finset.mem_insert.mp h' with rfl | h'
            exacts [hfar x hx, h1 hx z' h']
        rcases le_or_gt q (zl z ϑ) with h1 | h1
        · refine outer (fun x hx => .inl (hx.2.trans h1)) fun x hx => ?_
          have h2 : zl z ϑ = z - ϑ := max_eq_right (by
            by_contra! h3
            have : zl z ϑ = 0 := max_eq_left h3.le
            linarith)
          rw [abs_sub_comm]
          exact le_abs.mpr (.inl (by linarith [hx.2]))
        have h2 : zl z ϑ ≤ p := by by_contra! h2; exact hP' _ k7 ⟨h2, h1⟩
        rcases le_or_gt (zr z ϑ) p with h3 | h3
        · refine outer (fun x hx => .inr (h3.trans hx.1)) fun x hx => ?_
          have h4 : zr z ϑ = z + ϑ := min_eq_right (by
            by_contra! h4
            have : zr z ϑ = 1 := min_eq_left h4.le
            linarith)
          exact le_abs.mpr (.inl (by linarith [hx.1]))
        have h4 : q ≤ zr z ϑ := by by_contra! h4; exact hP' _ k8 ⟨h3, h4⟩
        exact .inl ((k9 p q h2 hpq h4 hP').mono hΛ' (le_max_right _ _))
  obtain ⟨G, g1, g2, g3, g4, ⟨S', g5⟩, P, Λ', hΛ', g6⟩ := key Z Finset.Subset.rfl
  obtain ⟨κ, Λ, hκ, hΛ, h1⟩ := hK ϑ hϑ
  refine ⟨G, ⟨fun x hx => by linarith [g3 x hx], ⟨max S' 1, by positivity,
    g5.mono (le_max_left _ _)⟩, ?_, g4⟩, g1, g2⟩
  refine ⟨min κ 1/2^P.card, max Λ Λ', by positivity, by positivity, fun l r hl hlr hr => ?_⟩
  refine steep_of_marks P (by positivity) hl hlr hr fun p q hp _ hpq _ hq h => ?_
  have h0 : 0 ≤ q - p := by linarith
  rcases g6 p q hp hpq hq h with h2 | h2
  · exact ⟨p, q, le_rfl, le_rfl, mul_le_of_le_one_left h0 (min_le_right _ _),
      h2.mono hΛ' (le_max_right _ _)⟩
  · obtain ⟨p', q', h3, h4, h5, h6⟩ := h1 p q hp hpq hq ⟨p, h2 ⟨le_rfl, hpq.le⟩, le_rfl, hpq.le⟩
    refine ⟨p', q', h3, h4, (mul_le_mul_of_nonneg_right (min_le_left _ _) h0).trans h5,
      (h6.congr fun x hx => ?_).mono (by linarith) (le_max_left _ _)⟩
    have hx' : x ∈ Icc p q := ⟨h3.trans hx.1, hx.2.trans h4⟩
    exact g2 x ⟨hp.trans hx'.1, hx'.2.trans hq⟩ (h2 hx')

end OracleCount.CLT
