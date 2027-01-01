import MiddleCut.SampleMean
import MiddleCut.Near

/-! # What a block of the sample pays

The block (l,r) is good if its bias and its signal are close to those of the local model. Then every
near best cut in the middle half, kept or removed, pays the charge of the block. -/

open MeasureTheory Set
noncomputable section
namespace MiddleCut
open OracleCount OracleCount.Cart
open OracleCount.RandomCuts (bump arch dev bump_dev)

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {l r c σ ε δ : ℝ}

/-- How much the cut u of the bin (l,r) lowers the empirical squared loss. This is what CART compares. -/
def gain (X : Fin n → ℝ) (l r u : ℝ) : ℝ :=
  sampleMass X l u^2/(u-l) + sampleMass X u r^2/(r-u) - sampleMass X l r^2/(r-l)

/-- The cut c lies in the middle half of (l,r), and no other cut there has a gain larger by δ/n. -/
def NearBest (δ : ℝ) (X : Fin n → ℝ) (l r c : ℝ) : Prop :=
  c ∈ Icc (l+(r-l)/4) (l+3*(r-l)/4) ∧ ∀ u ∈ Icc (l+(r-l)/4) (l+3*(r-l)/4), gain X l r u ≤ gain X l r c + δ/n

/-- The contrast of the true distribution at the fraction p, in standard units. -/
def signal (f : ℝ → ℝ) (n : ℕ) (l r p : ℝ) : ℝ :=
  2*√(n:ℝ)*dev (prim f) l r (l+(r-l)*p)/(√(prim f r - prim f l)*scale p)

/-- The block behaves nearly as in the local model. -/
structure Good (f : ℝ → ℝ) (n : ℕ) (σ ε l r : ℝ) : Prop where
  stop : (4-ε)*(prim f r - prim f l) ≤ n*(r-l)*SharpRisk.bias f l r
  cut : ∀ u ∈ Ioo l r, (1-ε)*(prim f r - prim f l) ≤ n*(r-l)*(SharpRisk.bias f l u + SharpRisk.bias f u r)
  signal : ∀ p ∈ Icc (1/4:ℝ) (3/4), |σ*signal f n l r p - √3*scale p| ≤ ε

/-- The mean height of the block. -/
def height (f : ℝ → ℝ) (l r : ℝ) : ℝ := (prim f r - prim f l)/(r-l)

theorem gain_bump (h1 : l ≤ c) (h2 : c ≤ r) : gain X l r c = bump (leftCDF X) l r c := by
  unfold gain bump
  rw [sampleMass_eq X h1, sampleMass_eq X h2, sampleMass_eq X (h1.trans h2)]

theorem arch_scale {p : ℝ} (hlr : l < r) (hp : p ∈ Icc (1/4:ℝ) (3/4)) : arch l r (l+(r-l)*p) = (r-l)*scale p^2/4 := by
  have := sub_pos.mpr hlr
  unfold arch
  rw [scale_sq hp]; field_simp; ring

theorem stop_pays (hf : Continuous f) (hn : 0 < n) (hlr : l < r) (hd : 0 < prim f r - prim f l) (H : Good f n σ ε l r)
    (hσ : σ = 1 ∨ σ = -1) (he : 0 ≤ ε) (N : ℕ) :
    height f l r/n*(dueOf N (fun p => σ*path f X l r p) - 13*ε) ≤ binLossOf f X l r := by
  have w := sub_pos.mpr hlr
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have hh : 0 < height f l r := div_pos hd w
  rw [SharpRisk.binLossOf_bias hf X hlr]
  have h1 : (4-ε)*(height f l r/n) ≤ SharpRisk.bias f l r := by
    have := H.stop
    unfold height
    rw [← mul_div_assoc, ← mul_div_assoc, div_div, div_le_iff₀ (by positivity)]
    linarith
  have h2 : massErr f X l r^2/(r-l) = height f l r/n*(σ*path f X l r 1)^2 := by
    have s2 : σ^2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    unfold path height
    rw [mul_pow, s2, mul_one, add_sub_cancel, div_pow, mul_pow, Real.sq_sqrt n0.le, Real.sq_sqrt hd.le]
    field_simp
  have h3 : dueOf N (fun p => σ*path f X l r p) ≤ (σ*path f X l r 1)^2 + 4 := by
    have h := (toll_mem (top N fun i => scoreOf (fun p => σ*path f X l r p) (spot i))).2
    unfold dueOf
    linarith [min_le_right 12 ((σ*path f X l r 1)^2)]
  have h4 : 0 < height f l r/n := by positivity
  rw [h2]
  nlinarith

theorem cut_pays (hf : Continuous f) (hn : 0 < n) (hlr : l < r) (hd : 0 < prim f r - prim f l) (H : Good f n σ ε l r)
    (hσ : σ = 1 ∨ σ = -1) (he : 0 ≤ ε) (hδ : δ*(r-l) ≤ ε^2*(prim f r - prim f l)) (hc : NearBest δ X l r c) (N : ℕ) :
    height f l r/n*(dueOf N (fun p => σ*path f X l r p) - 13*ε) ≤ binLossOf f X l c + binLossOf f X c r := by
  have w := sub_pos.mpr hlr
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have hh : 0 < height f l r := div_pos hd w
  have sa : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have s2 : σ^2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have sn := Real.sqrt_pos.mpr n0
  have sd := Real.sqrt_pos.mpr hd
  have qn := Real.sq_sqrt n0.le
  have qd := Real.sq_sqrt hd.le
  set d := prim f r - prim f l with hdd
  let E : ℝ → ℝ := fun u => leftCDF X u - prim f u
  have err {a b : ℝ} (h : a ≤ b) : massErr f X a b = E b - E a := by
    unfold massErr; rw [sampleMass_eq X h]; simp only [E]; ring
  let T : ℝ → ℝ := fun p => 2*√(n:ℝ)*dev (leftCDF X) l r (l+(r-l)*p)/(√d*scale p)
  let Z : ℝ → ℝ := fun p => 2*(path f X l r p - p*path f X l r 1)/scale p
  have pos {p : ℝ} (hp : p ∈ Icc (1/4:ℝ) (3/4)) : 0 < scale p ∧ scale p ≤ 1 ∧ l < l+(r-l)*p ∧ l+(r-l)*p < r := by
    obtain ⟨a1, a2⟩ := scale_bounds hp.1 hp.2
    exact ⟨by linarith, a2, by nlinarith [hp.1], by nlinarith [hp.2]⟩
  have devE {p : ℝ} (hp : p ∈ Icc (1/4:ℝ) (3/4)) : dev E l r (l+(r-l)*p) = √d/√(n:ℝ)*(path f X l r p - p*path f X l r 1) := by
    obtain ⟨_, _, h1, h2⟩ := pos hp
    unfold path dev
    rw [mul_one, add_sub_cancel, err h1.le, err hlr.le, ← hdd]
    field_simp; ring
  have split {p : ℝ} (hp : p ∈ Icc (1/4:ℝ) (3/4)) : T p = signal f n l r p + Z p := by
    have s0 := (pos hp).1
    have e : dev (leftCDF X) l r (l+(r-l)*p) = dev (prim f) l r (l+(r-l)*p) + dev E l r (l+(r-l)*p) := by
      unfold dev; simp only [E]; ring
    simp only [T, Z]
    rw [e, devE hp]
    unfold signal
    rw [← hdd]
    field_simp
  have bumpT {p : ℝ} (hp : p ∈ Icc (1/4:ℝ) (3/4)) : gain X l r (l+(r-l)*p) = height f l r/n*T p^2 := by
    obtain ⟨s0, _, h1, h2⟩ := pos hp
    rw [gain_bump h1.le h2.le, bump_dev h1 h2, arch_scale hlr hp]
    simp only [T]
    unfold height
    rw [← hdd, div_pow, mul_pow, mul_pow, mul_pow, qn, qd]
    field_simp; ring
  have bumpZ {p : ℝ} (hp : p ∈ Icc (1/4:ℝ) (3/4)) : bump E l r (l+(r-l)*p) = height f l r/n*Z p^2 := by
    obtain ⟨s0, _, h1, h2⟩ := pos hp
    rw [bump_dev h1 h2, arch_scale hlr hp, devE hp]
    simp only [Z]
    unfold height
    rw [← hdd, div_pow, mul_pow, mul_pow, div_pow, qn, qd]
    field_simp; ring
  obtain ⟨⟨c1, c2⟩, best⟩ := hc
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ Icc (1/4:ℝ) (3/4), l+(r-l)*p = c := by
    refine ⟨(c-l)/(r-l), ⟨?_, ?_⟩, by field_simp; ring⟩
    · rw [le_div_iff₀ w]; linarith
    · rw [div_le_iff₀ w]; linarith
  obtain ⟨s0, s1, h1, h2⟩ := pos hp
  have hT {q : ℝ} (hq : q ∈ Icc (1/4:ℝ) (3/4)) : |T q| ≤ |T p| + ε := by
    have b := best (l+(r-l)*q) ⟨by nlinarith [hq.1], by nlinarith [hq.2]⟩
    rw [bumpT hq, bumpT hp] at b
    have b2 : T q^2 ≤ T p^2 + ε^2 := by
      have e : δ/n ≤ height f l r/n*ε^2 := by
        unfold height
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right n0, div_mul_eq_mul_div, le_div_iff₀ w]
        linarith
      have h : height f l r/n*T q^2 ≤ height f l r/n*(T p^2 + ε^2) := by rw [mul_add]; linarith
      exact le_of_mul_le_mul_left h (by positivity)
    refine abs_le_of_sq_le_sq ?_ (by positivity) |> fun h => h
    rw [add_sq, sq_abs]
    nlinarith [mul_nonneg (abs_nonneg (T p)) he]
  have sig {q : ℝ} (hq : q ∈ Icc (1/4:ℝ) (3/4)) : |σ*T q - scoreOf (fun p => σ*path f X l r p) q| ≤ ε := by
    have e : σ*T q - scoreOf (fun p => σ*path f X l r p) q = σ*signal f n l r q - √3*scale q := by
      rw [split hq]; unfold scoreOf; simp only [Z]; ring
    rw [e]; exact H.signal q hq
  have t1 : top N (fun i => scoreOf (fun p => σ*path f X l r p) (spot i)) ≤ √3*scale p + |Z p| + 3*ε := by
    refine top_le fun i _ => ?_
    have a1 := (abs_le.mp (sig (spot_mem i))).1
    have a2 := hT (spot_mem i)
    have a3 : σ*T (spot i) ≤ |T (spot i)| := (le_abs_self _).trans_eq (by rw [abs_mul, sa, one_mul])
    have a4 : |T p| ≤ √3*scale p + ε + |Z p| := by
      have h3 : |σ*signal f n l r p| ≤ √3*scale p + ε := by
        have := H.signal p hp
        have b := abs_sub_abs_le_abs_sub (σ*signal f n l r p) (√3*scale p)
        rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg 3) s0.le)] at b
        linarith
      rw [abs_mul, sa, one_mul] at h3
      rw [split hp]
      exact (abs_add_le _ _).trans (by linarith)
    linarith
  have t2 : toll (top N (fun i => scoreOf (fun p => σ*path f X l r p) (spot i))) ≤ Z p^2 + 12*ε := by
    have a1 := toll_noise s1 (le_refl (√3*scale p + |Z p|))
    have a2 := toll_lip (√3*scale p + |Z p| + 3*ε) (√3*scale p + |Z p|)
    rw [add_sub_cancel_left, abs_of_nonneg (by linarith : 0 ≤ 3*ε)] at a2
    linarith [toll_mono t1, le_abs_self (toll (√3*scale p + |Z p| + 3*ε) - toll (√3*scale p + |Z p|))]
  have h3 : dueOf N (fun p => σ*path f X l r p) ≤ (σ*path f X l r 1)^2 + 1 + (Z p^2 + 12*ε) := by
    unfold dueOf
    linarith [min_le_right 12 ((σ*path f X l r 1)^2)]
  have h4 : 0 < height f l r/n := by positivity
  have noise : massErr f X l (l+(r-l)*p)^2/(l+(r-l)*p-l) + massErr f X (l+(r-l)*p) r^2/(r-(l+(r-l)*p)) =
      height f l r/n*((σ*path f X l r 1)^2 + Z p^2) := by
    have e1 : massErr f X l r^2/(r-l) = height f l r/n*(σ*path f X l r 1)^2 := by
      unfold path height
      rw [mul_pow, s2, mul_one, add_sub_cancel, div_pow, mul_pow, ← hdd, qn, qd]
      field_simp
    rw [mul_add, ← bumpZ hp, ← e1, err h1.le, err h2.le, err hlr.le]
    unfold bump; ring
  have b := H.cut _ ⟨h1, h2⟩
  have b2 : (1-ε)*(height f l r/n) ≤ SharpRisk.bias f l (l+(r-l)*p) + SharpRisk.bias f (l+(r-l)*p) r := by
    unfold height
    rw [← hdd, ← mul_div_assoc, ← mul_div_assoc, div_div, div_le_iff₀ (by positivity)]
    linarith
  rw [SharpRisk.binLossOf_bias hf X h1, SharpRisk.binLossOf_bias hf X h2]
  nlinarith

end MiddleCut
