module

public import SlopeNeeded.Long
public import SlopeNeeded.Path
public import PilotLower.Few
import Mathlib.Tactic

/-! # From the path to a window

`Size` collects the constants. They depend on the slope a of f, on the slope a + σ' of the other
function with σ/σ' in (0,1], and on bounds for the density, but not on n. If the path of the counts
follows the curve `peaks` of a window, and both slopes are nearly constant there, then every
partition can be improved in the window for f or for S, or it has a long bin (`window_cases`). -/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.SlopeNeeded
open NoUniform FrequencyRule PilotFine

variable {f g s : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins}

/-- The constants of a window, in units of n^{-1/3}. -/
structure Size (a σ lo hi H L h κ ϑ d μ : ℝ) (M : ℕ) : Prop where
  wide : Wide a hi H L
  lo0 : 0 < lo
  σ0 : σ ≠ 0
  M1 : 1 ≤ M
  h0 : 0 < h
  h1 : h ≤ 1
  κ0 : 0 < κ
  κ1 : κ ≤ 1
  ϑ0 : 0 < ϑ
  ϑa : ϑ ≤ |a|/4
  hd : d = 4*L + 2*(hi*h) + hi*(2*M*h)
  hμ : μ = (2*L+hi)/lo
  μℓ : μ ≤ 2*M*h/2000
  small : 2*(|a|+|σ|)*h + 4*(ϑ*(d/lo)) + 4*κ/h ≤ |σ| * (2*M*h)/100
  amp : |σ| * (2*M*h)^2 ≤ 1

/-- Outside O all means of ψ inside [A,B] are at most ϑ. -/
def Flat (ψ : ℝ → ℝ) (A B ϑ : ℝ) (O : Set ℝ) : Prop :=
  ∀ y ∉ O, ∀ l r, A ≤ l → l ≤ y → y ≤ r → r ≤ B → ∫ x in l..r, ψ x ≤ ϑ*(r-l)

/-- The curve of a window that starts at time p. The inner part starts at y. -/
def peaks (f : ℝ → ℝ) (T σ lo h y : ℝ) (M : ℕ) (t : ℝ) : ℝ :=
  zig M (fun j => T*prim f (y+(2*j+1)*(h/T))) (fun j => σ/2*((2*j+1)*h*((2*j+1)*h-2*M*h)))
    (lo*h) t

variable {a σ lo hi H L h κ ϑ d μ A A' T p y : ℝ} {M : ℕ}

theorem Size.d_pos (Z : Size a σ lo hi H L h κ ϑ d μ M) : 0 < d := by
  have := Z.h0; have := Z.wide.one; have := Z.wide.hi_one
  rw [Z.hd]; positivity

theorem peak_height {j : ℕ} (hj : j < M) (hh : 0 ≤ h) (σ : ℝ) :
    |σ/2*((2*j+1)*h*((2*j+1)*h-2*M*h))| ≤ |σ| * (2*M*h)^2/2 := by
  have h1 : (j:ℝ)+1 ≤ M := by exact_mod_cast hj
  have h2 := mul_le_mul_of_nonneg_right h1 hh
  have h3 : 0 ≤ (j:ℝ)*h := by positivity
  rw [abs_mul, abs_div, abs_two, abs_mul]
  have h4 : |(2*j+1)*h| ≤ 2*M*h := by rw [abs_le]; constructor <;> linarith
  have h5 : |(2*j+1)*h-2*M*h| ≤ 2*M*h := by rw [abs_le]; constructor <;> linarith
  have := mul_le_mul_of_nonneg_left (mul_le_mul h4 h5 (abs_nonneg _) ((abs_nonneg _).trans h4))
    (show 0 ≤ |σ|/2 by positivity)
  linarith

/-- Position of a window: y is the start of the inner part, and the window has room in [A,A']. -/
structure Place (f : ℝ → ℝ) (A A' hi L h d T p y : ℝ) : Prop where
  mem : y ∈ Icc A A'
  time : T*prim f y = p + 2*L + hi*h
  left : T*prim f A ≤ p
  right : p + d ≤ T*prim f A'

theorem Place.inner (P : Place f A A' hi L h d T p y) (hD : Dens f g) (sp : Spot f lo hi A A')
    (Z : Size a σ lo hi H L h κ ϑ d μ M) (hT : 0 < T) {u : ℝ} (h0 : 0 ≤ u) (hu : u ≤ 2*M*h) :
    y + u/T ∈ Icc A A' ∧ T*prim f (y+u/T) ≤ p + 2*L + hi*h + hi*u := by
  have hhi := sp.hi_pos
  have hh := Z.h0
  have hL := Z.wide.one
  obtain ⟨z, hz, hzt⟩ := time_onto (T := T) (t := p + 2*L + hi*h + hi*u) hD.cont P.mem.2
    ⟨by rw [P.time]; linarith [mul_nonneg hhi.le h0], by
      have h1 := P.right
      rw [Z.hd] at h1
      linarith [mul_le_mul_of_nonneg_left hu hhi.le, mul_pos hhi hh]⟩
  have h1 := (sp.time hD.cont hT.le P.mem.1 hz.1 hz.2).2
  rw [hzt, P.time] at h1
  have h2 : u ≤ T*(z-y) := le_of_mul_le_mul_left (by linarith) hhi
  have h3 : y + u/T ≤ z := by
    rw [← le_sub_iff_add_le', div_le_iff₀ hT]; linarith
  refine ⟨⟨P.mem.1.trans (le_add_of_nonneg_right (by positivity)), h3.trans hz.2⟩, ?_⟩
  rw [← hzt]
  exact mul_le_mul_of_nonneg_left (hD.mono h3) hT.le

/-- Properties of the curve of a window. -/
theorem Place.peaks (P : Place f A A' hi L h d T p y) (hD : Dens f g) (sp : Spot f lo hi A A')
    (Z : Size a σ lo hi H L h κ ϑ d μ M) (hT : 0 < T) :
    (∀ t u, |peaks f T σ lo h y M t - peaks f T σ lo h y M u| ≤ M/(lo*h)*|t-u|) ∧
    (∀ t, |peaks f T σ lo h y M t| ≤ 1) ∧
    (∀ t, t ≤ T*prim f y ∨ T*prim f (y+2*M*h/T) ≤ t → peaks f T σ lo h y M t = 0) ∧
    (∀ j ≤ M, peaks f T σ lo h y M (T*prim f (y+2*j*(h/T))) = 0) ∧
    (∀ j < M, peaks f T σ lo h y M (T*prim f (y+(2*j+1)*(h/T))) =
      σ/2*((2*j+1)*h*((2*j+1)*h-2*M*h))) := by
  have hh := Z.h0
  have hlo := sp.pos
  have hω : 0 < lo*h := by positivity
  -- times between two points of the inner part
  have gap (u v : ℝ) (h0 : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 2*M*h) :
      lo*(v-u) ≤ T*prim f (y+v/T) - T*prim f (y+u/T) := by
    have h1 := (P.inner hD sp Z hT h0 (huv.trans hv)).1
    have h2 := (P.inner hD sp Z hT (h0.trans huv) hv).1
    have h3 := (sp.time hD.cont hT.le h1.1
      (show y+u/T ≤ y+v/T by linarith [div_le_div_of_nonneg_right huv hT.le]) h2.2).1
    refine le_of_eq_of_le ?_ h3; field_simp; ring
  have e1 (j : ℕ) : y+(2*j+1)*(h/T) = y+((2*j+1)*h)/T := by ring
  have e2 (j : ℕ) : y+2*j*(h/T) = y+(2*j*h)/T := by ring
  have hle {i j : ℕ} (hij : i < j) : (i:ℝ)*h + h ≤ j*h := by
    have : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    linarith [mul_le_mul_of_nonneg_right this hh.le]
  have hc (j : ℕ) (hj : j < M) : |σ/2*((2*j+1)*h*((2*j+1)*h-2*M*h))| ≤ 1 := by
    linarith [peak_height hj hh.le σ, Z.amp]
  have hs : ∀ i < M, ∀ j < M, i ≠ j →
      2*(lo*h) ≤ |T*prim f (y+(2*i+1)*(h/T)) - T*prim f (y+(2*j+1)*(h/T))| := by
    have aux (i j : ℕ) (hij : i < j) (hj : j < M) :
        2*(lo*h) ≤ T*prim f (y+(2*j+1)*(h/T)) - T*prim f (y+(2*i+1)*(h/T)) := by
      have k1 := hle hij
      have k2 := hle hj
      have k0 : 0 ≤ (i:ℝ)*h := by positivity
      rw [e1, e1]
      refine le_trans ?_ (gap _ _ (by linarith) (by linarith) (by linarith))
      have := mul_le_mul_of_nonneg_left k1 hlo.le
      linarith
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with h1 | h1
    · rw [abs_sub_comm]; exact (aux i j h1 hj).trans (le_abs_self _)
    · exact (aux j i h1 hi).trans (le_abs_self _)
  refine ⟨fun t u => ?_, zig_bound hω zero_le_one hc hs, fun t ht => ?_, fun j hj => ?_,
    fun j hj => zig_peak hω hs hj⟩
  · have := zig_lip hω hc t u (s := fun j => T*prim f (y+(2*j+1)*(h/T)))
    rwa [mul_one] at this
  · refine zig_zero hω fun i hi => ?_
    have k2 := hle hi
    have k0 : 0 ≤ (i:ℝ)*h := by positivity
    rcases ht with ht | ht
    · have k3 := gap 0 ((2*i+1)*h) le_rfl (by linarith) (by linarith)
      rw [zero_div, add_zero, ← e1] at k3
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      linarith [mul_nonneg hlo.le k0]
    · have k3 := gap ((2*i+1)*h) (2*M*h) (by linarith) (by linarith) le_rfl
      rw [← e1] at k3
      refine le_trans ?_ (le_abs_self _)
      linarith [mul_le_mul_of_nonneg_left k2 hlo.le]
  · refine zig_zero hω fun i hi => ?_
    have k2 := hle hi
    have k0 : 0 ≤ (i:ℝ)*h := by positivity
    have k4 : (j:ℝ)*h ≤ M*h := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh.le
    have k5 : 0 ≤ (j:ℝ)*h := by positivity
    rw [e1, e2]
    rcases Nat.lt_or_ge i j with h1 | h1
    · have k1 := hle h1
      refine le_trans ?_ ((gap ((2*i+1)*h) (2*j*h) (by linarith) (by linarith)
        (by linarith)).trans (le_abs_self _))
      linarith [mul_le_mul_of_nonneg_left k1 hlo.le]
    · have k1 : (j:ℝ)*h ≤ i*h := mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hh.le
      rw [abs_sub_comm]
      refine le_trans ?_ ((gap (2*j*h) ((2*i+1)*h) (by linarith) (by linarith)
        (by linarith)).trans (le_abs_self _))
      linarith [mul_le_mul_of_nonneg_left k1 hlo.le]

/-- The end of the inner part and the start of the right stretch, in time. -/
def rightTime (f : ℝ → ℝ) (T hi h y : ℝ) (M : ℕ) : ℝ := T*prim f (y+2*M*h/T) + hi*h

/-- The errors of the counts in a window that follows its curve. -/
structure Quiet (f : ℝ → ℝ) (X : Fin n → ℝ) (A A' σ hi H L h κ d T p y c : ℝ) (M : ℕ) : Prop where
  flat : ∀ x ∈ Icc A A', T*prim f x ∈ Icc p (p+d) → x ≤ y ∨ y+2*M*(h/T) ≤ x →
    |cdfDev f X x - c| ≤ κ/T^2
  even : ∀ j ≤ M, |cdfDev f X (y+2*j*(h/T)) - c| ≤ κ/T^2
  odd : ∀ j < M, |cdfDev f X (y+(2*j+1)*(h/T)) - c -
    σ/2*((2*j+1)*(h/T)*((2*j+1)*(h/T)-2*M*(h/T)))| ≤ κ/T^2
  grow : ∀ q, p ≤ q+L → q+L ≤ p+d → ∀ x ∈ Icc A A',
    |discr f X T x - T^2*c| ≤ H + |T*prim f x - (q+L)|

theorem quiet {H₀ : ℝ} (P : Place f A A' hi L h d T p y) (hD : Dens f g) (sp : Spot f lo hi A A')
    (Z : Size a σ lo hi H L h κ ϑ d μ M) (hT : 1 ≤ T) (hTκ : 4/κ ≤ T) (hn : (n:ℝ) = T^3)
    (hX : Reg f X) (hH : H₀ + 4 ≤ H) (hH0 : 0 ≤ H₀)
    (ht : Track (batchZ n T (times f X)) (peaks f T σ lo h y M) p d (κ/2) H₀ 0 T) :
    ∃ c, Quiet f X A A' σ hi H L h κ d T p y c M := by
  have hT0 : 0 < T := by linarith
  have hh := Z.h0
  have hd := Z.d_pos
  have hhi := sp.hi_pos
  have hL := Z.wide.one
  obtain ⟨z1, z2, z3, z4, z5⟩ := P.peaks hD sp Z hT0
  have hT2 : 0 < T^2 := by positivity
  have hκT : 1/T ≤ κ/4 := by
    rw [div_le_iff₀ Z.κ0] at hTκ
    rw [div_le_iff₀ hT0]; linarith
  set c := batchZ n T (times f X) p/T^2 with hc
  have hcT : T^2*c = batchZ n T (times f X) p := by rw [hc]; field_simp
  have hdev (x : ℝ) : T^2*(cdfDev f X x - c) = discr f X T x - batchZ n T (times f X) p := by
    rw [mul_sub, hcT, cdfDev, discr]
  have hclose := hD.discr_close' hT0 hn hX
  -- at a point of the window
  have key (x v : ℝ) (hx : T*prim f x ∈ Icc p (p+d)) (hv : peaks f T σ lo h y M (T*prim f x) = T^2*v) :
      |cdfDev f X x - c - v| ≤ κ/T^2 := by
    have h1 := ht.tube _ hx
    have h2 := hclose x
    rw [le_div_iff₀ hT2, ← abs_of_pos hT2, ← abs_mul, mul_comm, mul_sub, hdev]
    rw [hv] at h1
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have hin (u : ℝ) (h0 : 0 ≤ u) (hu : u ≤ 2*M*h) : T*prim f (y+u/T) ∈ Icc p (p+d) := by
    have h1 := (P.inner hD sp Z hT0 h0 hu).2
    have h2 := mul_le_mul_of_nonneg_left (hD.mono (show y ≤ y+u/T by
      linarith [div_nonneg h0 hT0.le])) hT0.le
    rw [P.time] at h2
    have h3 := mul_pos hhi hh
    refine ⟨by linarith, h1.trans ?_⟩
    rw [Z.hd]; linarith [mul_le_mul_of_nonneg_left hu hhi.le]
  have hjM {j : ℕ} (hj : j ≤ M) : (j:ℝ)*h ≤ M*h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hh.le
  refine ⟨c, fun x hx hxt hxy => ?_, fun j hj => ?_, fun j hj => ?_, fun q hq1 hq2 x hx => ?_⟩
  · have h1 := key x 0 hxt (by
      rw [mul_zero]
      refine z3 _ ?_
      rcases hxy with h1 | h1
      · exact .inl (mul_le_mul_of_nonneg_left (hD.mono h1) hT0.le)
      · rw [show 2*M*(h/T) = 2*M*h/T by ring] at h1
        exact .inr (mul_le_mul_of_nonneg_left (hD.mono h1) hT0.le))
    rwa [sub_zero] at h1
  · have h1 := key (y+2*j*(h/T)) 0 (by
      rw [show 2*j*(h/T) = 2*j*h/T by ring]
      exact hin _ (by positivity) (by linarith [hjM hj])) (by rw [z4 j hj, mul_zero])
    rwa [sub_zero] at h1
  · have hj1 : (j:ℝ)*h + h ≤ M*h := by
      have := hjM (Nat.succ_le_of_lt hj); push_cast at this; linarith
    refine key _ _ (by
      rw [show (2*j+1)*(h/T) = (2*j+1)*h/T by ring]
      exact hin _ (by positivity) (by linarith)) ?_
    rw [z5 j hj]; field_simp
  · rw [hcT]
    have h2 := abs_le.mp (hclose x)
    have h3 : 1/T ≤ 1 := (div_le_one hT0).mpr hT
    have hκ1 := Z.κ1
    have hκ0 := Z.κ0
    set t := T*prim f x with htdef
    have ht0 : 0 ≤ t := by
      have := mul_le_mul_of_nonneg_left (hD.mono (sp.left.trans hx.1)) hT0.le
      rwa [prim_zero, mul_zero] at this
    have htT : t ≤ T := by
      have := mul_le_mul_of_nonneg_left (hD.mono (hx.2.trans sp.right)) hT0.le
      rwa [hD.prim_one, mul_one] at this
    have h4 := le_abs_self (t-(q+L))
    have h5 := neg_abs_le (t-(q+L))
    have hpd := ht.tube (p+d) ⟨by linarith, le_rfl⟩
    have k2 := abs_le.mp (z2 (p+d))
    rcases le_total t p with h6 | h6
    · have k := abs_le.mp (ht.left t ⟨ht0, h6⟩)
      rw [abs_le]; constructor <;> linarith
    rcases le_total t (p+d) with h7 | h7
    · have k := abs_le.mp (ht.tube t ⟨h6, h7⟩)
      have k1 := abs_le.mp (z2 t)
      have k3 := abs_nonneg (t-(q+L))
      rw [abs_le]; constructor <;> linarith
    · have k := abs_le.mp (ht.right t ⟨h7, htT⟩)
      have k4 := abs_le.mp hpd
      rw [abs_le]; constructor <;> linarith

end OracleCount.SlopeNeeded
