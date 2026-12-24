module

public import StringSlope.Noise
public import StringSlope.Osc
import Mathlib.Tactic

/-! # The error at one point

`noise_window`: the noise of every window that contains x is at most r(G(x) + 1). `point_bound`: the
error of the string slope at x is small unless x is in the set `badSet`, whose measure is small
(`badSet_le`). This set contains the points of short pieces whose windows are long. -/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.StringSlope
open GeneralPilot TautString

variable {n m k a b i j K N : ℕ} {X : Fin n → ℝ} {f S : ℝ → ℝ} {t w : ℕ → ℝ}
  {ε g u v x y z c p q M A B lam mu del r G th th' : ℝ}

theorem mass_le (h : H1Density f) (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hu : 0 ≤ u) (huv : u ≤ v)
    (hv : v ≤ 1) : ∫ x in u..v, f x ≤ M*(v-u) := by
  refine (intervalIntegral.integral_mono_on huv (f_int h hu huv hv)
    intervalIntegrable_const (g := fun _ => M)
    fun x hx => hM x ⟨hu.trans hx.1, hx.2.trans hv⟩).trans_eq ?_
  simp; ring

theorem mass_mono (h : H1Density f) (hu : 0 ≤ u) (hup : u ≤ p) (hpq : p ≤ q) (hqv : q ≤ v)
    (hv : v ≤ 1) : ∫ x in p..q, f x ≤ ∫ x in u..v, f x :=
  intervalIntegral.integral_mono_interval hup hpq hqv
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx =>
      h.nonneg x ⟨hu.trans hx.1.le, hx.2.trans hv⟩)) (f_int h hu (hup.trans (hpq.trans hqv)) hv)

theorem errBound_nonneg (n : ℕ) (p : ℝ) : 0 ≤ errBound n p := by
  have : 0 ≤ Real.log n / n := div_nonneg (Real.log_natCast_nonneg n) n.cast_nonneg
  unfold errBound; positivity

/-- The sizes for which the proof works. C is the constant in the error of a window. -/
structure Sizes (n k : ℕ) (M z ε g lam mu del r : ℝ) : Prop where
  M1 : 1 ≤ M
  z0 : 0 ≤ z
  n3 : 3 ≤ n
  nM : 2*M ≤ n
  k2 : 2 ≤ k
  long : 81*M*Real.log n < (2*k-3 : ℕ)
  eps : 0 < ε
  lam0 : 0 < lam
  lam1 : lam ≤ del
  short : 40*M*errBound n (M*lam) ≤ ε/2
  g_eq : ε + 40*M*errBound n 1 ≤ g
  r1 : 720*M*(1+z) * √(128*(Real.log n/(2*k-3 : ℕ))) ≤ r
  r2 : 720*M*(1+z) * (8*errBound n (M*lam)/ε) ≤ r
  r3 : 720*M*(1+z) * (4*errBound n 1/lam^2) ≤ r
  r4 : 36*g/lam^2 ≤ r
  r5 : 36*g/mu^2 ≤ r
  mu0 : 0 < mu
  mu1 : mu ≤ 1

/-- What the sample has to satisfy. -/
structure Nice (f : ℝ → ℝ) (n k : ℕ) (X : Fin n → ℝ) : Prop where
  mem : ∀ i, X i ∈ Ioo (0:ℝ) 1
  inj : Function.Injective X
  err : GridErr f n X
  run : NoRun f (2*k-3) n X

theorem hull_errors (P : Sizes n k M z ε g lam mu del r) (Q : Nice f n k X) (h : H1Density f)
    (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) (hl : v-u ≤ lam) :
    gapErr f X u v ≤ ε/2 := by
  have h1 := P.M1
  refine (Q.err.gapErr h hM P.M1 P.n3 hu huv hv).trans (le_trans ?_ P.short)
  have := errBound_mono ((mass_le h hM hu huv hv).trans
    (mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ M))) n
  gcongr

theorem near (P : Sizes n k M z ε g lam mu del r) (Q : Nice f n k X) (h : H1Density f)
    (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (T : Taut (upCdf X) (loCdf X) S ε m t w) :
    ∀ x ∈ Icc (0:ℝ) 1, |S x - prim f x| ≤ g := by
  intro x hx
  have h1 := P.M1
  refine (string_near T (g := 40*M*errBound n 1) (fun y hy => ?_) Q.mem hx).trans P.g_eq
  refine (Q.err.gapErr h hM P.M1 P.n3 le_rfl hy.1 hy.2).trans ?_
  have := errBound_mono ((mass_mono h le_rfl le_rfl hy.1 hy.2 le_rfl).trans_eq h.mass) n
  gcongr

theorem noise_window (P : Sizes n k M z ε g lam mu del r) (Q : Nice f n k X) (h : H1Density f)
    (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (T : Taut (upCdf X) (loCdf X) S ε m t w)
    (H : Stretch m w a b) (h1 : a ≤ j) (h2 : j ≤ b)
    (hx : x ∈ Icc (cut m t a b j) (cut m t a b (j+1))) (hG0 : 0 ≤ G)
    (hG : ∀ u v, 0 ≤ u → u < v → v ≤ 1 → x ∈ Icc u v → ∫ y in u..v, |deriv f y| ≤ G * (v-u))
    (hu : u = cut m t a b (winL k a b j)) (hv : v = cut m t a b (winR k a b j)) :
    720*M*(1+z) * (errBound n (∫ y in u..v, f y)/(v-u)^2) ≤ r*(G+1) := by
  have hm := H.lt_m
  have hab := H.lt
  have hk := P.k2
  have hM1 := P.M1
  have hz := P.z0
  have hε := P.eps
  have hlam := P.lam0
  obtain ⟨w1, w2, w3, w4, w5, w6⟩ := win_spec (k := k) h1 h2
  set c := winL k a b j
  set d := winR k a b j
  have hr0 : 0 ≤ r := le_trans (by positivity) P.r1
  have hux : u ≤ x := by rw [hu]; exact (cut_mono T H w1 w2 (by omega)).trans hx.1
  have hxv : x ≤ v := by rw [hv]; exact hx.2.trans (cut_mono T H (by omega) w3 w4)
  have huv : u < v := by
    rw [hu, hv]; exact (cut_lt T H w1 (by omega)).trans_le (cut_mono T H (by omega) (by omega) w4)
  have h0 : 0 ≤ t a := (knot_mem T (by omega)).1
  have h9 : t (b+1) ≤ 1 := (knot_mem T hm).2
  have hau : t a ≤ u := by
    rw [hu]; exact (T.mono w1).trans (cut_piece T H w1 (by omega)).1
  have hvb : v ≤ t (b+1) := by
    have h3 := (cut_piece T H (i := d-1) (by omega) (by omega)).2
    rw [show d-1+1 = d by omega] at h3
    rw [hv]; exact h3.trans (T.mono w4)
  have hC : 0 ≤ 720*M*(1+z) := by positivity
  have hE := errBound_nonneg n (∫ y in u..v, f y)
  have hw : 0 < v-u := sub_pos.mpr huv
  rcases w6 with ⟨w6, w7⟩ | w6
  · -- the whole stretch
    have h3 := hull_le T H
    rw [← cut_left T H, ← cut_right T H] at h3
    have hue : u = cut m t a b a := by rw [hu, w6]
    have hve : v = cut m t a b (b+1) := by rw [hv, w7]
    rw [← hue, ← hve] at h3
    have hL : 0 < t (b+1) - t a := by linarith
    have h4 : 1/(v-u)^2 ≤ 4/(t (b+1) - t a)^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [h3.1]
    rcases le_or_gt (t (b+1) - t a) lam with hs | hs
    · have h5 := noise_short T H h hε
        (hull_errors P Q h hM h0 (T.lt a (by omega)).le (knot_mem T (by omega)).2
          (by linarith [T.mono (show a+1 ≤ b+1 by omega)]))
        (hull_errors P Q h hM (knot_mem T (by omega)).1 (T.lt b hm).le h9
          (by linarith [T.mono hab.le]))
        (hG _ _ h0 (by linarith) h9 ⟨hau.trans hux, hxv.trans hvb⟩)
      have h6 : errBound n (∫ y in u..v, f y) ≤ errBound n (M*lam) := by
        refine errBound_mono ((mass_le h hM (h0.trans hau) huv.le (hvb.trans h9)).trans ?_) n
        gcongr; linarith
      have h7 : errBound n (∫ y in u..v, f y)/(v-u)^2 ≤ 8*errBound n (M*lam)/ε*G := by
        calc errBound n (∫ y in u..v, f y)/(v-u)^2
            = errBound n (∫ y in u..v, f y) * (1/(v-u)^2) := by ring
          _ ≤ errBound n (M*lam) * (4/(t (b+1) - t a)^2) := by
              gcongr; exact hE.trans h6
          _ = 4*errBound n (M*lam) * (1/(t (b+1) - t a)^2) := by ring
          _ ≤ 4*errBound n (M*lam) * (2*G/ε) := by
              have := errBound_nonneg n (M*lam); gcongr
          _ = _ := by ring
      calc _ ≤ 720*M*(1+z) * (8*errBound n (M*lam)/ε*G) := by gcongr
        _ = 720*M*(1+z) * (8*errBound n (M*lam)/ε)*G := by ring
        _ ≤ r*G := by gcongr; exact P.r2
        _ ≤ _ := by nlinarith
    · have h6 : errBound n (∫ y in u..v, f y) ≤ errBound n 1 :=
        errBound_mono ((mass_mono h le_rfl (h0.trans hau) huv.le (hvb.trans h9) le_rfl).trans_eq
          h.mass) n
      have h7 : errBound n (∫ y in u..v, f y)/(v-u)^2 ≤ 4*errBound n 1/lam^2 := by
        calc errBound n (∫ y in u..v, f y)/(v-u)^2
            = errBound n (∫ y in u..v, f y) * (1/(v-u)^2) := by ring
          _ ≤ errBound n 1 * (4/(t (b+1) - t a)^2) := by
              gcongr; exact hE.trans h6
          _ ≤ errBound n 1 * (4/lam^2) := by have := errBound_nonneg n 1; gcongr
          _ = _ := by ring
      calc _ ≤ 720*M*(1+z) * (4*errBound n 1/lam^2) := by gcongr
        _ ≤ r := P.r3
        _ ≤ _ := by nlinarith
  · -- 2k+1 parts
    have hut : u ≤ t (c+2) := by
      rw [hu]
      exact (cut_lt T H w1 (by omega)).le.trans ((cut_piece T H w1 (by omega)).2.trans
        (T.mono (by omega)))
    have hvt : t (c+2 + (2*k-3)) ≤ v := by
      have h3 := (cut_piece T H (i := c+2*k) (by omega) (by omega)).1
      have h4 := (cut_lt T H (i := c+2*k) (by omega) (by omega)).le
      rw [hv, w6]
      exact (T.mono (by omega)).trans (h3.trans h4)
    have h3 := noise_run (A := G) h hM hM1 P.n3 P.nM Q.err Q.run P.long (dir_or w a)
      (h0.trans hau) huv (hvb.trans h9)
      (fun u' v' hu' hv' => stretch_run T H Q.inj (c := c+2) (by omega) (by omega)
        (hu'.trans hut) (hvt.trans hv'))
      (stretch_cnt T H (c := c+2) (by omega) (by omega) hut hvt)
      (fun u' v' h4 h5 h6 h7 => hG u' v' h4 (by linarith) h7 ⟨h5.trans hux, hxv.trans h6⟩)
    have hK : (0:ℝ) < (2*k-3 : ℕ) := lt_of_le_of_lt (by
      have := Real.log_natCast_nonneg n; positivity) P.long
    have hL0 := Real.log_natCast_nonneg n
    have h4 : errBound n (∫ y in u..v, f y)/(v-u)^2 ≤
        √(128*(Real.log n/(2*k-3 : ℕ))) * G := by
      refine (Real.le_sqrt_of_sq_le h3).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hG0]
    calc _ ≤ 720*M*(1+z) * (√(128*(Real.log n/(2*k-3 : ℕ))) * G) := by gcongr
      _ = 720*M*(1+z) * √(128*(Real.log n/(2*k-3 : ℕ))) * G := by ring
      _ ≤ r*G := by gcongr; exact P.r1
      _ ≤ _ := by nlinarith

/-! ### Short pieces with long windows -/

/-- The piece j if it is short. -/
def shortPiece (m : ℕ) (t : ℕ → ℝ) (mu : ℝ) (j : ℕ) : Set ℝ := by
  classical exact if j < m ∧ t (j+1) - t j < mu then Icc (t j) (t (j+1)) else ∅

theorem shortPiece_meas (m : ℕ) (t : ℕ → ℝ) (mu : ℝ) (j : ℕ) :
    MeasurableSet (shortPiece m t mu j) := by
  unfold shortPiece; split_ifs
  exacts [measurableSet_Icc, .empty]

theorem shortPiece_le (m : ℕ) (t : ℕ → ℝ) (hmu : 0 ≤ mu) (j : ℕ) :
    unitVol (shortPiece m t mu j) ≤ ENNReal.ofReal mu := by
  refine (Measure.restrict_le_self _).trans ?_
  unfold shortPiece; split_ifs with h1
  · rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal h1.2.le
  · simp

theorem unitVol_union {ι : Type*} (s : Finset ι) (A : ι → Set ℝ) (hmu : 0 ≤ mu)
    (hA : ∀ i ∈ s, unitVol (A i) ≤ ENNReal.ofReal mu) :
    unitVol.real (⋃ i ∈ s, A i) ≤ s.card * mu := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hA).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- The short pieces within 2k places of a piece that contains one of the points l/N. -/
def badSet (m : ℕ) (t : ℕ → ℝ) (mu : ℝ) (k N : ℕ) (J : ℕ → ℕ) : Set ℝ :=
  ⋃ q ∈ Finset.range N ×ˢ Finset.range (4*k+1), shortPiece m t mu (J q.1 + q.2 - 2*k)

theorem badSet_meas (J : ℕ → ℕ) : MeasurableSet (badSet m t mu k N J) :=
  Finset.measurableSet_biUnion _ fun _ _ => shortPiece_meas _ _ _ _

theorem badSet_le (hmu : 0 ≤ mu) (J : ℕ → ℕ) :
    unitVol.real (badSet m t mu k N J) ≤ (N*(4*k+1) : ℕ) * mu := by
  refine (unitVol_union _ _ hmu fun q _ => shortPiece_le _ _ hmu _).trans_eq ?_
  rw [Finset.card_product, Finset.card_range, Finset.card_range]

/-- J l is the piece that contains l/N. -/
def Locates (m : ℕ) (t : ℕ → ℝ) (N : ℕ) (J : ℕ → ℕ) : Prop :=
  ∀ l < N, J l < m ∧ (l:ℝ)/N ∈ Ico (t (J l)) (t (J l + 1))

theorem exists_locates (T : Taut (upCdf X) (loCdf X) S ε m t w) (N : ℕ) :
    ∃ J, Locates m t N J := by
  classical
  have h1 (l : ℕ) : ∃ i, l < N → i < m ∧ (l:ℝ)/N ∈ Ico (t i) (t (i+1)) := by
    by_cases hl : l < N
    · have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have h2 : (l:ℝ)/N < 1 := by rw [div_lt_one hN]; exact_mod_cast hl
      have hex : ∃ i, (l:ℝ)/N < t (i+1) := ⟨m-1, by
        rw [Nat.sub_add_cancel T.pos, T.one]; exact h2⟩
      refine ⟨Nat.find hex, fun _ => ⟨?_, ?_, Nat.find_spec hex⟩⟩
      · have : Nat.find hex ≤ m-1 := Nat.find_min' hex (by
          rw [Nat.sub_add_cancel T.pos, T.one]; exact h2)
        have := T.pos; omega
      · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
        · rw [h0, T.zero]; positivity
        · have h3 := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
          rw [Nat.sub_add_cancel h0] at h3; exact not_lt.mp h3
    · exact ⟨0, fun h => absurd h hl⟩
  choose J hJ using h1
  exact ⟨J, hJ⟩

theorem mem_badSet (T : Taut (upCdf X) (loCdf X) S ε m t w) (H : Stretch m w a b) (h1 : a ≤ j)
    (h2 : j ≤ b) {J : ℕ → ℕ} (hJ : Locates m t N J) (hN : 0 < N)
    (hx : x ∈ Icc (cut m t a b j) (cut m t a b (j+1))) (hs : t (j+1) - t j < mu)
    (hl : 1/(N:ℝ) < cut m t a b (winR k a b j) - cut m t a b (winL k a b j)) :
    x ∈ badSet m t mu k N J := by
  classical
  have hm := H.lt_m
  obtain ⟨w1, w2, w3, w4, w5, -⟩ := win_spec (k := k) h1 h2
  set c := winL k a b j
  set d := winR k a b j
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have huc := (cut_piece T H (i := c) w1 (by omega)).1
  have hvd := (cut_piece T H (i := d-1) (by omega) (by omega)).2
  rw [show d-1+1 = d by omega] at hvd
  have h0 := (knot_mem T (i := c) (by omega)).1
  have h9 := (knot_mem T (i := d) (by omega)).2
  set l := ⌈cut m t a b c * N⌉₊
  have l1 : cut m t a b c * N ≤ l := Nat.le_ceil _
  have l2 : (l:ℝ) < cut m t a b c * N + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (h0.trans huc) hN'.le)
  have l3 : cut m t a b c ≤ l/N := by rwa [le_div_iff₀ hN']
  have l4 : (l:ℝ)/N < cut m t a b d := by
    have : (l:ℝ)/N < cut m t a b c + 1/N := by
      rw [div_lt_iff₀ hN', add_mul, one_div_mul_cancel hN'.ne']; exact l2
    linarith
  have l5 : l < N := by
    have : (l:ℝ)/N < 1 := l4.trans_le (hvd.trans h9)
    rw [div_lt_one hN'] at this; exact_mod_cast this
  obtain ⟨j1, j2⟩ := hJ l l5
  have c1 : c ≤ J l := by
    by_contra! hlt
    have := T.mono (show J l + 1 ≤ c by omega)
    linarith [j2.2]
  have c2 : J l < d := by
    by_contra! hle
    have := T.mono hle
    linarith [j2.1]
  refine mem_iUnion₂.mpr ⟨(l, j + 2*k - J l), ?_, ?_⟩
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; exact ⟨l5, by dsimp only; omega⟩
  · dsimp only
    rw [show J l + (j + 2*k - J l) - 2*k = j by omega, shortPiece, ite_eq_left ⟨by omega, hs⟩]
    have h3 := cut_piece T H h1 h2
    exact ⟨h3.1.trans hx.1, hx.2.trans h3.2⟩

/-- The integral of |f'| over a window. -/
theorem window_int (T : Taut (upCdf X) (loCdf X) S ε m t w) (H : Stretch m w a b) (h : H1Density f)
    (hmu : 0 ≤ mu) {φ : ℝ → ℝ} (hφ : Integrable φ unitVol) (hφ0 : ∀ x, 0 ≤ φ x)
    (hl : ∀ᵐ x ∂unitVol, ∀ i < m, mu ≤ t (i+1) - t i → x ∈ Icc (t i) (t (i+1)) → |deriv f x| ≤ φ x)
    (hB : ∀ A : Set ℝ, MeasurableSet A → unitVol.real A ≤ (2*k+1 : ℕ)*mu →
      ∫ x in A, |deriv f x| ∂unitVol ≤ B)
    (h1 : a ≤ j) (h2 : j ≤ b) (hu : u = cut m t a b (winL k a b j))
    (hv : v = cut m t a b (winR k a b j)) :
    ∫ x in u..v, |deriv f x| ≤ ∫ x, φ x ∂unitVol + B := by
  classical
  have hm := H.lt_m
  obtain ⟨w1, w2, w3, w4, w5, -⟩ := win_spec (k := k) h1 h2
  set c := winL k a b j
  set d := winR k a b j
  let A : Set ℝ := ⋃ i ∈ Finset.Ico c d, shortPiece m t mu i
  have hA : MeasurableSet A := Finset.measurableSet_biUnion _ fun _ _ => shortPiece_meas _ _ _ _
  have hAB := hB A hA ((unitVol_union _ _ hmu fun q _ => shortPiece_le _ _ hmu _).trans (by
    rw [Nat.card_Ico]; gcongr; omega))
  have hdi : Integrable (deriv f) unitVol := by
    have := deriv_int h le_rfl zero_le_one le_rfl
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
  have huc := (cut_piece T H (i := c) w1 (by omega)).1
  have hvd := (cut_piece T H (i := d-1) (by omega) (by omega)).2
  rw [show d-1+1 = d by omega] at hvd
  have h0 := (knot_mem T (i := c) (by omega)).1
  have h9 := (knot_mem T (i := d) (by omega)).2
  have huv : u ≤ v := by rw [hu, hv]; exact cut_mono T H w1 (by omega) w4
  have hsub : Ioc u v ⊆ Ioc 0 1 := Ioc_subset_Ioc (by rw [hu]; exact h0.trans huc)
    (by rw [hv]; exact hvd.trans h9)
  have e : ∫ x in u..v, |deriv f x| = ∫ x in Ioc u v, |deriv f x| ∂unitVol := by
    rw [intervalIntegral.integral_of_le huv, unitVol, Measure.restrict_restrict_of_subset hsub]
  rw [e]
  have hφi : IntegrableOn φ (Ioc u v) unitVol := hφ.integrableOn
  have hai : Integrable (A.indicator fun x => |deriv f x|) unitVol := hdi.abs.indicator hA
  calc ∫ x in Ioc u v, |deriv f x| ∂unitVol
      ≤ ∫ x in Ioc u v, (φ x + A.indicator (fun x => |deriv f x|) x) ∂unitVol := by
        refine setIntegral_mono_on_ae hdi.abs.integrableOn (hφi.add hai.integrableOn)
          measurableSet_Ioc ?_
        filter_upwards [hl] with x hx hxI
        have hxt : x ∈ Icc (t c) (t (d-1+1)) := by
          rw [show d-1+1 = d by omega]
          exact ⟨huc.trans (hu ▸ hxI.1.le), (hv ▸ hxI.2).trans hvd⟩
        obtain ⟨i, i1, i2, i3⟩ := exists_piece (show c ≤ d-1 by omega) hxt
        rcases le_or_gt mu (t (i+1) - t i) with h3 | h3
        · have := hx i (by omega) h3 i3
          have h4 : 0 ≤ A.indicator (fun x => |deriv f x|) x :=
            indicator_nonneg (fun _ _ => abs_nonneg _) x
          linarith
        · have h4 : x ∈ A := mem_iUnion₂.mpr ⟨i, Finset.mem_Ico.mpr ⟨i1, by omega⟩, by
            rw [shortPiece, ite_eq_left ⟨by omega, h3⟩]; exact i3⟩
          rw [indicator_of_mem h4]; linarith [hφ0 x]
    _ = ∫ x in Ioc u v, φ x ∂unitVol +
        ∫ x in Ioc u v, A.indicator (fun x => |deriv f x|) x ∂unitVol :=
        integral_add hφi hai.integrableOn
    _ ≤ ∫ x, φ x ∂unitVol + ∫ x, A.indicator (fun x => |deriv f x|) x ∂unitVol := by
        refine add_le_add (setIntegral_le_integral hφ (ae_of_all _ hφ0))
          (setIntegral_le_integral hai (ae_of_all _ fun x =>
            indicator_nonneg (fun _ _ => abs_nonneg _) x))
    _ ≤ _ := by rw [integral_indicator hA]; gcongr

/-- **The error at a point.** -/
theorem point_bound (P : Sizes n k M z ε g lam mu del r) (Q : Nice f n k X) (h : H1Density f)
    (hM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) (T : Taut (upCdf X) (loCdf X) S ε m t w)
    {J : ℕ → ℕ} (hJ : Locates m t N J) (hN : 0 < N) (hNd : 1/(N:ℝ) ≤ del)
    (hx : x ∈ Ico (0:ℝ) 1) (hG0 : 0 ≤ G)
    (hG : ∀ u v, 0 ≤ u → u < v → v ≤ 1 → x ∈ Icc u v → ∫ y in u..v, |deriv f y| ≤ G * (v-u))
    (hth0 : 0 ≤ th) (hth : ∀ u v, 0 ≤ u → u < v → v ≤ 1 → v - u ≤ del → x ∈ Icc u v →
      ∫ y in u..v, |deriv f y - deriv f x| ≤ th * (v-u))
    (hl : ∀ i < m, mu ≤ t (i+1) - t i → x ∈ Icc (t i) (t (i+1)) → |deriv f x| ≤ th')
    (hth'0 : 0 ≤ th')
    (hB : ∀ a b j, Stretch m w a b → a ≤ j → j ≤ b →
      ∫ y in (cut m t a b (winL k a b j))..(cut m t a b (winR k a b j)), |deriv f y| ≤ B)
    (hB0 : 0 ≤ B) :
    |stringSlope X k z m t w x - deriv f x| ≤ r*(G+2) + 6*th + th' + 3/(2*del)*B +
      (badSet m t mu k N J).indicator (fun x => |deriv f x|) x := by
  have hdel : 0 < del := P.lam0.trans_le P.lam1
  have hr0 : 0 ≤ r := le_trans (by have := P.M1; have := P.z0; positivity) P.r1
  have hI : 0 ≤ (badSet m t mu k N J).indicator (fun x => |deriv f x|) x :=
    indicator_nonneg (fun _ _ => abs_nonneg _) x
  have hB' : 0 ≤ 3/(2*del)*B := by positivity
  have hrG : 0 ≤ r*(G+2) := by positivity
  rcases lt_or_ge m 2 with hm2 | hm2
  · -- one piece
    have hm1 : m = 1 := by have := T.pos; omega
    subst hm1
    rw [stringSlope_one hm2, zero_sub, abs_neg]
    have h1 := hl 0 one_pos (by rw [T.one, T.zero, sub_zero]; exact P.mu1)
      (by rw [T.one, T.zero]; exact ⟨hx.1, hx.2.le⟩)
    linarith
  obtain ⟨a, b, j, H, h1, h2, hxj⟩ := exists_part T hm2 hx
  have hxj' := Ico_subset_Icc_self hxj
  have hm := H.lt_m
  rw [stringSlope_eq T H ⟨h1, h2⟩ hxj]
  obtain ⟨w1, w2, w3, w4, w5, -⟩ := win_spec (k := k) h1 h2
  obtain ⟨u, hu⟩ : ∃ u, u = cut m t a b (winL k a b j) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = cut m t a b (winR k a b j) := ⟨_, rfl⟩
  have hBw := hB a b j H h1 h2
  rw [← hu, ← hv] at hBw ⊢
  have hux : u ≤ x := by rw [hu]; exact (cut_mono T H w1 w2 (by omega)).trans hxj'.1
  have hxv : x ≤ v := by rw [hv]; exact hxj'.2.trans (cut_mono T H (by omega) w3 w4)
  have huv : u < v := by
    rw [hu, hv]
    exact (cut_lt T H w1 (by omega)).trans_le (cut_mono T H (by omega) (by omega) w4)
  have h0 : 0 ≤ u := by
    rw [hu]; exact (knot_mem T (by omega)).1.trans (cut_piece T H w1 (by omega)).1
  have h9 : v ≤ 1 := by
    have h3 := (cut_piece T H (i := winR k a b j - 1) (by omega) (by omega)).2
    rw [show winR k a b j - 1 + 1 = winR k a b j by omega] at h3
    rw [hv]; exact h3.trans (knot_mem T (by omega)).2
  have hw : 0 < v-u := sub_pos.mpr huv
  have hnoise := noise_window P Q h hM T H h1 h2 hxj' hG0 hG hu hv
  rcases le_or_gt (v-u) del with hs | hs
  · -- a short window
    have h3 := window_error (z := z) h hM P.M1 P.n3 Q.err h0 huv h9 (dir_or w a) P.z0 (deriv f x)
    have h4 : 3/(2*(v-u)) * (∫ y in u..v, |deriv f y - deriv f x|) ≤ 3/2*th := by
      calc _ ≤ 3/(2*(v-u))*(th*(v-u)) := by gcongr; exact hth u v h0 huv h9 hs ⟨hux, hxv⟩
        _ = _ := by field_simp
    have h5 : (if dir w a * deriv f x < 0 then |deriv f x| else 0) ≤ 4*th + r := by
      split_ifs with hc
      · have hk := cut_piece T H h1 h2
        refine (sign_bound T H h P.eps P.lam0 (fun hsh => ⟨?_, ?_⟩) (near P Q h hM T)
          ⟨(T.mono h1).trans (hk.1.trans hxj'.1), hxj'.2.trans (hk.2.trans (T.mono (by omega)))⟩
          (fun u v h1 h2 h3 h4 h5 => hth u v h1 h2 h3 (h4.trans P.lam1) h5) hth0 hc).trans
          (by linarith [P.r4])
        · exact hull_errors P Q h hM (knot_mem T (by omega)).1 (T.lt a (by omega)).le
            (knot_mem T (by omega)).2 (by linarith [T.mono (show a+1 ≤ b+1 by omega)])
        · exact hull_errors P Q h hM (knot_mem T (by omega)).1 (T.lt b hm).le
            (knot_mem T (by omega)).2 (by linarith [T.mono H.lt.le])
      · positivity
    linarith
  · -- a long window
    have h3 := window_error (z := z) h hM P.M1 P.n3 Q.err h0 huv h9 (dir_or w a) P.z0 0
    simp only [mul_zero, lt_irrefl, ite_false, sub_zero, add_zero] at h3
    have h40 : 0 ≤ ∫ y in u..v, |deriv f y| :=
      intervalIntegral.integral_nonneg huv.le fun _ _ => abs_nonneg _
    have h4 : 3/(2*(v-u)) * (∫ y in u..v, |deriv f y|) ≤ 3/(2*del)*B := by gcongr
    have h5 : |deriv f x| ≤ th' + (badSet m t mu k N J).indicator (fun x => |deriv f x|) x := by
      rcases le_or_gt mu (t (j+1) - t j) with h6 | h6
      · have hk := cut_piece T H h1 h2
        have := hl j (by omega) h6 ⟨hk.1.trans hxj'.1, hxj'.2.trans hk.2⟩
        linarith
      · rw [indicator_of_mem (mem_badSet T H h1 h2 hJ hN hxj' h6 (by
          rw [← hu, ← hv]; exact hNd.trans_lt hs))]
        linarith
    have h6 := abs_sub (signed X (dir w a) z u v) (deriv f x)
    linarith

end OracleCount.StringSlope
