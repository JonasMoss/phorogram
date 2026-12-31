import ScanCount.Chop
import Mathlib.Tactic

/-! # The limit curve, and the price inequality for one bin and for all bins

Let a be the squared slope over 12 and s the price saved by not using short bins. The least cost
per unit of length of bins of any width is psi a s = 3 a^(1/3) (s/2)^(2/3). -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised
open ShortBins (Chain)

variable {f g : ℝ → ℝ} {c F K w a b p : ℝ} {n : ℕ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)}

/-- The least value of a t² + s/t over t. -/
def psi (a s : ℝ) : ℝ := 3*a^(1/3:ℝ)*(s/2)^(2/3:ℝ)

theorem root_cube {x : ℝ} (hx : 0 ≤ x) : (x^(1/3:ℝ))^3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

theorem root_sq {x : ℝ} (hx : 0 ≤ x) : (x^(1/3:ℝ))^2 = x^(2/3:ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

theorem psi_nonneg {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) : 0 ≤ psi a s := by unfold psi; positivity

theorem psi_le {a s t : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (ht : 0 < t) : psi a s ≤ a*t^2 + s/t := by
  have h1 := root_cube ha
  have hs2 : 0 ≤ s/2 := by linarith
  have h2 := root_cube (hs2)
  rw [psi, ← root_sq (hs2)]
  set A := a^(1/3:ℝ)
  set S := (s/2)^(1/3:ℝ)
  have hA : 0 ≤ A := Real.rpow_nonneg ha _
  have hS : 0 ≤ S := Real.rpow_nonneg (hs2) _
  have h3 : s = 2*S^3 := by linarith
  rw [← h1, h3]
  have h4 : A^3*t^2 + 2*S^3/t - 3*A*S^2 = (A*t - S)^2*(A*t+2*S)/t := by field_simp; ring
  have h5 : 0 ≤ (A*t - S)^2*(A*t+2*S)/t := by positivity
  linarith

theorem psi_scale {q a s : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) : psi (q*a) s = q^(1/3:ℝ)*psi a s := by
  rw [psi, psi, Real.mul_rpow hq ha]; ring

theorem psi_cont : Continuous fun x : ℝ × ℝ => psi x.1 x.2 := by
  unfold psi
  exact (continuous_const.mul (continuous_fst.rpow_const fun x => Or.inr (by norm_num))).mul
    ((continuous_snd.div_const 2).rpow_const fun x => Or.inr (by norm_num))

theorem psi_mono {a a' s s' : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (h1 : a ≤ a') (h2 : s ≤ s') :
    psi a s ≤ psi a' s' := by
  have := ha.trans h1
  unfold psi; gcongr

/-- A small change of a and s changes psi by little. -/
theorem psi_unif (A S : ℝ) {η : ℝ} (hη : 0 < η) : ∃ δ > 0, ∀ a a' s s', 0 ≤ a → 0 ≤ a' → 0 ≤ s → 0 ≤ s' →
    a ≤ A → a' ≤ A → s ≤ S → s' ≤ S → |a-a'| ≤ δ → |s-s'| ≤ δ → |psi a s - psi a' s'| ≤ η := by
  obtain ⟨δ, h1, h2⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0:ℝ) A ×ˢ Icc (0:ℝ) S)).uniformContinuousOn_of_continuous
      psi_cont.continuousOn) η hη
  refine ⟨δ/2, by positivity, fun a a' s s' a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 => ?_⟩
  have := h2 (a, s) ⟨⟨a1, b1⟩, ⟨a3, b3⟩⟩ (a', s') ⟨⟨a2, b2⟩, ⟨a4, b4⟩⟩ (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt (by linarith) (by linarith))
  rw [Real.dist_eq] at this; exact this.le

/-- What a long bin saves at price p when the density is y. -/
def ps (p y : ℝ) : ℝ := p - max (y - p) 0

theorem ps_nonneg {y : ℝ} (hp : F ≤ 2*p) (hy : y ≤ F) (hF : 0 < F) : 0 ≤ ps p y := by
  unfold ps; have : max (y-p) 0 ≤ p := max_le (by linarith) (by linarith); linarith

theorem ps_le (p y : ℝ) : ps p y ≤ p := by unfold ps; linarith [le_max_right (y-p) 0]

theorem ps_lip (p y z : ℝ) : |ps p y - ps p z| ≤ |y - z| := by
  have h4 := abs_max_sub_max_le_max (y - p) 0 (z - p) 0
  rw [sub_self, abs_zero, sub_sub_sub_cancel_right, max_eq_left (abs_nonneg (y-z))] at h4
  rw [show ps p y - ps p z = -(max (y-p) 0 - max (z-p) 0) by unfold ps; ring, abs_neg]
  exact h4

/-- The local cost at price p. -/
def phi (f g : ℝ → ℝ) (p x : ℝ) : ℝ := psi (g x^2/12) (ps p (f x))

/-- The cost of the best partition at price p. -/
def curve (f g : ℝ → ℝ) (p : ℝ) : ℝ := ∫ x in (0:ℝ)..1, phi f g p x

theorem Reg.phi_cont (h : Reg f g c F K) (p : ℝ) : ContinuousOn (phi f g p) (Icc 0 1) := by
  have h1 : Continuous (ps p) := by unfold ps; fun_prop
  have h2 : ContinuousOn (fun x => (g x^2/12, ps p (f x))) (Icc 0 1) :=
    ((h.osc.pow 2).div_const 12).prodMk (h1.comp h.dens.cont).continuousOn
  exact psi_cont.comp_continuousOn (f := fun x => (g x^2/12, ps p (f x))) h2

theorem Reg.phi_int (h : Reg f g c F K) (p : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (phi f g p) volume a b :=
  ((h.phi_cont p).mono (uIcc_subset_Icc ha hb)).intervalIntegrable

theorem Reg.phi_bound (h : Reg f g c F K) {P x : ℝ} (hp : F ≤ 2*p) (hP : p ≤ P) (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ phi f g p x ∧ phi f g p x ≤ psi (K^2/12) P := by
  have h1 := ps_nonneg hp (h.high x hx) h.F_pos
  refine ⟨psi_nonneg (by positivity) h1, psi_mono (by positivity) h1 ?_ ((ps_le _ _).trans hP)⟩
  have h2 : g x^2 ≤ K^2 := sq_le_sq' (by linarith [(abs_le.mp (h.slope x hx)).1]) (abs_le.mp (h.slope x hx)).2
  linarith

/-- **One short enough bin.** The squared bias with weight q plus the saved price is at least the
integral of the local cost. -/
theorem Reg.bin_low (h : Reg f g c F K) (P : ℝ) {η : ℝ} (hη : 0 < η) : ∃ ρ > 0, ∀ p q d a b,
    F ≤ 2*p → p ≤ P → 0 ≤ q → q ≤ 8 → 0 < d → 0 ≤ a → a < b → b ≤ 1 → b - a ≤ ρ →
      q^(1/3:ℝ)*(∫ x in a..b, phi f g p x) ≤
        q*(d^2*ShortBins.bias f (a, b)) + ps p (avg f (a, b))/d + η*(b-a) := by
  have hK := h.K_pos
  obtain ⟨δ, hδ, h1⟩ := psi_unif (K^2/12) P (show 0 < η/2 by positivity)
  obtain ⟨ρ, hρ, h2⟩ := h.bias_near hδ
  refine ⟨min ρ (δ/K), by positivity, fun p q d a b hp hP hq hq8 hd ha hab hb hl => ?_⟩
  have hw := sub_pos.mpr hab
  have hq2 : q^(1/3:ℝ) ≤ 2 := by
    have h3 : q^(1/3:ℝ) ≤ 8^(1/3:ℝ) := Real.rpow_le_rpow hq hq8 (by norm_num)
    have h4 : (8:ℝ)^(1/3:ℝ) = 2 := by
      rw [show (8:ℝ) = 2^(3:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hB0 : 0 ≤ ShortBins.bias f (a, b) := SharpRisk.bias_nonneg hab.le
  obtain ⟨y, hy, e1⟩ := avg_exists h.dens.cont hab
  have hy1 : y ∈ Icc (0:ℝ) 1 := ⟨ha.trans hy.1, hy.2.trans hb⟩
  set s := ps p (avg f (a, b)) with hs
  have hs0 : 0 ≤ s := by rw [hs, e1]; exact ps_nonneg hp (h.high y hy1) h.F_pos
  have key : ∀ x ∈ Icc a b, q^(1/3:ℝ)*phi f g p x ≤
      (q*(d^2*ShortBins.bias f (a, b)) + s/d)/(b-a) + η := by
    intro x hx
    have hx1 : x ∈ Icc (0:ℝ) 1 := ⟨ha.trans hx.1, hx.2.trans hb⟩
    set A := g x^2/12 with hA
    have hA0 : 0 ≤ A := by positivity
    have hAK : A ≤ K^2/12 := by
      have := sq_le_sq' (by linarith [(abs_le.mp (h.slope x hx1)).1]) (abs_le.mp (h.slope x hx1)).2
      linarith
    have h3 := (abs_le.mp (h2 a b ha hab hb (hl.trans (min_le_left _ _)) x hx)).1
    set A' := max (A - δ) 0
    have hA' : A'*(b-a)^3 ≤ ShortBins.bias f (a, b) := by
      rcases le_total (A-δ) 0 with h' | h'
      · rw [show A' = 0 from max_eq_right h', zero_mul]; exact hB0
      · rw [show A' = A - δ from max_eq_left h']
        have : g x^2*(b-a)^3/12 = A*(b-a)^3 := by rw [hA]; ring
        change _ ≤ SharpRisk.bias f a b
        linarith
    have h4 : |ps p (f x) - s| ≤ δ := by
      rw [hs, e1]
      refine (ps_lip _ _ _).trans ((h.lip hx1 hy1).trans ?_)
      have h5 : |x-y| ≤ δ/K := (abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩ :
        |x-y| ≤ b-a).trans (hl.trans (min_le_right _ _))
      calc K*|x-y| ≤ K*(δ/K) := by gcongr
        _ = δ := by field_simp
    have h5 := (abs_le.mp (h1 A A' (ps p (f x)) s hA0 (le_max_right _ _)
      (ps_nonneg hp (h.high x hx1) h.F_pos) hs0 hAK (max_le (by linarith) (by positivity))
      ((ps_le _ _).trans hP) ((ps_le _ _).trans hP) (by
        rw [abs_le]; constructor
        · have : A' ≤ A := max_le (by linarith) hA0
          linarith
        · linarith [le_max_left (A-δ) 0]) h4)).2
    have h6 := psi_le (a := q*A') (s := s) (t := (b-a)*d) (mul_nonneg hq (le_max_right _ _)) hs0 (by positivity)
    rw [psi_scale hq (le_max_right _ _)] at h6
    have h7 : q*A'*((b-a)*d)^2 + s/((b-a)*d) = (q*(d^2*(A'*(b-a)^3)) + s/d)/(b-a) := by field_simp
    rw [h7] at h6
    have h8 : (q*(d^2*(A'*(b-a)^3)) + s/d)/(b-a) ≤ (q*(d^2*ShortBins.bias f (a, b)) + s/d)/(b-a) := by gcongr
    have h9 : q^(1/3:ℝ)*phi f g p x ≤ q^(1/3:ℝ)*(psi A' s + η/2) :=
      mul_le_mul_of_nonneg_left (by change psi A _ ≤ _; linarith) (by positivity)
    have h10 : q^(1/3:ℝ)*(η/2) ≤ η := by nlinarith
    linarith
  have h3 := intervalIntegral.integral_mono_on hab.le
    ((h.phi_int p ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩).const_mul _) intervalIntegrable_const key
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h3
  refine h3.trans (le_of_eq ?_)
  field_simp

end OracleCount.ScanCount
