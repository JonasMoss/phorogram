import RandomCuts.Rules
import RandomCuts.Midpoint

/-! # Trees whose cuts stay in a window around the middle

Every bin (a,c) of a Brownian path may be cut only at a fraction p with |p - 1/2| ≤ ε. `knownFrac` is the
allowed fraction with the least true cost, `dataFrac` the one with the largest gain in the data x²/2 + w(x).
The leftmost one breaks ties. `grown` keeps a cut only if it lowers the true cost, `kept` is the least true
cost of all prunings. `slim` and `trim` are the same costs without the noise of the first bin. -/

open Set
open scoped Topology
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts

variable {ε a c L p q : ℝ} {w : ℝ → ℝ} {d : ℕ}

/-- The allowed fractions. -/
def win (ε : ℝ) : Set ℝ := Icc (1/2-ε) (1/2+ε)

/-- The leftmost place in the window where g is least. -/
def first (ε : ℝ) (g : ℝ → ℝ) : ℝ := sInf {p ∈ win ε | ∀ q ∈ win ε, g p ≤ g q}

/-- The allowed cut with the least true cost. -/
def knownFrac (ε : ℝ) (w : ℝ → ℝ) (a c : ℝ) : ℝ := first ε fun p => after w a c (place a c p)

/-- The allowed cut with the largest gain in the data. -/
def dataFrac (ε : ℝ) (w : ℝ → ℝ) (a c : ℝ) : ℝ := first ε fun p => -seen w a c (place a c p)

/-- The cost of greedy splitting with known f after d rounds: a bin is cut at the best allowed place if
that lowers its true cost. -/
def grown (ε : ℝ) (w : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, a, c => cost w a c
  | d+1, a, c => if after w a c (place a c (knownFrac ε w a c)) < cost w a c then
      grown ε w d a (place a c (knownFrac ε w a c)) + grown ε w d (place a c (knownFrac ε w a c)) c
      else cost w a c

/-- The least true cost of all prunings with at most d levels of cuts of the tree that is grown on the
data: every bin is cut at the allowed place that looks best in the data. -/
def kept (ε : ℝ) (w : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, a, c => cost w a c
  | d+1, a, c => min (cost w a c) (kept ε w d a (place a c (dataFrac ε w a c)) +
      kept ε w d (place a c (dataFrac ε w a c)) c)

/-- The noise of the cut at the fraction p. -/
def noi (w : ℝ → ℝ) (a c p : ℝ) : ℝ := zed w a c (place a c p)

/-- `grown` without the noise of (a,c). -/
def slim (ε : ℝ) (w : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, a, c => (c-a)^3/12
  | d+1, a, c => if noi w a c (knownFrac ε w a c)^2 < half (c-a) (knownFrac ε w a c)^2 then
      noi w a c (knownFrac ε w a c)^2 + slim ε w d a (place a c (knownFrac ε w a c)) +
        slim ε w d (place a c (knownFrac ε w a c)) c else (c-a)^3/12

/-- `kept` without the noise of (a,c). -/
def trim (ε : ℝ) (w : ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, a, c => (c-a)^3/12
  | d+1, a, c => min ((c-a)^3/12) (noi w a c (dataFrac ε w a c)^2 +
      trim ε w d a (place a c (dataFrac ε w a c)) + trim ε w d (place a c (dataFrac ε w a c)) c)

/-! ### The chosen place -/

theorem first_mem (h0 : 0 ≤ ε) {g : ℝ → ℝ} (hg : ContinuousOn g (win ε)) :
    first ε g ∈ win ε ∧ ∀ q ∈ win ε, g (first ε g) ≤ g q := by
  have hc : IsCompact (win ε) := isCompact_Icc
  have hn : (win ε).Nonempty := ⟨1/2, by constructor <;> linarith⟩
  set S := {p ∈ win ε | ∀ q ∈ win ε, g p ≤ g q}
  obtain ⟨m, hm, hmin⟩ := hc.exists_isMinOn hn hg
  have hS : S = win ε ∩ g ⁻¹' Iic (g m) := by
    ext p
    exact ⟨fun h => ⟨h.1, h.2 m hm⟩, fun h => ⟨h.1, fun q hq => (show g p ≤ g m from h.2).trans (hmin hq)⟩⟩
  have cl : IsClosed S := hS ▸ hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  exact cl.csInf_mem ⟨m, hm, fun q hq => hmin hq⟩ ⟨1/2-ε, fun p hp => hp.1.1⟩

theorem win_sub (h1 : ε < 1/2) (hp : p ∈ win ε) : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩

theorem noi_eq (h : a < c) (hp : p ∈ Ioo (0:ℝ) 1) :
    noi w a c p = (w (place a c p) - (1-p)*w a - p*w c)/√((c-a)*(p*(1-p))) := by
  have L0 := sub_pos.mpr h
  have q0 := sub_pos.mpr hp.2
  have p0 := hp.1
  have e : (place a c p - a)*(c-place a c p)*(c-a) = (c-a)^2*((c-a)*(p*(1-p))) := by unfold place; ring
  rw [noi, zed, e, Real.sqrt_mul (by positivity), Real.sqrt_sq L0.le]
  have : 0 < √((c-a)*(p*(1-p))) := Real.sqrt_pos.mpr (by positivity)
  field_simp
  unfold place; ring

theorem half_sq (h : a < c) (hp : p ∈ Ioo (0:ℝ) 1) : half (c-a) p^2 = (c-a)^3*(p*(1-p))/4 := by
  have L0 := sub_pos.mpr h
  have q0 := sub_pos.mpr hp.2
  have p0 := hp.1
  rw [half, div_pow, Real.sq_sqrt (by positivity)]; ring

theorem after_noi (h : a < c) (hp : p ∈ Ioo (0:ℝ) 1) :
    after w a c (place a c p) = cost w a c + noi w a c p^2 - half (c-a) p^2 := by
  have hu := place_mem h hp
  rw [after_eq, half_sq h hp, noi, zed_sq hu.1 hu.2]

theorem noi_cont (hw : Continuous w) (h : a < c) (h1 : ε < 1/2) : ContinuousOn (noi w a c) (win ε) := by
  have L0 := sub_pos.mpr h
  have e : EqOn (noi w a c) (fun p => (w (place a c p) - (1-p)*w a - p*w c)/√((c-a)*(p*(1-p)))) (win ε) :=
    fun p hp => noi_eq h (win_sub h1 hp)
  refine ContinuousOn.congr ?_ e
  have c1 : Continuous fun p => w (place a c p) - (1-p)*w a - p*w c := by unfold place; fun_prop
  refine c1.continuousOn.div (by fun_prop) fun p hp => ?_
  have := win_sub h1 hp
  have := mul_pos L0 (mul_pos this.1 (sub_pos.mpr this.2))
  exact (Real.sqrt_pos.mpr this).ne'

/-- The rule with known f. -/
theorem known_spec (hw : Continuous w) (h : a < c) (h0 : 0 ≤ ε) (h1 : ε < 1/2) :
    knownFrac ε w a c ∈ win ε ∧ ∀ q ∈ win ε, noi w a c (knownFrac ε w a c)^2 - half (c-a) (knownFrac ε w a c)^2 ≤
      noi w a c q^2 - half (c-a) q^2 := by
  have hc : ContinuousOn (fun p => after w a c (place a c p)) (win ε) := by
    refine ContinuousOn.congr (f := fun p => cost w a c + noi w a c p^2 - half (c-a) p^2) ?_
      fun p hp => after_noi h (win_sub h1 hp)
    have := noi_cont hw h h1
    have h2 : Continuous fun p => half (c-a) p^2 := by unfold half; fun_prop
    exact (continuousOn_const.add (this.pow 2)).sub h2.continuousOn
  have := first_mem h0 hc
  refine ⟨this.1, fun q hq => ?_⟩
  have h3 := this.2 q hq
  change after w a c (place a c (knownFrac ε w a c)) ≤ _ at h3
  rw [after_noi (p := knownFrac ε w a c) h (win_sub h1 this.1), after_noi h (win_sub h1 hq)] at h3
  linarith

/-- The rule of the data tree. -/
theorem data_spec (hw : Continuous w) (h : a < c) (h0 : 0 ≤ ε) (h1 : ε < 1/2) :
    dataFrac ε w a c ∈ win ε ∧ ∀ q ∈ win ε, (noi w a c q - half (c-a) q)^2 ≤
      (noi w a c (dataFrac ε w a c) - half (c-a) (dataFrac ε w a c))^2 := by
  have hc : ContinuousOn (fun p => -seen w a c (place a c p)) (win ε) := by
    refine ContinuousOn.congr (f := fun p => -(noi w a c p - half (c-a) p)^2) ?_
      fun p hp => congrArg Neg.neg (seen_eq h (win_sub h1 hp))
    have := noi_cont hw h h1
    have h2 : Continuous fun p => half (c-a) p := by unfold half; fun_prop
    exact ((this.sub h2.continuousOn).pow 2).neg
  have := first_mem h0 hc
  refine ⟨this.1, fun q hq => ?_⟩
  have h3 := this.2 q hq
  change -seen w a c (place a c (dataFrac ε w a c)) ≤ _ at h3
  rw [seen_eq (p := dataFrac ε w a c) h (win_sub h1 this.1), seen_eq h (win_sub h1 hq)] at h3
  exact neg_le_neg_iff.mp h3

/-! ### Without the noise of the first bin -/

theorem two_noises (h : a < c) (hp : p ∈ Ioo (0:ℝ) 1) :
    (w (place a c p) - w a)^2/(place a c p - a) + (w c - w (place a c p))^2/(c - place a c p) =
      (w c - w a)^2/(c-a) + noi w a c p^2 := by
  have hu := place_mem h hp
  rw [noi, zed_sq hu.1 hu.2, bump]; ring

theorem grown_eq (hw : Continuous w) (h0 : 0 ≤ ε) (h1 : ε < 1/2) (d : ℕ) : ∀ {a c}, a < c →
    grown ε w d a c = (w c - w a)^2/(c-a) + slim ε w d a c := by
  induction d with
  | zero => intro a c _; rw [grown, slim, cost, add_comm]
  | succ d ih =>
    intro a c h
    have hp := win_sub h1 (known_spec hw h h0 h1).1
    have hu := place_mem h hp
    have e := two_noises (w := w) h hp
    have hi : after w a c (place a c (knownFrac ε w a c)) < cost w a c ↔
        noi w a c (knownFrac ε w a c)^2 < half (c-a) (knownFrac ε w a c)^2 := by
      rw [after_noi h hp]; constructor <;> intro h <;> linarith
    rw [grown, slim]
    by_cases hc : noi w a c (knownFrac ε w a c)^2 < half (c-a) (knownFrac ε w a c)^2
    · rw [ite_eq_left (hi.mpr hc), ite_eq_left hc, ih hu.1, ih hu.2]; linarith
    · rw [ite_eq_right (fun h => hc (hi.mp h)), ite_eq_right hc, cost, add_comm]

theorem kept_eq (hw : Continuous w) (h0 : 0 ≤ ε) (h1 : ε < 1/2) (d : ℕ) : ∀ {a c}, a < c →
    kept ε w d a c = (w c - w a)^2/(c-a) + trim ε w d a c := by
  induction d with
  | zero => intro a c _; rw [kept, trim, cost, add_comm]
  | succ d ih =>
    intro a c h
    have hp := win_sub h1 (data_spec hw h h0 h1).1
    have hu := place_mem h hp
    have e := two_noises (w := w) h hp
    rw [kept, trim, ih hu.1, ih hu.2, ← min_add_add_left, cost, add_comm ((c-a)^3/12)]
    congr 1; linarith

end OracleCount.RandomCuts.WindowCuts
