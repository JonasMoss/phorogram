import ScanCount.Noise
import Penalised.FastBudget
import Penalised.FastCross
import Mathlib.Tactic

/-! # The cross term without its common part

The score of a partition is its squared bias less its squared error plus twice the centred cross
term, up to a term that is the same for all partitions. Long bins are chopped into pieces to bound
the centred cross term. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised Penalised.Extreme Penalised.Extreme.Fast
open ShortBins (Chain)

variable {f g : ℝ → ℝ} {c F K w a b r v : ℝ} {n : ℕ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)}

/-- The integral of f - v over a bin against the error of the empirical law. -/
def lin (f : ℝ → ℝ) (X : Fin n → ℝ) (a b v : ℝ) : ℝ := localTerm f f X a b v/n

/-- The centred cross term of a bin. -/
def cen (f : ℝ → ℝ) (X : Fin n → ℝ) (e : ℝ × ℝ) : ℝ := lin f X e.1 e.2 (avg f e)

/-- The common part of the cross terms of all partitions. -/
def com (f : ℝ → ℝ) (X : Fin n → ℝ) : ℝ := lin f X 0 1 0

theorem lin_shift (hn : 0 < n) (a b v u : ℝ) :
    lin f X a b v = lin f X a b u + (u - v)*massErr f X a b := by
  have : (n:ℝ) ≠ 0 := by positivity
  simp only [lin, localTerm]; field_simp; ring

theorem err_add (h1 : a ≤ r) (h2 : r ≤ b) :
    massErr f X a b = massErr f X a r + massErr f X r b := by
  rw [ShortBins.err_eq h1, ShortBins.err_eq h2, ShortBins.err_eq (h1.trans h2)]; ring

theorem lin_add (hf : Continuous f) (h1 : a ≤ r) (h2 : r ≤ b) :
    lin f X a b v = lin f X a r v + lin f X r b v := by
  simp only [lin, localTerm]
  have hi (p q : ℝ) : IntervalIntegrable (fun t => f t*f t) volume p q :=
    (hf.mul hf).intervalIntegrable _ _
  rw [err_add h1 h2, ← intervalIntegral.integral_add_adjacent_intervals (hi a r) (hi r b)]
  have : (∑ i, if a ≤ X i ∧ X i < b then f (X i) else 0) =
      (∑ i, if a ≤ X i ∧ X i < r then f (X i) else 0) + ∑ i, if r ≤ X i ∧ X i < b then f (X i) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_or_ge (X i) r with h | h
    · by_cases h' : a ≤ X i <;> simp [h', h, h.not_ge, h.trans_le h2]
    · simp [h, h.not_gt, h1.trans h]
  rw [this]; ring

theorem lin_self (a v : ℝ) : lin f X a a v = 0 := by
  have : ∀ i, ¬ (a ≤ X i ∧ X i < a) := fun i h => absurd h.2 h.1.not_gt
  simp [lin, localTerm, this, ShortBins.err_eq le_rfl]

/-- One value for all bins, or the average of each. -/
theorem Chain.cen_sum (h : Chain w a b l) (hw : 0 < w) (hf : Continuous f) (hn : 0 < n) (v : ℝ) :
    lin f X a b v = ShortBins.total (cen f X) l +
      ShortBins.total (fun e => (avg f e - v)*massErr f X e.1 e.2) l := by
  induction h with
  | nil a => simp [lin_self]
  | @cons a r b l h t ih =>
    rw [lin_add hf (by linarith) (t.le hw.le), ih, ShortBins.total_cons, ShortBins.total_cons,
      lin_shift hn a r v (avg f (a, r)), cen]
    ring

/-- The score without its common part. -/
theorem Chain.risk_cen (h : Chain w 0 1 l) (hw : 0 < w) (hf : Continuous f) (hn : 0 < n) :
    ShortBins.total (ShortBins.bias f) l - ShortBins.total (ShortBins.noise f X) l -
        2*ShortBins.total (ShortBins.cross f X) l + 2*com f X =
      ShortBins.total (ShortBins.bias f) l - ShortBins.total (ShortBins.noise f X) l +
        2*ShortBins.total (cen f X) l := by
  have h1 := Chain.cen_sum (X := X) h hw hf hn 0
  have h2 : (fun e : ℝ × ℝ => (avg f e - 0)*massErr f X e.1 e.2) = ShortBins.cross f X := by
    funext e; simp [ShortBins.cross, avg]
  rw [h2] at h1
  rw [com, h1]; ring

theorem sq_split (hf : Continuous f) (h : a < b) (v : ℝ) :
    (b-a)*(avg f (a, b) - v)^2 ≤ ∫ x in a..b, (v - f x)^2 := by
  have h0 := sub_pos.mpr h
  have h1 := ShortBins.bias_eq hf h
  have h2 : 0 ≤ ShortBins.bias f (a, b) := SharpRisk.bias_nonneg h.le
  have e : (fun x => (v - f x)^2) = fun x => f x^2 - (2*v*f x - v^2) := by funext x; ring
  have h3 : ∫ x in a..b, (v - f x)^2 = ShortBins.square f (a, b) - (2*v*(prim f b - prim f a) - v^2*(b-a)) := by
    rw [e, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        intervalIntegrable_const, intervalIntegral.integral_const_mul, ← prim_sub hf,
      intervalIntegral.integral_const, smul_eq_mul, ShortBins.square]
    ring
  rw [h3]
  have h4 : (b-a)*(avg f (a, b) - v)^2 = (prim f b - prim f a)^2/(b-a) - (2*v*(prim f b - prim f a) - v^2*(b-a)) := by
    simp only [avg]; field_simp; ring
  rw [h4]; linarith

/-- The averages of the pieces differ little from the average of the bin. -/
theorem Chain.sq_sum (h : Chain w a b l) (hw : 0 < w) (hf : Continuous f) (v : ℝ) :
    ShortBins.total (fun e => (e.2-e.1)*(avg f e - v)^2) l ≤ ∫ x in a..b, (v - f x)^2 := by
  induction h with
  | nil a => simp
  | @cons a r b l h t ih =>
    have hi (p q : ℝ) : IntervalIntegrable (fun x => (v - f x)^2) volume p q := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [ShortBins.total_cons, ← intervalIntegral.integral_add_adjacent_intervals (hi a r) (hi r b)]
    exact add_le_add (sq_split hf (by linarith) v) ih

theorem total_mono {φ ψ : ℝ × ℝ → ℝ} (h : ∀ e ∈ l, φ e ≤ ψ e) :
    ShortBins.total φ l ≤ ShortBins.total ψ l := List.sum_le_sum h

theorem abs_total (φ : ℝ × ℝ → ℝ) (l : List (ℝ × ℝ)) :
    |ShortBins.total φ l| ≤ ShortBins.total (fun e => |φ e|) l := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [ShortBins.total_cons, ShortBins.total_cons]; exact (abs_add_le _ _).trans (by linarith)

theorem total_add (φ ψ : ℝ × ℝ → ℝ) (l : List (ℝ × ℝ)) :
    ShortBins.total (fun e => φ e + ψ e) l = ShortBins.total φ l + ShortBins.total ψ l := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [ShortBins.total_cons, ih]; ring

theorem total_mul (s : ℝ) (φ : ℝ × ℝ → ℝ) (l : List (ℝ × ℝ)) :
    ShortBins.total (fun e => s*φ e) l = s*ShortBins.total φ l := by
  induction l with
  | nil => simp
  | cons e l ih => simp only [ShortBins.total_cons, ih]; ring

/-- Chopping one bin. -/
theorem chop_one (hn : 0 < n) (hw : 0 < w) (hf : Continuous f) {θ : ℝ} (hθ : 0 < θ) (hab : a < b)
    (h : Chain w a b l) : |cen f X (a, b) - ShortBins.total (cen f X) l| ≤
      θ*ShortBins.bias f (a, b) + 1/(4*θ)*ShortBins.total (ShortBins.noise f X) l := by
  have h1 := Chain.cen_sum (X := X) h hw hf hn (avg f (a, b))
  have h2 := Chain.sq_sum h hw hf (avg f (a, b))
  have h3 : ∫ x in a..b, (avg f (a, b) - f x)^2 = ShortBins.bias f (a, b) := by
    simp only [ShortBins.bias, SharpRisk.bias, avg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  rw [h3] at h2
  have hmem : ∀ e ∈ l, 0 < e.2 - e.1 := by
    clear h1 h2 h3
    induction h with
    | nil a => simp
    | @cons a r b l h t ih =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · simp only; linarith
      · rcases (t.le hw.le).eq_or_lt with rfl | h'
        · cases t with
          | nil => simp at he
          | cons h2 t2 => exact absurd (t2.le hw.le) (by linarith)
        · exact ih h' e he
  rw [show cen f X (a, b) = lin f X a b (avg f (a, b)) from rfl, h1, add_sub_cancel_left]
  refine (abs_total _ _).trans ?_
  have h4 := total_mono (l := l) (φ := fun e => |(avg f e - avg f (a, b))*massErr f X e.1 e.2|)
    (ψ := fun e => θ*((e.2-e.1)*(avg f e - avg f (a, b))^2) + 1/(4*θ)*ShortBins.noise f X e) fun e he => by
      have h5 := hmem e he
      have h6 : ShortBins.noise f X e = massErr f X e.1 e.2^2/(e.2-e.1) := rfl
      rw [h6]
      set p := avg f e - avg f (a, b)
      set q := massErr f X e.1 e.2
      have h7 : θ*((e.2-e.1)*p^2) + 1/(4*θ)*(q^2/(e.2-e.1)) - p*q =
          θ*(e.2-e.1)*(p - q/(2*θ*(e.2-e.1)))^2 := by field_simp; ring
      have h8 : θ*((e.2-e.1)*p^2) + 1/(4*θ)*(q^2/(e.2-e.1)) + p*q =
          θ*(e.2-e.1)*(p + q/(2*θ*(e.2-e.1)))^2 := by field_simp; ring
      have h9 : 0 ≤ θ*(e.2-e.1)*(p - q/(2*θ*(e.2-e.1)))^2 := by positivity
      have h10 : 0 ≤ θ*(e.2-e.1)*(p + q/(2*θ*(e.2-e.1)))^2 := by positivity
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine h4.trans ?_
  rw [total_add, total_mul, total_mul]
  gcongr

end OracleCount.ScanCount
