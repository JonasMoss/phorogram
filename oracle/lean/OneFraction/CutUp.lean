import OneFraction.Convex
import OneFraction.Tail
import Mathlib.Tactic

/-! # One cut pays less than the square of a normal variable

The standardized binomial number is discrete, so its square is not below Z². It is after a small
discount, if large deviations are not counted: then every increasing convex test function has a smaller
mean. -/
open MeasureTheory ProbabilityTheory Set Filter Real
noncomputable section
namespace OracleCount.OneFraction
open TwoNormal PricedTree PricedTree.Grid

local notation "γ" => gaussianReal 0 1

theorem var_low {η q : ℝ} (hη : 0 < η) (h1 : η ≤ q) (h2 : q ≤ 1-η) : η^2 ≤ q*(1-q) := by
  rw [sq]; exact mul_le_mul h1 (by linarith) hη.le (by linarith)

theorem over_pos (A : ℝ) (hA : 0 ≤ A) : 0 < ∫ z : ℝ, (max (z^2) A - A) ∂γ := by
  have i : Integrable (fun z : ℝ => max (z^2) A - A) γ := (sq_int.sup (integrable_const A)).sub (integrable_const A)
  rw [integral_pos_iff_support_of_nonneg (fun z => sub_nonneg.2 (le_max_right _ _)) i]
  obtain ⟨p, hp, h⟩ := normal_tail
  have a : 0 < (γ).real {z | A < z^2} := (by positivity : 0 < p * exp (-((√A+1)^2)/2)).trans_le (h A hA)
  refine (ENNReal.toReal_pos_iff.1 a).1.trans_le (measure_mono fun z hz => ?_)
  have hz' : A < z^2 := hz
  simp only [Function.mem_support]
  rw [max_eq_left hz'.le]; linarith

/-- The payment of a cut with a of N observations on the left: the square of the standardized number at
a discount, but nothing for few observations or a large deviation. -/
def upE (δ κ : ℝ) (N₀ : ℕ) (q : ℝ) (N a : ℕ) : ℝ :=
  if N₀ ≤ N ∧ |(a:ℝ) - N*q| ≤ κ*N then (1-δ)*st q N a^2 else 0

theorem upE_nonneg {δ κ q : ℝ} (h : δ < 1) (N₀ N a : ℕ) : 0 ≤ upE δ κ N₀ q N a := by
  unfold upE; split_ifs
  · exact mul_nonneg (by linarith) (sq_nonneg _)
  · exact le_rfl

theorem cut_up {η δ : ℝ} (hη : 0 < η) (h0 : 0 < δ) (h1 : δ < 1) : ∃ (κ : ℝ) (N₀ : ℕ), 0 < κ ∧ 0 < N₀ ∧
    ∀ q, η ≤ q → q ≤ 1-η → ∀ N ψ, Grid.Convex ψ →
      binMean q N (fun a => ψ (upE δ κ N₀ q N a)) ≤ ∫ z, ψ (z^2) ∂γ := by
  obtain ⟨A, hA, htail⟩ := tail_order h0 h1
  set cA := ∫ z : ℝ, (max (z^2) A - A) ∂γ
  have hcA : 0 < cA := over_pos A hA.le
  obtain ⟨N₀, hN₀, hcouple⟩ := couple_exists hη (show 0 < δ*cA/2 by positivity)
  set κ := η^2*δ/2
  refine ⟨κ, N₀, by positivity, hN₀, fun q q1 q2 N ψ hψ => ?_⟩
  have q0 : 0 ≤ q := by linarith
  have q3 : q ≤ 1 := by linarith
  by_cases hN : N₀ ≤ N
  swap
  · simp only [upE, hN, false_and, ite_false, binMean_const]
    have := integral_mono (integrable_const (ψ 0)) (lip_int hψ.2.1 sq_int) fun z => hψ.1 (sq_nonneg z)
    simpa using this
  obtain ⟨Q, hQ, hclose⟩ := hcouple N hN q q1 q2
  have vl := var_low hη q1 q2
  have n0 : (0:ℝ) < N := by exact_mod_cast hN₀.trans_le hN
  set V := N*(q*(1-q))
  have hV : 0 < V := mul_pos n0 (by nlinarith)
  let u : ℝ → ℝ := fun s => if |s| * √V ≤ κ*N then (1-δ)*s^2 else 0
  have hu : Measurable u := Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const
  have dev (a : ℕ) : |st q N a| * √V = |(a:ℝ) - N*q| := by
    unfold st
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have := (sqrt_pos.2 hV).ne'
    change (√V)⁻¹*_*√V = _
    field_simp
  have hue (a : ℕ) : upE δ κ N₀ q N a = u (st q N a) := by simp only [upE, u, hN, true_and, dev]
  have u0 (s : ℝ) : 0 ≤ u s := by
    simp only [u]; split_ifs
    · exact mul_nonneg (by linarith) (sq_nonneg _)
    · exact le_rfl
  have u1 (s : ℝ) : u s ≤ (1-δ)*s^2 := by
    simp only [u]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by linarith) (sq_nonneg _)
  obtain ⟨m, m0, -, m2, m3⟩ := support hψ A
  let ρ : ℝ → ℝ := fun x => ψ (max x A) - ψ A - m*(max x A - A)
  have ρm : Monotone ρ := fun x y hxy => by
    have := m3 (max x A) (max y A) (le_max_right _ _) (max_le_max hxy le_rfl)
    simp only [ρ]; linarith
  have ρA : ∀ x ≤ A, ρ x = 0 := fun x hx => by simp only [ρ, max_eq_right hx]; ring
  have ρ0 : ∀ x, 0 ≤ ρ x := fun x => by
    rw [← ρA (min x A) (min_le_right _ _)]; exact ρm (min_le_left _ _)
  have iψ : Integrable (fun z : ℝ => ψ (z^2)) γ := lip_int hψ.2.1 sq_int
  have iA : Integrable (fun z : ℝ => max (z^2) A - A) γ := (sq_int.sup (integrable_const A)).sub (integrable_const A)
  have iρ : Integrable (fun z : ℝ => ρ (z^2)) γ :=
    ((lip_int hψ.2.1 (sq_int.sup (integrable_const A))).sub (integrable_const (ψ A))).sub (iA.const_mul m)
  have iρX : Integrable (fun z => ρ (u (Q z))) γ := hQ.int (fun s => ρ (u s)) (ρm.measurable.comp hu)
  have iX : Integrable (fun z => ψ (u (Q z))) γ := hQ.int (fun s => ψ (u s)) (hψ.1.measurable.comp hu)
  have iQ : Integrable (fun z => |Q z^2 - z^2|) γ := ((hQ.int (fun x => x^2) (by fun_prop)).sub sq_int).abs
  have dom : ∫ z, ρ (u (Q z)) ∂γ ≤ ∫ z, ρ (z^2) ∂γ := by
    refine dominated (X := fun z => u (Q z)) (Y := fun z => z^2) (hu.comp hQ.meas) (by fun_prop) (A := A)
      (fun s hs => ?_) ρm ρ0 ρA iρ
    have s0 : 0 < s := hA.trans_le hs
    refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    refine le_trans ?_ (htail s hs)
    have hms : MeasurableSet {x : ℝ | s ≤ u x} := measurableSet_le measurable_const hu
    have e : ((γ) {z | s ≤ u (Q z)}).toReal = binMean q N fun a => if s ≤ u (st q N a) then (1:ℝ) else 0 := by
      rw [← hQ.mean (fun x => if s ≤ u x then (1:ℝ) else 0) (Measurable.ite hms measurable_const measurable_const)]
      have : (fun z => if s ≤ u (Q z) then (1:ℝ) else 0) = {z | s ≤ u (Q z)}.indicator 1 := by
        funext z; simp [indicator]
      rw [this]; exact (integral_indicator_one (μ := gaussianReal 0 1) (hQ.meas hms)).symm
    rw [e]
    set w := √(s/(1-δ))*√V
    have hs' : 0 < s/(1-δ) := div_pos s0 (by linarith)
    have w0 : 0 ≤ w := by positivity
    have w2 : w^2 = s/(1-δ)*V := by simp only [w]; rw [mul_pow, sq_sqrt hs'.le, sq_sqrt hV.le]
    have key (a : ℕ) (h : s ≤ u (st q N a)) : w ≤ |(a:ℝ) - N*q| ∧ |(a:ℝ) - N*q| ≤ κ*N := by
      constructor
      · have h2 : s/(1-δ) ≤ st q N a^2 := by
          rw [div_le_iff₀ (by linarith)]; linarith [h.trans (u1 _)]
        rw [← dev]
        refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
        rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt h2
      · by_contra hc
        have : u (st q N a) = 0 := by simp only [u, dev, hc, ite_false]
        linarith
    by_cases hw : w ≤ δ/2*V
    · refine (binMean_mono q0 q3 N (g := fun a => if w ≤ |(a:ℝ) - N*q| then (1:ℝ) else 0) fun a _ => ?_).trans
        ((bin_tail q0 q3 (by linarith) hV w0 hw).trans (le_of_eq ?_))
      · split_ifs with a1 a2 a2
        · exact le_rfl
        · exact absurd (key a a1).1 a2
        · exact zero_le_one
        · exact le_rfl
      · change 2*exp (-((1-δ/2)*w^2/(2*V))) = _
        rw [w2]; congr 3; field_simp
    · have z (a : ℕ) : (if s ≤ u (st q N a) then (1:ℝ) else 0) = 0 := by
        rw [ite_eq_right]
        intro h
        obtain ⟨k1, k2⟩ := key a h
        refine hw (k1.trans (k2.trans ?_))
        have := mul_le_mul_of_nonneg_left vl n0.le
        change (N:ℝ)*η^2 ≤ V at this
        simp only [κ]; nlinarith
      simp only [z, binMean_const]
      positivity
  have pt (z : ℝ) : ψ (u (Q z)) ≤ ψ (z^2) - m*δ*(max (z^2) A - A) + 2*m*|Q z^2 - z^2| + ρ (u (Q z)) - ρ (z^2) := by
    set X := u (Q z)
    set D := |Q z^2 - z^2|
    have D0 : 0 ≤ D := abs_nonneg _
    have hD : Q z^2 ≤ z^2 + D := by linarith [le_abs_self (Q z^2 - z^2)]
    have hX : X ≤ (1-δ)*Q z^2 := u1 _
    have e (x : ℝ) : ψ x = ψ (min x A) + m*(max x A - A) + ρ x := by
      simp only [ρ]
      rcases le_total x A with h | h
      · rw [min_eq_left h, max_eq_right h]; ring
      · rw [min_eq_right h, max_eq_left h]; ring
    have b1 : ψ (min X A) ≤ ψ (min (z^2) A) + m*D := by
      rcases le_total (min X A) (min (z^2) A) with h | h
      · linarith [hψ.1 h, mul_nonneg m0 D0]
      · have := m2 _ _ h (min_le_right _ _)
        have k : min X A ≤ min (z^2) A + D := by
          rw [← min_add_add_right]
          exact min_le_min (by nlinarith [sq_nonneg (Q z)]) (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left (show min X A - min (z^2) A ≤ D by linarith) m0]
    have b2 : max X A - A ≤ (1-δ)*(max (z^2) A - A) + D := by
      have k := le_max_left (z^2) A
      have k' := le_max_right (z^2) A
      rw [sub_le_iff_le_add, max_le_iff]
      constructor
      · nlinarith
      · nlinarith
    have b3 := mul_le_mul_of_nonneg_left b2 m0
    rw [e X, e (z^2)]
    linarith
  rw [show (fun a => ψ (upE δ κ N₀ q N a)) = fun a => ψ (u (st q N a)) by funext a; rw [hue],
    ← hQ.mean (fun s => ψ (u s)) (hψ.1.measurable.comp hu)]
  have i1 := (iψ.sub (iA.const_mul (m*δ)))
  have i2 := i1.add (iQ.const_mul (2*m))
  have i3 := i2.add iρX
  have h := integral_mono iX (i3.sub iρ) pt
  refine h.trans ?_
  rw [integral_sub' i3 iρ, integral_add' i2 iρX, integral_add' i1 (iQ.const_mul (2*m)),
    integral_sub' iψ (iA.const_mul (m*δ)), integral_const_mul, integral_const_mul]
  change _ - m*δ*cA + _ + _ - _ ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hclose m0]
end OracleCount.OneFraction
