import ScanCount.Curve
import ScanCount.Cross
import Mathlib.Tactic

/-! # The lower bound for all partitions at all prices -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised
open Penalised.Extreme.Fast (Dense)
open ShortBins (Chain)

variable {f g : ℝ → ℝ} {c F K w a b p : ℝ} {n : ℕ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)}

theorem Chain.bias_sum (h : Chain w a b l) (hw : 0 < w) (hf : Continuous f) :
    ShortBins.total (ShortBins.bias f) l ≤ ShortBins.bias f (a, b) := by
  induction h with
  | nil a => simp [ShortBins.bias, SharpRisk.bias]
  | @cons a r b l h t ih =>
    rw [ShortBins.total_cons]
    exact (add_le_add_right ih _).trans (FewKnots.bias_add_le hf (by linarith) (t.le hw.le))

theorem ps_charge {u : ℝ} (e : ℝ × ℝ) : p - charge f u p e = if e.2 - e.1 ≤ u then 0 else ps p (avg f e) := by
  unfold charge ps; split_ifs <;> ring

/-- A sum of the inequalities for short enough bins. -/
theorem Reg.pieces_low (h : Reg f g c F K) {P η ρ q d : ℝ} (hw : 0 < w)
    (hB : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → b - a ≤ ρ → q^(1/3:ℝ)*(∫ x in a..b, phi f g p x) ≤
        q*(d^2*ShortBins.bias f (a, b)) + ps p (avg f (a, b))/d + η*(b-a))
    (hp : F ≤ 2*p) (hP : p ≤ P) (hd : 0 < d) (hl : Chain w a b l) : 0 ≤ a → b ≤ 1 →
    (∀ e ∈ l, e.2 - e.1 ≤ ρ) → q^(1/3:ℝ)*(∫ x in a..b, phi f g p x) ≤
      q*(d^2*ShortBins.total (ShortBins.bias f) l) + P/d*l.length + η*(b-a) := by
  induction hl with
  | nil a => intros; simp
  | @cons a r b l h' t ih =>
    intro ha hb hs
    have h1 := t.le hw.le
    have h2 : a < r := by linarith
    have h3 := ih (by linarith) hb fun e he => hs e (List.mem_cons_of_mem _ he)
    have h4 := hB a r ha h2 (h1.trans hb) (hs _ List.mem_cons_self)
    have i1 := h.phi_int p (a := a) (b := r) ⟨ha, by linarith⟩ ⟨by linarith, by linarith⟩
    have i2 := h.phi_int p (a := r) (b := b) ⟨by linarith, by linarith⟩ ⟨by linarith, hb⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, ShortBins.total_cons, List.length_cons]
    have h5 : ps p (avg f (a, r))/d ≤ P/d := by gcongr; exact (ps_le _ _).trans hP
    push_cast
    rw [mul_add]; linarith

/-- **The deterministic inequality for all partitions.** -/
theorem Reg.chain_low (h : Reg f g c F K) (P : ℝ) {η : ℝ} (hη : 0 < η) : ∃ D₀ > 0, ∃ β > 0,
    ∀ p q d u w a b l, F ≤ 2*p → p ≤ P → 0 ≤ q → q ≤ 8 → D₀ ≤ d → u*d ≤ β → 0 < w → Chain w a b l →
      0 ≤ a → b ≤ 1 → q^(1/3:ℝ)*(∫ x in a..b, phi f g p x) ≤
        q*(d^2*ShortBins.total (ShortBins.bias f) l) +
          ShortBins.total (fun e => p - charge f u p e + η) l/d + η*(b-a) := by
  obtain ⟨ρ, hρ, h1⟩ := h.bin_low P (show 0 < η/2 by positivity)
  set C := psi (K^2/12) (max P 0) + 1 with hC
  have hC0 : 0 < C := by
    have := psi_nonneg (a := K^2/12) (s := max P 0) (by positivity) (le_max_right _ _)
    rw [hC]; linarith
  refine ⟨4*(max P 0 + 1)/(ρ^2*η), by positivity, η/(2*C), by positivity, ?_⟩
  intro p q d u w a b l hp hP hq hq8 hd hu hw hl
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hp0 : 0 < p := by linarith [h.F_pos]
  have hP0 : 0 < P := hp0.trans_le hP
  rw [max_eq_left hP0.le] at hd hC
  have hq2 : q^(1/3:ℝ) ≤ 2 := by
    have h3 : q^(1/3:ℝ) ≤ 8^(1/3:ℝ) := Real.rpow_le_rpow hq hq8 (by norm_num)
    have h4 : (8:ℝ)^(1/3:ℝ) = 2 := by
      rw [show (8:ℝ) = 2^(3:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hB := fun a b => h1 p q d a b hp hP hq hq8 hd0
  induction hl with
  | nil a => intros; simp
  | @cons a r b l h' t ih =>
    intro ha hb
    have h2 := t.le hw.le
    have h3 : a < r := by linarith
    have h4 := ih (by linarith) hb
    have i1 := h.phi_int p (a := a) (b := r) ⟨ha, by linarith⟩ ⟨by linarith, by linarith⟩
    have i2 := h.phi_int p (a := r) (b := b) ⟨by linarith, by linarith⟩ ⟨by linarith, hb⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2, ShortBins.total_cons,
      ShortBins.total_cons]
    suffices hs : q^(1/3:ℝ)*(∫ x in a..r, phi f g p x) ≤ q*(d^2*ShortBins.bias f (a, r)) +
        (p - charge f u p (a, r) + η)/d + η*(r-a) by
      rw [mul_add, add_div]; linarith
    have hB0 : 0 ≤ q*(d^2*ShortBins.bias f (a, r)) :=
      mul_nonneg hq (mul_nonneg (sq_nonneg _) (SharpRisk.bias_nonneg h3.le))
    have hηw : 0 < η*(r-a) := mul_pos hη (by linarith)
    rw [ps_charge]
    have hsn : 0 ≤ ps p (avg f (a, r)) :=
      ps_nonneg hp (h.avg_mem (e := (a, r)) ha h3 (h2.trans hb)).2 h.F_pos
    simp only
    split_ifs with hsh
    · have h5 := intervalIntegral.integral_mono_on h3.le i1 (intervalIntegrable_const (c := C))
        fun x hx => by
          have := (h.phi_bound hp hP ⟨ha.trans hx.1, hx.2.trans (h2.trans hb)⟩).2
          rw [hC]; linarith
      rw [intervalIntegral.integral_const, smul_eq_mul] at h5
      have h6 : 0 ≤ ∫ x in a..r, phi f g p x := intervalIntegral.integral_nonneg h3.le fun x hx =>
        (h.phi_bound hp hP ⟨ha.trans hx.1, hx.2.trans (h2.trans hb)⟩).1
      have h7 : (r-a)*C*2 ≤ η/d := by
        rw [le_div_iff₀ hd0]
        rw [le_div_iff₀ (by positivity)] at hu
        have : (r-a)*(d*C*2) ≤ u*(d*C*2) := mul_le_mul_of_nonneg_right hsh (by positivity)
        linarith
      have h8 : q^(1/3:ℝ)*(∫ x in a..r, phi f g p x) ≤ 2*((r-a)*C) :=
        mul_le_mul hq2 h5 h6 (by norm_num)
      rw [zero_add]; linarith
    · have hηd : 0 < η/d := by positivity
      rcases le_or_gt (r-a) ρ with h5 | h5
      · have h6 := hB a r ha h3 (h2.trans hb) h5
        rw [add_div]; linarith
      · obtain ⟨m, m1, m2⟩ := pieces hρ h3 h5
        have h6 := h.pieces_low (by linarith) hB hp hP hd0 m1 ha (h2.trans hb) fun e he => (m2 e he).2
        have h7 := Chain.bias_sum m1 (by linarith) h.dens.cont
        have h8 : (m.length:ℝ)*(ρ/2) ≤ r - a := by
          rw [← Chain.length m1, ← total_one, mul_comm, ← total_mul]
          exact total_mono fun e he => by rw [mul_one]; exact (m2 e he).1
        have h9 : P/d*m.length ≤ η/2*(r-a) := by
          rw [div_le_iff₀ (by positivity)] at hd
          have a1 : (m.length:ℝ) ≤ 2/ρ := by rw [le_div_iff₀ hρ]; linarith
          have a2 : P/d*m.length ≤ P/d*(2/ρ) := by gcongr
          have a3 : P/d*(2/ρ) ≤ η/2*ρ := by
            rw [div_mul_div_comm, div_le_iff₀ (by positivity)]; nlinarith
          have a4 : η/2*ρ ≤ η/2*(r-a) := by gcongr
          linarith
        have h10 : q*(d^2*ShortBins.total (ShortBins.bias f) m) ≤ q*(d^2*ShortBins.bias f (a, r)) := by gcongr
        have h11 : 0 ≤ ps p (avg f (a, r))/d := by positivity
        rw [add_div]; linarith

end OracleCount.ScanCount
