import ScanCount.Centred
import Mathlib.Tactic

/-! # Chopping long bins into pieces of about the same length -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised Penalised.Extreme Penalised.Extreme.Fast
open ShortBins (Chain)

variable {f g : ℝ → ℝ} {c F K w a b r v : ℝ} {n : ℕ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)}

theorem Chain.mono (h : Chain w a b l) (hv : v ≤ w) : Chain v a b l := by
  induction h with
  | nil a => exact .nil a
  | cons h _ ih => exact .cons (hv.trans h) ih

/-- m bins of the same width s. -/
theorem even_chain (s : ℝ) : ∀ (m : ℕ) (a : ℝ), ∃ l, Chain s a (a + m*s) l ∧ l.length = m ∧
    ∀ e ∈ l, e.2 - e.1 = s := by
  intro m
  induction m with
  | zero => intro a; exact ⟨[], by simpa using Chain.nil (w := s) a, rfl, by simp⟩
  | succ m ih =>
    intro a
    obtain ⟨l, h1, h2, h3⟩ := ih (a+s)
    refine ⟨(a, a+s) :: l, .cons (by linarith) ?_, by simp [h2], ?_⟩
    · convert h1 using 1; push_cast; ring
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · simp
      · exact h3 e he

/-- The bins of a chain lie between its ends. -/
theorem Chain.mem (h : Chain w a b l) (hw : 0 < w) : ∀ e ∈ l, a ≤ e.1 ∧ w ≤ e.2 - e.1 ∧ e.2 ≤ b := by
  induction h with
  | nil a => simp
  | @cons a r b l h t ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨le_rfl, h, t.le hw.le⟩
    · obtain ⟨h1, h2, h3⟩ := ih e he
      exact ⟨by linarith, h2, h3⟩

/-- A long bin in pieces between h/2 and h. -/
theorem pieces {h : ℝ} (hh : 0 < h) (hab : a < b) (hl : h < b - a) :
    ∃ l, Chain (h/2) a b l ∧ ∀ e ∈ l, h/2 ≤ e.2 - e.1 ∧ e.2 - e.1 ≤ h := by
  set m := ⌈(b-a)/h⌉₊
  have h1 : 1 < (b-a)/h := by rw [lt_div_iff₀ hh]; linarith
  have h2 : (b-a)/h ≤ m := Nat.le_ceil _
  have h3 : (m:ℝ) < (b-a)/h + 1 := Nat.ceil_lt_add_one (by linarith)
  have hm : (0:ℝ) < m := by linarith
  obtain ⟨l, a1, a2, a3⟩ := even_chain ((b-a)/m) m a
  have e : a + m*((b-a)/m) = b := by field_simp; ring
  rw [e] at a1
  have h4 : h/2 ≤ (b-a)/m := by
    rw [le_div_iff₀ hm]
    have h5 : h*m < h*((b-a)/h+1) := mul_lt_mul_of_pos_left h3 hh
    have h6 : h*((b-a)/h+1) = b - a + h := by field_simp
    linarith
  have h5 : (b-a)/m ≤ h := by
    rw [div_le_iff₀ hm]; rw [div_le_iff₀ hh] at h2; linarith
  exact ⟨l, Chain.mono a1 h4, fun e he => by rw [a3 e he]; exact ⟨h4, h5⟩⟩

/-- **Chopping.** The centred cross term changes by little. -/
theorem Chain.chop (h : Chain w a b l) (hn : 0 < n) (hw : 0 < w) (hf : Continuous f) {θ s : ℝ} (hθ : 0 < θ)
    (hs : 2*w ≤ s) (X : Fin n → ℝ) : ∃ l', Chain w a b l' ∧ (∀ e ∈ l', e.2 - e.1 ≤ s) ∧
      |ShortBins.total (cen f X) l - ShortBins.total (cen f X) l'| ≤
        θ*ShortBins.total (ShortBins.bias f) l +
          1/(4*θ)*ShortBins.total (fun e => if s/2 ≤ e.2 - e.1 then ShortBins.noise f X e else 0) l' := by
  induction h with
  | nil a => exact ⟨[], .nil a, by simp, by simp⟩
  | @cons a r b l h t ih =>
    obtain ⟨l', h1, h2, h3⟩ := ih
    have h0 : 0 ≤ ShortBins.bias f (a, r) := SharpRisk.bias_nonneg (by linarith)
    rcases le_or_gt (r-a) s with h4 | h4
    · refine ⟨(a, r) :: l', .cons h h1, ?_, ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact h4
        · exact h2 e he
      · rw [ShortBins.total_cons, ShortBins.total_cons, ShortBins.total_cons, ShortBins.total_cons,
          add_sub_add_left_eq_sub]
        refine h3.trans ?_
        have h5 : 0 ≤ (if s/2 ≤ r - a then ShortBins.noise f X (a, r) else 0) := by
          split_ifs
          · exact ShortBins.noise_nonneg (by simp only; linarith)
          · exact le_rfl
        have h6 : 0 ≤ 1/(4*θ)*(if s/2 ≤ r - a then ShortBins.noise f X (a, r) else 0) := by positivity
        have h7 : 0 ≤ θ*ShortBins.bias f (a, r) := by positivity
        rw [mul_add, mul_add]; linarith
    · obtain ⟨p, p1, p2⟩ := pieces (by linarith) (by linarith) h4
      have p3 := chop_one (X := X) hn (by linarith) hf hθ (by linarith) p1
      refine ⟨p ++ l', (Chain.mono p1 (by linarith)).append h1, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact (p2 e he).2
        · exact h2 e he
      · rw [ShortBins.total_cons, ShortBins.total_cons, ShortBins.total_append, ShortBins.total_append]
        have p4 : ShortBins.total (fun e => if s/2 ≤ e.2 - e.1 then ShortBins.noise f X e else 0) p =
            ShortBins.total (ShortBins.noise f X) p := by
          unfold ShortBins.total
          congr 1
          exact List.map_congr_left fun e he => if_pos (p2 e he).1
        rw [p4]
        have e1 : cen f X (a, r) + ShortBins.total (cen f X) l -
            (ShortBins.total (cen f X) p + ShortBins.total (cen f X) l') =
          (cen f X (a, r) - ShortBins.total (cen f X) p) +
            (ShortBins.total (cen f X) l - ShortBins.total (cen f X) l') := by ring
        rw [e1, mul_add, mul_add]
        exact (abs_add_le _ _).trans (by linarith)

end OracleCount.ScanCount
