import Greedy.RateWindow

/-!
# Greedy splitting against a line inside a block

Any line a + βx with β ≠ 0 may be used, on any part of [0,1]. The cut of a bin is close to its middle if
the count errors in the two halves nearly agree (`line_cut`). So a tree that starts from a bin with ends
on a regular grid follows the repeated halving of this grid, as long as the count errors near a place y
grow slowly with the distance from y (`chain_cut`). Errors are measured against the line, so they contain
the difference between the line and the density of the sample.
-/

open MeasureTheory Set
open scoped Interval
noncomputable section
namespace GreedyBlock

open GreedyStuck

variable {X : List ℝ} {a β : ℝ}

/-- The line a + βx. -/
def lineAt (a β : ℝ) (x : ℝ) : ℝ := a + β*x

theorem lineAt_cont (a β : ℝ) : Continuous (lineAt a β) := by unfold lineAt; fun_prop

theorem lineAt_int (a β s t : ℝ) : ∫ x in s..t, lineAt a β x = a*(t-s) + β*(t^2-s^2)/2 := by
  unfold lineAt
  have h : IntervalIntegrable (fun x : ℝ => β*x) volume s t :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const h,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

theorem drop_line {s t u : ℝ} (h1 : s < u) (h2 : u < t) :
    drop (lineAt a β) s t u = β^2*((u-s)*(t-u)*(t-s))/4 := by
  have h3 : u-s ≠ 0 := (sub_pos.mpr h1).ne'
  have h4 : t-u ≠ 0 := (sub_pos.mpr h2).ne'
  have h5 : t-s ≠ 0 := (sub_pos.mpr (h1.trans h2)).ne'
  unfold drop tilt fac
  rw [lineAt_int, lineAt_int]
  have e : a*(u-s) + β*(u^2-s^2)/2 - (u-s)/(t-s)*(a*(t-s)+β*(t^2-s^2)/2) = -(β*(u-s)*(t-u)/2) := by
    field_simp; ring
  rw [e]; field_simp; ring

/-- **The first cut is close to the middle.** E bounds half the difference of the errors in the halves. -/
theorem line_cut {pick : Rule X} (hβ : β ≠ 0) (hp : Greedy (lineAt a β) pick) {l r : Cut X}
    (h0 : 0 ≤ l.x) (h1 : l.x < r.x) (h2 : r.x ≤ 1) {E : ℝ}
    (hm : ∀ m : Cut X, m.x = (l.x+r.x)/2 →
      |err (lineAt a β) l m - err (lineAt a β) m r| ≤ 2*E) (hE : 8*E < |β| *(r.x-l.x)^2) :
    ∃ c, pick l r = some c ∧ |2*c.x - l.x - r.x| * (|β| *(r.x-l.x)) ≤ 8*E := by
  let m := cutAt X ((l.x+r.x)/2)
  have hmx : m.x = (l.x+r.x)/2 := rfl
  have h3 : l.x < m.x := by rw [hmx]; linarith
  have h4 : m.x < r.x := by rw [hmx]; linarith
  have hc := lineAt_cont a β
  set L := r.x - l.x with hLd
  have hL : 0 < L := sub_pos.mpr h1
  have hb : 0 < |β| := abs_pos.mpr hβ
  have e1 : m.x - l.x = L/2 := by rw [hmx]; simp only [hLd]; ring
  have e2 : r.x - m.x = L/2 := by rw [hmx]; simp only [hLd]; ring
  have hE0 : 0 ≤ E := by linarith [(abs_nonneg _).trans (hm m hmx)]
  have hu := hm m hmx
  set u := err (lineAt a β) l m - err (lineAt a β) m r with hud
  have hu2 : u^2 ≤ (2*E)^2 := sq_le_sq' (by linarith [(abs_le.mp hu).1]) (abs_le.mp hu).2
  have g1 : rise (lineAt a β) l r m = u^2/L := by
    unfold rise fac
    rw [e1, e2, ← hLd, err_add hc l m r]
    have : err (lineAt a β) l m - L/2/L*(err (lineAt a β) l m + err (lineAt a β) m r) = u/2 := by
      rw [hud]; field_simp; ring
    rw [this]; field_simp
  have g2 : drop (lineAt a β) l.x r.x m.x = β^2*L^3/16 := by
    rw [drop_line h3 h4, e1, e2, ← hLd]; ring
  have hu3 : u^2/L ≤ 4*E^2/L := div_le_div_of_nonneg_right (hu2.trans_eq (by ring)) hL.le
  have k1 := loss_one hc h3 h4
  rw [g1, g2] at k1
  have hpos : 4*E^2/L < β^2*L^3/16 := by
    rw [div_lt_iff₀ hL]
    have := pow_lt_pow_left₀ hE (by positivity) (two_ne_zero)
    rw [mul_pow |β|, sq_abs] at this
    nlinarith
  cases hq : pick l r with
  | none => have := hp.stop l r h0 h1 h2 hq m h3 h4; linarith
  | some c =>
    refine ⟨c, rfl, ?_⟩
    obtain ⟨⟨h5, h6⟩, -, h7⟩ := hp.cut l r c h0 h1 h2 hq
    have k2 := h7 m h3 h4
    have k3 := loss_one hc h5 h6
    rw [drop_line h5 h6, ← hLd] at k3
    have k4 := rise_nonneg (f := lineAt a β) h5 h6
    have h9 : β^2*L^3/16 - 4*E^2/L ≤ β^2*((c.x-l.x)*(r.x-c.x)*L)/4 := by linarith
    have e5 : (c.x-l.x)*(r.x-c.x) = L^2/4 - (2*c.x-l.x-r.x)^2/4 := by simp only [hLd]; ring
    rw [e5] at h9
    have h10 : β^2*L*(2*c.x-l.x-r.x)^2/16 ≤ 4*E^2/L := by
      refine le_of_sub_nonneg ((sub_nonneg.mpr h9).trans_eq ?_); ring
    rw [le_div_iff₀ hL] at h10
    rw [← abs_of_pos (mul_pos hb hL), ← abs_mul]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow |β|, sq_abs]; linarith

/-- Near y, inside the block [P,Q], the errors against the line grow slowly with the distance. -/
def Quiet (f : ℝ → ℝ) (P Q h ε y : ℝ) (X : List ℝ) : Prop :=
  ∀ (k : ℕ) (c d : Cut X), P ≤ c.x → c.x ≤ d.x → d.x ≤ Q → y - 2^(k+1)*h ≤ c.x → d.x ≤ y + 2^(k+1)*h →
    |err f c d| ≤ ε*(5/3)^k

/-- **The tree follows repeated halving.** The ends of the bin are within ρ(5/6)^k of grid points that are
2^k cells apart. Then the tree has a cut within 2ρ of the middle of the cell that contains y. -/
theorem chain_cut {pick : Rule X} (hβ : β ≠ 0) (hp : Greedy (lineAt a β) pick) {P Q o h ρ ε y : ℝ}
    (hP : 0 ≤ P) (hQ : Q ≤ 1) (hh : 0 < h) (hρ : 0 < ρ) (hρ' : ρ ≤ h/4) (hε : 40*ε ≤ |β| *h*ρ)
    (H : Quiet (lineAt a β) P Q h ε y X) (k : ℕ) :
    ∀ {l r : Cut X} (m : ℕ), P ≤ l.x → r.x ≤ Q → |l.x - (o+h*m)| ≤ ρ*(5/6)^k →
      |r.x - (o+h*(m+2^k))| ≤ ρ*(5/6)^k → o+h*m ≤ y → y ≤ o+h*(m+2^k) →
      ∃ m' : ℕ, m ≤ m' ∧ m' < m+2^k ∧ o+h*m' ≤ y ∧ y ≤ o+h*(m'+1) ∧
        ∃ c ∈ cuts pick (k+1) l r, |c.x - (o+h*(m'+1/2))| ≤ 2*ρ := by
  have hb : 0 < |β| := abs_pos.mpr hβ
  -- one step
  have step : ∀ (k : ℕ) {l r : Cut X} (m : ℕ), P ≤ l.x → r.x ≤ Q → |l.x - (o+h*m)| ≤ ρ*(5/6)^k →
      |r.x - (o+h*(m+2^k))| ≤ ρ*(5/6)^k → o+h*m ≤ y → y ≤ o+h*(m+2^k) →
      l.x < r.x ∧ ∃ c, pick l r = some c ∧ l.x < c.x ∧ c.x < r.x ∧
        |c.x - (o+h*(m+2^k/2))| ≤ 6/5*(ρ*(5/6)^k) := by
    intro k l r m h0 h2 hl hr hy1 hy2
    set e : ℝ := (5/6)^k with he
    have he0 : 0 < e := by positivity
    have he1 : e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    set G : ℝ := 2^k with hG
    have hG1 : 1 ≤ G := one_le_pow₀ (by norm_num)
    have hee : (5/3:ℝ)^k = G*e := by rw [he, hG, ← mul_pow]; norm_num
    have hre : ρ*e ≤ ρ := mul_le_of_le_one_right hρ.le he1
    have hGh : h ≤ G*h := le_mul_of_one_le_left hh.le hG1
    have hl' := abs_le.mp hl
    have hr' := abs_le.mp hr
    have ex : o+h*(m+G) = o+h*m+G*h := by ring
    rw [ex] at hr' hy2
    have hlr : G*h/2 ≤ r.x - l.x := by linarith
    have hlt : l.x < r.x := by nlinarith
    have hw : (2:ℝ)^(k+1)*h = 2*(G*h) := by rw [pow_succ, hG]; ring
    have hq : ε*(5/3)^k ≤ |β| *(G*h)*(ρ*e)/40 := by
      rw [hee]
      have := mul_le_mul_of_nonneg_right hε (by positivity : 0 ≤ G*e)
      linarith
    obtain ⟨c, hc, hc2⟩ := line_cut hβ hp (hP.trans h0) hlt (h2.trans hQ) (E := ε*(5/3)^k) (fun u hu => by
        have q1 := H k l u h0 (by rw [hu]; linarith) (by rw [hu]; linarith) (by rw [hw]; linarith)
          (by rw [hw, hu]; linarith)
        have q2 := H k u r (by rw [hu]; linarith) (by rw [hu]; linarith) h2 (by rw [hw, hu]; linarith)
          (by rw [hw]; linarith)
        rw [abs_le] at *; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]) (by
      have k1 : (G*h/2)^2 ≤ (r.x-l.x)^2 := pow_le_pow_left₀ (by positivity) hlr 2
      have k2 := mul_le_mul_of_nonneg_left k1 hb.le
      have k3 : |β| *(G*h)*(ρ*e) ≤ |β| *(G*h)*(G*h/4) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have k4 : 0 < |β| *(G*h)*(G*h) := by positivity
      nlinarith)
    refine ⟨hlt, c, hc, ?_⟩
    obtain ⟨⟨h5, h6⟩, -, -⟩ := hp.cut l r c (hP.trans h0) hlt (h2.trans hQ) hc
    refine ⟨h5, h6, ?_⟩
    have k5 : |2*c.x-l.x-r.x| * (|β| *(G*h/2)) ≤ 2/5*(ρ*e) * (|β| *(G*h/2)) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlr hb.le) (abs_nonneg (2*c.x-l.x-r.x))
      linarith
    have k6 := abs_le.mp (le_of_mul_le_mul_right k5 (by positivity))
    have ex2 : o+h*(m+G/2) = o+h*m+G*h/2 := by ring
    rw [ex2, abs_le]
    constructor <;> linarith [k6.1, k6.2, hl'.1, hl'.2, hr'.1, hr'.2]
  induction k with
  | zero =>
    intro l r m h0 h2 hl hr hy1 hy2
    obtain ⟨-, c, hc, -, -, h7⟩ := step 0 m h0 h2 hl hr hy1 hy2
    refine ⟨m, le_rfl, by simp, hy1, by simpa using hy2, c, ?_, ?_⟩
    · rw [cuts, hc]; simp
    · simp only [pow_zero, mul_one] at h7
      exact h7.trans (by linarith)
  | succ k ih =>
    intro l r m h0 h2 hl hr hy1 hy2
    obtain ⟨-, c, hc, h5, h6, h7⟩ := step (k+1) m h0 h2 hl hr hy1 hy2
    have e1 : 6/5*(ρ*(5/6:ℝ)^(k+1)) = ρ*(5/6)^k := by rw [pow_succ]; ring
    have e2 : ρ*(5/6:ℝ)^(k+1) ≤ ρ*(5/6)^k := by
      rw [pow_succ]; have : 0 < ρ*(5/6:ℝ)^k := by positivity
      linarith
    have e3 : (2:ℝ)^(k+1)/2 = 2^k := by rw [pow_succ]; ring
    rw [e1, e3] at h7
    have hcu : ∀ e, e ∈ cuts pick (k+1) l c ∨ e ∈ cuts pick (k+1) c r → e ∈ cuts pick (k+1+1) l r := by
      intro e he
      rw [cuts, hc]
      simp only [List.mem_append, List.mem_cons]
      tauto
    have hpw : (2:ℕ)^(k+1) = 2^k+2^k := by ring
    rcases le_total y (o+h*(m+2^k)) with h8 | h8
    · obtain ⟨m', a1, a2, a3, a4, e, he, a5⟩ := ih m h0 (h6.le.trans h2) (hl.trans e2) h7 hy1 h8
      exact ⟨m', a1, by omega, a3, a4, e, hcu e (Or.inl he), a5⟩
    · have ex : ((m+2^k : ℕ):ℝ) = m+2^k := by push_cast; ring
      have ex2 : (m:ℝ)+2^k+2^k = m+2^(k+1) := by ring
      obtain ⟨m', a1, a2, a3, a4, e, he, a5⟩ := ih (l := c) (r := r) (m+2^k) (h0.trans h5.le) h2 (by rw [ex]; exact h7)
        (by rw [ex, ex2]; exact hr.trans e2) (by rw [ex]; exact h8) (by rw [ex, ex2]; exact hy2)
      exact ⟨m', by omega, by omega, a3, a4, e, hcu e (Or.inr he), a5⟩

end GreedyBlock
