import ScanCount.Good
import ShortBins.Spread
import Mathlib.Tactic

/-! # The effect of one observation on the centred score

The effect is at most the error of the height at the new observation plus that at the old one. The
sum of the squares over the observations is a multiple of the loss. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace OracleCount.ScanCount
open GeneralPilot SharpRisk Penalised BinNumber
open Penalised.Extreme (PrefixBudget)
open ShortBins (Chain minus)

variable {f g : ℝ → ℝ} {c F K : ℝ} {n k : ℕ} {X : Fin n → ℝ} {l : List (ℝ × ℝ)} {w a b r z : ℝ}

/-- The height of a bin at a point. -/
def one (X : Fin n → ℝ) (z : ℝ) (e : ℝ × ℝ) : ℝ :=
  if e.1 ≤ z ∧ z < e.2 then sampleMass X e.1 e.2/(e.2-e.1) else 0

/-- The height of the histogram at a point. -/
def hgt (X : Fin n → ℝ) (d : Fin (k+1) → ℝ) (z : ℝ) : ℝ :=
  ∑ j : Fin k, one X z (d j.castSucc, d j.succ)

/-- f on [0,1) and 0 elsewhere. -/
def cut1 (f : ℝ → ℝ) (z : ℝ) : ℝ := if 0 ≤ z ∧ z < 1 then f z else 0

/-- Minus the score of a fit, less the part common to all partitions. -/
def zc (f : ℝ → ℝ) (d : (Fin n → ℝ) → Fin (k+1) → ℝ) (X : Fin n → ℝ) : ℝ := minus d X - 2*com f X

theorem mass_update (i : Fin n) (X : Fin n → ℝ) (y a b : ℝ) :
    sampleMass (Function.update X i y) a b = sampleMass X a b +
      ((if a ≤ y ∧ y < b then 1 else 0) - (if a ≤ X i ∧ X i < b then 1 else 0))/(n:ℝ) := by
  have h : ∀ Y : Fin n → ℝ, sampleMass Y a b = ((if a ≤ Y i ∧ Y i < b then (1:ℝ) else 0) +
      ∑ j ∈ Finset.univ.erase i, (if a ≤ Y j ∧ Y j < b then (1:ℝ) else 0))/n := fun Y => by
    exact congrArg (·/(n:ℝ)) (Finset.add_sum_erase Finset.univ
      (fun j => if a ≤ Y j ∧ Y j < b then (1:ℝ) else 0) (Finset.mem_univ i)).symm
  rw [h, h X, Function.update_self]
  have e : ∑ j ∈ Finset.univ.erase i, (if a ≤ Function.update X i y j ∧ Function.update X i y j < b then (1:ℝ) else 0) =
      ∑ j ∈ Finset.univ.erase i, (if a ≤ X j ∧ X j < b then (1:ℝ) else 0) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [e]; ring

theorem com_update (_hn : 0 < n) (f : ℝ → ℝ) (i : Fin n) (X : Fin n → ℝ) (y : ℝ) :
    com f (Function.update X i y) = com f X + (cut1 f y - cut1 f (X i))/n := by
  have h : ∀ Y : Fin n → ℝ, com f Y = ((cut1 f (Y i)) + ∑ j ∈ Finset.univ.erase i, cut1 f (Y j) -
      n*∫ t in (0:ℝ)..1, f t*f t)/n := fun Y => by
    rw [Finset.add_sum_erase Finset.univ (fun j => cut1 f (Y j)) (Finset.mem_univ i)]
    simp [com, lin, Penalised.Extreme.Fast.localTerm, cut1]
  rw [h, h X, Function.update_self]
  have e : ∑ j ∈ Finset.univ.erase i, cut1 f (Function.update X i y j) =
      ∑ j ∈ Finset.univ.erase i, cut1 f (X j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [e]; ring

/-- **The effect of one observation.** -/
theorem center_step (hn : 0 < n) (hw : 0 < w) {σ : ℝ} {d : (Fin n → ℝ) → Fin (k+1) → ℝ}
    (hd : ∀ X, NearBest w σ X (d X)) (i : Fin n) (X : Fin n → ℝ) (y : ℝ) :
    zc f d (Function.update X i y) - zc f d X ≤ σ + 2/n*
      (|hgt (Function.update X i y) (d (Function.update X i y)) y - cut1 f y| +
        |hgt (Function.update X i y) (d (Function.update X i y)) (X i) - cut1 f (X i)|) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set Y := Function.update X i y with hY
  have hC := (hd Y).wide.cuts hw
  have h1 := (hd X).best _ (hd Y).wide
  have h2 := ShortBins.gain_cuts hC X
  have h3 := ShortBins.gain_cuts hC Y
  have h4 : ∑ j : Fin k, ShortBins.gain Y (d Y j.castSucc, d Y j.succ) -
      2/n*(hgt Y (d Y) y - hgt Y (d Y) (X i)) ≤ ∑ j : Fin k, ShortBins.gain X (d Y j.castSucc, d Y j.succ) := by
    unfold hgt
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h0 := sub_pos.mpr (hC.lt j)
    have h5 := mass_update i X y (d Y j.castSucc) (d Y j.succ)
    rw [← hY] at h5
    simp only [ShortBins.gain, one]
    set m := sampleMass Y (d Y j.castSucc) (d Y j.succ)
    set m' := sampleMass X (d Y j.castSucc) (d Y j.succ)
    set p : ℝ := if d Y j.castSucc ≤ y ∧ y < d Y j.succ then 1 else 0 with hp
    set q : ℝ := if d Y j.castSucc ≤ X i ∧ X i < d Y j.succ then 1 else 0 with hq
    have e1 : (if d Y j.castSucc ≤ y ∧ y < d Y j.succ then m/(d Y j.succ - d Y j.castSucc) else 0) =
        p*(m/(d Y j.succ - d Y j.castSucc)) := by rw [hp]; split_ifs <;> simp
    have e2 : (if d Y j.castSucc ≤ X i ∧ X i < d Y j.succ then m/(d Y j.succ - d Y j.castSucc) else 0) =
        q*(m/(d Y j.succ - d Y j.castSucc)) := by rw [hq]; split_ifs <;> simp
    rw [e1, e2]
    have e3 : m^2/(d Y j.succ - d Y j.castSucc) - 2/n*(p*(m/(d Y j.succ - d Y j.castSucc)) -
        q*(m/(d Y j.succ - d Y j.castSucc))) = (m^2 - 2*m*((p-q)/n))/(d Y j.succ - d Y j.castSucc) := by ring
    rw [e3]
    gcongr
    have : m' = m - (p-q)/n := by linarith
    rw [this]; nlinarith [sq_nonneg ((p-q)/n)]
  have h6 := com_update hn f i X y
  rw [← hY] at h6
  have h7 := le_abs_self (hgt Y (d Y) y - cut1 f y)
  have h8 := neg_abs_le (hgt Y (d Y) (X i) - cut1 f (X i))
  have h9 : 2/n*(hgt Y (d Y) y - hgt Y (d Y) (X i)) - 2*((cut1 f y - cut1 f (X i))/n) ≤
      2/n*(|hgt Y (d Y) y - cut1 f y| + |hgt Y (d Y) (X i) - cut1 f (X i)|) := by
    have : 2/n*(hgt Y (d Y) y - hgt Y (d Y) (X i)) - 2*((cut1 f y - cut1 f (X i))/n) =
        2/n*((hgt Y (d Y) y - cut1 f y) - (hgt Y (d Y) (X i) - cut1 f (X i))) := by ring
    rw [this]; gcongr; linarith
  unfold zc minus
  rw [h6]
  linarith

/-! ### The height along a chain -/

theorem one_before (h : Chain w a b l) (hw : 0 < w) (hz : z < a) : ShortBins.total (one X z) l = 0 := by
  induction h with
  | nil a => rfl
  | @cons a r b l h t ih =>
    rw [ShortBins.total_cons, ih (by linarith), one, ite_eq_right (fun h' => absurd h'.1 hz.not_ge)]; simp

theorem one_head (_h : w ≤ r - a) (t : Chain w r b l) (hw : 0 < w) (h1 : a ≤ z) (h2 : z < r) :
    ShortBins.total (one X z) ((a, r) :: l) = sampleMass X a r/(r-a) := by
  rw [ShortBins.total_cons, one_before t hw h2, one, ite_eq_left ⟨h1, h2⟩, add_zero]

theorem one_tail (h2 : r ≤ z) :
    ShortBins.total (one X z) ((a, r) :: l) = ShortBins.total (one X z) l := by
  rw [ShortBins.total_cons, one, ite_eq_right (fun h' => absurd h'.2 h2.not_gt), zero_add]

/-- The loss of one bin. -/
theorem bin_loss (hf : Continuous f) (h : a < b) (X : Fin n → ℝ) :
    ∫ x in a..b, (sampleMass X a b/(b-a) - f x)^2 = ShortBins.bias f (a, b) + ShortBins.noise f X (a, b) := by
  have h0 := (sub_pos.mpr h).ne'
  have e : (fun x => (sampleMass X a b/(b-a) - f x)^2) = fun x => f x^2 - (2*(sampleMass X a b/(b-a))*f x -
      (sampleMass X a b/(b-a))^2) := by funext x; ring
  rw [ShortBins.bias_eq hf h, e, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        intervalIntegrable_const, intervalIntegral.integral_const_mul, ← prim_sub hf,
      intervalIntegral.integral_const, smul_eq_mul]
  simp only [ShortBins.square, ShortBins.noise, massErr]
  field_simp; ring

theorem chain_loss (h : Chain w a b l) (hw : 0 < w) (hf : Continuous f) (X : Fin n → ℝ) :
    IntervalIntegrable (fun x => (ShortBins.total (one X x) l - f x)^2) volume a b ∧
    ∫ x in a..b, (ShortBins.total (one X x) l - f x)^2 =
      ShortBins.total (ShortBins.bias f) l + ShortBins.total (ShortBins.noise f X) l := by
  induction h with
  | nil a => simp
  | @cons a r b l h t ih =>
    obtain ⟨i1, i2⟩ := ih
    have h1 : a < r := by linarith
    have h2 := t.le hw.le
    have c1 : ∀ᵐ x ∂volume, x ∈ uIoc a r → (sampleMass X a r/(r-a) - f x)^2 =
        (ShortBins.total (one X x) ((a, r) :: l) - f x)^2 := by
      filter_upwards [Measure.ae_ne volume r] with x hx hx'
      rw [uIoc_of_le h1.le] at hx'
      rw [one_head h t hw hx'.1.le (lt_of_le_of_ne hx'.2 hx)]
    have c2 : ∀ x ∈ uIoc r b, (ShortBins.total (one X x) l - f x)^2 =
        (ShortBins.total (one X x) ((a, r) :: l) - f x)^2 := fun x hx => by
      rw [uIoc_of_le h2] at hx
      rw [one_tail hx.1.le]
    have j1 : IntervalIntegrable (fun x => (ShortBins.total (one X x) ((a, r) :: l) - f x)^2) volume a r := by
      refine (Continuous.intervalIntegrable (u := fun x => (sampleMass X a r/(r-a) - f x)^2)
        (by fun_prop) a r).congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]; exact c1
    have j2 : IntervalIntegrable (fun x => (ShortBins.total (one X x) ((a, r) :: l) - f x)^2) volume r b :=
      i1.congr c2
    refine ⟨j1.trans j2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals j1 j2, ShortBins.total_cons, ShortBins.total_cons,
      ← intervalIntegral.integral_congr_ae c1, bin_loss hf h1 X,
      ← intervalIntegral.integral_congr_ae (ae_of_all _ c2), i2]
    ring

/-! ### Sums over the observations -/

/-- The sum of ψ over the observations in [a,b). -/
def obs (X : Fin n → ℝ) (ψ : ℝ → ℝ) (a b : ℝ) : ℝ := ∑ i, if a ≤ X i ∧ X i < b then ψ (X i) else 0

theorem obs_add (ψ : ℝ → ℝ) (h1 : a ≤ r) (h2 : r ≤ b) : obs X ψ a b = obs X ψ a r + obs X ψ r b := by
  unfold obs
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_or_ge (X i) r with h | h
  · by_cases h' : a ≤ X i <;> simp [h', h, h.not_ge, h.trans_le h2]
  · simp [h, h.not_gt, h1.trans h]

theorem obs_le (hn : 0 < n) {ψ : ℝ → ℝ} {q : ℝ} (h : ∀ z, a ≤ z → z < b → ψ z ≤ q) :
    obs X ψ a b ≤ n*sampleMass X a b*q := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  unfold obs sampleMass
  rw [mul_div_cancel₀ _ hn', Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h'
  · rw [one_mul]; exact h _ h'.1 h'.2
  · simp

theorem obs_self (ψ : ℝ → ℝ) (a : ℝ) : obs X ψ a a = 0 :=
  Finset.sum_eq_zero fun i _ => ite_eq_right fun h => absurd h.2 h.1.not_gt

/-- The heights of all bins of width at least w are at most H. -/
def Low (X : Fin n → ℝ) (w H : ℝ) : Prop :=
  ∀ a b, 0 ≤ a → w ≤ b - a → b ≤ 1 → sampleMass X a b ≤ H*(b-a)

theorem Reg.obs_piece (h : Reg f g c F K) (hn : 0 < n) {H : ℝ} (hw : 0 < w) (hH : 0 ≤ H) (hX : Low X w H)
    (ha : 0 ≤ a) (h1 : w ≤ b - a) (h2 : b - a ≤ 2*w) (hb : b ≤ 1) (v : ℝ) :
    obs X (fun z => (v - f z)^2) a b ≤ n*H*(2*(∫ x in a..b, (v - f x)^2) + 8*K^2*w^2*(b-a)) := by
  have h0 : 0 < b - a := by linarith
  have hK := h.K_pos
  set I := ∫ x in a..b, (v - f x)^2
  have hq : ∀ z, a ≤ z → z < b → (v - f z)^2 ≤ 2*(I/(b-a)) + 8*K^2*w^2 := fun z z1 z2 => by
    have hc : Continuous fun x => 2*(v - f x)^2 + 8*K^2*w^2 := by have := h.dens.cont; fun_prop
    have h3 := intervalIntegral.integral_mono_on (μ := volume) (show a ≤ b by linarith)
      (intervalIntegrable_const (c := (v - f z)^2)) (hc.intervalIntegrable _ _) fun x hx => by
        have h4 := (h.lip (x := x) (y := z) ⟨ha.trans hx.1, hx.2.trans hb⟩ ⟨ha.trans z1, z2.le.trans hb⟩).trans
          (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩ : |x-z| ≤ 2*w) hK.le)
        have h5 := pow_le_pow_left₀ (abs_nonneg _) h4 2
        rw [sq_abs] at h5
        nlinarith [sq_nonneg ((v - f x) - (f x - f z))]
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add
      (by have := h.dens.cont; apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h3
    refine le_of_mul_le_mul_left ?_ h0
    have e : (b-a)*(2*(I/(b-a)) + 8*K^2*w^2) = 2*I + (b-a)*(8*K^2*w^2) := by field_simp
    rw [e]; exact h3
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _
  refine (obs_le hn hq).trans ?_
  calc (n:ℝ)*sampleMass X a b*(2*(I/(b-a)) + 8*K^2*w^2) ≤ n*(H*(b-a))*(2*(I/(b-a)) + 8*K^2*w^2) := by
        gcongr; exact hX a b ha h1 hb
    _ = _ := by field_simp

theorem Reg.obs_bin (h : Reg f g c F K) (hn : 0 < n) {H : ℝ} (hw : 0 < w) (hH : 0 ≤ H) (hX : Low X w H)
    (ha : 0 ≤ a) (h1 : w ≤ b - a) (hb : b ≤ 1) (v : ℝ) :
    obs X (fun z => (v - f z)^2) a b ≤ n*H*(2*(∫ x in a..b, (v - f x)^2) + 8*K^2*w^2*(b-a)) := by
  rcases le_or_gt (b-a) (2*w) with h2 | h2
  · exact h.obs_piece hn hw hH hX ha h1 h2 hb v
  obtain ⟨l, l1, l2⟩ := pieces (show 0 < 2*w by linarith) (by linarith) h2
  have key : ∀ {w' a b : ℝ} {l : List (ℝ × ℝ)}, Chain w' a b l → 0 < w' → 0 ≤ a → b ≤ 1 →
      (∀ e ∈ l, 2*w/2 ≤ e.2 - e.1 ∧ e.2 - e.1 ≤ 2*w) →
      obs X (fun z => (v - f z)^2) a b ≤ n*H*(2*(∫ x in a..b, (v - f x)^2) + 8*K^2*w^2*(b-a)) := by
    intro w' a b l hl hw'
    induction hl with
    | nil a => intros; simp [obs_self]
    | @cons a r b l h' t ih =>
      intro ha hb hs
      have e1 := t.le hw'.le
      have e2 := hs (a, r) List.mem_cons_self
      simp only at e2
      have hi (p q : ℝ) : IntervalIntegrable (fun x => (v - f x)^2) volume p q := by
        have := h.dens.cont; apply Continuous.intervalIntegrable; fun_prop
      rw [obs_add _ (by linarith) e1, ← intervalIntegral.integral_add_adjacent_intervals (hi a r) (hi r b)]
      have e3 := h.obs_piece hn hw hH hX ha (by linarith) e2.2 (e1.trans hb) v
      have e4 := ih (by linarith) hb fun e he => hs e (List.mem_cons_of_mem _ he)
      have : ∀ A B : ℝ, n*H*(2*(A + B) + 8*K^2*w^2*(b-a)) =
          n*H*(2*A + 8*K^2*w^2*(r-a)) + n*H*(2*B + 8*K^2*w^2*(b-r)) := fun A B => by ring
      rw [this]; linarith
  exact key l1 (by linarith) ha hb l2

/-- **The squared errors of the heights at the observations.** -/
theorem Reg.obs_chain (h : Reg f g c F K) (hn : 0 < n) {H : ℝ} (hw : 0 < w) (hH : 0 ≤ H) (hX : Low X w H)
    (hl : Chain w a b l) : 0 ≤ a → b ≤ 1 →
    obs X (fun z => (ShortBins.total (one X z) l - f z)^2) a b ≤
      n*H*(4*ShortBins.total (ShortBins.bias f) l + 2*ShortBins.total (ShortBins.noise f X) l + 16*K^2*w^2*(b-a)) := by
  induction hl with
  | nil a => intros; simp [obs_self]
  | @cons a r b l h' t ih =>
    intro ha hb
    have e1 := t.le hw.le
    have h1 : a < r := by linarith
    have hr := sub_pos.mpr h1
    have hK := h.K_pos
    have i1 := ih (by linarith) hb
    rw [obs_add _ h1.le e1]
    have c1 : obs X (fun z => (ShortBins.total (one X z) ((a, r) :: l) - f z)^2) r b =
        obs X (fun z => (ShortBins.total (one X z) l - f z)^2) r b := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h2
      · beta_reduce; rw [one_tail h2.1]
      · rfl
    set H1 := sampleMass X a r/(r-a) with hH1
    have c2 : obs X (fun z => (ShortBins.total (one X z) ((a, r) :: l) - f z)^2) a r ≤
        obs X (fun _ => 2*(H1 - avg f (a, r))^2) a r + 2*obs X (fun z => (avg f (a, r) - f z)^2) a r := by
      unfold obs
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h2
      · beta_reduce; rw [one_head h' t hw h2.1 h2.2]
        nlinarith [sq_nonneg ((H1 - avg f (a, r)) - (avg f (a, r) - f (X i)))]
      · simp
    have hm := hX a r ha h' (e1.trans hb)
    have c3 : obs X (fun _ => 2*(H1 - avg f (a, r))^2) a r ≤ n*H*(2*ShortBins.noise f X (a, r)) := by
      refine (obs_le hn fun z _ _ => le_rfl).trans ?_
      have e : ShortBins.noise f X (a, r) = (r-a)*(H1 - avg f (a, r))^2 := by
        simp only [ShortBins.noise, massErr, hH1, avg]; field_simp
      rw [e]
      calc (n:ℝ)*sampleMass X a r*(2*(H1 - avg f (a, r))^2) ≤ n*(H*(r-a))*(2*(H1 - avg f (a, r))^2) := by gcongr
        _ = _ := by ring
    have c4 := h.obs_bin hn hw hH hX ha h' (e1.trans hb) (avg f (a, r))
    have c5 : ∫ x in a..r, (avg f (a, r) - f x)^2 = ShortBins.bias f (a, r) := by
      simp only [ShortBins.bias, SharpRisk.bias, avg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      ring
    rw [c5] at c4
    rw [c1, ShortBins.total_cons, ShortBins.total_cons]
    have : ∀ A A' B B' : ℝ, n*H*(4*(A+A') + 2*(B+B') + 16*K^2*w^2*(b-a)) =
        n*H*(2*B) + 2*(n*H*(2*A + 8*K^2*w^2*(r-a))) + n*H*(4*A' + 2*B' + 16*K^2*w^2*(b-r)) :=
      fun A A' B B' => by ring
    rw [this]; linarith

/-- Heights on a good sample. -/
theorem Reg.good_low (h : Reg f g c F K) (hn : 0 < n) {T : ℝ} (hw : 0 < w) (hT : 0 ≤ T)
    (hX : PrefixBudget (densLaw f) X w T 1) (hwT : F*(T+1) ≤ n*w) : Low X w (F+1) := by
  intro a b ha hab hb
  have hF := h.F_pos
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h0 : 0 < b - a := by linarith
  have h1 := h.one_err (e := (a, b)) hn hw hT hX ha hab hb
  have h2 := (h.slopes _ _ ha (by linarith : a ≤ b) hb).2
  rw [ShortBins.noise, ← mul_div_assoc, div_le_iff₀ h0] at h1
  have h3 : massErr f X a b ^2 ≤ (b-a)^2 := by
    refine le_of_mul_le_mul_left ?_ hn'
    refine h1.trans ?_
    calc F*(T+1)*(b-a) ≤ n*w*(b-a) := by gcongr
      _ ≤ n*(b-a)*(b-a) := by gcongr
      _ = _ := by ring
  have h4 := abs_le_of_sq_le_sq' h3 h0.le
  have h5 : massErr f X a b = sampleMass X a b - (prim f b - prim f a) := rfl
  linarith [h4.2]

end OracleCount.ScanCount
