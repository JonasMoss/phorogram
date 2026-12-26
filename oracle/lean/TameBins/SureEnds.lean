module

public import TameBins.SureArm
public import TameBins.SureLight
public import TameBins.CriticalRangeRow
import Mathlib.Tactic

/-!
# A critical end in the coordinate `t`

Near an end with the limit `3/2` the function `ψ(u) = t f(t)`, with `t = exp (ρ u)`, falls, and `u² ψ(u)`
grows (`Bal`). So `f` is slowly varying in the coordinate `t` (`Bal.slow`), and the shells of
`SureArm.lean` are the intervals `[v j, v (j+1)]` with `v j = (m + j) log 2` (`vv`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Sure
open TameBins.Sparse.Ends TameBins.Profile.Tails TameBins.Profile.Tails.CritRange TameBins.Total
open Edge (Slow lam mass Kind)
open Edge.Dense (off)

variable {f : ℝ → ℝ} {D : Set ℝ} {e : End} {a b u w : ℝ} {n m j p q : ℕ}

/-- `ψ` falls slowly near a critical end. -/
structure Bal (f : ℝ → ℝ) (e : End) (a : ℝ) : Prop where
  crit : Crit (e.psi f) (e.psi (rate f)) a
  grow : MonotoneOn (fun u => u ^ (2 : ℝ) * e.psi f u) (Ici a)
  big : 16 ≤ a

theorem exists_bal (hf : Shape f) (h : Leads f (3 / 2) e) : ∀ᶠ a in atTop, Bal f e a := by
  obtain ⟨-, a, -, hn, hs⟩ := id h.1
  filter_upwards [exists_crit hf h.1 h.2, rpow_monotone hn hs h.2
    (EReal.coe_lt_coe_iff.2 (by norm_num : (3 / 2 : ℝ) < 2)), eventually_ge_atTop 16] with b h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The same from a later place. -/
theorem Bal.from (h : Bal f e a) (hb : a ≤ b) : Crit (e.psi f) (e.psi (rate f)) b where
  one_le := by linarith [h.big]
  pos u hu := h.crit.pos u (hb.trans hu)
  anti := h.crit.anti.mono (Ici_subset_Ici.2 hb)
  late := h.crit.late
  cont := h.crit.cont.mono (Ici_subset_Ici.2 hb)
  lower u hu := h.crit.lower u (hb.trans hu)

theorem Bal.ratio (h : Bal f e a) (hw : a ≤ w) (hwu : w ≤ u) :
    e.psi f w ≤ e.psi f u * (u / w) ^ 2 := by
  have hw0 : 0 < w := by linarith [h.big]
  have h1 := h.grow (show w ∈ Ici a from hw) (show u ∈ Ici a from hw.trans hwu) hwu
  simp only [Real.rpow_ofNat] at h1
  rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
  linarith

theorem Bal.exp (h : Bal f e a) (hw : a ≤ w) (hwu : w ≤ u) :
    e.psi f w * Real.exp (w / 8) ≤ e.psi f u * Real.exp (u / 8) := by
  have hw0 : 16 ≤ w := h.big.trans hw
  have h1 := h.ratio hw hwu
  have h2 : (u / w) ^ 2 ≤ Real.exp ((u - w) / 8) := by
    have h3 : u / w ≤ Real.exp ((u - w) / 16) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.2 hwu) (sub_nonneg.2 hw0)]
    calc _ ≤ Real.exp ((u - w) / 16) ^ 2 := pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) h3 2
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h3 := (h.crit.pos u (hw.trans hwu)).le
  calc _ ≤ e.psi f u * (u / w) ^ 2 * Real.exp (w / 8) := by gcongr
    _ ≤ e.psi f u * Real.exp ((u - w) / 8) * Real.exp (w / 8) := by gcongr
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- `f` in the coordinate `t`. -/
theorem vf_exp (f : ℝ → ℝ) (e : End) (u : ℝ) :
    vf f e.z e.σ (Real.exp (e.ρ * u)) = Real.exp (-(e.ρ * u)) * e.psi f u := e.f_pt f u

theorem lam_exp (f : ℝ → ℝ) (e : End) (n : ℕ) (u : ℝ) :
    lam (vf f e.z e.σ) n (Real.exp (e.ρ * u)) = n * e.psi f u := by
  rw [lam, vf_exp, show Real.exp (e.ρ * u) * (n * (Real.exp (-(e.ρ * u)) * e.psi f u)) =
    (Real.exp (e.ρ * u) * Real.exp (-(e.ρ * u))) * (n * e.psi f u) by ring, ← Real.exp_add]
  simp

/-- A tail or a pole. -/
def kd (e : End) : Kind := if e.ρ = 1 then .tail else .pole

/-- The size of the arm. -/
def jd (e : End) (m : ℕ) : ℤ := if e.ρ = 1 then m else -m

/-- The place of the shell `j` in the coordinate `u`. -/
def vv (m j : ℕ) : ℝ := ((m + j : ℕ) : ℝ) * Real.log 2

theorem two_zpow (i : ℤ) : (2 : ℝ) ^ i = Real.exp (i * Real.log 2) := by
  rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_intCast]

theorem place_exp (e : End) (m j : ℕ) : place (jd e m) (kd e) j =
    Real.exp (e.ρ * vv m (if e.ρ = 1 then j else j + 1)) := by
  rcases e.rho with h | h
  · simp only [kd, jd, h, ite_true, place, vv]
    rw [two_zpow]; congr 1; push_cast; ring
  · have h1 : ¬(-1 : ℝ) = 1 := by norm_num
    simp only [kd, jd, h, h1, ite_false, place, vv]
    rw [two_zpow]; congr 1; push_cast; ring

/-- The arm in the coordinate `u`. -/
theorem arm_exp (e : End) (m : ℕ) {x : ℝ} (hx : x ∈ (kd e).arm (jd e m)) (h0 : 0 < x) :
    ∃ u, vv m 0 ≤ u ∧ x = Real.exp (e.ρ * u) := by
  refine ⟨e.ρ * Real.log x, ?_, by rw [← mul_assoc, e.sq_rho, one_mul, Real.exp_log h0]⟩
  rcases e.rho with h | h
  · simp only [kd, jd, h, ite_true, Kind.arm, mem_Ici] at hx
    rw [two_zpow, ← Real.le_log_iff_exp_le h0] at hx
    simp only [vv, h]; push_cast at hx ⊢; linarith
  · have h1 : ¬(-1 : ℝ) = 1 := by norm_num
    simp only [kd, jd, h, h1, ite_false, Kind.arm, mem_Icc] at hx
    have h2 := hx.2
    rw [two_zpow, ← Real.log_le_iff_le_exp h0] at h2
    simp only [vv, h]; push_cast at h2 ⊢; linarith

theorem vv_mono (h : p ≤ q) : vv m p ≤ vv m q := by
  have := Real.log_nonneg one_le_two
  unfold vv
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left h m) this

/-- **`f` is slowly varying in the coordinate `t`.** -/
theorem Bal.slow (h : Bal f e a) (hm : a ≤ vv m 0) :
    Slow (vf f e.z e.σ) ((kd e).arm (jd e m)) := by
  have key {x : ℝ} (hx : x ∈ (kd e).arm (jd e m)) (h0 : 0 < x) := arm_exp e m hx h0
  have e1 (c u : ℝ) : vf f e.z e.σ (Real.exp (e.ρ * u)) * Real.exp (e.ρ * u) ^ (1 + c) =
      e.psi f u * Real.exp (e.ρ * u * c) := by
    rw [vf_exp, ← Real.exp_mul, show Real.exp (-(e.ρ * u)) * e.psi f u * Real.exp (e.ρ * u * (1 + c)) =
      e.psi f u * (Real.exp (-(e.ρ * u)) * Real.exp (e.ρ * u * (1 + c))) by ring, ← Real.exp_add]
    congr 2; ring
  have mul {u w s t : ℝ} (hu : a ≤ u) (hw : a ≤ w) (h1 : u ≤ w) (h2 : s ≤ t) :
      e.psi f w * Real.exp s ≤ e.psi f u * Real.exp t :=
    mul_le_mul (h.crit.antitone hu hw h1) (Real.exp_le_exp.2 h2) (Real.exp_pos _).le
      (h.crit.pos u hu).le
  refine ⟨fun x hx => ?_, ?_, fun x hx h0 => ?_, fun x hx y hy h0 hxy => ?_, fun x hx y hy h0 hxy => ?_⟩
  · unfold kd at hx; split_ifs at hx
    · exact (zpow_pos two_pos _).le.trans hx
    · exact hx.1
  · unfold kd; split_ifs
    exacts [ordConnected_Ici, ordConnected_Icc]
  · obtain ⟨u, h1, rfl⟩ := key hx h0
    rw [vf_exp]
    exact mul_pos (Real.exp_pos _) (h.crit.pos u (hm.trans h1))
  · obtain ⟨u, h1, rfl⟩ := key hx h0
    obtain ⟨w, h2, rfl⟩ := key hy (h0.trans_le hxy)
    rw [show (7 / 8 : ℝ) = 1 + (-(1 / 8)) by norm_num, e1, e1]
    rw [Real.exp_le_exp] at hxy
    rcases e.rho with hr | hr
    · rw [hr] at hxy ⊢
      exact mul (hm.trans h1) (hm.trans h2) (by linarith) (by linarith)
    · rw [hr] at hxy ⊢
      have := h.exp (hm.trans h2) (show w ≤ u by linarith)
      convert this using 3 <;> ring
  · obtain ⟨u, h1, rfl⟩ := key hx h0
    obtain ⟨w, h2, rfl⟩ := key hy (h0.trans_le hxy)
    rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, e1, e1]
    rw [Real.exp_le_exp] at hxy
    rcases e.rho with hr | hr
    · rw [hr] at hxy ⊢
      have := h.exp (hm.trans h1) (show u ≤ w by linarith)
      convert this using 3 <;> ring
    · rw [hr] at hxy ⊢
      exact mul (hm.trans h2) (hm.trans h1) (by linarith) (by linarith)

/-- `λ` of the shells. -/
theorem Bal.lam_place (h : Bal f e a) (hm : a ≤ vv m 0) (n j : ℕ) :
    n * e.psi f (vv m (j + 1)) ≤ lam (vf f e.z e.σ) n (place (jd e m) (kd e) j) ∧
      lam (vf f e.z e.σ) n (place (jd e m) (kd e) j) ≤ n * e.psi f (vv m j) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : e.psi f (vv m (j + 1)) ≤ e.psi f (vv m j) :=
    h.crit.antitone (hm.trans (vv_mono (Nat.zero_le _))) (hm.trans (vv_mono (Nat.zero_le _)))
      (vv_mono (Nat.le_succ j))
  rw [place_exp, lam_exp]
  split_ifs
  · exact ⟨mul_le_mul_of_nonneg_left h1 hn, le_rfl⟩
  · exact ⟨le_rfl, mul_le_mul_of_nonneg_left h1 hn⟩

theorem Bal.lam_anti (h : Bal f e a) (hm : a ≤ vv m 0) (n i j : ℕ) (hij : i ≤ j) :
    lam (vf f e.z e.σ) n (place (jd e m) (kd e) j) ≤
      lam (vf f e.z e.σ) n (place (jd e m) (kd e) i) := by
  rw [place_exp, place_exp, lam_exp, lam_exp]
  refine mul_le_mul_of_nonneg_left (h.crit.antitone (hm.trans (vv_mono (Nat.zero_le _)))
    (hm.trans (vv_mono (Nat.zero_le _))) (vv_mono ?_)) (Nat.cast_nonneg n)
  split_ifs <;> omega

/-- The arm is a part of the domain. -/
theorem Bal.sub (h : Bal f e a) (hm : a ≤ vv m 0) (hD : IsDomain f D) :
    (kd e).arm (jd e m) ⊆ vD D e.z e.σ := by
  have h1 : ∀ x ∈ (kd e).arm (jd e m), 0 < x → x ∈ vD D e.z e.σ := fun x hx h0 =>
    not_not.1 fun h1 => ((h.slow hm).pos x hx h0).ne' (hD.support _ h1)
  have hc : IsClosed (vD D e.z e.σ) := hD.closed.preimage (by fun_prop)
  intro x hx
  rcases (((h.slow hm).nonneg x hx)).eq_or_lt with h0 | h0
  · unfold kd at hx h1
    split_ifs at hx h1
    · exact absurd (h0 ▸ hx : (2 : ℝ) ^ jd e m ≤ 0) (not_le.2 (by positivity))
    · have h2 : (0 : ℝ) < 2 ^ jd e m := by positivity
      have h3 : closure (Ioc 0 ((2 : ℝ) ^ jd e m)) ⊆ vD D e.z e.σ :=
        hc.closure_subset_iff.2 fun y hy => h1 y ⟨hy.1.le, hy.2⟩ hy.1
      rw [closure_Ioc h2.ne] at h3
      exact h3 hx
  · exact h1 x hx h0

end TameBins.Sure
