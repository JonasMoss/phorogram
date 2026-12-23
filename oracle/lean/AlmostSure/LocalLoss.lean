module

public import AlmostSure.LocalDensity
public import AlmostSure.LocalExtend
public import AlmostSure.FullUps
import Mathlib.Tactic

/-! # The loss near a block

A state is extended to a partition B of [0,1]. The loss of B on a small neighbourhood of the block
is at most the cost of the state, plus the cost of the few short bins next to the block. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.AlmostSure
open GeneralPilot SharpRisk SharpCount

variable {f g φ : ℝ → ℝ} {a b c d l r v q ϱ : ℝ} {n : ℕ} {X : Fin n → ℝ} {B P : Bins}

/-- Each occupied bin has an up-crossing. -/
theorem occ_le_ups (hB : FreePartition B) (hP : P ⊆ B) (hX : Reg f X)
    (h : ∀ e ∈ P, a ≤ e.1 ∧ e.2 ≤ b) : (occ (draw n X) P).card ≤ ups X B (Ico a b) := by
  classical
  have h1 (e) (he : e ∈ occ (draw n X) P) :
      ∃ i, X i ∈ Ico e.1 e.2 ∧ gap X B (X i) ∈ Ioc (-1:ℝ) 0 := by
    obtain ⟨h2, h3⟩ := Finset.mem_filter.mp he
    refine bin_exists_up hB (fun i => (hX.mem i).1.le) (reg_injective hX) (hP h2) ?_
    have h4 : (0:ℝ) < cnt (draw n X) e.1 e.2 := by exact_mod_cast h3
    rw [cnt_draw] at h4
    exact pos_of_mul_pos_right h4 n.cast_nonneg
  rcases (occ (draw n X) P).eq_empty_or_nonempty with h0 | ⟨e₀, he₀⟩
  · simp [h0]
  have : Nonempty (Fin n) := ⟨(h1 e₀ he₀).choose⟩
  choose! i hi using h1
  rw [ups, ← ncard_coe_finset]
  refine ncard_le_ncard_of_injOn i (fun e he => ?_) (fun e he d hd hed => ?_) (toFinite _)
  · have h2 := h e (Finset.mem_filter.mp he).1
    have h3 := hi e he
    exact ⟨⟨h2.1.trans h3.1.1, h3.1.2.trans_le h2.2⟩, h3.2⟩
  · by_contra hne
    exact disjoint_left.mp (hB.disjoint (hP (Finset.mem_filter.mp he).1)
      (hP (Finset.mem_filter.mp hd).1) hne) (hi e he).1 (hed ▸ (hi d hd).1)

/-- The integral over [c,d] is a sum over the bins. -/
theorem sum_clamp (hB : FreePartition B) (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1)
    (hφ : ∀ a b, IntervalIntegrable φ volume a b) :
    ∑ e ∈ B, ∫ x in clamp c d e.1..clamp c d e.2, φ x = ∫ x in c..d, φ x := by
  have h1 := (PartOn.free.mpr hB).sum_integral zero_le_one (ind_int hφ c d 0 1)
  rw [ind_ftc hφ hcd, clamp_low hc, clamp_high hcd hd] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun e _ => (ind_ftc hφ hcd _ _).symm

theorem clamp_mono (c d : ℝ) (h : l ≤ r) : clamp c d l ≤ clamp c d r :=
  max_le_max le_rfl (min_le_min h le_rfl)

/-- Bins inside [c,d]. -/
theorem sum_inside (hB : FreePartition B) (hP : P ⊆ B) (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1)
    (hφ : ∀ a b, IntervalIntegrable φ volume a b) (h0 : ∀ x, 0 ≤ φ x)
    (h : ∀ e ∈ P, c ≤ e.1 ∧ e.2 ≤ d) : ∑ e ∈ P, ∫ x in e.1..e.2, φ x ≤ ∫ x in c..d, φ x := by
  rw [← sum_clamp hB hc hcd hd hφ]
  refine (Finset.sum_le_sum fun e he => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hP
    fun e he _ => intervalIntegral.integral_nonneg_of_forall
      (clamp_mono c d (hB.proper e he).2.1.le) h0)
  have h1 := h e he
  have h2 := (hB.proper e (hP he)).2.1.le
  rw [clamp_mid h1.1 (h2.trans h1.2), clamp_mid (h1.1.trans h2) h1.2]

/-- The loss on [c,d] is at most the cost of the bins that meet it. -/
theorem loss_meet (hf : Continuous f) (hn : 0 < n) (hB : FreePartition B) (hc : 0 ≤ c)
    (hcd : c ≤ d) (hd : d ≤ 1) : n * ∫ x in c..d, (histogram X B x - f x)^2 ≤
      ∑ e ∈ B with c < e.2 ∧ e.1 < d, binCost f n (draw n X) e := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  let φ := (Ioc (0:ℝ) 1).indicator fun x => (histogram X B x - f x)^2
  have hφ (a b : ℝ) : IntervalIntegrable φ volume a b := by
    have h1 := hist_err_int hf X hB le_rfl zero_le_one le_rfl
    exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h1).integrable_indicator
      measurableSet_Ioc).intervalIntegrable
  have h0 (x : ℝ) : 0 ≤ φ x := indicator_nonneg (fun _ _ => sq_nonneg _) x
  have e1 : ∫ x in c..d, (histogram X B x - f x)^2 = ∫ x in c..d, φ x := by
    rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hcd]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    simp only [φ]
    rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨hc.trans_lt hx.1, hx.2.trans hd⟩)]
  have e2 (e) (he : e ∈ B) : binCost f n (draw n X) e = n * ∫ x in e.1..e.2, φ x := by
    have h1 := hB.proper e he
    rw [binCost]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume e.2] with x hx hx'
    rw [uIoc_of_le h1.2.1.le] at hx'
    simp only [φ]
    rw [indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨h1.1.trans_lt hx'.1, hx'.2.trans h1.2.2⟩),
      hB.histogram_eq X he ⟨hx'.1.le, hx'.2.lt_of_ne hx⟩, cnt_draw, mul_div_mul_left _ _ hn',
      sampleHeight]
    ring
  rw [e1, ← sum_clamp hB hc hcd hd hφ, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun e he => ?_
  have h1 := hB.proper e he
  split_ifs with h
  · rw [e2 e he]
    refine mul_le_mul_of_nonneg_left ?_ n.cast_nonneg
    refine intervalIntegral.integral_mono_interval ?_ (clamp_mono c d h1.2.1.le) ?_
      (ae_of_all _ h0) (hφ _ _)
    · exact (le_min le_rfl h.2.le).trans (le_max_right _ _)
    · exact max_le h.1.le (min_le_left _ _)
  · rcases not_and_or.mp h with h | h <;> push Not at h
    · rw [clamp_low h, clamp_low (h1.2.1.le.trans h)]; simp
    · rw [clamp_high hcd h, clamp_high hcd (h.trans h1.2.1.le)]; simp

/-- Short bins inside [c,d]. -/
theorem short_cost (hD : Dens f g) (hn : 0 < n) (hv : 0 < v) (hR : RegAt f n v q (draw n X))
    (hq : 0 ≤ q) (hB : FreePartition B) (hP : P ⊆ B) (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1)
    (h : ∀ e ∈ P, c ≤ e.1 ∧ e.2 ≤ d) (h1 : ∀ e ∈ P, v ≤ e.2-e.1 ∧ e.2-e.1 ≤ 3*v) :
    ∑ e ∈ P, binCost f n (draw n X) e ≤ q*((d-c)/v) + 9*n*v^2*∫ x in c..d, g x^2 := by
  have hcard : (P.card:ℝ) ≤ (d-c)/v := by
    have h2 := sum_inside (φ := fun _ => 1) hB hP hc hcd hd (fun _ _ => intervalIntegrable_const)
      (fun _ => zero_le_one) h
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
    have h3 := Finset.card_nsmul_le_sum P (fun e => e.2-e.1) v fun e he => (h1 e he).1
    rw [nsmul_eq_mul] at h3
    rw [le_div_iff₀ hv]
    exact h3.trans h2
  have h2 : ∀ e ∈ P, binCost f n (draw n X) e ≤ q + 9*n*v^2*∫ x in e.1..e.2, g x^2 := by
    intro e he
    have hp := hB.proper e (hP he)
    have h3 := binCost_le hD.cont hn hv hR hp.1 hp.2.2 (h1 e he).1
    have h4 := freeCost_le hD n hp.2.1.le
    have h5 : 0 ≤ ∫ x in e.1..e.2, g x^2 :=
      intervalIntegral.integral_nonneg_of_forall hp.2.1.le fun x => sq_nonneg (g x)
    have h6 := pow_le_pow_left₀ (sub_nonneg.mpr hp.2.1.le) (h1 e he).2 2
    have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6 h5) (n.cast_nonneg (α := ℝ))
    change binCost f n (draw n X) (e.1, e.2) ≤ _
    linarith
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, mul_comm q]
  exact add_le_add (mul_le_mul_of_nonneg_right hcard hq) (mul_le_mul_of_nonneg_left
    (sum_inside hB hP hc hcd hd hD.sq (fun x => sq_nonneg _) h) (by positivity))

/-- **The loss near the block.** -/
theorem state_loss {L R : Prop} {s : Cells} (hD : Dens f g) (hn : 0 < n) (hv : 0 < v)
    (hR : RegAt f n v q (draw n X)) (hq : 0 ≤ q) (hs : IsState (draw n X) a b L R s)
    (hϱ : 0 ≤ ϱ) (ha : ϱ+3*v ≤ a) (hb : b+ϱ+3*v ≤ 1) : ∃ B, FreePartition B ∧ s.bins ⊆ B ∧
      n * ∫ x in a-ϱ..b+ϱ, (histogram X B x - f x)^2 ≤ stateCost f n (draw n X) a b s +
        q*(2*(ϱ/v)+14) + 9*n*v^2*((∫ x in a-ϱ-3*v..a+3*v, g x^2) +
          ∫ x in b-3*v..b+ϱ+3*v, g x^2) := by
  classical
  obtain ⟨B, hB, hsB, h1⟩ := hs.extend hv (by linarith) (by linarith)
  refine ⟨B, hB, hsB, ?_⟩
  have m1 := hs.le_left
  have m2 := hs.le_mid
  have m3 := hs.le_right
  refine (loss_meet hD.cont hn hB (by linarith) (by linarith) (by linarith)).trans ?_
  set M := B.filter fun e => a-ϱ < e.2 ∧ e.1 < b+ϱ with hM
  let S1 := M.filter fun e => (v ≤ e.2-e.1 ∧ e.2-e.1 ≤ 3*v) ∧ e.1 ≤ a
  let S2 := M.filter fun e => (v ≤ e.2-e.1 ∧ e.2-e.1 ≤ 3*v) ∧ b ≤ e.2
  let k1 := freeCost f n a s.left
  let k2 := freeCost f n s.right b
  let β := binCost f n (draw n X)
  have hk1 : 0 ≤ k1 := freeCost_nonneg f n m1
  have hk2 : 0 ≤ k2 := freeCost_nonneg f n m3
  have hβ (e) (he : e ∈ B) : 0 ≤ β e := binCost_nonneg f n _ (hB.proper e he).2.1.le
  have hS1 : S1 ⊆ B := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hS2 : S2 ⊆ B := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hsum : ∑ e ∈ M, β e ≤ ∑ e ∈ M, ((if e ∈ s.bins then β e else 0) +
      (if e = (a+v, s.left) then k1+q else 0) + (if e = (s.right, b-v) then k2+q else 0) +
      (if (v ≤ e.2-e.1 ∧ e.2-e.1 ≤ 3*v) ∧ e.1 ≤ a then β e else 0) +
      (if (v ≤ e.2-e.1 ∧ e.2-e.1 ≤ 3*v) ∧ b ≤ e.2 then β e else 0)) := by
    refine Finset.sum_le_sum fun e he => ?_
    have heB := (Finset.mem_filter.mp he).1
    have h0 := hβ e heB
    have hp := hB.proper e heB
    have t1 : 0 ≤ if e ∈ s.bins then β e else 0 := by split_ifs <;> linarith
    have t2 : 0 ≤ if e = (a+v, s.left) then k1+q else 0 := by split_ifs <;> linarith
    have t3 : 0 ≤ if e = (s.right, b-v) then k2+q else 0 := by split_ifs <;> linarith
    have t4 : 0 ≤ if (v ≤ e.2-e.1 ∧ e.2-e.1 ≤ 3*v) ∧ e.1 ≤ a then β e else 0 := by
      split_ifs <;> linarith
    have t5 : 0 ≤ if (v ≤ e.2-e.1 ∧ e.2-e.1 ≤ 3*v) ∧ b ≤ e.2 then β e else 0 := by
      split_ifs <;> linarith
    rcases h1 e heB with h | ⟨h2, h | h | ⟨h3, h | h⟩⟩
    · rw [ite_eq_left h] at t1 ⊢; linarith
    · have h4 : β e ≤ k1 + q := by
        subst h
        refine (binCost_le hD.cont hn hv hR hp.1 hp.2.2 h2).trans ?_
        have := freeCost_mono hD.cont n (a := a) (b := s.left) (by linarith) hp.2.1.le le_rfl
        simp only [k1]
        linarith
      rw [ite_eq_left h] at t2 ⊢; linarith
    · have h4 : β e ≤ k2 + q := by
        subst h
        refine (binCost_le hD.cont hn hv hR hp.1 hp.2.2 h2).trans ?_
        have := freeCost_mono hD.cont n (a := s.right) (b := b) le_rfl hp.2.1.le (by linarith)
        simp only [k2]
        linarith
      rw [ite_eq_left h] at t3 ⊢; linarith
    · have c : (v ≤ e.2-e.1 ∧ e.2-e.1 ≤ 3*v) ∧ e.1 ≤ a := ⟨⟨h2, h3⟩, h⟩
      rw [ite_eq_left c] at t4 ⊢; linarith
    · have c : (v ≤ e.2-e.1 ∧ e.2-e.1 ≤ 3*v) ∧ b ≤ e.2 := ⟨⟨h2, h3⟩, h⟩
      rw [ite_eq_left c] at t5 ⊢; linarith
  refine hsum.trans ?_
  simp only [Finset.sum_add_distrib]
  have u1 : ∑ e ∈ M, (if e ∈ s.bins then β e else 0) ≤ ∑ e ∈ s.bins, β e := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => (Finset.mem_filter.mp he).2)
      fun e he _ => hβ e (hsB he)
  have u2 : ∑ e ∈ M, (if e = (a+v, s.left) then k1+q else 0) ≤ k1+q := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> linarith
  have u3 : ∑ e ∈ M, (if e = (s.right, b-v) then k2+q else 0) ≤ k2+q := by
    rw [Finset.sum_ite_eq']
    split_ifs <;> linarith
  have u4 := short_cost hD hn hv hR hq hB hS1 (c := a-ϱ-3*v) (d := a+3*v) (by linarith)
    (by linarith) (by linarith) (fun e he => by
      obtain ⟨he, h2⟩ := Finset.mem_filter.mp he
      have h3 := (Finset.mem_filter.mp he).2
      exact ⟨by linarith [h2.1.2], by linarith [h2.1.2]⟩) fun e he => (Finset.mem_filter.mp he).2.1
  have u5 := short_cost hD hn hv hR hq hB hS2 (c := b-3*v) (d := b+ϱ+3*v) (by linarith)
    (by linarith) (by linarith) (fun e he => by
      obtain ⟨he, h2⟩ := Finset.mem_filter.mp he
      have h3 := (Finset.mem_filter.mp he).2
      exact ⟨by linarith [h2.1.2], by linarith [h2.1.2]⟩) fun e he => (Finset.mem_filter.mp he).2.1
  rw [Finset.sum_filter] at u4 u5
  have e1 : (a+3*v-(a-ϱ-3*v))/v = ϱ/v+6 := by field_simp; ring
  have e2 : (b+ϱ+3*v-(b-3*v))/v = ϱ/v+6 := by field_simp; ring
  rw [e1] at u4
  rw [e2] at u5
  simp only [stateCost]
  linarith

end OracleCount.AlmostSure
