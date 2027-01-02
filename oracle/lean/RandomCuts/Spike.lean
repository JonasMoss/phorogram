import RandomCuts.Main
import PseudoRegular.MergeOverlap

/-! # A forced knot at a high point of the path

Let a path rise by a large amount just before m and fall again just after it, and let it grow at most
linearly away from m. Then every partition of [0,2m] with a knot at m can be improved by at least one. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace OracleCount.RandomCuts
open AlmostSure BrownianC
variable {w : ℝ → ℝ} {a b c m p r s u C A D D₁ D₂ N : ℝ} {B : Bins}

/-- The cost of a set of bins. -/
abbrev total' (w : ℝ → ℝ) (B : Bins) : ℝ := ∑ e ∈ B, pinCost w e

/-- By Cauchy-Schwarz the noise of a partition is at least that of one bin. -/
theorem noise_sum (hB : PartOn a b B) (h : a < b) :
    (w b - w a)^2/(b-a) ≤ ∑ e ∈ B, (w e.2 - w e.1)^2/(e.2-e.1) := by
  have hp := sub_pos.mpr h
  set s := (w b - w a)/(b-a) with hs
  have e1 := PseudoRegular.bin_telescope hB h.le w
  have e2 := PseudoRegular.bin_telescope hB h.le id
  have h1 : ∑ e ∈ B, (2*s*(w e.2 - w e.1) - s^2*(id e.2 - id e.1)) ≤ ∑ e ∈ B, (w e.2 - w e.1)^2/(e.2-e.1) := by
    refine Finset.sum_le_sum fun e he => ?_
    have := sub_pos.mpr (hB.proper e he).2.1
    rw [le_div_iff₀ this]
    simp only [id]
    nlinarith [sq_nonneg (w e.2 - w e.1 - s*(e.2-e.1))]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e1, e2] at h1
  refine le_trans (le_of_eq ?_) h1
  simp only [hs, id]; field_simp; ring

/-- A partition costs at least its noise and the bias of any one of its bins. -/
theorem part_low (hB : PartOn a b B) (h : a < b) {e : ℝ × ℝ} (he : e ∈ B) (hu : 0 ≤ u) (hue : u ≤ e.2-e.1) :
    u^3/12 + (w b - w a)^2/(b-a) ≤ total' w B := by
  have h1 : (e.2-e.1)^3/12 ≤ ∑ e ∈ B, (e.2-e.1)^3/12 :=
    Finset.single_le_sum (f := fun e : ℝ × ℝ => (e.2-e.1)^3/12) (fun d hd => by
      have := sub_pos.mpr (hB.proper d hd).2.1; positivity) he
  have h2 : u^3 ≤ (e.2-e.1)^3 := by gcongr
  unfold total' pinCost
  rw [Finset.sum_add_distrib]
  linarith [noise_sum (w := w) hB h]

/-- The arithmetic of the improvement, at distance u from the high point. -/
theorem trade (hC : 1 ≤ C) (hA : 120*C^2 ≤ A) (hu : 0 ≤ u) (hD : |D| ≤ C*(1+u)) (hN : (A+D)^2/(1+u) ≤ N) :
    (u ≤ 1 → 20*C^2 ≤ N) ∧ (1 ≤ u → u ≤ 36*C → D^2/u + 20*C^2 ≤ N) ∧
    (36*C ≤ u → |D₁| ≤ 2*C*u → |D₂| ≤ 4*C*u →
      2*((u/2)^3/12) + D₁^2/(u/2) + D₂^2/(u/2) + 20*C^2 ≤ u^3/12) := by
  have hD' := abs_le.mp hD
  have hC2 : C ≤ C^2 := by nlinarith
  have h1u : 0 < 1+u := by linarith
  have sq {x y : ℝ} (h : |x| ≤ y) : x^2 ≤ y^2 := sq_le_sq' (by linarith [(abs_le.mp h).1]) (abs_le.mp h).2
  have low {q : ℝ} (hq : 0 ≤ q) (h : q ≤ A+D) : q^2 ≤ N*(1+u) :=
    (pow_le_pow_left₀ hq h 2).trans ((div_le_iff₀ h1u).mp hN)
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h1 h2 => ?_⟩
  · have h3 := low (q := 100*C) (by linarith) (by nlinarith)
    nlinarith
  · have h3 : 1+u ≤ 37*C := by linarith
    have h4 := low (q := 80*C^2) (by positivity) (by nlinarith)
    have h5 : D^2/u ≤ 144*C^3 := by
      rw [div_le_iff₀ (by linarith)]
      have : (C*(1+u))^2 ≤ (2*C*u)^2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      have h6 : 4*C^2*u*u ≤ 4*C^2*(36*C)*u := by gcongr
      nlinarith [sq hD]
    have h0 : 0 ≤ N := le_trans (by positivity) hN
    have h7 : N*(1+u) ≤ N*(37*C) := by gcongr
    have h8 : (144*C^3+20*C^2)*(37*C) ≤ N*(37*C) := by nlinarith [pow_pos (by linarith : 0 < C) 3, pow_pos (by linarith : 0 < C) 4]
    linarith [le_of_mul_le_mul_right h8 (by linarith)]
  · have hu0 : 0 < u := by linarith
    have h3 : D₁^2/(u/2) + D₂^2/(u/2) ≤ 40*C^2*u := by
      rw [← add_div, div_le_iff₀ (by linarith)]
      nlinarith [sq h1, sq h2]
    have h4 : (36*C)^2*u ≤ u^2*u := by gcongr
    have h5 : C^2*1 ≤ C^2*u := by gcongr; linarith
    nlinarith

theorem pin_pair (a b : ℝ) : pinCost w (a, b) = (b-a)^3/12 + (w b - w a)^2/(b-a) := rfl

/-- The part to the left of the high point. -/
theorem left_fix (hC : 1 ≤ C) (hp : 0 ≤ p) (hB : PartOn 0 (p+1) B)
    (hg : ∀ s ∈ Icc 0 p, |w p - w s| ≤ C*(1+(p-s))) (hA : 120*C^2 ≤ w (p+1) - w p) :
    ∃ a ∈ Icc 0 p, p - a ≤ 1 ∧ ∃ B', PartOn 0 a B' ∧ total' w B' + 20*C^2 ≤ total' w B := by
  obtain ⟨e, he, he1, he2⟩ := hB.covers p ⟨hp, by linarith⟩
  obtain ⟨hp1, hp2, hp3⟩ := hB.proper e he
  have hL := hB.left_of he
  have hR := (PartOn.single hp2).union (hB.right_of he) hp2.le hp3
  have hsum := hB.sum_three he (pinCost w)
  have hdis := (PartOn.single hp2).disjoint (hB.right_of he)
  have hlow := part_low (w := w) (u := p-e.1) hR (by linarith) (e := e) (Finset.mem_union_left _ (by simp))
    (by linarith) (by linarith)
  rw [total', Finset.sum_union hdis, Finset.sum_singleton] at hlow
  set u := p - e.1
  have hu : 0 ≤ u := by simp only [u]; linarith
  have hD := hg e.1 ⟨hp1, he1⟩
  have e1 : w (p+1) - w e.1 = (w (p+1) - w p) + (w p - w e.1) := by ring
  have e2 : p+1-e.1 = 1+u := by simp only [u]; ring
  rw [e1, e2] at hlow
  have hq : (w p + 0 - w p) = 0 := by ring
  obtain ⟨t1, t2, t3⟩ := trade (D₁ := w p - w (e.1+u/2)) (D₂ := w (e.1+u/2) - w e.1) hC hA hu hD le_rfl
  have u3 : 0 ≤ u^3 := by positivity
  rcases le_total u 1 with h1 | h1
  · exact ⟨e.1, ⟨hp1, he1⟩, h1, _, hL, by have := t1 h1; unfold total'; linarith⟩
  have hep : e.1 < p := by simp only [u] at h1; linarith
  refine ⟨p, ⟨hp, le_rfl⟩, by linarith, ?_⟩
  rcases le_total u (36*C) with h2 | h2
  · refine ⟨_, hL.union (PartOn.single hep) hp1 he1, ?_⟩
    rw [total', Finset.sum_union (hL.disjoint (PartOn.single hep)), Finset.sum_singleton, pin_pair]
    have := t2 h1 h2
    unfold total'
    change _ + (u^3/12 + (w p - w e.1)^2/u) + _ ≤ _
    linarith
  · have hm1 : e.1 < e.1+u/2 := by linarith
    have hm2 : e.1+u/2 < p := by simp only [u] at *; linarith
    have hS := (PartOn.single hm1).union (PartOn.single hm2) hm1.le hm2.le
    refine ⟨_, hL.union hS hp1 he1, ?_⟩
    rw [total', Finset.sum_union (hL.disjoint hS), Finset.sum_union ((PartOn.single hm1).disjoint (PartOn.single hm2)),
      Finset.sum_singleton, Finset.sum_singleton, pin_pair, pin_pair]
    have hG := hg (e.1+u/2) ⟨by linarith, hm2.le⟩
    have g1 : p - (e.1+u/2) = u/2 := by simp only [u]; ring
    have g2 : e.1+u/2-e.1 = u/2 := by ring
    rw [g1] at hG ⊢
    rw [g2]
    have a1 := abs_le.mp hG
    have a2 := abs_le.mp hD
    have := t3 h2 (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    have n0 : 0 ≤ (w (p+1) - w p + (w p - w e.1))^2/(1+u) := by positivity
    unfold total'
    linarith

/-- The part to the right of the high point. -/
theorem right_fix (hC : 1 ≤ C) (hp : p < r) (hB : PartOn (p-1) r B)
    (hg : ∀ s ∈ Icc p r, |w p - w s| ≤ C*(1+(s-p))) (hA : 120*C^2 ≤ w (p-1) - w p) :
    ∃ a ∈ Icc p r, a - p ≤ 1 ∧ ∃ B', PartOn a r B' ∧ total' w B' + 20*C^2 ≤ total' w B := by
  obtain ⟨e, he, he1, he2⟩ := hB.covers p ⟨by linarith, hp⟩
  obtain ⟨hp1, hp2, hp3⟩ := hB.proper e he
  have hL := hB.right_of he
  have hR := (hB.left_of he).union (PartOn.single hp2) hp1 hp2.le
  have hsum := hB.sum_three he (pinCost w)
  have hdis := (hB.left_of he).disjoint (PartOn.single hp2)
  have hlow := part_low (w := w) (u := e.2-p) hR (by linarith) (e := e) (Finset.mem_union_right _ (by simp))
    (by linarith) (by linarith)
  rw [total', Finset.sum_union hdis, Finset.sum_singleton] at hlow
  set u := e.2 - p
  have hu : 0 < u := by simp only [u]; linarith
  have hD := hg e.2 ⟨he2.le, hp3⟩
  have e1 : (w e.2 - w (p-1))^2 = ((w (p-1) - w p) + (w p - w e.2))^2 := by ring
  have e2 : e.2-(p-1) = 1+u := by simp only [u]; ring
  rw [e1, e2] at hlow
  obtain ⟨t1, t2, t3⟩ := trade (D₁ := w p - w (p+u/2)) (D₂ := w (p+u/2) - w e.2) hC hA hu.le hD le_rfl
  have u3 : 0 ≤ u^3 := by positivity
  rcases le_total u 1 with h1 | h1
  · exact ⟨e.2, ⟨he2.le, hp3⟩, h1, _, hL, by have := t1 h1; unfold total'; linarith⟩
  refine ⟨p, ⟨le_rfl, hp.le⟩, by linarith, ?_⟩
  rcases le_total u (36*C) with h2 | h2
  · refine ⟨_, (PartOn.single he2).union hL he2.le hp3, ?_⟩
    rw [total', Finset.sum_union ((PartOn.single he2).disjoint hL), Finset.sum_singleton, pin_pair]
    have := t2 h1 h2
    unfold total'
    change (u^3/12 + (w e.2 - w p)^2/u) + _ + _ ≤ _
    rw [show (w e.2 - w p)^2 = (w p - w e.2)^2 by ring]
    linarith
  · have hm1 : p < p+u/2 := by linarith
    have hm2 : p+u/2 < e.2 := by simp only [u] at *; linarith
    have hS := (PartOn.single hm1).union (PartOn.single hm2) hm1.le hm2.le
    refine ⟨_, hS.union hL (hm1.le.trans hm2.le) hp3, ?_⟩
    rw [total', Finset.sum_union (hS.disjoint hL), Finset.sum_union ((PartOn.single hm1).disjoint (PartOn.single hm2)),
      Finset.sum_singleton, Finset.sum_singleton, pin_pair, pin_pair]
    have hG := hg (p+u/2) ⟨by linarith, by linarith⟩
    have g1 : e.2 - (p+u/2) = u/2 := by simp only [u]; ring
    have g2 : p+u/2-p = u/2 := by ring
    rw [g2] at hG ⊢
    rw [g1]
    have a1 := abs_le.mp hG
    have a2 := abs_le.mp hD
    have := t3 h2 (abs_le.mpr ⟨by nlinarith, by nlinarith⟩) (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
    have n0 : 0 ≤ (w (p-1) - w p + (w p - w e.2))^2/(1+u) := by positivity
    rw [show (w (p+u/2) - w p)^2 = (w p - w (p+u/2))^2 by ring,
      show (w e.2 - w (p+u/2))^2 = (w (p+u/2) - w e.2)^2 by ring]
    unfold total'
    linarith

/-- **A knot at a high point costs at least one.** -/
theorem spike_gain (hC : 1 ≤ C) (hm : 1 < m) {P Q : Bins} (hP : PartOn 0 m P) (hQ : PartOn m (2*m) Q)
    (g1 : ∀ s ∈ Icc 0 (m-1), |w (m-1) - w s| ≤ C*(1+(m-1-s)))
    (g2 : ∀ s ∈ Icc (m+1) (2*m), |w (m+1) - w s| ≤ C*(1+(s-(m+1)))) (g3 : |w (m+1) - w (m-1)| ≤ C)
    (hA : 120*C^2 + C ≤ w m - w (m-1)) : pinOpt (2*m) w + 1 ≤ total' w P + total' w Q := by
  have g3' := abs_le.mp g3
  obtain ⟨a, ha, ha1, P', hP', eP⟩ := left_fix (p := m-1) hC (by linarith) (by rwa [sub_add_cancel]) g1
    (by rw [sub_add_cancel]; linarith)
  obtain ⟨b, hb, hb1, Q', hQ', eQ⟩ := right_fix (p := m+1) hC (by linarith) (by rwa [add_sub_cancel_right]) g2
    (by rw [add_sub_cancel_right]; linarith)
  have hab : a < b := by linarith [ha.2, hb.1]
  have hU := (hP'.union (PartOn.single hab) ha.1 hab.le).union hQ' (ha.1.trans hab.le) hb.2
  have h := pinOpt_le w hU
  rw [Finset.sum_union ((hP'.union (PartOn.single hab) ha.1 hab.le).disjoint hQ'),
    Finset.sum_union (hP'.disjoint (PartOn.single hab)), Finset.sum_singleton, pin_pair] at h
  have i1 := abs_le.mp (g1 a ha)
  have i2 := abs_le.mp (g2 b hb)
  have d1 : 2 ≤ b-a := by linarith [ha.2, hb.1]
  have d2 : b-a ≤ 4 := by linarith
  have w1 : |w b - w a| ≤ 5*C := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have w2 : (w b - w a)^2 ≤ (5*C)^2 := sq_le_sq' (by linarith [(abs_le.mp w1).1]) (abs_le.mp w1).2
  have c1 : (b-a)^3 ≤ 4^3 := by gcongr
  have c2 : (w b - w a)^2/(b-a) ≤ 25*C^2/2 := by
    rw [div_le_div_iff₀ (by linarith) two_pos]; nlinarith
  have hC2 : 1 ≤ C^2 := one_le_pow₀ hC
  unfold total' at *
  linarith

end OracleCount.RandomCuts
