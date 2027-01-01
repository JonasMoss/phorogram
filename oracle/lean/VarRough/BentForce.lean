module

public import VarRough.BentHalf
import Mathlib.Tactic

/-! # The forced knot where the function is only nearly linear

`forced_knot_near`: φ is within 1/8 of a line with slope a on [-R,R], 2 ≤ |a| ≤ Λ-1/4, and the path
has the shape of `CountClt.forced_knot`. Then every cheapest chain from [-R,-2] to [2,R] has the
knot (0,0). φ need not be monotone at any scale. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.VarRough
open SharpRisk OracleCount.CountClt

variable {φ L U : ℝ → ℝ} {Λ ρ γ R C₁ M a c d x : ℝ} {i j k m u r : ℕ} {t y : ℕ → ℝ} {p q : ℝ × ℝ}

/-- A cheapest chain that is long enough, with its first knots beyond ±(1+ρ), of numbers e and
b+1. -/
structure BSetup (φ L U : ℝ → ℝ) (Λ ρ γ R : ℝ) (k : ℕ) (t y : ℕ → ℝ) (e b : ℕ) : Prop where
  steep : Bent Λ φ
  small : Small Λ ρ γ
  shape : Shape L U (61*Λ^2) (5*Λ^2) R ρ γ
  chain : IsChain L U k t y
  least : Cheapest L U φ k t y
  two : 2 ≤ R
  low : ∀ i ≤ k, |t i| ≤ R
  eb : e ≤ b
  bk : b < k
  eknot : t e ≤ -(1+ρ)
  enext : ∀ i, e < i → i ≤ k → -(1+ρ) < t i
  bprev : ∀ i ≤ b, t i < 1+ρ
  bknot : 1+ρ ≤ t (b+1)

variable {e b : ℕ}

theorem BSetup.good (h : BSetup φ L U Λ ρ γ R k t y e b) (hi : i ≤ k) :
    Good (61*Λ^2) (5*Λ^2) ρ γ (t i) (y i) := h.shape.good (h.low i hi) (h.chain.mem i hi)

theorem BSetup.right (h : BSetup φ L U Λ ρ γ R k t y e b) (hm : u + m = b+1) :
    BHalf φ Λ ρ γ m (fun l => t (u+l)) (fun l => y (u+l)) where
  steep := h.steep
  small := h.small
  mono i hi := h.chain.mono (u+i) (by have := h.bk; omega)
  good i hi := h.good (by have := h.bk; omega)
  inner i hi := h.bprev _ (by omega)
  last := by simpa only [hm] using h.bknot

theorem BSetup.left (h : BSetup φ L U Λ ρ γ R k t y e b) (hm : e + m = u) (hu : u ≤ k) :
    BHalf (fun x => -φ (-x)) Λ ρ γ m (fun l => -t (u-l)) (fun l => y (u-l)) where
  steep := h.steep.reflect
  small := h.small
  mono i hi := by
    have := h.chain.mono (u-(i+1)) (by omega)
    rw [show u-(i+1)+1 = u-i by omega] at this
    exact neg_lt_neg this
  good i hi := (h.good (by omega)).symm
  inner i hi := by have := h.enext (u-i) (by omega) (by omega); linarith
  last := by have := h.eknot; rw [show u-m = e by omega]; linarith

/-- **The comparator**: a chain from one end to the other through (0,0). -/
theorem BSetup.comp (h : BSetup φ L U Λ ρ γ R k t y e b) :
    nz t y e (b+1) + bs φ t e (b+1) ≤ -t e/16 + cutBias (fun x => -φ (-x)) ρ (-t e) +
      t (b+1)/16 + cutBias φ ρ (t (b+1)) + 14*Λ^2*γ := by
  have hr := h.small.rho
  have hg := h.small.gam
  have hek := h.eknot
  have hbk := h.bknot
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := h.small.facts
  have gw (x : ℝ) (hx : |x| = 1+ρ) : Good (61*Λ^2) (5*Λ^2) ρ γ x (L x) :=
    h.shape.good (by have := h.two; linarith) (Or.inl rfl)
  have hR : Reach φ L U (0,0) (t (b+1), y (b+1))
      (if γ ≤ t (b+1)-(1+ρ) then step φ (0,0) (1+ρ, L (1+ρ)) +
        step φ (1+ρ, L (1+ρ)) (t (b+1), y (b+1)) else step φ (0,0) (t (b+1), y (b+1))) := by
    split_ifs with hc
    · exact (Reach.one (show (0:ℝ) < 1+ρ by linarith) (Or.inl rfl)).trans
        (Reach.one (show 1+ρ < t (b+1) by linarith) (h.chain.mem _ h.bk))
    · exact Reach.one (show (0:ℝ) < t (b+1) by linarith) (h.chain.mem _ h.bk)
  have hL : Reach φ L U (t e, y e) (0,0)
      (if γ ≤ -t e-(1+ρ) then step φ (t e, y e) (-(1+ρ), L (-(1+ρ))) +
        step φ (-(1+ρ), L (-(1+ρ))) (0,0) else step φ (t e, y e) (0,0)) := by
    split_ifs with hc
    · exact (Reach.one (show t e < -(1+ρ) by linarith) (Or.inl rfl)).trans
        (Reach.one (show -(1+ρ) < (0:ℝ) by linarith) (Or.inl h.shape.zero.symm))
    · exact Reach.one (show t e < (0:ℝ) by linarith) (Or.inl h.shape.zero.symm)
  have h1 := h.least.part h.chain (Nat.le_succ_of_le h.eb) h.bk (hL.trans hR)
  have c1 := bhalf_comp h.steep h.small hbk (h.good h.bk)
    (gw (1+ρ) (abs_of_nonneg (by linarith)))
  have c2 := bhalf_comp h.steep.reflect h.small (b := -t e) (by linarith)
    (h.good (show e ≤ k by have := h.eb; have := h.bk; omega)).symm
    (w := L (-(1+ρ)))
    (by simpa only [neg_neg] using
      (gw (-(1+ρ)) (by rw [abs_neg, abs_of_nonneg (by linarith)])).symm)
  have d1 : (if γ ≤ t (b+1)-(1+ρ) then step φ (0,0) (1+ρ, L (1+ρ)) +
        step φ (1+ρ, L (1+ρ)) (t (b+1), y (b+1)) else step φ (0,0) (t (b+1), y (b+1))) ≤
      t (b+1)/16 + cutBias φ ρ (t (b+1)) + 7*Λ^2*γ := by
    split_ifs with hc
    · refine le_trans (le_of_eq ?_) (c1.1 hc)
      simp only [step, cutBias, sub_zero]; ring
    · refine le_trans (le_of_eq ?_) (c1.2 (not_le.mp hc))
      simp only [step, sub_zero]
  have d2 : (if γ ≤ -t e-(1+ρ) then step φ (t e, y e) (-(1+ρ), L (-(1+ρ))) +
        step φ (-(1+ρ), L (-(1+ρ))) (0,0) else step φ (t e, y e) (0,0)) ≤
      -t e/16 + cutBias (fun x => -φ (-x)) ρ (-t e) + 7*Λ^2*γ := by
    split_ifs with hc
    · refine le_trans (le_of_eq ?_) (c2.1 hc)
      simp only [step, cutBias_reflect, neg_neg, zero_sub]
      rw [show -(1+ρ) - t e = -t e - (1+ρ) by ring]; ring
    · refine le_trans (le_of_eq ?_) (c2.2 (not_le.mp hc))
      simp only [step, bias_reflect, zero_sub, neg_neg, neg_zero]; ring
  linarith

/-- **Case 1.** No bin contains 0 with both ends at a distance of at least one. -/
theorem BSetup.no_gap (h : BSetup φ L U Λ ρ γ R k t y e b) (h1 : e ≤ i) (h2 : i ≤ b)
    (h3 : t i ≤ -1) (h4 : 1 ≤ t (i+1)) : False := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := h.small.facts
  have hb := h.bk
  have r1 := (h.right (u := i+1) (m := b-i) (by omega)).outer h4
  have l1 := (h.left (u := i) (m := i-e) (by omega) (by omega)).outer
    (show 1 ≤ -t (i-0) by rw [Nat.sub_zero]; linarith)
  rw [nz_shift (Nat.zero_le _), bs_shift (Nat.zero_le _)] at r1
  rw [nz_flip (Nat.zero_le _) (Nat.sub_le _ _), bs_flip (Nat.zero_le _) (Nat.sub_le _ _),
    bias_reflect] at l1
  simp only [Nat.sub_zero, add_zero, neg_neg, neg_zero] at r1 l1
  rw [show i+1+(b-i) = b+1 by omega] at r1
  rw [show i-(i-e) = e by omega] at l1
  have hs := h.steep.bias_split (l := t i) (m := 0) (r := t (i+1)) (by linarith) (by linarith)
    (by linarith)
  have hc := h.comp
  have n0 := nz_tangent (y := y) h.chain.mono 0 (Nat.le_succ i) (show i+1 ≤ k by omega)
  rw [← nz_add (Nat.le_succ_of_le h1) (show i+1 ≤ b+1 by omega), ← nz_add h1 (Nat.le_succ i),
    ← bs_add (Nat.le_succ_of_le h1) (show i+1 ≤ b+1 by omega), ← bs_add h1 (Nat.le_succ i),
    Nat.succ_eq_add_one, bs_one] at hc
  rw [Nat.succ_eq_add_one] at n0
  have hq : (t (i+1) - t i) ≤ (0-t i)*(t (i+1)-0)*(t (i+1)-t i) := by
    refine le_mul_of_one_le_left (by linarith) ?_
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  linarith

/-- **Case 2.** If there are inside knots, one of them is (0,0). -/
theorem BSetup.inside (h : BSetup φ L U Λ ρ γ R k t y e b) {v w : ℕ} (h1 : e ≤ v) (h2 : v < w)
    (h3 : w ≤ b) (hv : t v ≤ -1) (hv' : -1 < t (v+1)) (hw : t w < 1) (hw' : 1 ≤ t (w+1)) :
    ∃ i ≤ k, t i = 0 ∧ y i = 0 := by
  by_contra! hno
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := h.small.facts
  have hbk := h.bk
  have hmono := h.chain.mono
  have hin (i : ℕ) (hi : i ∈ Finset.Icc (v+1) w) : i ≤ k ∧ |t i| < 1 ∧ t (v+1) ≤ t i ∧
      t i ≤ t w := by
    have hi := Finset.mem_Icc.mp hi
    have a1 := chain_le hmono hi.1 (show i ≤ k by omega)
    have a2 := chain_le hmono hi.2 (show w ≤ k by omega)
    exact ⟨by omega, abs_lt.mpr ⟨by linarith, by linarith⟩, a1, a2⟩
  have hpos (i : ℕ) (hi : i ∈ Finset.Icc (v+1) w) : 0 < y i := by
    obtain ⟨a1, a2, -, -⟩ := hin i hi
    by_cases ht : t i = 0
    · rcases h.chain.mem i a1 with hy | hy
      · exact absurd (by rw [hy, ht, h.shape.zero]) (hno i a1 ht)
      · rw [hy, ht]; exact h.shape.jump
    · have := abs_pos.mpr ht
      exact (lt_min (by positivity) (by positivity)).trans_le ((h.good a1).near this a2)
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image (Finset.Icc (v+1) w) y
    ⟨v+1, Finset.mem_Icc.mpr ⟨le_rfl, h2⟩⟩
  have hyg := hpos g hg
  obtain ⟨hgk, hg1, hg2, hg3⟩ := hin g hg
  have hg' := Finset.mem_Icc.mp hg
  have mv : v+1 ∈ Finset.Icc (v+1) w := Finset.mem_Icc.mpr ⟨le_rfl, h2⟩
  have mw : w ∈ Finset.Icc (v+1) w := Finset.mem_Icc.mpr ⟨h2, le_rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = max |t (v+1)| |t w| := ⟨_, rfl⟩
  have av : |t (v+1)| ≤ a := ha ▸ le_max_left _ _
  have aw : |t w| ≤ a := ha ▸ le_max_right _ _
  have a1 : a ≤ 1 := ha ▸ max_le (hin _ mv).2.1.le (hin _ mw).2.1.le
  have a0 : 0 ≤ a := (abs_nonneg _).trans av
  have ir : Inside a (b+1-g) (w-g) (fun l => t (g+l)) := by
    refine ⟨by omega, ?_, ?_, a0, a1, ?_, ?_⟩
    · simpa only [show g+(w-g) = w by omega] using hw
    · simpa only [show g+(w-g+1) = w+1 by omega] using hw'
    · simpa only [show g+(w-g) = w by omega] using (le_abs_self _).trans aw
    · simp only [add_zero]; linarith [neg_abs_le (t (v+1))]
  have il : Inside a (g-e) (g-(v+1)) (fun l => -t (g-l)) := by
    refine ⟨by omega, ?_, ?_, a0, a1, ?_, ?_⟩
    · simp only [show g-(g-(v+1)) = v+1 by omega]; linarith
    · simp only [show g-(g-(v+1)+1) = v by omega]; linarith
    · simp only [show g-(g-(v+1)) = v+1 by omega]; exact (neg_le_abs _).trans av
    · simp only [Nat.sub_zero]; linarith [le_abs_self (t w)]
  have hr := h.right (u := g) (m := b+1-g) (by omega)
  have hl := h.left (u := g) (m := g-e) (by omega) hgk
  have er := hr.excess ir
  have el := hl.excess il
  have lr := hr.low ir
  have ll := hl.low il
  have rr := hr.replace ir
  have rl := hl.replace il
  rw [nz_shift (Nat.zero_le _), bs_shift ir.lt.le] at er lr
  rw [nz_shift (Nat.zero_le _)] at rr
  rw [nz_flip (Nat.zero_le _) (Nat.sub_le _ _), bs_flip il.lt.le (Nat.sub_le _ _)] at el ll
  rw [nz_flip (Nat.zero_le _) (by omega), bias_reflect, bias_reflect] at rl
  simp only [Nat.sub_zero, add_zero, neg_neg, neg_zero, show g+(b+1-g) = b+1 by omega,
    show g+(w-g) = w by omega, show g+(w-g+1) = w+1 by omega, show g-(g-e) = e by omega,
    show g-(g-(v+1)) = v+1 by omega, show g-(g-(v+1)+1) = v by omega] at er el lr ll rr rl
  -- both halves together are at most the comparator
  have hc := h.comp
  have b0 := bs_nonneg (φ := φ) (i := v+1) (j := w) hmono (by omega)
  rw [← nz_add (show e ≤ g by omega) (show g ≤ b+1 by omega),
    ← bs_add (show e ≤ v+1 by omega) (show v+1 ≤ b+1 by omega),
    ← bs_add (show v+1 ≤ w by omega) (show w ≤ b+1 by omega)] at hc
  -- the height is below M, so the inside knots are close to 0
  have hq : Λ^2*a ≤ Λ^2 := mul_le_of_le_one_right (by positivity) a1
  have hyM : y g < 5*Λ^2 := by linarith
  have hnear (i : ℕ) (hi : i ∈ Finset.Icc (v+1) w) : 61*Λ^2*|t i| ≤ y g := by
    obtain ⟨c1, c2, -, -⟩ := hin i hi
    rcases (abs_nonneg (t i)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact hyg.le
    · have := ((h.good c1).near h0 c2).trans (hmax i hi)
      rcases min_le_iff.mp this with h5 | h5
      · exact h5
      · linarith
  have hay : 61*Λ^2*a ≤ y g := by
    rcases max_choice |t (v+1)| |t w| with h5 | h5
    · rw [ha, h5]; exact hnear _ mv
    · rw [ha, h5]; exact hnear _ mw
  have ha1 : a ≤ Λ^2*a := le_mul_of_one_le_left a0 f1
  obtain ⟨p1, p2, p3⟩ := lr hyg.le (by linarith) hay (by linarith)
  obtain ⟨q1, q2, q3⟩ := ll hyg.le (by linarith) hay (by linarith)
  have rr := rr hyg hay p1 p2 p3
  have rl := rl hyg hay q1 q2 q3
  -- the chain through (0,0) between the neighbours
  have hT : Reach φ L U (t v, y v) (t (w+1), y (w+1))
      (step φ (t v, y v) (0,0) + step φ (0,0) (t (w+1), y (w+1))) :=
    (Reach.one (show t v < (0:ℝ) by linarith) (Or.inl h.shape.zero.symm)).trans
      (Reach.one (show (0:ℝ) < t (w+1) by linarith) (h.chain.mem _ (by omega)))
  have hf := h.least.part h.chain (show v ≤ w+1 by omega) (show w+1 ≤ k by omega) hT
  rw [← nz_add (show v ≤ g by omega) (show g ≤ w+1 by omega),
    ← bs_add (show v ≤ v+1 by omega) (show v+1 ≤ w+1 by omega),
    ← bs_add (show v+1 ≤ w by omega) (show w ≤ w+1 by omega), bs_one, bs_one] at hf
  simp only [step, zero_sub, sub_zero, neg_sq] at hf
  linarith

/-! ### The theorem -/

/-- The forced knot, if the slopes are controlled on the whole line. -/
theorem forced_knot_bent (hS : Bent Λ φ) (hs : Small Λ ρ γ)
    (hsh : Shape L U (61*Λ^2) (5*Λ^2) R ρ γ) (hC : IsChain L U k t y) (h0 : -R ≤ t 0)
    (h1 : t 0 ≤ -2) (h2 : 2 ≤ t k) (h3 : t k ≤ R) (hmin : Cheapest L U φ k t y) :
    ∃ i ≤ k, t i = 0 ∧ y i = 0 := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hs.facts
  have hr := hs.rho
  obtain ⟨e, e1, e2, e3⟩ := first_gt (t := t) (k := k) (x := -(1+ρ)) (by linarith) (by linarith)
  obtain ⟨b, b1, b2, b3⟩ := first_ge (t := t) (k := k) (x := 1+ρ) (by linarith) (by linarith)
  obtain ⟨v, v1, v2, v3⟩ := first_gt (t := t) (k := k) (x := -1) (by linarith) (by linarith)
  obtain ⟨w, w1, w2, w3⟩ := first_ge (t := t) (k := k) (x := 1) (by linarith) (by linarith)
  have ev : e ≤ v := by by_contra! hc; linarith [e2 (v+1) hc]
  have vw : v ≤ w := by by_contra! hc; linarith [v2 (w+1) hc]
  have wb : w ≤ b := by
    by_contra! hc
    linarith [w2 (b+1) hc]
  have h : BSetup φ L U Λ ρ γ R k t y e b :=
    { steep := hS, small := hs, shape := hsh, chain := hC, least := hmin
      two := by linarith
      low := fun i hi => abs_le.mpr ⟨by linarith [chain_le hC.mono (Nat.zero_le i) hi],
        by linarith [chain_le hC.mono hi le_rfl]⟩
      eb := by omega
      bk := b1
      eknot := e2 e le_rfl
      enext := fun i hi hk => e3.trans_le (chain_le hC.mono hi hk)
      bprev := b2
      bknot := b3 }
  rcases vw.eq_or_lt with rfl | hvw
  · exact (h.no_gap ev wb (v2 v le_rfl) w3).elim
  · exact h.inside ev hvw wb (v2 v le_rfl) v3 (w2 w le_rfl) w3

/-- **The forced knot for a nearly linear φ.** -/
theorem forced_knot_near (hφ : Continuous φ) {κ δ η : ℝ}
    (h : ∀ x, -R ≤ x → x ≤ R → |φ x - (κ*x + δ)| ≤ η) (hη : η ≤ 1/8) (hκ : 2 ≤ |κ|)
    (hκΛ : |κ| + 1/4 ≤ Λ) (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hs : ρ + γ ≤ 1/(11000*Λ^2))
    (hsh : Shape L U (61*Λ^2) (5*Λ^2) R ρ γ) (hC : IsChain L U k t y) (h0 : -R ≤ t 0)
    (h1 : t 0 ≤ -2) (h2 : 2 ≤ t k) (h3 : t k ≤ R) (hmin : Cheapest L U φ k t y) :
    ∃ i ≤ k, t i = 0 ∧ y i = 0 := by
  have hS : Small Λ ρ γ := ⟨by linarith, hρ, hγ, hs⟩
  have main {φ : ℝ → ℝ} (hφ : Continuous φ) {κ δ : ℝ} (hκ : 2 ≤ κ) (hκΛ : κ + 1/4 ≤ Λ)
      (h : ∀ x, -R ≤ x → x ≤ R → |φ x - (κ*x + δ)| ≤ η) (hmin : Cheapest L U φ k t y) :
      ∃ i ≤ k, t i = 0 ∧ y i = 0 := by
    obtain ⟨ψ, p1, p2, p3⟩ := extend_near (by linarith) hφ h
    exact forced_knot_bent (Bent.of_near p1 p2 hκ hη hκΛ) hS hsh hC h0 h1 h2 h3
      (cheapest_congr p3 hC h0 h3 hmin)
  rcases le_total 0 κ with hk | hk
  · rw [abs_of_nonneg hk] at hκ hκΛ
    exact main hφ hκ hκΛ h hmin
  · rw [abs_of_nonpos hk] at hκ hκΛ
    refine main (φ := fun x => -φ x) hφ.neg (δ := -δ) hκ hκΛ (fun x a1 a2 => ?_)
      (cheapest_congr (fun l r _ _ _ => bias_neg φ l r) hC h0 h3 hmin)
    rw [show -φ x - (-κ*x + -δ) = -(φ x - (κ*x + δ)) by ring, abs_neg]
    exact h x a1 a2

end OracleCount.VarRough
