module

public import CountClt.ForceHalf
import Mathlib.Tactic

/-! # The forced knot

A path with a sharp corner at 0 and the slope -|t|/4 farther away. Every cheapest chain of knots
across this shape uses the point (0,0). The slopes of φ are between 1 and Λ, and no constant
depends on the length of the chain. The proof follows `oracle/reviews/variance-all-referee.md`,
section 3. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.CountClt
open SharpRisk

/-! ### Statement -/

/-- Noise and bias of the bins between the knots t 0 < … < t k with heights y i. -/
def chainCost (φ : ℝ → ℝ) (k : ℕ) (t y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, ((y (i+1) - y i)^2 / (t (i+1) - t i) + bias φ (t i) (t (i+1)))

/-- A chain of knots. L and U are the left and right values of the path. -/
structure IsChain (L U : ℝ → ℝ) (k : ℕ) (t y : ℕ → ℝ) : Prop where
  mono : ∀ i < k, t i < t (i+1)
  mem : ∀ i ≤ k, y i = L (t i) ∨ y i = U (t i)

/-- No chain with the same two end points costs less. -/
def Cheapest (L U φ : ℝ → ℝ) (k : ℕ) (t y : ℕ → ℝ) : Prop :=
  ∀ k' t' y', IsChain L U k' t' y' → t' 0 = t 0 → y' 0 = y 0 → t' k' = t k → y' k' = y k →
    chainCost φ k t y ≤ chainCost φ k' t' y'

/-- The shape at 0: a corner of slope C₁ up to the height M, and the slope -1/4 farther away. -/
structure Shape (L U : ℝ → ℝ) (C₁ M R ρ γ : ℝ) : Prop where
  zero : L 0 = 0
  jump : 0 < U 0
  near : ∀ t, 0 < |t| → |t| < 1 → ∀ z ∈ ({L t, U t} : Set ℝ), min (C₁ * |t|) M ≤ z
  ring : ∀ t, 1 ≤ |t| → |t| ≤ 1 + ρ → ∀ z ∈ ({L t, U t} : Set ℝ), -(1+ρ)/4 - γ ≤ z
  far : ∀ t, 1 + ρ ≤ |t| → |t| ≤ R → ∀ z ∈ ({L t, U t} : Set ℝ), |z + |t|/4| ≤ γ

/-! ### Chains as steps, and their composition -/

variable {φ L U : ℝ → ℝ} {Λ ρ γ R C₁ M a c d x : ℝ} {i j k m u r : ℕ} {t y : ℕ → ℝ} {p q : ℝ × ℝ}

/-- Cost of one bin between two points of the path. -/
def step (φ : ℝ → ℝ) (p q : ℝ × ℝ) : ℝ := (q.2 - p.2)^2/(q.1 - p.1) + bias φ p.1 q.1

/-- There is a chain from p to q with cost c. -/
inductive Reach (φ L U : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ → ℝ → Prop
  | nil : Reach φ L U p p 0
  | snoc {q r : ℝ × ℝ} {c : ℝ} : Reach φ L U p q c → q.1 < r.1 → (r.2 = L r.1 ∨ r.2 = U r.1) →
      Reach φ L U p r (c + step φ q r)

theorem Reach.trans {r : ℝ × ℝ} (h : Reach φ L U p q c) (h' : Reach φ L U q r d) :
    Reach φ L U p r (c + d) := by
  induction h' with
  | nil => rwa [add_zero]
  | snoc _ h1 h2 ih => rw [← add_assoc]; exact ih.snoc h1 h2

theorem Reach.one (h1 : p.1 < q.1) (h2 : q.2 = L q.1 ∨ q.2 = U q.1) :
    Reach φ L U p q (step φ p q) := by
  have := (Reach.nil (φ := φ) (L := L) (U := U) (p := p)).snoc h1 h2
  rwa [zero_add] at this

/-- A part of a chain. -/
theorem IsChain.reach (h : IsChain L U k t y) (hij : i ≤ j) (hj : j ≤ k) :
    Reach φ L U (t i, y i) (t j, y j) (nz t y i j + bs φ t i j) := by
  induction j, hij using Nat.le_induction with
  | base => simpa [nz, bs] using Reach.nil (φ := φ) (L := L) (U := U) (p := (t i, y i))
  | succ j hij ih =>
    have := (ih (by omega)).snoc (r := (t (j+1), y (j+1))) (h.mono j hj) (h.mem (j+1) hj)
    rw [← nz_add hij (Nat.le_succ j), ← bs_add hij (Nat.le_succ j), nz_one, bs_one]
    convert this using 1
    simp only [step]; ring

theorem chainCost_eq : chainCost φ k t y = nz t y 0 k + bs φ t 0 k := by
  simp only [chainCost, nz, bs, Finset.sum_add_distrib, Finset.range_eq_Ico]

/-- Back to knots with numbers. -/
theorem Reach.chain (h : Reach φ L U p q c) (hp : p.2 = L p.1 ∨ p.2 = U p.1) :
    ∃ k t y, IsChain L U k t y ∧ t 0 = p.1 ∧ y 0 = p.2 ∧ t k = q.1 ∧ y k = q.2 ∧
      chainCost φ k t y = c := by
  induction h with
  | nil => exact ⟨0, fun _ => p.1, fun _ => p.2, ⟨by simp, fun _ _ => hp⟩, rfl, rfl, rfl, rfl,
      by simp [chainCost]⟩
  | @snoc q r c _ h1 h2 ih =>
    obtain ⟨k, t, y, hC, a1, a2, a3, a4, a5⟩ := ih
    let t' : ℕ → ℝ := fun i => if i ≤ k then t i else r.1
    let y' : ℕ → ℝ := fun i => if i ≤ k then y i else r.2
    have e (i : ℕ) (hi : i ≤ k) : t' i = t i ∧ y' i = y i := by simp [t', y', hi]
    have e' : t' (k+1) = r.1 ∧ y' (k+1) = r.2 := by simp [t', y']
    refine ⟨k+1, t', y', ⟨fun i hi => ?_, fun i hi => ?_⟩, by rw [(e 0 (Nat.zero_le k)).1, a1],
      by rw [(e 0 (Nat.zero_le k)).2, a2], e'.1, e'.2, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [(e i hi.le).1, (e (i+1) hi).1]; exact hC.mono i hi
      · rw [(e i le_rfl).1, e'.1, a3]; exact h1
    · rcases Nat.lt_or_eq_of_le hi with hi | rfl
      · rw [(e i (by omega)).1, (e i (by omega)).2]; exact hC.mem i (by omega)
      · rw [e'.1, e'.2]; exact h2
    · rw [← a5, chainCost, Finset.sum_range_succ, chainCost]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi := Finset.mem_range.mp hi
        rw [(e i hi.le).1, (e (i+1) hi).1, (e i hi.le).2, (e (i+1) hi).2]
      · rw [(e k le_rfl).1, (e k le_rfl).2, e'.1, e'.2, a3, a4, step]

/-- **Each part of a cheapest chain is cheapest.** -/
theorem Cheapest.part (h : Cheapest L U φ k t y) (hC : IsChain L U k t y) (hij : i ≤ j)
    (hj : j ≤ k) (hc : Reach φ L U (t i, y i) (t j, y j) c) : nz t y i j + bs φ t i j ≤ c := by
  have h1 := ((hC.reach (φ := φ) (Nat.zero_le i) (hij.trans hj)).trans hc).trans
    (hC.reach (φ := φ) hj le_rfl)
  obtain ⟨k', t', y', hC', a1, a2, a3, a4, a5⟩ := h1.chain (hC.mem 0 (Nat.zero_le k))
  have h2 := h k' t' y' hC' a1 a2 a3 a4
  rw [a5, chainCost_eq, ← nz_add (Nat.zero_le i) (hij.trans hj), ← nz_add hij hj,
    ← bs_add (Nat.zero_le i) (hij.trans hj), ← bs_add hij hj] at h2
  linarith

/-! ### The two halves -/

/-- The first knot at or after x. -/
theorem first_ge (h0 : t 0 < x) (hk : x ≤ t k) : ∃ j < k, (∀ i ≤ j, t i < x) ∧ x ≤ t (j+1) := by
  classical
  have hex : ∃ i, x ≤ t i := ⟨k, hk⟩
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≠ 0 := fun h => by rw [h] at h1; linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h2
  refine ⟨j, ?_, fun i hi => not_le.mp (Nat.find_min hex (by omega)), by rw [hj] at h1; exact h1⟩
  have := Nat.find_min' hex hk
  omega

/-- The first knot after x. -/
theorem first_gt (h0 : t 0 ≤ x) (hk : x < t k) : ∃ j < k, (∀ i ≤ j, t i ≤ x) ∧ x < t (j+1) := by
  classical
  have hex : ∃ i, x < t i := ⟨k, hk⟩
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≠ 0 := fun h => by rw [h] at h1; linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h2
  refine ⟨j, ?_, fun i hi => not_lt.mp (Nat.find_min hex (by omega)), by rw [hj] at h1; exact h1⟩
  have := Nat.find_min' hex hk
  omega

theorem Good.symm (h : Good C₁ M ρ γ a c) : Good C₁ M ρ γ (-a) c :=
  ⟨by simpa only [abs_neg] using h.near, by simpa only [abs_neg] using h.ring,
    by simpa only [abs_neg] using h.far⟩

theorem Shape.good (h : Shape L U C₁ M R ρ γ) (hx : |x| ≤ R) (hc : c = L x ∨ c = U x) :
    Good C₁ M ρ γ x c := by
  have hm : c ∈ ({L x, U x} : Set ℝ) := hc
  exact ⟨fun h1 h2 => h.near x h1 h2 c hm, fun h1 h2 => h.ring x h1 h2 c hm,
    fun h1 => h.far x h1 hx c hm⟩

theorem nz_shift (hij : i ≤ j) :
    nz (fun l => t (u+l)) (fun l => y (u+l)) i j = nz t y (u+i) (u+j) := by
  induction j, hij using Nat.le_induction with
  | base => simp [nz]
  | succ j hij ih =>
    rw [← nz_add hij (Nat.le_succ j), ih, nz_one, ← add_assoc,
      ← nz_add (show u+i ≤ u+j by omega) (Nat.le_succ _), Nat.succ_eq_add_one, nz_one]

theorem bs_shift (hij : i ≤ j) : bs φ (fun l => t (u+l)) i j = bs φ t (u+i) (u+j) := by
  induction j, hij using Nat.le_induction with
  | base => simp [bs]
  | succ j hij ih =>
    rw [← bs_add hij (Nat.le_succ j), ih, bs_one, ← add_assoc,
      ← bs_add (show u+i ≤ u+j by omega) (Nat.le_succ _), Nat.succ_eq_add_one, bs_one]

theorem nz_flip (hij : i ≤ j) (hj : j ≤ u) :
    nz (fun l => -t (u-l)) (fun l => y (u-l)) i j = nz t y (u-j) (u-i) := by
  induction j, hij using Nat.le_induction with
  | base => simp [nz]
  | succ j hij ih =>
    obtain ⟨v, hv⟩ : ∃ v, u - j = v+1 := ⟨u-j-1, by omega⟩
    have hv' : u - (j+1) = v := by omega
    rw [← nz_add hij (Nat.le_succ j), ih (by omega), Nat.succ_eq_add_one, nz_one, hv, hv',
      ← nz_add (Nat.le_succ v) (show v+1 ≤ u-i by omega), Nat.succ_eq_add_one, nz_one, add_comm]
    congr 2 <;> ring

theorem bs_flip (hij : i ≤ j) (hj : j ≤ u) :
    bs (fun x => -φ (-x)) (fun l => -t (u-l)) i j = bs φ t (u-j) (u-i) := by
  induction j, hij using Nat.le_induction with
  | base => simp [bs]
  | succ j hij ih =>
    obtain ⟨v, hv⟩ : ∃ v, u - j = v+1 := ⟨u-j-1, by omega⟩
    have hv' : u - (j+1) = v := by omega
    rw [← bs_add hij (Nat.le_succ j), ih (by omega), Nat.succ_eq_add_one, bs_one, hv, hv',
      ← bs_add (Nat.le_succ v) (show v+1 ≤ u-i by omega), Nat.succ_eq_add_one, bs_one, add_comm,
      bias_reflect, neg_neg, neg_neg]

/-- A cheapest chain that is long enough, with its first knots beyond ±(1+ρ), of numbers e and
b+1. -/
structure Setup (φ L U : ℝ → ℝ) (Λ ρ γ R : ℝ) (k : ℕ) (t y : ℕ → ℝ) (e b : ℕ) : Prop where
  steep : Steep Λ φ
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

theorem Setup.good (h : Setup φ L U Λ ρ γ R k t y e b) (hi : i ≤ k) :
    Good (61*Λ^2) (5*Λ^2) ρ γ (t i) (y i) := h.shape.good (h.low i hi) (h.chain.mem i hi)

theorem Setup.right (h : Setup φ L U Λ ρ γ R k t y e b) (hm : u + m = b+1) :
    Half φ Λ ρ γ m (fun l => t (u+l)) (fun l => y (u+l)) where
  steep := h.steep
  small := h.small
  mono i hi := h.chain.mono (u+i) (by have := h.bk; omega)
  good i hi := h.good (by have := h.bk; omega)
  inner i hi := h.bprev _ (by omega)
  last := by simpa only [hm] using h.bknot

theorem Setup.left (h : Setup φ L U Λ ρ γ R k t y e b) (hm : e + m = u) (hu : u ≤ k) :
    Half (fun x => -φ (-x)) Λ ρ γ m (fun l => -t (u-l)) (fun l => y (u-l)) where
  steep := h.steep.reflect
  small := h.small
  mono i hi := by
    have := h.chain.mono (u-(i+1)) (by omega)
    rw [show u-(i+1)+1 = u-i by omega] at this
    exact neg_lt_neg this
  good i hi := (h.good (by omega)).symm
  inner i hi := by have := h.enext (u-i) (by omega) (by omega); linarith
  last := by have := h.eknot; rw [show u-m = e by omega]; linarith

theorem cutBias_reflect (φ : ℝ → ℝ) (ρ b : ℝ) : cutBias (fun x => -φ (-x)) ρ b =
    bias φ (-(1+ρ)) 0 + bias φ (-b) (-(1+ρ)) := by
  simp only [cutBias, bias_reflect, neg_zero]

/-- **The comparator**: a chain from one end to the other through (0,0). -/
theorem Setup.comp (h : Setup φ L U Λ ρ γ R k t y e b) :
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
  have c1 := half_comp h.steep h.small hbk (h.good h.bk)
    (gw (1+ρ) (abs_of_nonneg (by linarith)))
  have c2 := half_comp h.steep.reflect h.small (b := -t e) (by linarith)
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
theorem Setup.no_gap (h : Setup φ L U Λ ρ γ R k t y e b) (h1 : e ≤ i) (h2 : i ≤ b)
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
theorem Setup.inside (h : Setup φ L U Λ ρ γ R k t y e b) {v w : ℕ} (h1 : e ≤ v) (h2 : v < w)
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
theorem forced_knot_line (hS : Steep Λ φ) (hs : Small Λ ρ γ)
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
  have h : Setup φ L U Λ ρ γ R k t y e b :=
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

/-- Only the values on [-R,R] matter: extend with the slope 1. -/
theorem extend (hR : 0 ≤ R)
    (h : ∀ s t, -R ≤ s → s ≤ t → t ≤ R → t - s ≤ φ t - φ s ∧ φ t - φ s ≤ Λ * (t - s))
    (hΛ : 1 ≤ Λ) : ∃ ψ, Steep Λ ψ ∧ ∀ l r, -R ≤ l → l ≤ r → r ≤ R → bias ψ l r = bias φ l r := by
  let c (x : ℝ) : ℝ := max (-R) (min x R)
  have c1 (x : ℝ) : -R ≤ c x := le_max_left _ _
  have c2 (x : ℝ) : c x ≤ R := max_le (by linarith) (min_le_right _ _)
  have c3 {s t : ℝ} (hst : s ≤ t) : c s ≤ c t := max_le_max le_rfl (min_le_min hst le_rfl)
  have c4 {s t : ℝ} (hst : s ≤ t) : c t - c s ≤ t - s := by
    simp only [c]
    rcases le_total s R with a1 | a1 <;> rcases le_total t R with a2 | a2 <;>
      simp only [min_eq_left, min_eq_right, a1, a2] <;>
      rcases max_cases (-R) s with a3 | a3 <;> rcases max_cases (-R) t with a4 | a4 <;>
      rcases max_cases (-R) R with a5 | a5 <;> linarith
  have c5 (x : ℝ) (h1 : -R ≤ x) (h2 : x ≤ R) : c x = x := by
    simp only [c, min_eq_left h2, max_eq_right h1]
  refine ⟨fun x => φ (c x) + (x - c x), ⟨fun s t hst => ?_, fun s t hst => ?_⟩, ?_⟩
  · have := (h _ _ (c1 s) (c3 hst) (c2 t)).1
    linarith
  · have h1 := (h _ _ (c1 s) (c3 hst) (c2 t)).2
    have h2 := mul_le_mul_of_nonneg_right hΛ (sub_nonneg.mpr (c4 hst))
    linarith
  · intro l r h1 h2 h3
    have hp (x : ℝ) (h1 : -R ≤ x) (h2 : x ≤ R) :
        prim (fun x => φ (c x) + (x - c x)) x = prim φ x := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      have hz := uIcc_subset_Icc (a₂ := -R) (b₂ := R) ⟨by linarith, hR⟩ ⟨h1, h2⟩ hz
      simp only [c5 z hz.1 hz.2, sub_self, add_zero]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le h2] at hz
    simp only [hp l h1 (h2.trans h3), hp r (h1.trans h2) h3,
      c5 z (h1.trans hz.1) (hz.2.trans h3), sub_self, add_zero]

/-- The cost of a chain in [-R,R] depends on the biases in [-R,R] only. -/
theorem cheapest_congr {ψ : ℝ → ℝ}
    (hb : ∀ l r, -R ≤ l → l ≤ r → r ≤ R → bias ψ l r = bias φ l r) (hC : IsChain L U k t y)
    (h0 : -R ≤ t 0) (h3 : t k ≤ R) (h : Cheapest L U φ k t y) : Cheapest L U ψ k t y := by
  have e {k : ℕ} {t y : ℕ → ℝ} (hC : IsChain L U k t y) (h0 : -R ≤ t 0) (h3 : t k ≤ R) :
      chainCost ψ k t y = chainCost φ k t y := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    rw [hb _ _ (h0.trans (chain_le hC.mono (Nat.zero_le i) hi.le)) (hC.mono i hi).le
      ((chain_le hC.mono hi le_rfl).trans h3)]
  intro k' t' y' hC' a1 a2 a3 a4
  rw [e hC h0 h3, e hC' (by rwa [a1]) (by rwa [a3])]
  exact h k' t' y' hC' a1 a2 a3 a4

/-- **The forced knot.** φ has slopes in [1,Λ] on [-R,R], and the path has the shape with a corner
of slope 61Λ² up to the height 5Λ² and errors ρ+γ ≤ 1/(11000Λ²). Then every cheapest chain from a
knot in [-R,-2] to a knot in [2,R] contains the knot (0,0). No constant depends on R. -/
theorem forced_knot (hΛ : 1 ≤ Λ) (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hs : ρ + γ ≤ 1/(11000*Λ^2))
    (hφ : ∀ s t, -R ≤ s → s ≤ t → t ≤ R → t - s ≤ φ t - φ s ∧ φ t - φ s ≤ Λ * (t - s))
    (hsh : Shape L U (61*Λ^2) (5*Λ^2) R ρ γ) (hC : IsChain L U k t y) (h0 : -R ≤ t 0)
    (h1 : t 0 ≤ -2) (h2 : 2 ≤ t k) (h3 : t k ≤ R) (hmin : Cheapest L U φ k t y) :
    ∃ i ≤ k, t i = 0 ∧ y i = 0 := by
  obtain ⟨ψ, hψ, hb⟩ := extend (by linarith) hφ hΛ
  exact forced_knot_line hψ ⟨hΛ, hρ, hγ, hs⟩ hsh hC h0 h1 h2 h3 (cheapest_congr hb hC h0 h3 hmin)

/-- **The forced knot for a decreasing φ.** The bias of -φ is the one of φ, so the path keeps the
same shape. -/
theorem forced_knot_anti (hΛ : 1 ≤ Λ) (hρ : 0 ≤ ρ) (hγ : 0 < γ) (hs : ρ + γ ≤ 1/(11000*Λ^2))
    (hφ : ∀ s t, -R ≤ s → s ≤ t → t ≤ R → t - s ≤ φ s - φ t ∧ φ s - φ t ≤ Λ * (t - s))
    (hsh : Shape L U (61*Λ^2) (5*Λ^2) R ρ γ) (hC : IsChain L U k t y) (h0 : -R ≤ t 0)
    (h1 : t 0 ≤ -2) (h2 : 2 ≤ t k) (h3 : t k ≤ R) (hmin : Cheapest L U φ k t y) :
    ∃ i ≤ k, t i = 0 ∧ y i = 0 := by
  refine forced_knot (φ := fun x => -φ x) hΛ hρ hγ hs (fun s t a1 a2 a3 => ?_) hsh hC h0 h1 h2 h3
    (cheapest_congr (fun l r _ _ _ => bias_neg φ l r) hC h0 h3 hmin)
  have := hφ s t a1 a2 a3
  constructor <;> linarith [this.1, this.2]

end OracleCount.CountClt
