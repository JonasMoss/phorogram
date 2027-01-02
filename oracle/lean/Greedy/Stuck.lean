import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The energy inequality behind "stopped means stopped"

Section 1 of oracle/notes/greedy-refinement.md. On a chain of cuts at places t, let q be the
detrended primitive of the target and R that of the residual. The gain of the cuts is the
energy of q minus that of R. If q is concave, a sum over the edges of the chain bounds this by the
gains of the single cuts. The proof goes edge by edge, so R is arbitrary.
-/

noncomputable section
namespace GreedyStuck

variable {α : Type*} (t q R : α → ℝ)

/-- Energy of q minus energy of R along one edge. -/
def edge (a b : α) : ℝ := ((q b - q a)^2 - (R b - R a)^2) / (t b - t a)

/-- Energy of q minus energy of R along the chain a, cs, r. -/
def energy : α → List α → α → ℝ
  | a, [], r => edge t q R a r
  | a, c :: cs, r => edge t q R a c + energy c cs r

/-- The places a, cs, r increase strictly. -/
def Increasing (a : α) (cs : List α) (r : α) : Prop :=
  List.IsChain (fun u v => t u < t v) (a :: (cs ++ [r]))

def slope (a b : α) : ℝ := (q b - q a) / (t b - t a)

/-- Up to a positive factor, the gain of a single cut. -/
def psi (a : α) : ℝ := q a - R a ^ 2 / q a

variable {t q R}

@[simp] theorem increasing_nil {a r : α} : Increasing t a [] r ↔ t a < t r := by
  simp [Increasing]

@[simp] theorem increasing_cons {a c r : α} {cs : List α} :
    Increasing t a (c :: cs) r ↔ t a < t c ∧ Increasing t c cs r := by
  simp [Increasing]

theorem Increasing.lt {a r : α} {cs : List α} (h : Increasing t a cs r) : t a < t r := by
  induction cs generalizing a with
  | nil => simpa using h
  | cons c cs ih => rw [increasing_cons] at h; exact h.1.trans (ih h.2)

theorem Increasing.mem {a r : α} {cs : List α} (h : Increasing t a cs r) :
    ∀ c ∈ cs, t a < t c ∧ t c < t r := by
  induction cs generalizing a with
  | nil => simp
  | cons c cs ih =>
    rw [increasing_cons] at h
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨h.1, h.2.lt⟩
    · exact ⟨h.1.trans (ih h.2 d hd).1, (ih h.2 d hd).2⟩

/-- One edge. Equality holds if R/q is the same at both ends. -/
theorem edge_le {a b : α} (hab : t a < t b) (ha : 0 ≤ q a) (hb : 0 ≤ q b)
    (ha' : q a = 0 → R a = 0) (hb' : q b = 0 → R b = 0) :
    edge t q R a b ≤ slope t q a b * (psi q R b - psi q R a) := by
  have key (c : α) (h : q c = 0 → R c = 0) :
      ∃ u, R c = u * q c ∧ psi q R c = q c * (1 - u^2) := by
    by_cases hc : q c = 0
    · exact ⟨0, by simp [h hc], by simp [psi, h hc]⟩
    · exact ⟨R c / q c, by field_simp, by unfold psi; field_simp⟩
  obtain ⟨u, hu, hu'⟩ := key a ha'
  obtain ⟨v, hv, hv'⟩ := key b hb'
  rw [edge, slope, hu', hv', hu, hv, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hab).le
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]

/-- Summation along the chain. S is the set of admissible points of the bin, M bounds psi at
the cuts, and K and τ bound the first and last slopes, both multiplied by a factor that
vanishes in the application to monotone targets. -/
theorem energy_le {S : α → Prop} {M τ : ℝ}
    (h0 : ∀ a, S a → 0 ≤ q a) (h1 : ∀ a, S a → q a = 0 → R a = 0)
    (hs : ∀ a b c, S a → S b → S c → t a < t b → t b < t c → slope t q b c ≤ slope t q a b)
    (hτ : ∀ a b, S a → S b → t a < t b → τ ≤ M * slope t q a b)
    {r : α} (hr : S r) (hr' : psi q R r = 0) (cs : List α) :
    ∀ a K, S a → (∀ c ∈ cs, S c ∧ psi q R c ≤ M) → Increasing t a cs r →
      (∀ b, S b → t a < t b → slope t q a b * (M - psi q R a) ≤ K) →
      energy t q R a cs r ≤ K - τ := by
  induction cs with
  | nil =>
    intro a K ha _ hi hK
    rw [increasing_nil] at hi
    have h2 := edge_le hi (h0 a ha) (h0 r hr) (h1 a ha) (h1 r hr)
    rw [hr'] at h2
    have h3 := hK r hr hi
    have h4 := hτ a r ha hr hi
    change edge t q R a r ≤ _
    linarith
  | cons c cs ih =>
    intro a K ha hc hi hK
    rw [increasing_cons] at hi
    obtain ⟨hSc, hMc⟩ := hc c (by simp)
    have h2 := edge_le hi.1 (h0 a ha) (h0 c hSc) (h1 a ha) (h1 c hSc)
    have h3 := hK c hSc hi.1
    have h4 := ih c (slope t q a c * (M - psi q R c)) hSc
      (fun d hd => hc d (List.mem_cons_of_mem _ hd)) hi.2
      (fun b hb hcb => mul_le_mul_of_nonneg_right (hs a c b ha hSc hb hi.1 hcb) (by linarith))
    change edge t q R a c + energy t q R c cs r ≤ _
    linarith

/-- If q vanishes, cuts only add noise. -/
theorem energy_nonpos {S : α → Prop} (h0 : ∀ a, S a → q a = 0) {r : α} (hr : S r)
    (cs : List α) : ∀ a, S a → (∀ c ∈ cs, S c) → Increasing t a cs r →
      energy t q R a cs r ≤ 0 := by
  have he {a b : α} (ha : S a) (hb : S b) (h : t a < t b) : edge t q R a b ≤ 0 := by
    rw [edge, h0 a ha, h0 b hb]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sub_pos.mpr h).le
    nlinarith [sq_nonneg (R b - R a)]
  induction cs with
  | nil => intro a ha _ hi; exact he ha hr (by simpa using hi)
  | cons c cs ih =>
    intro a ha hc hi
    rw [increasing_cons] at hi
    have h1 := ih c (hc c (by simp)) (fun d hd => hc d (List.mem_cons_of_mem _ hd)) hi.2
    exact add_nonpos (he ha (hc c (by simp)) hi.1) h1

/-- Gain of one cut, when q and R vanish at the ends of the bin. -/
theorem energy_single {l c r : α} (h1 : t l < t c) (h2 : t c < t r)
    (hq : q l = 0 ∧ q r = 0) (hR : R l = 0 ∧ R r = 0) :
    energy t q R l [c] r =
      (t r - t l) / ((t c - t l) * (t r - t c)) * (q c ^ 2 - R c ^ 2) := by
  have e1 := (sub_pos.mpr h1).ne'
  have e2 := (sub_pos.mpr h2).ne'
  simp only [energy, edge, hq.1, hq.2, hR.1, hR.2]
  field_simp
  ring

/-- The energy does not see the sign of q. -/
theorem energy_neg (a : α) (cs : List α) (r : α) :
    energy t (fun c => -q c) R a cs r = energy t q R a cs r := by
  have he (a b : α) : edge t (fun c => -q c) R a b = edge t q R a b := by
    unfold edge; ring
  induction cs generalizing a with
  | nil => exact he a r
  | cons c cs ih => simp only [energy, he, ih]

end GreedyStuck
