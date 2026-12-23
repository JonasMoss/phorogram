module

public import GridH1.SpotCount
public import H1Counts.Local

/-! # The clock of a density that is bounded below on one interval only

`spotTime f A B` is the distribution function on [A,B]. Outside it is linear, with the same values
at 0, A, B and 1. So its cells have the expected counts of a density with values between two
positive constants, on the whole grid. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
variable {f g : ℝ → ℝ} {lo hi A B : ℝ} {n G : ℕ}

def spotTime (f : ℝ → ℝ) (A B x : ℝ) : ℝ :=
  if x ≤ A then prim f A/A*x else if x ≤ B then prim f x else
    1 - (1-prim f B)/(1-B)*(1-x)

theorem spotTime_eq (hA : 0 < A) {x : ℝ} (hx : x ∈ Icc A B) : spotTime f A B x = prim f x := by
  unfold spotTime
  split_ifs with h h'
  · rw [le_antisymm h hx.1]; field_simp
  · rfl
  · exact absurd hx.2 h'

/-- The slopes of `spotTime` lie between two positive constants. -/
theorem spotTime_slopes (hf : Dens f g) (s : Spot f lo hi A B) (hA : 0 < A) (hB : B < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ lo ∧ hi ≤ c₂ ∧ ∀ x y : ℝ, x ≤ y →
      c₁*(y-x) ≤ spotTime f A B y - spotTime f A B x ∧
      spotTime f A B y - spotTime f A B x ≤ c₂*(y-x) := by
  have hAB := s.lt
  set p := prim f A/A with hp
  set q := (1-prim f B)/(1-B) with hq
  have hp0 : 0 < p := by
    have := hf.prim_lt hA (.inr (s.fpos ⟨le_rfl, hAB.le⟩))
    rw [prim_zero] at this
    exact div_pos this hA
  have hq0 : 0 < q := by
    have := hf.prim_lt hB (.inl (s.fpos ⟨hAB.le, le_rfl⟩))
    rw [hf.prim_one] at this
    exact div_pos (by linarith) (by linarith)
  have hlo := s.pos
  refine ⟨min lo (min p q), max hi (max p q), lt_min hlo (lt_min hp0 hq0), min_le_left _ _,
    le_max_left _ _, ?_⟩
  set c₁ := min lo (min p q)
  set c₂ := max hi (max p q)
  have a1 : c₁ ≤ lo := min_le_left _ _
  have a2 : c₁ ≤ p := (min_le_right _ _).trans (min_le_left _ _)
  have a3 : c₁ ≤ q := (min_le_right _ _).trans (min_le_right _ _)
  have b1 : hi ≤ c₂ := le_max_left _ _
  have b2 : p ≤ c₂ := (le_max_left _ _).trans (le_max_right _ _)
  have b3 : q ≤ c₂ := (le_max_right _ _).trans (le_max_right _ _)
  have e1 {x} (hx : x ≤ A) : spotTime f A B x = p*x := ite_eq_left hx
  have e2 {x} (hx : x ∈ Icc A B) : spotTime f A B x = prim f x := spotTime_eq hA hx
  have e3 {x} (hx : B ≤ x) : spotTime f A B x = 1-q*(1-x) := by
    rcases hx.eq_or_lt with h | h
    · rw [← h, e2 ⟨hAB.le, le_rfl⟩, hq]
      have : 1-B ≠ 0 := by linarith
      field_simp; ring
    · unfold spotTime
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
  have g1 {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ A) : c₁*(y-x) ≤ spotTime f A B y - spotTime f A B x ∧
      spotTime f A B y - spotTime f A B x ≤ c₂*(y-x) := by
    rw [e1 hy, e1 (hxy.trans hy), ← mul_sub]
    have := sub_nonneg.mpr hxy
    constructor <;> gcongr
  have g2 {x y : ℝ} (hxy : x ≤ y) (hx : A ≤ x) (hy : y ≤ B) :
      c₁*(y-x) ≤ spotTime f A B y - spotTime f A B x ∧
      spotTime f A B y - spotTime f A B x ≤ c₂*(y-x) := by
    rw [e2 ⟨hx.trans hxy, hy⟩, e2 ⟨hx, hxy.trans hy⟩]
    have h := s.time (T := 1) hf.cont zero_le_one hx hxy hy
    simp only [one_mul] at h
    have := sub_nonneg.mpr hxy
    exact ⟨le_trans (by gcongr) h.1, h.2.trans (by gcongr)⟩
  have g3 {x y : ℝ} (hxy : x ≤ y) (hx : B ≤ x) :
      c₁*(y-x) ≤ spotTime f A B y - spotTime f A B x ∧
      spotTime f A B y - spotTime f A B x ≤ c₂*(y-x) := by
    rw [e3 hx, e3 (hx.trans hxy)]
    have := sub_nonneg.mpr hxy
    have e : 1-q*(1-y)-(1-q*(1-x)) = q*(y-x) := by ring
    rw [e]
    constructor <;> gcongr
  have g4 {x y : ℝ} (hxy : x ≤ y) (hx : A ≤ x) :
      c₁*(y-x) ≤ spotTime f A B y - spotTime f A B x ∧
      spotTime f A B y - spotTime f A B x ≤ c₂*(y-x) := by
    rcases le_total y B with h | h
    · exact g2 hxy hx h
    rcases le_total B x with h' | h'
    · exact g3 hxy h'
    have h1 := g2 h' hx le_rfl
    have h2 := g3 h le_rfl
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  intro x y hxy
  rcases le_total y A with h | h
  · exact g1 hxy h
  rcases le_total A x with h' | h'
  · exact g4 hxy h'
  have h1 := g1 h' le_rfl
  have h2 := g4 h le_rfl
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The clock on the grid. -/
def spotClock (f : ℝ → ℝ) (A B : ℝ) (G a : ℕ) : ℝ := spotTime f A B ((a:ℝ)/G)

theorem spotClock_eq (hA : 0 < A) {a : ℕ} (h : (a:ℝ)/G ∈ Icc A B) :
    spotClock f A B G a = gridTime f G a := spotTime_eq hA h

theorem spotClock_good (hf : Dens f g) (s : Spot f lo hi A B) (hA : 0 < A) (hB : B < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ lo ∧ hi ≤ c₂ ∧ ∀ n G : ℕ, 0 < n → 0 < G →
      Clock (spotClock f A B G) n G c₁ c₂ := by
  obtain ⟨c₁, c₂, h1, h2, h3, h⟩ := spotTime_slopes hf s hA hB
  refine ⟨c₁, c₂, h1, h2, h3, fun n G hn hG => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hle {a b : ℕ} (hab : a ≤ b) : (a:ℝ)/G ≤ (b:ℝ)/G :=
    div_le_div_of_nonneg_right (by exact_mod_cast hab) hG'.le
  have hmono : Monotone (spotTime f A B) := fun x y hxy => by
    have := (h x y hxy).1
    have := mul_nonneg h1.le (sub_nonneg.mpr hxy)
    linarith
  have e0 : spotTime f A B 0 = 0 := by unfold spotTime; rw [ite_eq_left hA.le, mul_zero]
  have e1 : spotTime f A B 1 = 1 := by
    unfold spotTime
    rw [ite_eq_right (by linarith [s.lt]), ite_eq_right (by linarith)]; ring
  refine ⟨hn, hG, h1, fun a b hab => hmono (hle hab), fun a ha => ⟨?_, ?_⟩, fun a b hab _ => ?_,
    fun a b hab _ => ?_⟩
  · rw [← e0]; exact hmono (by positivity)
  · rw [← e1]; exact hmono ((div_le_one hG').mpr (by exact_mod_cast ha))
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h _ _ (hle hab)).1 hn'.le)
    ring
  · refine (mul_le_mul_of_nonneg_left (h _ _ (hle hab)).2 hn'.le).trans (le_of_eq ?_)
    ring

end OracleCount.GridH1
