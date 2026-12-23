module

public import PriceLimit.Blocks
public import PriceLimit.Thin
import Mathlib.Tactic

/-! # Lemma E, the deterministic part

e is the path minus a constant level, and u is a curve with |u| ≤ b. `Bad` is the event of Lemma E.
Outside it each near cell has a fine contact of e - u and a coarse contact of e close to it
(`near_close`), and each contact is close to a near cell. So the two sets of contacts are close
(`close_of_not_bad`). -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

variable {r b d : ℝ} {e u : ℕ → ℝ} {j p q s t w m x : ℕ}

/-! ### Changes of sign -/

/-- A change of sign between two multiples of j is seen in one step of length j. -/
theorem exists_cross (hj : 0 < j) (hp : j ∣ p) (hq : j ∣ q) (h : p < q) (he : e p * e q ≤ 0) :
    ∃ c, p ≤ c ∧ c + j ≤ q ∧ j ∣ c ∧ e c * e (c+j) ≤ 0 := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨a', rfl⟩ := hq
  have h1 : a < a' := Nat.lt_of_mul_lt_mul_left h
  induction a', h1 using Nat.le_induction with
  | base => exact ⟨j*a, le_rfl, by rw [Nat.mul_succ], Dvd.intro _ rfl, by rwa [Nat.mul_succ] at he⟩
  | succ k hk ih =>
    by_cases h2 : e (j*a) * e (j*k) ≤ 0
    · obtain ⟨c, h3, h4, h5⟩ := ih (Nat.mul_lt_mul_of_pos_left hk hj) h2
      exact ⟨c, h3, h4.trans (Nat.mul_le_mul_left j (Nat.le_succ k)), h5⟩
    · refine ⟨j*k, Nat.mul_le_mul_left j (by omega), by rw [Nat.mul_succ], Dvd.intro _ rfl, ?_⟩
      rw [Nat.mul_succ] at he
      push Not at h2
      by_contra h3
      push Not at h3
      have h4 : 0 < (e (j*a) * e (j*k)) * (e (j*k) * e (j*k+j)) := mul_pos h2 h3
      nlinarith [mul_nonneg (sq_nonneg (e (j*k))) (neg_nonneg.2 he)]

/-- A contact of e - u is near zero. -/
theorem near_of_cross (h1 : |u x| ≤ r) (h2 : |u (x+1)| ≤ r)
    (h : (e x - u x) * (e (x+1) - u (x+1)) ≤ 0) : Near r e x := by
  rw [abs_le] at h1 h2
  constructor
  · rintro ⟨h3, h4⟩
    nlinarith [mul_pos (show 0 < e x - u x by linarith) (show 0 < e (x+1) - u (x+1) by linarith)]
  · rintro ⟨h3, h4⟩
    nlinarith [mul_pos (show 0 < u x - e x by linarith) (show 0 < u (x+1) - e (x+1) by linarith)]

/-- Between two points where e has different signs there is a near cell. -/
theorem exists_near (hr : 0 ≤ r) (h : p < q) (he : e p * e q ≤ 0) :
    ∃ x, p ≤ x ∧ x < q ∧ Near r e x := by
  obtain ⟨c, h1, h2, -, h3⟩ := exists_cross one_pos (one_dvd p) (one_dvd q) h he
  exact ⟨c, h1, h2, near_of_cross (u := fun _ => 0) (by simpa) (by simpa) (by simpa)⟩

theorem mem_zer_step {y : ℕ} : y ∈ zer e j p q ↔
    y = p ∨ y = q ∨ (p ≤ y ∧ y < q) ∧ j ∣ y ∧ e y * e (y+j) ≤ 0 := by simp [zer]

/-- The next multiple of j does not jump over q. -/
theorem step_le (hq : j ∣ q) (hx : j ∣ x) (h : x < q) : x + j ≤ q := by
  obtain ⟨a, rfl⟩ := hq
  obtain ⟨a', rfl⟩ := hx
  have h1 : a' < a := Nat.lt_of_mul_lt_mul_left h
  calc j*a' + j = j*(a'+1) := by ring
    _ ≤ j*a := Nat.mul_le_mul_left j h1

/-- **Lemma E(c).** Without near cells there are no contacts. -/
theorem zer_of_not_near (hj : 0 < j) (hr : 0 ≤ r)
    (_hp : j ∣ p) (hq : j ∣ q) (h : ∀ x, p ≤ x → x < q → ¬ Near r e x)
    (hu : ∀ x, p ≤ x → x ≤ q → |u x| ≤ r) :
    zer (fun x => e x - u x) 1 p q = {p, q} ∧ zer e j p q = {p, q} := by
  constructor
  · ext y
    rw [mem_zer_step, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h1 => ?_, fun h1 => by tauto⟩
    rcases h1 with h1 | h1 | ⟨⟨h1, h2⟩, -, h3⟩
    · exact .inl h1
    · exact .inr h1
    · exact absurd (near_of_cross (hu y h1 h2.le) (hu (y+1) (by omega) h2) h3) (h y h1 h2)
  · ext y
    rw [mem_zer_step, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h1 => ?_, fun h1 => by tauto⟩
    rcases h1 with h1 | h1 | ⟨⟨h1, h2⟩, h4, h3⟩
    · exact .inl h1
    · exact .inr h1
    · obtain ⟨x, h5, h6, h7⟩ := exists_near hr (Nat.lt_add_of_pos_right hj) h3
      exact absurd h7 (h x (h1.trans h5) (h6.trans_le (step_le hq h4 h2)))

/-! ### The bad event -/

/-- x is the first near cell from s on. -/
def First (b : ℝ) (e : ℕ → ℝ) (s x : ℕ) : Prop := Near b e x ∧ ∀ y, s ≤ y → y < x → ¬ Near b e y

/-- Among the multiples of j in [a,a+w], e has a value above b and a value below -b. -/
def Both (b : ℝ) (e : ℕ → ℝ) (j a w : ℕ) : Prop :=
  (∃ y, (a ≤ y ∧ y ≤ a+w ∧ j ∣ y) ∧ b < e y) ∧ ∃ y, (a ≤ y ∧ y ≤ a+w ∧ j ∣ y) ∧ e y < -b

/-- x is the first near cell in the i-th interval of w cells, and in the next w cells e does not
reach both sides. -/
def Miss (b : ℝ) (e : ℕ → ℝ) (j w m i x : ℕ) : Prop :=
  (i*w ≤ x ∧ x < (i+1)*w ∧ x+1+w ≤ m) ∧ First b e (i*w) x ∧ ¬ Both b e j (x+1) w

/-- The event of Lemma E on m cells. -/
def Bad (b : ℝ) (e : ℕ → ℝ) (j w m : ℕ) : Prop :=
  (∃ x, x < m ∧ Near b e x) ∧
    ((∃ i x, Miss b e j w m i x) ∨ ∃ y, y < m ∧ b < |e (y+1) - e y|)

theorem Near.congr {e' : ℕ → ℝ} (h : ∀ x ≤ m, e x = e' x) (hx : x < m) :
    Near b e x ↔ Near b e' x := by
  rw [Near, Near, h x hx.le, h (x+1) hx]

theorem Bad.congr {e' : ℕ → ℝ} (h : ∀ x ≤ m, e x = e' x) (hb : Bad b e j w m) :
    Bad b e' j w m := by
  obtain ⟨⟨x, h1, h2⟩, h3⟩ := hb
  refine ⟨⟨x, h1, (Near.congr h h1).1 h2⟩, ?_⟩
  rcases h3 with ⟨i, x, h4, ⟨h5, h6⟩, h7⟩ | ⟨y, h4, h5⟩
  · refine .inl ⟨i, x, h4, ⟨(Near.congr h (by omega)).1 h5, fun y h8 h9 h10 =>
      h6 y h8 h9 ((Near.congr h (by omega)).2 h10)⟩, fun h8 => h7 ?_⟩
    obtain ⟨⟨y, h9, h10⟩, y', h11, h12⟩ := h8
    exact ⟨⟨y, h9, by rwa [h y (by omega)]⟩, y', h11, by rwa [h y' (by omega)]⟩
  · exact .inr ⟨y, h4, by rwa [← h y h4.le, ← h (y+1) h4]⟩

/-! ### Closeness -/

/-- A contact c outside the block [s,t] can be replaced by an end of the block. -/
theorem end_close {Z : Finset ℕ} {c a l : ℕ} (hs : s ∈ Z) (ht : t ∈ Z) (h1 : s ≤ x) (h2 : x < t)
    (h : s ≤ c → c < t → c ∈ Z) (h3 : a ≤ x) (h4 : x ≤ a + l) (h5 : a ≤ c) (h6 : c ≤ a + l) :
    ∃ y ∈ Z, x ≤ y + l ∧ y ≤ x + l := by
  rcases lt_or_ge c s with h7 | h7
  · exact ⟨s, hs, by omega, by omega⟩
  rcases lt_or_ge c t with h8 | h8
  · exact ⟨c, h h7 h8, by omega, by omega⟩
  · exact ⟨t, ht, by omega, by omega⟩

/-- Outside the bad event a near cell is close to a contact of each kind. -/
theorem near_close (hj : 0 < j) (hw : 0 < w) (hb : 0 ≤ b) (h : ¬ Bad b e j w m)
    (hu : ∀ x ≤ m, |u x| ≤ b) (h1 : s ≤ x) (h2 : x < t) (h3 : t ≤ m) (hx : Near b e x) :
    (∃ y ∈ zer (fun x => e x - u x) 1 s t, x ≤ y + 2*w ∧ y ≤ x + 2*w) ∧
      ∃ y ∈ zer e j s t, x ≤ y + 2*w ∧ y ≤ x + 2*w := by
  classical
  have hlo := Nat.div_mul_le_self x w
  have hhi : x < (x/w+1)*w := by have := Nat.lt_div_mul_add (a := x) hw; nlinarith
  have hex : ∃ y, x/w*w ≤ y ∧ Near b e y := ⟨x, hlo, hx⟩
  set y₀ := Nat.find hex with hy₀
  obtain ⟨h4, h5⟩ := Nat.find_spec hex
  rw [← hy₀] at h4 h5
  have h6 : y₀ ≤ x := Nat.find_min' hex ⟨hlo, hx⟩
  have h7 : x < y₀ + w := by nlinarith
  have hf : First b e (x/w*w) y₀ := ⟨h5, fun y h8 h9 h10 => Nat.find_min hex h9 ⟨h8, h10⟩⟩
  rcases lt_or_ge m (y₀+1+w) with h8 | h8
  · exact ⟨⟨t, mem_zer_step.2 (.inr (.inl rfl)), by omega, by omega⟩,
      t, mem_zer_step.2 (.inr (.inl rfl)), by omega, by omega⟩
  have h9 : Both b e j (y₀+1) w := by
    by_contra h9
    exact h ⟨⟨x, by omega, hx⟩, .inl ⟨x/w, y₀, ⟨h4, h6.trans_lt hhi, h8⟩, hf, h9⟩⟩
  obtain ⟨⟨y, ⟨a1, a2, a3⟩, a4⟩, y', ⟨b1, b2, b3⟩, b4⟩ := h9
  -- two points in order, with values of e on the two sides of [-b,b]
  obtain ⟨c, c', k1, k2, k3, k4, k5, k6, k7⟩ : ∃ c c', y₀+1 ≤ c ∧ c' ≤ y₀+1+w ∧ c < c' ∧ j ∣ c ∧
      j ∣ c' ∧ e c * e c' ≤ 0 ∧ (e c - u c) * (e c' - u c') ≤ 0 := by
    have u1 := abs_le.1 (hu y (by omega))
    have u2 := abs_le.1 (hu y' (by omega))
    have e1 : e y * e y' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have e2 : (e y - u y) * (e y' - u y') ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    rcases lt_trichotomy y y' with h10 | h10 | h10
    · exact ⟨y, y', a1, b2, h10, a3, b3, e1, e2⟩
    · rw [h10] at a4; linarith
    · exact ⟨y', y, b1, a2, h10, b3, a3, by rwa [mul_comm], by rwa [mul_comm]⟩
  obtain ⟨z, l1, l2, -, l3⟩ := exists_cross (e := fun x => e x - u x) one_pos (one_dvd c)
    (one_dvd c') k3 k7
  obtain ⟨z', n1, n2, n3, n4⟩ := exists_cross hj k4 k5 k3 k6
  constructor
  · exact end_close (a := y₀) (c := z) (mem_zer_step.2 (.inl rfl))
      (mem_zer_step.2 (.inr (.inl rfl))) h1 h2
      (fun h10 h11 => mem_zer_step.2 (.inr (.inr ⟨⟨h10, h11⟩, one_dvd _, l3⟩))) h6
      (by omega) (by omega) (by omega)
  · exact end_close (a := y₀) (c := z') (mem_zer_step.2 (.inl rfl))
      (mem_zer_step.2 (.inr (.inl rfl))) h1 h2
      (fun h10 h11 => mem_zer_step.2 (.inr (.inr ⟨⟨h10, h11⟩, n3, n4⟩))) h6
      (by omega) (by omega) (by omega)

/-- **Lemma E(b).** Outside the bad event the two sets of contacts are close. -/
theorem close_of_not_bad (hd : 0 < d) (hj : 0 < j) (hw : 0 < w) (hjw : j ≤ w) (hb : 0 ≤ b)
    (h : ¬ Bad b e j w m) (hu : ∀ x ≤ m, |u x| ≤ b) (ht : t ≤ m) (hjt : j ∣ t)
    (hr : 4*w*d ≤ r) : Close d r (zer (fun x => e x - u x) 1 s t) (zer e j s t) := by
  have key {x y : ℕ} (h1 : x ≤ y + 4*w) (h2 : y ≤ x + 4*w) : |(x:ℝ) - y| * d ≤ r := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hd.le) hr
    have h3 : (x:ℝ) ≤ y + 4*w := by exact_mod_cast h1
    have h4 : (y:ℝ) ≤ x + 4*w := by exact_mod_cast h2
    rw [abs_le]; constructor <;> linarith
  constructor
  · intro x hx
    rcases mem_zer_step.1 hx with rfl | rfl | ⟨⟨h1, h2⟩, -, h3⟩
    · exact ⟨x, mem_zer_step.2 (.inl rfl), key (by omega) (by omega)⟩
    · exact ⟨x, mem_zer_step.2 (.inr (.inl rfl)), key (by omega) (by omega)⟩
    · have h4 := near_of_cross (hu x (by omega)) (hu (x+1) (by omega)) h3
      obtain ⟨-, y, hy, h5, h6⟩ := near_close hj hw hb h hu h1 h2 ht h4
      exact ⟨y, hy, key (by omega) (by omega)⟩
  · intro x hx
    rcases mem_zer_step.1 hx with rfl | rfl | ⟨⟨h1, h2⟩, h7, h3⟩
    · exact ⟨x, mem_zer_step.2 (.inl rfl), key (by omega) (by omega)⟩
    · exact ⟨x, mem_zer_step.2 (.inr (.inl rfl)), key (by omega) (by omega)⟩
    · obtain ⟨x', h8, h9, h4⟩ := exists_near hb (Nat.lt_add_of_pos_right hj) h3
      have h10 := step_le hjt h7 h2
      obtain ⟨⟨y, hy, h5, h6⟩, -⟩ := near_close hj hw hb h hu (h1.trans h8) (by omega) ht h4
      exact ⟨y, hy, key (by omega) (by omega)⟩

/-! ### Measurability -/

section
variable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℕ → ℝ}

theorem near_meas (h : ∀ x, Measurable fun ω => f ω x) (b : ℝ) (x : ℕ) :
    Measurable fun ω => Near b (f ω) x := by
  have h1 (x : ℕ) : Measurable fun ω => b < f ω x :=
    measurableSet_setOfPred.1 (measurableSet_lt measurable_const (h x))
  have h2 (x : ℕ) : Measurable fun ω => f ω x < -b :=
    measurableSet_setOfPred.1 (measurableSet_lt (h x) measurable_const)
  exact ((h1 x).and (h1 (x+1))).not.and ((h2 x).and (h2 (x+1))).not

theorem first_meas (h : ∀ x, Measurable fun ω => f ω x) (b : ℝ) (s x : ℕ) :
    Measurable fun ω => First b (f ω) s x :=
  (near_meas h b x).and (Measurable.forall fun y => measurable_const.imp
    (measurable_const.imp (near_meas h b y).not))

theorem both_meas (h : ∀ x, Measurable fun ω => f ω x) (b : ℝ) (j a w : ℕ) :
    Measurable fun ω => Both b (f ω) j a w :=
  (Measurable.exists fun y => measurable_const.and
    (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (h y)))).and
  (Measurable.exists fun y => measurable_const.and
    (measurableSet_setOfPred.1 (measurableSet_lt (h y) measurable_const)))

theorem bad_meas (h : ∀ x, Measurable fun ω => f ω x) (b : ℝ) (j w m : ℕ) :
    MeasurableSet {ω | Bad b (f ω) j w m} := by
  refine measurableSet_setOfPred.2 ((Measurable.exists fun x => measurable_const.and
    (near_meas h b x)).and (Measurable.or ?_ ?_))
  · exact Measurable.exists fun i => Measurable.exists fun x =>
      measurable_const.and ((first_meas h b _ x).and (both_meas h b j _ w).not)
  · exact Measurable.exists fun y => measurable_const.and (measurableSet_setOfPred.1
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp ((h (y+1)).sub (h y)))))

end

end OracleCount.PriceLimit
