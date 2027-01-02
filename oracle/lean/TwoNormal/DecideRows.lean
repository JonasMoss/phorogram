module

public import TwoNormal.TieRelief
import Mathlib.Tactic

/-!
# Rows of real places near the bump

`relief` is a supremum over rows of rational places with the counts `below`. A chain of knots in the
zone has real places, and at an observation the count can be one more. `rgain_le`: such a chain
gains at most `relief`. Each knot is a limit of rational places with the same count, from the left
if its count is `below`, and from the right otherwise. `exists_row`: some row gains nearly `relief`.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TwoNormal.Decide
open CantorBins
open FreeCuts (below upto)

variable {n m : ℕ} {p t : ℝ} {k : ℕ} {Y : Fin m → ℝ}

/-- The place `t` in units of the width of the bump. -/
def unit (n : ℕ) (p t : ℝ) : ℝ := (t - 1 / 2) * p / θ n

/-- `step` for real places and given counts. -/
def rstep (n : ℕ) (p : ℝ) (a b : ℝ × ℕ) : ℝ :=
  let M := n * θ n
  let y := (b.2 : ℝ) - a.2 - M * (unit n p b.1 - unit n p a.1)
  let x := √M * ∫ t in unit n p a.1..unit n p b.1, Bumps.bump t
  y * (2 * x - y) / (M * (unit n p b.1 - unit n p a.1))

/-- The gain of a chain of knots. -/
def rgain (n : ℕ) (p : ℝ) : List (ℝ × ℕ) → ℝ
  | a :: b :: l => rstep n p a b + rgain n p (b :: l)
  | _ => 0

theorem unit_place (hθ : 0 < θ n) (hp : 0 < p) (u : ℝ) : unit n p (1 / 2 + u * θ n / p) = u := by
  unfold unit; field_simp; ring

theorem place_unit (hθ : 0 < θ n) (hp : 0 < p) (t : ℝ) : 1 / 2 + unit n p t * θ n / p = t := by
  unfold unit; field_simp; ring

theorem unit_lt (hθ : 0 < θ n) (hp : 0 < p) {s t : ℝ} : unit n p s < unit n p t ↔ s < t := by
  unfold unit
  rw [div_lt_div_iff_of_pos_right hθ, mul_lt_mul_iff_left₀ hp, sub_lt_sub_iff_right]

/-- The zone in units of the width of the bump. -/
theorem reach_unit (hθ : 0 < θ n) (hp : 0 < p) :
    unit n p (1 / 2 + reach n p) = θ n ^ (-(3 / 4) : ℝ) ∧
      unit n p (1 / 2 - reach n p) = -θ n ^ (-(3 / 4) : ℝ) := by
  have h : reach n p * p / θ n = θ n ^ (-(3 / 4) : ℝ) := by
    rw [reach, div_mul_cancel₀ _ hp.ne', div_eq_iff hθ.ne']
    nth_rw 3 [← Real.rpow_one (θ n)]
    rw [← Real.rpow_add hθ]; norm_num
  constructor
  · rw [← h]; unfold unit; ring
  · rw [← h]; unfold unit; ring

/-- A row of rational places is a chain. -/
theorem gain_eq (hθ : 0 < θ n) (hp : 0 < p) (Y : Fin m → ℝ) : ∀ l : List ℚ, gain n p Y l =
    rgain n p (l.map fun u : ℚ => (1 / 2 + u * θ n / p, below Y (1 / 2 + u * θ n / p)))
  | [] => rfl
  | [_] => rfl
  | u :: v :: l => by
    rw [gain, gain_eq hθ hp Y (v :: l)]
    simp only [List.map_cons, rgain, rstep, unit_place hθ hp, step]

theorem relief_nonneg (n : ℕ) (p : ℝ) (Y : Fin m → ℝ) : 0 ≤ relief n p Y := (relief_mem n p Y).1

theorem bdd_gain (n : ℕ) (p : ℝ) (Y : Fin m → ℝ) :
    BddAbove (range fun l : Rows n => gain n p Y l) := gain_bdd n p Y

/-- Some row gains nearly the greatest gain. -/
theorem exists_row (n : ℕ) (p : ℝ) (Y : Fin m → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ l ∈ Rows n, relief n p Y - ε < gain n p Y l := by
  have : Nonempty (Rows n) := ⟨⟨[], List.Pairwise.nil, by simp⟩⟩
  obtain ⟨l, hl⟩ := exists_lt_of_lt_ciSup (show relief n p Y - ε < ⨆ l : Rows n, gain n p Y l from
    sub_lt_self _ hε)
  exact ⟨l, l.2, hl⟩

/-- Counts close to a place, from the left. -/
theorem below_left {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 t)) (h : ∀ j, g j < t) :
    ∀ᶠ j in atTop, below Y (g j) = below Y t := by
  have h1 : ∀ᶠ j in atTop, ∀ i, Y i < t → Y i < g j := eventually_all.2 fun i => by
    by_cases hi : Y i < t
    · exact (hg.eventually_const_lt hi).mono fun _ h _ => h
    · exact .of_forall fun _ h => absurd h hi
  filter_upwards [h1] with j hj
  unfold below; congr 1; ext i
  simpa using ⟨fun hi => hi.trans (h j), hj i⟩

/-- Counts close to a place, from the right. -/
theorem below_right {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 t)) (h : ∀ j, t < g j) :
    ∀ᶠ j in atTop, below Y (g j) = upto Y t := by
  have h1 : ∀ᶠ j in atTop, ∀ i, t < Y i → g j < Y i := eventually_all.2 fun i => by
    by_cases hi : t < Y i
    · exact (hg.eventually_lt_const hi).mono fun _ h _ => h
    · exact .of_forall fun _ h => absurd h hi
  filter_upwards [h1] with j hj
  unfold below upto; congr 1; ext i
  simpa using ⟨fun hi => not_lt.1 fun h' => (hj i h').not_gt hi, fun hi => hi.trans_lt (h j)⟩

theorem upto_of_ne (h : ∀ i, Y i ≠ t) : upto Y t = below Y t := by
  unfold below upto; congr 1; ext i
  simpa using ⟨fun h1 => lt_of_le_of_ne h1 (h i), le_of_lt⟩

/-- **A knot in the zone** is a limit of rational places with the same count. -/
theorem approach (hθ : 0 < θ n) (hp : 0 < p) (hY : Function.Injective Y)
    (hl : ∀ i, Y i ≠ 1 / 2 - reach n p) (hr : ∀ i, Y i ≠ 1 / 2 + reach n p)
    (ht : t ∈ Icc (1 / 2 - reach n p) (1 / 2 + reach n p)) (h1 : below Y t ≤ k)
    (h2 : k ≤ upto Y t) : ∃ q : ℕ → ℚ, Tendsto (fun j => (q j : ℝ)) atTop (𝓝 (unit n p t)) ∧
      ∀ᶠ j in atTop, |(q j : ℝ)| ≤ θ n ^ (-(3 / 4) : ℝ) ∧
        below Y (1 / 2 + q j * θ n / p) = k := by
  obtain ⟨e1, e2⟩ := reach_unit hθ hp
  have hw : 0 < reach n p := by unfold reach; positivity
  have mono {s t : ℝ} (h : s ≤ t) : unit n p s ≤ unit n p t := by unfold unit; gcongr
  have b1 := mono ht.1
  have b2 := mono ht.2
  rw [e2] at b1
  rw [e1] at b2
  have lim {q : ℕ → ℚ} (h : Tendsto (fun j => (q j : ℝ)) atTop (𝓝 (unit n p t))) :
      Tendsto (fun j => 1 / 2 + (q j : ℝ) * θ n / p) atTop (𝓝 t) := by
    have := ((h.mul_const (θ n)).div_const p).const_add (1 / 2)
    rwa [place_unit hθ hp] at this
  have cases : (1 / 2 - reach n p < t ∧ k = below Y t) ∨
      (t < 1 / 2 + reach n p ∧ k = upto Y t) := by
    have h3 := FreeCuts.upto_le_succ hY t
    rcases (show k = below Y t ∨ k = upto Y t by omega) with h | h
    · rcases ht.1.eq_or_lt with h4 | h4
      · exact .inr ⟨by linarith, by rw [h, upto_of_ne (h4 ▸ hl)]⟩
      · exact .inl ⟨h4, h⟩
    · rcases ht.2.eq_or_lt with h4 | h4
      · exact .inl ⟨by linarith, by rw [h, upto_of_ne (h4 ▸ hr)]⟩
      · exact .inr ⟨h4, h⟩
  rcases cases with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
  · obtain ⟨q, -, q1, q2⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto Rat.cast_mono
      (unit n p t)
    have h4 : -θ n ^ (-(3 / 4) : ℝ) < unit n p t := by rw [← e2]; exact (unit_lt hθ hp).2 h3
    have side (j : ℕ) : 1 / 2 + (q j : ℝ) * θ n / p < t := by
      rw [← unit_lt hθ hp, unit_place hθ hp]; exact q1 j
    refine ⟨q, q2, ?_⟩
    filter_upwards [q2.eventually_const_lt h4, below_left (Y := Y) (lim q2) side]
      with j h5 h6
    exact ⟨abs_le.2 ⟨h5.le, (q1 j).le.trans b2⟩, h6⟩
  · obtain ⟨q, -, q1, q2⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto Rat.cast_mono
      (unit n p t)
    have h4 : unit n p t < θ n ^ (-(3 / 4) : ℝ) := by rw [← e1]; exact (unit_lt hθ hp).2 h3
    have side (j : ℕ) : t < 1 / 2 + (q j : ℝ) * θ n / p := by
      rw [← unit_lt hθ hp, unit_place hθ hp]; exact q1 j
    refine ⟨q, q2, ?_⟩
    filter_upwards [q2.eventually_lt_const h4, below_right (Y := Y) (lim q2) side]
      with j h5 h6
    exact ⟨abs_le.2 ⟨b1.trans (q1 j).le, h5.le⟩, h6⟩

/-- One step is continuous in the places. -/
theorem step_tendsto (hθ : 0 < θ n) (hp : 0 < p) {a b : ℝ × ℕ} (hab : a.1 < b.1) {q r : ℕ → ℚ}
    (hq : Tendsto (fun j => (q j : ℝ)) atTop (𝓝 (unit n p a.1)))
    (hr : Tendsto (fun j => (r j : ℝ)) atTop (𝓝 (unit n p b.1)))
    (ha : ∀ᶠ j in atTop, below Y (1 / 2 + q j * θ n / p) = a.2)
    (hb : ∀ᶠ j in atTop, below Y (1 / 2 + r j * θ n / p) = b.2) :
    Tendsto (fun j => step n p Y (q j) (r j)) atTop (𝓝 (rstep n p a b)) := by
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [θ] at hθ
    · exact_mod_cast h
  have hi (u v : ℝ) : IntervalIntegrable Bumps.bump volume u v :=
    Bumps.bump_smooth.continuous.intervalIntegrable _ _
  have hI : Continuous fun v => ∫ t in (0 : ℝ)..v, Bumps.bump t :=
    intervalIntegral.continuous_primitive hi 0
  have hF := ((hI.tendsto _).comp hr).sub ((hI.tendsto _).comp hq)
  have e (u v : ℝ) : (∫ t in (0 : ℝ)..v, Bumps.bump t) - ∫ t in (0 : ℝ)..u, Bumps.bump t =
      ∫ t in u..v, Bumps.bump t :=
    intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)
  simp only [Function.comp_def, e] at hF
  have hD := hr.sub hq
  have hy := (hD.const_mul (n * θ n)).const_sub ((b.2 : ℝ) - a.2)
  have hg : unit n p b.1 - unit n p a.1 ≠ 0 := (sub_pos.2 ((unit_lt hθ hp).2 hab)).ne'
  have := (hy.mul (((hF.const_mul √(n * θ n)).const_mul 2).sub hy)).div
    (hD.const_mul (n * θ n)) (by positivity)
  refine this.congr' ?_
  filter_upwards [ha, hb] with j h1 h2
  simp only [step, h1, h2, Pi.div_apply]

/-- **A chain of knots in the zone gains at most `relief`.** -/
theorem rgain_le (hθ : 0 < θ n) (hp : 0 < p) (hY : Function.Injective Y)
    (hl : ∀ i, Y i ≠ 1 / 2 - reach n p) (hr : ∀ i, Y i ≠ 1 / 2 + reach n p) {l : List (ℝ × ℕ)}
    (h1 : l.Pairwise (·.1 < ·.1))
    (h2 : ∀ a ∈ l, a.1 ∈ Icc (1 / 2 - reach n p) (1 / 2 + reach n p))
    (h3 : ∀ a ∈ l, below Y a.1 ≤ a.2 ∧ a.2 ≤ upto Y a.1) : rgain n p l ≤ relief n p Y := by
  have h4 : ∀ a ∈ l, ∃ q : ℕ → ℚ, Tendsto (fun j => (q j : ℝ)) atTop (𝓝 (unit n p a.1)) ∧
      ∀ᶠ j in atTop, |(q j : ℝ)| ≤ θ n ^ (-(3 / 4) : ℝ) ∧
        below Y (1 / 2 + q j * θ n / p) = a.2 := fun a ha =>
    approach hθ hp hY hl hr (h2 a ha) (h3 a ha).1 (h3 a ha).2
  choose! q q1 q2 using h4
  have hfin := l.finite_toSet
  have g1 : ∀ᶠ j in atTop, ∀ a ∈ l, |(q a j : ℝ)| ≤ θ n ^ (-(3 / 4) : ℝ) :=
    (eventually_all_finite hfin).2 fun a ha => (q2 a ha).mono fun _ h => h.1
  have g2 : ∀ᶠ j in atTop, ∀ a ∈ l, ∀ b ∈ l, a.1 < b.1 → q a j < q b j :=
    (eventually_all_finite hfin).2 fun a ha => (eventually_all_finite hfin).2 fun b hb => by
      by_cases hab : a.1 < b.1
      · filter_upwards [(q1 a ha).eventually_lt (q1 b hb) ((unit_lt hθ hp).2 hab)] with j h _
        exact_mod_cast h
      · exact .of_forall fun _ h => absurd h hab
  have g3 : ∀ l' : List (ℝ × ℕ), l'.Pairwise (·.1 < ·.1) → (∀ a ∈ l', a ∈ l) →
      Tendsto (fun j => gain n p Y (l'.map (q · j))) atTop (𝓝 (rgain n p l')) := by
    intro l' hl' hs
    induction l' with
    | nil => exact tendsto_const_nhds
    | cons a l' ih =>
      cases l' with
      | nil => exact tendsto_const_nhds
      | cons b l' =>
        rw [List.pairwise_cons] at hl'
        have ma := hs a (by simp)
        have mb := hs b (by simp)
        exact (step_tendsto hθ hp (hl'.1 b (by simp)) (q1 a ma) (q1 b mb)
          ((q2 a ma).mono fun _ h => h.2) ((q2 b mb).mono fun _ h => h.2)).add
            (ih hl'.2 fun c hc => hs c (List.mem_cons_of_mem _ hc))
  refine le_of_tendsto (g3 l h1 fun _ h => h) ?_
  filter_upwards [g1, g2] with j h5 h6
  refine gain_le_relief Y ⟨List.pairwise_map.2 (h1.imp_of_mem fun ha hb hab => h6 _ ha _ hb hab),
    fun u hu => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
  exact h5 a ha

end TwoNormal.Decide
