module

public import TautString.Hist
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Extra cuts in a bin of the string do not lower the loss

Theorem 1' of section 1 of oracle/notes/raw-trees.md. Take a bin of the taut string where the string
turns up at both ends, and let f be nondecreasing on it. Then no finite set of extra cuts lowers the
integrated squared error on the bin, for any sample (`string_no_cut`). An observation at a new cut may
go to either side. `string_no_cut_down` is the case where the string turns down and f is
nonincreasing.

A point (x,s) stands for a cut at x with the share s of the sample to its left. -/

open MeasureTheory Set
@[expose] public section
namespace OracleCount.StringTree
open TautString GeneralPilot

variable {f : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {ε α : ℝ} {B : Bins} {v : ℝ × ℝ → ℝ}

/-- The histogram between the points l and r with cuts cs. -/
noncomputable def cutHist : ℝ × ℝ → List (ℝ × ℝ) → ℝ × ℝ → ℝ → ℝ
  | l, [], r, _ => (r.2 - l.2) / (r.1 - l.1)
  | l, c :: cs, r, x => if x ≤ c.1 then (c.2 - l.2) / (c.1 - l.1) else cutHist c cs r x

/-- A finite set of cuts strictly between a and c, from left to right. Each observation at a cut goes
to one of its sides. -/
structure Cuts (X : Fin n → ℝ) (a : ℝ) (cs : List (ℝ × ℝ)) (c : ℝ) : Prop where
  sorted : (a :: (cs.map Prod.fst ++ [c])).Pairwise (· < ·)
  share : ∀ p ∈ cs, loCdf X p.1 ≤ p.2 ∧ p.2 ≤ upCdf X p.1

/-- The loss with height H on one bin. -/
theorem piece {u w : ℝ} (h1 : IntervalIntegrable f volume u w)
    (h2 : IntervalIntegrable (fun x => f x ^ 2) volume u w) (H : ℝ) :
    IntervalIntegrable (fun x => (H - f x)^2) volume u w ∧
    ∫ x in u..w, (H - f x)^2 = (∫ x in u..w, f x ^ 2) + H^2 * (w-u) - 2*H * ∫ x in u..w, f x := by
  have e : (fun x => (H - f x)^2) = fun x => H^2 - 2*H * f x + f x ^ 2 := by ext x; ring
  rw [e]
  refine ⟨(intervalIntegrable_const.sub (h1.const_mul _)).add h2, ?_⟩
  rw [intervalIntegral.integral_add (intervalIntegrable_const.sub (h1.const_mul _)) h2,
    intervalIntegral.integral_sub intervalIntegrable_const (h1.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

/-- Compare a histogram with the constant α. T is the height of a point above the line with slope α
through the last point r. If T ≥ 0 at all cuts, the difference of the losses is at least
2 T(l) (f(l) - α). At the start of a bin T = 0. -/
theorem compare {r : ℝ × ℝ} (cs : List (ℝ × ℝ)) : ∀ l : ℝ × ℝ,
    (l.1 :: (cs.map Prod.fst ++ [r.1])).Pairwise (· < ·) → MonotoneOn f (Icc l.1 r.1) →
    (∀ p ∈ cs, 0 ≤ p.2 - (r.2 + α * (p.1 - r.1))) → 0 ≤ l.2 - (r.2 + α * (l.1 - r.1)) →
    IntervalIntegrable (fun x => (cutHist l cs r x - f x)^2) volume l.1 r.1 ∧
    (∫ x in l.1..r.1, (α - f x)^2) + 2 * (l.2 - (r.2 + α * (l.1 - r.1))) * (f l.1 - α) ≤
      ∫ x in l.1..r.1, (cutHist l cs r x - f x)^2 := by
  -- one bin from l to c
  have one (l c : ℝ × ℝ) (hlc : l.1 < c.1) (hf : MonotoneOn f (Icc l.1 c.1))
      (h0 : 0 ≤ l.2 - (r.2 + α * (l.1 - r.1))) (h1 : 0 ≤ c.2 - (r.2 + α * (c.1 - r.1))) :
      IntervalIntegrable (fun x => ((c.2 - l.2) / (c.1 - l.1) - f x)^2) volume l.1 c.1 ∧
      IntervalIntegrable (fun x => (α - f x)^2) volume l.1 c.1 ∧
      (∫ x in l.1..c.1, (α - f x)^2) + 2 * (l.2 - (r.2 + α * (l.1 - r.1))) * (f l.1 - α) ≤
        (∫ x in l.1..c.1, ((c.2 - l.2) / (c.1 - l.1) - f x)^2) +
          2 * (c.2 - (r.2 + α * (c.1 - r.1))) * (f c.1 - α) := by
    have hu : uIcc l.1 c.1 = Icc l.1 c.1 := uIcc_of_le hlc.le
    have i1 : IntervalIntegrable f volume l.1 c.1 :=
      MonotoneOn.intervalIntegrable (by rwa [hu])
    have i2 : IntervalIntegrable (fun x => f x ^ 2) volume l.1 c.1 := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlc.le]
      exact (hf.memLp_isCompact isCompact_Icc).integrable_sq
    obtain ⟨a1, a2⟩ := piece i1 i2 ((c.2 - l.2) / (c.1 - l.1))
    obtain ⟨b1, b2⟩ := piece i1 i2 α
    refine ⟨a1, b1, ?_⟩
    rw [a2, b2]
    have d0 : 0 < c.1 - l.1 := sub_pos.mpr hlc
    have m1 : f l.1 * (c.1 - l.1) ≤ ∫ x in l.1..c.1, f x := by
      have := intervalIntegral.integral_mono_on hlc.le intervalIntegrable_const i1
        (f := fun _ => f l.1) fun x hx => hf ⟨le_rfl, hlc.le⟩ hx hx.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at this; linarith
    have m2 : ∫ x in l.1..c.1, f x ≤ f c.1 * (c.1 - l.1) := by
      have := intervalIntegral.integral_mono_on hlc.le i1 intervalIntegrable_const
        (g := fun _ => f c.1) fun x hx => hf hx ⟨hlc.le, le_rfl⟩ hx.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at this; linarith
    set F := ∫ x in l.1..c.1, f x
    set d := c.1 - l.1 with hd
    obtain ⟨μ, hμ⟩ : ∃ μ, F = μ * d := ⟨F / d, by field_simp⟩
    rw [hμ] at m1 m2 ⊢
    have n1 : f l.1 ≤ μ := le_of_mul_le_mul_right m1 d0
    have n2 : μ ≤ f c.1 := le_of_mul_le_mul_right m2 d0
    set T0 := l.2 - (r.2 + α * (l.1 - r.1)) with hT0
    set T1 := c.2 - (r.2 + α * (c.1 - r.1)) with hT1
    obtain ⟨β, hβ⟩ : ∃ β, (c.2 - l.2) / d = α + β := ⟨(c.2 - l.2) / d - α, by ring⟩
    have hβ' : T1 - T0 = β * d := by
      rw [div_eq_iff d0.ne'] at hβ
      rw [hT0, hT1]; linarith
    rw [hβ]
    have p1 := mul_nonneg h0 (sub_nonneg.mpr n1)
    have p2 := mul_nonneg h1 (sub_nonneg.mpr n2)
    have p3 : 0 ≤ β^2 * d := by positivity
    have e : (α+β)^2*d - 2*(α+β)*(μ*d) - (α^2*d - 2*α*(μ*d)) = β^2*d + 2*(T1-T0)*(α-μ) := by
      rw [hβ']; ring
    linarith
  induction cs with
  | nil =>
    intro l hs hf _ h0
    have hlr : l.1 < r.1 := by simpa using hs
    obtain ⟨a1, -, a3⟩ := one l r hlr hf h0 (by simp)
    exact ⟨a1, by simpa [cutHist] using a3⟩
  | cons c cs ih =>
    intro l hs hf hT h0
    simp only [List.map_cons, List.cons_append] at hs
    have hs2 := List.pairwise_cons.mp hs
    have hlc : l.1 < c.1 := hs2.1 _ (by simp)
    have hcr : c.1 < r.1 := (List.pairwise_cons.mp hs2.2).1 _ (by simp)
    have h1 := hT c (by simp)
    obtain ⟨a1, a2, a3⟩ := one l c hlc (hf.mono (Icc_subset_Icc le_rfl hcr.le)) h0 h1
    obtain ⟨b1, b2⟩ := ih c hs2.2 (hf.mono (Icc_subset_Icc hlc.le le_rfl))
      (fun p hp => hT p (by simp [hp])) h1
    have hf' := hf.mono (Icc_subset_Icc hlc.le le_rfl)
    have b3 : IntervalIntegrable (fun x => (α - f x)^2) volume c.1 r.1 := by
      refine (piece (MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le hcr.le])) ?_ α).1
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hcr.le]
      exact (hf'.memLp_isCompact isCompact_Icc).integrable_sq
    have e1 : ∀ x ∈ uIoc l.1 c.1, ((c.2 - l.2) / (c.1 - l.1) - f x)^2 =
        (cutHist l (c::cs) r x - f x)^2 := by
      intro x hx
      rw [uIoc_of_le hlc.le] at hx
      rw [cutHist, ite_eq_left hx.2]
    have e2 : ∀ x ∈ uIoc c.1 r.1, (cutHist c cs r x - f x)^2 =
        (cutHist l (c::cs) r x - f x)^2 := by
      intro x hx
      rw [uIoc_of_le hcr.le] at hx
      rw [cutHist, ite_eq_right hx.1.not_ge]
    have j1 := a1.congr e1
    have j2 := b1.congr e2
    refine ⟨j1.trans j2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals j1 j2,
      ← intervalIntegral.integral_add_adjacent_intervals a2 b3,
      ← intervalIntegral.integral_congr_ae (ae_of_all _ e1),
      ← intervalIntegral.integral_congr_ae (ae_of_all _ e2)]
    linarith

theorem cutHist_neg (r : ℝ × ℝ) (cs : List (ℝ × ℝ)) : ∀ (l : ℝ × ℝ) (x : ℝ),
    cutHist (l.1, -l.2) (cs.map fun p => (p.1, -p.2)) (r.1, -r.2) x = -cutHist l cs r x := by
  induction cs with
  | nil => intro l x; simp only [List.map_nil, cutHist]; ring
  | cons c cs ih =>
    intro l x
    simp only [List.map_cons, cutHist]
    split_ifs
    · ring
    · exact ih c x

/-- The neighbours of a bin in terms of the knots. -/
theorem neighbours {m : ℕ} {t w : ℕ → ℝ} {L U S : ℝ → ℝ} (T : Taut L U S ε m t w)
    (hB' : ∀ e ∈ B, ∃ i < m, e = (t i, t (i+1))) {e₀ e e₁ : ℝ × ℝ} (h₀ : e₀ ∈ B) (he : e ∈ B)
    (h₁ : e₁ ∈ B) (j₀ : e₀.2 = e.1) (j₁ : e.2 = e₁.1) : ∃ i, i+2 < m ∧ e₀ = (t i, t (i+1)) ∧
      e = (t (i+1), t (i+2)) ∧ e₁ = (t (i+2), t (i+3)) := by
  obtain ⟨i, hi, rfl⟩ := hB' _ h₀
  obtain ⟨j, hj, rfl⟩ := hB' _ he
  obtain ⟨k, hk, rfl⟩ := hB' _ h₁
  simp only at j₀ j₁
  have inj {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) (h : t a = t b) : a = b := by
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact absurd h ((T.lt a (by omega)).trans_le (T.mono h1)).ne
    · exact h1
    · exact absurd h ((T.lt b (by omega)).trans_le (T.mono h1)).ne'
  obtain rfl := inj (by omega) (by omega) j₀
  obtain rfl := inj (by omega) (by omega) j₁
  exact ⟨i, hk, rfl, rfl, rfl⟩

/-- On its bin e the string histogram has the height of e. -/
theorem taut_integral (hB : FreePartition B) {e : ℝ × ℝ} (he : e ∈ B) :
    ∫ x in e.1..e.2, (tautHist X B v x - f x)^2 =
      ∫ x in e.1..e.2, (tallMass X B v e / (e.2 - e.1) - f x)^2 :=
  intervalIntegral.integral_congr_Ioo_of_le (hB.proper e he).2.1.le fun x hx => by
    simp only [tautHist]; rw [stepFn_eq hB _ he ⟨hx.1.le, hx.2⟩]

/-- **No extra cut helps.** The string turns up at both ends of its bin e, and f is nondecreasing on
e. Cut the bin at any finite set of places, which may depend on the sample and on f. The loss on the
bin does not become smaller. -/
theorem string_no_cut (h : IsString X ε B v) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hn : 0 < n)
    (hε : 0 ≤ ε) {e₀ e e₁ : ℝ × ℝ} (h₀ : e₀ ∈ B) (he : e ∈ B) (h₁ : e₁ ∈ B) (j₀ : e₀.2 = e.1)
    (j₁ : e.2 = e₁.1) (v₀ : v e₀ < v e) (v₁ : v e < v e₁) (hf : MonotoneOn f (Icc e.1 e.2))
    {cs : List (ℝ × ℝ)} (hcs : Cuts X e.1 cs e.2) :
    ∫ x in e.1..e.2, (tautHist X B v x - f x)^2 ≤
      ∫ x in e.1..e.2, (cutHist (e.1, loCdf X e.1) cs (e.2, loCdf X e.2) x - f x)^2 := by
  obtain ⟨m, t, T, hB, hB'⟩ := h.taut hX hn hε
  rw [taut_integral h.part he]
  obtain ⟨i, hi, rfl, rfl, rfl⟩ := neighbours T hB' h₀ he h₁ j₀ j₁
  have a1 : path B v (t (i+1)) = loCdf X (t (i+1)) + ε := by
    rcases T.turn i (by omega) with h2 | h2
    · exact h2.2
    · exact absurd h2.1 v₀.not_gt
  have a2 : path B v (t (i+2)) = loCdf X (t (i+2)) + ε := by
    rcases T.turn (i+1) (by omega) with h2 | h2
    · exact h2.2
    · exact absurd h2.1 v₁.not_gt
  have hm : tallMass X B v (t (i+1), t (i+2)) = loCdf X (t (i+2)) - loCdf X (t (i+1)) := by
    have := tallMass_eq T hX hB hB' (i := i+1) (by omega)
    rw [this]
    simp only [topR, topL, show i+1+1 ≠ m by omega, ite_false, Nat.succ_ne_zero,
      Nat.add_sub_cancel, v₀, ite_true, show ¬ v (t (i+1+1), t (i+1+1+1)) < v (t (i+1), t (i+1+1))
        from v₁.not_gt]
    rw [show i+1+1 = i+2 by omega, a1, a2]; ring
  have hlt : t (i+1) < t (i+2) := T.lt (i+1) (by omega)
  have hl := T.lin_sub (i := i+1) (by omega) (x := t (i+1)) (y := t (i+2)) ⟨le_rfl, hlt.le⟩
    ⟨hlt.le, le_rfl⟩
  have hv : tallMass X B v (t (i+1), t (i+2)) / (t (i+2) - t (i+1)) = v (t (i+1), t (i+2)) := by
    rw [hm, div_eq_iff (sub_pos.mpr hlt).ne']; linarith
  simp only [hv]
  have hz : loCdf X (t (i+1)) - (loCdf X (t (i+2)) +
      v (t (i+1), t (i+2)) * (t (i+1) - t (i+2))) = 0 := by linarith
  have := (compare (f := f) (α := v (t (i+1), t (i+2))) (r := (t (i+2), loCdf X (t (i+2)))) cs
    (t (i+1), loCdf X (t (i+1))) hcs.sorted hf (fun p hp => ?_) hz.ge).2
  · simp only [hz, mul_zero, zero_mul, add_zero] at this
    exact this
  · have hs := List.pairwise_cons.mp hcs.sorted
    have p1 : t (i+1) < p.1 := hs.1 _ (by simp only [List.mem_append, List.mem_map]; exact .inl ⟨p, hp, rfl⟩)
    have p2 : p.1 < t (i+2) := (List.pairwise_append.mp hs.2).2.2 _ (List.mem_map_of_mem hp) _ (by simp)
    have b1 := T.high p.1 ⟨(T.mem (i+1) (by omega)).1.trans p1.le, p2.le.trans (T.mem (i+2) (by omega)).2⟩
    have b2 := T.lin_sub (i := i+1) (by omega) (x := p.1) (y := t (i+2)) ⟨p1.le, p2.le⟩ ⟨hlt.le, le_rfl⟩
    have b3 := (hcs.share p hp).1
    simp only at b2 ⊢
    linarith

/-- **No extra cut helps, for nonincreasing f**, in a bin where the string turns down at both ends. -/
theorem string_no_cut_down (h : IsString X ε B v) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hn : 0 < n)
    (hε : 0 ≤ ε) {e₀ e e₁ : ℝ × ℝ} (h₀ : e₀ ∈ B) (he : e ∈ B) (h₁ : e₁ ∈ B) (j₀ : e₀.2 = e.1)
    (j₁ : e.2 = e₁.1) (v₀ : v e < v e₀) (v₁ : v e₁ < v e) (hf : AntitoneOn f (Icc e.1 e.2))
    {cs : List (ℝ × ℝ)} (hcs : Cuts X e.1 cs e.2) :
    ∫ x in e.1..e.2, (tautHist X B v x - f x)^2 ≤
      ∫ x in e.1..e.2, (cutHist (e.1, upCdf X e.1) cs (e.2, upCdf X e.2) x - f x)^2 := by
  obtain ⟨m, t, T, hB, hB'⟩ := h.taut hX hn hε
  rw [taut_integral h.part he]
  obtain ⟨i, hi, rfl, rfl, rfl⟩ := neighbours T hB' h₀ he h₁ j₀ j₁
  have a1 : path B v (t (i+1)) = upCdf X (t (i+1)) - ε := by
    rcases T.turn i (by omega) with h2 | h2
    · exact absurd h2.1 v₀.not_gt
    · exact h2.2
  have a2 : path B v (t (i+2)) = upCdf X (t (i+2)) - ε := by
    rcases T.turn (i+1) (by omega) with h2 | h2
    · exact absurd h2.1 v₁.not_gt
    · exact h2.2
  have hm : tallMass X B v (t (i+1), t (i+2)) = upCdf X (t (i+2)) - upCdf X (t (i+1)) := by
    have := tallMass_eq T hX hB hB' (i := i+1) (by omega)
    rw [this]
    simp only [topR, topL, show i+1+1 ≠ m by omega, ite_false, Nat.succ_ne_zero,
      Nat.add_sub_cancel, show v (t (i+1+1), t (i+1+1+1)) < v (t (i+1), t (i+1+1)) from v₁, ite_true,
      v₀.not_gt]
    rw [show i+1+1 = i+2 by omega, a1, a2]; ring
  have hlt : t (i+1) < t (i+2) := T.lt (i+1) (by omega)
  have hl := T.lin_sub (i := i+1) (by omega) (x := t (i+1)) (y := t (i+2)) ⟨le_rfl, hlt.le⟩
    ⟨hlt.le, le_rfl⟩
  have hv : tallMass X B v (t (i+1), t (i+2)) / (t (i+2) - t (i+1)) = v (t (i+1), t (i+2)) := by
    rw [hm, div_eq_iff (sub_pos.mpr hlt).ne']; linarith
  simp only [hv]
  have hz : -upCdf X (t (i+1)) - (-upCdf X (t (i+2)) +
      -v (t (i+1), t (i+2)) * (t (i+1) - t (i+2))) = 0 := by linarith
  have := (compare (f := fun x => -f x) (α := -v (t (i+1), t (i+2)))
    (r := (t (i+2), -upCdf X (t (i+2)))) (cs.map fun p => (p.1, -p.2))
    (t (i+1), -upCdf X (t (i+1))) (by simpa [Function.comp_def] using hcs.sorted) hf.neg
    (fun p hp => ?_) hz.ge).2
  · simp only [hz, mul_zero, zero_mul, add_zero] at this
    have e (x : ℝ) := cutHist_neg (t (i+2), upCdf X (t (i+2))) cs (t (i+1), upCdf X (t (i+1))) x
    simp only at e
    simp only [e] at this
    have sq (p q : ℝ) : (-p - -q)^2 = (p-q)^2 := by ring
    simpa only [sq] using this
  · obtain ⟨p, hq, rfl⟩ := List.mem_map.mp hp
    have hs := List.pairwise_cons.mp hcs.sorted
    have p1 : t (i+1) < p.1 := hs.1 _ (by simp only [List.mem_append, List.mem_map]; exact .inl ⟨p, hq, rfl⟩)
    have p2 : p.1 < t (i+2) := (List.pairwise_append.mp hs.2).2.2 _ (List.mem_map_of_mem hq) _ (by simp)
    have b1 := T.low p.1 ⟨(T.mem (i+1) (by omega)).1.trans p1.le, p2.le.trans (T.mem (i+2) (by omega)).2⟩
    have b2 := T.lin_sub (i := i+1) (by omega) (x := p.1) (y := t (i+2)) ⟨p1.le, p2.le⟩ ⟨hlt.le, le_rfl⟩
    have b3 := (hcs.share p hq).2
    simp only at b2 ⊢
    linarith

end OracleCount.StringTree
