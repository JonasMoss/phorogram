module

public import GridH1.StopCell
public import GridH1.LevelBound

/-! # Targets with a bound for the slope

`SlopeBound φ p` says that p moves by at most ∫ φ between any two points of [0,1]. Every absolutely
continuous p with |p'| ≤ φ is of this kind. For a pilot p = f + e with |e'| ≤ r take φ = |f'| + r.

For a best fit to p the bins next to a common knot satisfy the merging condition of p, and this
gives a condition in φ alone, `Loose`. So one deterministic set of chains serves all targets with
the same φ. This is formula (2) of `oracle/notes/grid-pilots.md`. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.PilotFine
open SharpRisk GridH1
variable {f g φ p : ℝ → ℝ} {n G m : ℕ} {X : Fin n → ℝ} {B : Bins} {l x y r : ℝ} {k : ℕ → ℕ}

/-- φ and its square are integrable on every interval. -/
structure SqInt (φ : ℝ → ℝ) : Prop where
  int : ∀ a b, IntervalIntegrable φ volume a b
  sq : ∀ a b, IntervalIntegrable (fun x => φ x ^ 2) volume a b

/-- p moves by at most the integral of φ. -/
def SlopeBound (φ p : ℝ → ℝ) : Prop :=
  ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → |p y - p x| ≤ ∫ z in x..y, φ z

theorem SlopeBound.osc (h : SlopeBound φ p) (hφ : SqInt φ) (h0 : 0 ≤ l) (hl : l ≤ x) (hxy : x ≤ y)
    (hr : y ≤ r) (h1 : r ≤ 1) : (p y - p x)^2 ≤ (r-l) * ∫ z in l..r, φ z ^ 2 := by
  have h2 : 0 ≤ ∫ z in l..r, φ z ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) fun _ => sq_nonneg _
  rcases hxy.eq_or_lt with rfl | hlt
  · rw [sub_self, zero_pow two_ne_zero]; exact mul_nonneg (by linarith) h2
  have h3 := h x y (h0.trans hl) hxy (hr.trans h1)
  calc (p y - p x)^2 = |p y - p x|^2 := (sq_abs _).symm
    _ ≤ (∫ z in x..y, φ z)^2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    _ ≤ (y-x) * ∫ z in x..y, φ z ^ 2 := integral_cauchy hlt (hφ.int _ _) (hφ.sq _ _)
    _ ≤ _ := mul_le_mul (by linarith) (intervalIntegral.integral_mono_interval hl hxy hr
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hφ.sq _ _))
        (intervalIntegral.integral_nonneg_of_forall hxy fun _ => sq_nonneg _) (by linarith)

theorem chord_le (hp : Continuous p) (h : SlopeBound φ p) (hφ : SqInt φ) (h0 : 0 ≤ l) (hlx : l < x)
    (hxr : x < r) (hr : r ≤ 1) :
    |chordDev p l x r| ≤ (x-l)*(r-x)/(r-l) * √((r-l) * ∫ z in l..r, φ z ^ 2) := by
  have h1 := sub_pos.mpr hlx
  have h2 := sub_pos.mpr hxr
  have h3 := sub_pos.mpr (hlx.trans hxr)
  obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope (prim p) p hlx
    (prim_cont hp).continuousOn fun z _ => prim_deriv hp z
  obtain ⟨v, hv, hv'⟩ := exists_hasDerivAt_eq_slope (prim p) p hxr
    (prim_cont hp).continuousOn fun z _ => prim_deriv hp z
  have e : chordDev p l x r = (x-l)*(r-x)/(r-l) * (p v - p u) := by
    rw [hu', hv', chordDev]; field_simp; ring
  rw [e, abs_mul, abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Real.abs_le_sqrt (h.osc hφ h0 hu.1.le (hu.2.trans hv.1).le hv.2.le hr)

/-- The condition on three consecutive points of a chain that uses φ only. -/
def Loose (φ : ℝ → ℝ) (n G : ℕ) (P Q R : ℕ × ℕ) : Prop :=
  |((R.2:ℝ)-Q.2)*((Q.1:ℝ)-P.1) - ((Q.2:ℝ)-P.2)*((R.1:ℝ)-Q.1)| ≤
    ((Q.1:ℝ)-P.1)*(2*n*(gridLen G Q.1 R.1*√(gridLen G P.1 R.1 * gridE φ G P.1 R.1)))

theorem mergeable_loose (hp : Continuous p) (h : SlopeBound φ p) (hφ : SqInt φ) (hG : 0 < G)
    {P Q R : ℕ × ℕ} (h1 : P.1 < Q.1) (h2 : Q.1 < R.1) (h3 : R.1 ≤ G)
    (hm : GridH1.Mergeable p n G P Q R) : Loose φ n G P Q R := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hq : (0:ℝ) < (Q.1:ℝ)-P.1 := sub_pos.mpr (by exact_mod_cast h1)
  have hd : (0:ℝ) < (R.1:ℝ)-Q.1 := sub_pos.mpr (by exact_mod_cast h2)
  have hs : (0:ℝ) < (R.1:ℝ)-P.1 := by linarith
  have hD : |chordDev p ((P.1:ℝ)/G) ((Q.1:ℝ)/G) ((R.1:ℝ)/G)| ≤
      ((Q.1:ℝ)-P.1)/G*(gridLen G Q.1 R.1)/(gridLen G P.1 R.1) *
      √(gridLen G P.1 R.1 * gridE φ G P.1 R.1) := by
    have h := chord_le hp h hφ (by positivity : (0:ℝ) ≤ (P.1:ℝ)/G)
      (div_lt_div_of_pos_right (Nat.cast_lt (α := ℝ).mpr h1) hG')
      (div_lt_div_of_pos_right (Nat.cast_lt (α := ℝ).mpr h2) hG')
      ((div_le_one hG').mpr (by exact_mod_cast h3))
    simp only [← sub_div] at h
    exact h
  unfold GridH1.Mergeable at hm
  unfold Loose
  set D := chordDev p ((P.1:ℝ)/G) ((Q.1:ℝ)/G) ((R.1:ℝ)/G)
  set z := ((R.2:ℝ)-Q.2)*((Q.1:ℝ)-P.1) - ((Q.2:ℝ)-P.2)*((R.1:ℝ)-Q.1)
  have h4 : |z| ≤ |2*(n*((R.1:ℝ)-P.1))*D| := by
    refine sq_le_sq.mp ?_
    set W := 2*(n*((R.1:ℝ)-P.1))*D
    nlinarith [sq_nonneg (W-z)]
  refine h4.trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hD (by positivity)).trans (le_of_eq ?_)
  unfold gridLen
  field_simp

/-- Three consecutive knots of a best fit to p satisfy the condition in φ. -/
theorem fit_loose (s : GridSeq B G m k) (h : GridFit p X G B) (hp : Continuous p)
    (hs : SlopeBound φ p) (hφ : SqInt φ) (hn : 0 < n) (hG : 0 < G) {i : ℕ} (hi : i+2 ≤ m) :
    Loose φ n G (k i, gridCum X G (k i)) (k (i+1), gridCum X G (k (i+1)))
      (k (i+2), gridCum X G (k (i+2))) := by
  refine mergeable_loose hp hs hφ hG (s.lt i (by omega)) (s.lt (i+1) (by omega)) ?_
    (fit_mergeable s h hp hn hG hi)
  have := s.le_of_le hi le_rfl
  rwa [s.last] at this

/-- The number of admissible counts for the next bin. -/
theorem count_loose (n M : ℕ) {P Q : ℕ × ℕ} {c : ℕ} (hPQ : P.1 < Q.1)
    (hc : Q.1 < c) : (((Finset.range M).filter fun t => Loose φ n G P Q (c,t)).card:ℝ) ≤
      4*n*(gridLen G Q.1 c*√(gridLen G P.1 c * gridE φ G P.1 c)) + 1 := by
  have hq : (0:ℝ) < (Q.1:ℝ)-P.1 := sub_pos.mpr (by exact_mod_cast hPQ)
  set W := 2*n*(gridLen G Q.1 c*√(gridLen G P.1 c * gridE φ G P.1 c)) with hW
  have hW0 : 0 ≤ W := by
    have := gridLen_nonneg (G := G) hc.le
    positivity
  let x := (Q.2:ℝ) + ((Q.2:ℝ)-P.2)*((c:ℝ)-Q.1)/((Q.1:ℝ)-P.1) - W
  refine le_trans ?_ ((card_nat_between M x (2*W) (by positivity)).trans (by linarith))
  refine Nat.cast_le.mpr (Finset.card_le_card fun t ht => ?_)
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  change |_| ≤ _*W at h1
  obtain ⟨h2, h3⟩ := abs_le.mp h1
  dsimp only at h2 h3
  have e : ((Q.2:ℝ)-P.2)*((c:ℝ)-Q.1) =
      (((Q.2:ℝ)-P.2)*((c:ℝ)-Q.1)/((Q.1:ℝ)-P.1))*((Q.1:ℝ)-P.1) := by field_simp
  rw [e] at h2 h3
  set a := ((Q.2:ℝ)-P.2)*((c:ℝ)-Q.1)/((Q.1:ℝ)-P.1)
  have h4 : -W ≤ (t:ℝ)-Q.2-a := le_of_mul_le_mul_right (by linarith) hq
  have h5 : (t:ℝ)-Q.2-a ≤ W := le_of_mul_le_mul_right (by linarith) hq
  exact Finset.mem_filter.mpr ⟨ht, by simp only [x]; linarith, by simp only [x]; linarith⟩

end OracleCount.PilotFine
