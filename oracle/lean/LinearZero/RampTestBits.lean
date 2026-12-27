module

public import LinearZero.RampLossBits
public import LinearZero.RampOracleRound

/-!
# The adaptive ramp test by integer comparisons

Write the gap as `1/G` and the tolerance as `1/T`. The strict comparison
is between `2*centre + 2/T` and `plus + minus + 8/G`. All cross products
are evaluated on unreduced signed fractions.
-/

@[expose] public section
namespace LinearZero.LossBits
open Adaptive

variable {c p m : Cost} {G T W J n j : ℕ}

def twice (c : Cost) : Cost := ⟨2*c.num,c.den⟩

def left (T : ℕ) (c : Cost) := (twice c).add ⟨2,T⟩

def right (G : ℕ) (p m : Cost) := (p.add m).add ⟨8,G⟩

/-- Integer comparison. The test fails on equality. -/
def compareProbe (G T : ℕ) (c p m : Cost) : Bool :=
  !(right G p m).le (left T c)

theorem compareProbe_iff (hc : 0 < c.den) (hp : 0 < p.den) (hm : 0 < m.den)
    (hg : 0 < G) (ht : 0 < T) :
    compareProbe G T c p m = true ↔
      -8 / (G:ℚ) < p.rat + m.rat - 2*c.rat - 2 / (T:ℚ) := by
  have hL : 0 < (left T c).den := Nat.mul_pos hc ht
  have hR : 0 < (right G p m).den := Nat.mul_pos (Nat.mul_pos hp hm) hg
  have h₁ : (left T c).real = 2*c.real + 2/(T:ℝ) := by
    rw [left,Cost.add_real (p := twice c) hc ht]
    simp [Cost.real,twice,mul_div_assoc]
  have h₂ : (right G p m).real = p.real + m.real + 8/(G:ℝ) := by
    rw [right,Cost.add_real (p := p.add m) (Nat.mul_pos hp hm) hg,Cost.add_real hp hm]
    simp [Cost.real]
  rw [compareProbe,Bool.not_eq_true',← Bool.not_eq_true,Cost.le_iff hR hL,
    not_le,h₁,h₂,← Rat.cast_lt (K := ℝ)]
  push_cast
  rw [Cost.rat_real,Cost.rat_real,Cost.rat_real,neg_div]
  constructor <;> intro h <;> linarith

/-- All magnitudes of the operands, both cross products and the sum. -/
def AdditionFits (b : ℕ) (u v : Cost) : Prop :=
  (u.cross v).natAbs.size ≤ b ∧ (v.cross u).natAbs.size ≤ b ∧
  (u.add v).num.natAbs.size ≤ b ∧ (u.add v).den.size ≤ b

private theorem size_of_pow {x a b : ℕ} (h : x ≤ 2^a) (hab : a+1 ≤ b) : x.size ≤ b :=
  (Nat.size_le_size h).trans (by rw [Nat.size_pow]; exact hab)

private theorem add_pow {x y : ℕ} (h : Bounded c (2^x)) (k : Bounded p (2^y)) :
    Bounded (c.add p) (2^(1+x+y)) := by
  rw [pow_add, pow_add, pow_one]
  exact h.add k

private theorem cross_size {x y b : ℕ} (h : Bounded c (2^x)) (k : Bounded p (2^y))
    (hle : x+y+1 ≤ b) : (c.cross p).natAbs.size ≤ b := by
  apply size_of_pow _ hle
  rw [pow_add]
  exact h.cross k

private theorem add_fits {x y b : ℕ} (h : Bounded c (2^x)) (k : Bounded p (2^y))
    (hle : 1+x+y+1 ≤ b) : AdditionFits b c p := by
  have ha := add_pow h k
  exact ⟨cross_size h k (by omega),cross_size k h (by omega),
    size_of_pow ha.num hle,size_of_pow ha.den hle⟩

/-- Covers both sides of the final inequality and the three intermediate
fraction additions. Widths here count magnitude bits. -/
structure TestFits (b G T : ℕ) (c p m : Cost) : Prop where
  double : (twice c).num.natAbs.size ≤ b
  lhs : AdditionFits b (twice c) ⟨2,T⟩
  pair : AdditionFits b p m
  rhs : AdditionFits b (p.add m) ⟨8,G⟩
  crossL : ((left T c).cross (right G p m)).natAbs.size ≤ b
  crossR : ((right G p m).cross (left T c)).natAbs.size ≤ b

theorem compareProbe_bits (hc : Bounded c (2^W)) (hp : Bounded p (2^W))
    (hm : Bounded m (2^W)) (hg : 0 < G) (ht : 0 < T)
    (hG : G ≤ 2^J) (hT : T ≤ 2^J) :
    TestFits (3*W + 2*J + 9) G T c p m := by
  have hd : Bounded (twice c) (2^(1+W)) := by
    refine ⟨hc.pos,hc.den.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
    rw [twice,Int.natAbs_mul,pow_add,pow_one]
    exact Nat.mul_le_mul le_rfl hc.num
  have ht' : Bounded ⟨2,T⟩ (2^(1+J)) := by
    refine ⟨ht,hT.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
    exact Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega)
  have hg' : Bounded ⟨8,G⟩ (2^(3+J)) := by
    refine ⟨hg,hG.trans (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
    exact Nat.pow_le_pow_right (n := 2) (i := 3) (by decide) (by omega)
  have hl := add_pow hd ht'
  have hr := add_pow (add_pow hp hm) hg'
  exact ⟨size_of_pow hd.num (by omega),add_fits hd ht' (by omega),
    add_fits hp hm (by omega),add_fits (add_pow hp hm) hg' (by omega),
    cross_size hl hr (by omega),cross_size hr hl (by omega)⟩

/-! ## Exact thresholds in the adaptive round -/

def gapDen (n j : ℕ) := stepDen n j * (160000*n^9)

theorem gapDen_pos (hn : 0 < n) (j : ℕ) : 0 < gapDen n j :=
  Nat.mul_pos (stepDen_pos hn j) (by positivity)

theorem gapDen_eq (n j : ℕ) : gapQ n j = 1/(gapDen n j : ℚ) := by
  unfold gapQ stepQ gapDen
  push_cast
  rw [div_div]

theorem gapDen_le (hn : 0 < n) (j : ℕ) : gapDen n j ≤ 2 ^ bits n j := by
  apply le_trans _ (radius_size n j)
  have h : n^23 ≤ n^26 := Nat.pow_le_pow_right hn (by decide)
  unfold gapDen stepDen
  calc
    _ = 52428800000000 * n^23 * 2^j := by ring
    _ ≤ _ := by gcongr; norm_num

theorem adaptive_compare_iff (hn : 0 < n) (j : ℕ) (hc : 0 < c.den)
    (hp : 0 < p.den) (hm : 0 < m.den) :
    compareProbe (gapDen n j) (2^bits n j) c p m = true ↔
      -8 * gapQ n j < p.rat + m.rat - 2*c.rat - 2*tol (bits n j) := by
  rw [compareProbe_iff hc hp hm (gapDen_pos hn j) (by positivity), gapDen_eq, tol]
  push_cast
  rw [← mul_div_assoc,← mul_div_assoc,mul_one,mul_one]

theorem adaptive_compare_bits (hn : 0 < n) (j : ℕ) (hc : Bounded c (2^W))
    (hp : Bounded p (2^W)) (hm : Bounded m (2^W)) :
    TestFits (3*W + 2*bits n j + 9) (gapDen n j) (2^bits n j) c p m :=
  compareProbe_bits hc hp hm (gapDen_pos hn j) (by positivity) (gapDen_le hn j) le_rfl

def Cost.ofRat (x : ℚ) : Cost := ⟨x.num,x.den⟩

theorem Cost.ofRat_rat (x : ℚ) : (Cost.ofRat x).rat = x := Rat.num_divInt_den x

/-- A comparison applied directly to the rational outputs of the solver. -/
def testAt (S : Solver n) (Y : Fin n → ℚ) (j : ℕ) (u : ℚ) (i : Fin n) : Bool :=
  let plus := (S (bits n j) (shift Y i (stepQ n j))).1
  let minus := (S (bits n j) (shift Y i (-stepQ n j))).1
  compareProbe (gapDen n j) (2^bits n j) (.ofRat u) (.ofRat plus) (.ofRat minus)

/-- The entire conjunction of integer tests coincides with the test in
`Adaptive.check`. This equivalence requires no accuracy assumption. -/
theorem test_iff (hn : 0 < n) (S : Solver n) (Y : Fin n → ℚ) (j : ℕ) (u : ℚ) :
    (∀ i, testAt S Y j u i = true) ↔ Adaptive.test S Y j u := by
  apply forall_congr'
  intro i
  unfold testAt
  dsimp only
  rw [adaptive_compare_iff hn j (Rat.den_pos _) (Rat.den_pos _) (Rat.den_pos _),
    Cost.ofRat_rat, Cost.ofRat_rat, Cost.ofRat_rat]

/-- Same query schedule as `Adaptive.check`, using integer cross products
for the finite-difference inequalities. -/
def checkInt (S : Solver n) (j : ℕ) (w : Fin n → ℕ) : Option (List ℕ) :=
  let Y := centre (bits n j) w
  if spaced Y (stepQ n j) then
    let v := S (bits n j) Y
    if ∀ i, testAt S Y j v.1 i = true then some v.2 else none
  else none

theorem checkInt_eq (hn : 0 < n) (S : Solver n) (j : ℕ) (w : Fin n → ℕ) :
    checkInt S j w = Adaptive.check S j w := by
  simp only [checkInt, Adaptive.check, test_iff hn]

/-- A rational solver output with both magnitudes fitting `W` bits gives
the input needed by `adaptive_compare_bits`. -/
theorem ofRat_bounded {q : ℚ} (hu : q.num.natAbs.size ≤ W) (hv : q.den.size ≤ W) :
    Bounded (.ofRat q) (2^W) :=
  ⟨q.den_pos,(Nat.size_le.mp hv).le,(Nat.size_le.mp hu).le⟩

/-! ## Bounds for all solver outputs used by the test -/

open FreeCuts GapIntegral

/-- The size contract for a loss solver is separate from its accuracy.
It scales with the precision and an upper bound on the common input denominator. -/
def Sized (S : Solver n) : Prop :=
  ∀ b Y B E, 0 < E → E ≤ 2^B → Aligned (Scan.Q.real Y) E →
    Bounded (Cost.ofRat (S b Y).1) (2 ^ outputBits n b B)

/-- Feasible rational answers always exist with both the size and accuracy
contracts. This is an existence result for outputs, irrespective of how
a search procedure discovers them. -/
theorem exists_sized_solver (hn : 0 < n) : ∃ S : Solver n, Sound S ∧ Sized S := by
  classical
  have answer (b : ℕ) (Y : Fin n → ℚ) : ∃ v : ℚ × List ℕ,
      ((∀ i, Scan.Q.real Y i ∈ Set.Ioo (0:ℝ) 1) → Function.Injective (Scan.Q.real Y) →
      ∃ P, IsPartition (Scan.Q.real Y) P ∧ composition P = v.2 ∧
        loss ramp n P = (v.1:ℝ) ∧
        (v.1:ℝ) ∈ Set.Icc (value (Scan.Q.real Y)) (value (Scan.Q.real Y) + (tol b:ℝ))) ∧
      ∀ B E : ℕ, 0 < E → E ≤ 2^B → Aligned (Scan.Q.real Y) E →
        Bounded (Cost.ofRat v.1) (2 ^ outputBits n b B) := by
    by_cases hy : (∀ i, Scan.Q.real Y i ∈ Set.Ioo (0:ℝ) 1) ∧ Function.Injective (Scan.Q.real Y)
    · obtain ⟨P,hP⟩ := exists_optimal ramp_density hn (fun i => Set.Ioo_subset_Icc_self (hy.1 i))
      let fits (B : ℕ) := ∃ E : ℕ, 0 < E ∧ E ≤ 2^B ∧ Aligned (Scan.Q.real Y) E
      have ex : ∃ B, fits B := by
        obtain ⟨h₁,h₂,h₃⟩ := product_grid Y
        exact ⟨_,_,h₁,h₃,h₂⟩
      obtain ⟨E,hE,he,hx⟩ := Nat.find_spec ex
      obtain ⟨K,_,hk,_,_,eq,lo,hi,nb,db⟩ := dyadic_bits hn hP hE he hx b
      let Q := K.map (decode (Approx.denominator n b * E))
      refine ⟨((eval n (Approx.denominator n b * E) K).rat,composition Q),
        fun _ _ => ⟨Q,hk,rfl,eq.symm,?_⟩,?_⟩
      · rw [value_eq hy.2 hP,tol_real]
        exact ⟨sub_nonneg.mp lo,by dsimp; linarith⟩
      · intro B D hd hD hal
        have hmin := Nat.find_min' ex (m := B) ⟨D,hd,hD,hal⟩
        have hle : outputBits n b (Nat.find ex) ≤ outputBits n b B := by
          unfold outputBits
          gcongr
        exact ofRat_bounded (nb.trans hle) (db.trans hle)
    · refine ⟨(0,[]),fun h i => (hy ⟨h,i⟩).elim,?_⟩
      intro B E h₁ h₂ h₃
      simp only [Cost.ofRat,Rat.num_zero,Rat.den_zero]
      exact ⟨by decide,one_le_pow₀ (by decide),Nat.zero_le _⟩
  choose S hS using answer
  exact ⟨S,fun b Y => (hS b Y).1,fun b Y => (hS b Y).2⟩

/-- The common denominator of every actual query is bounded by `2^(2b)`.
This gives one explicit bound for *all* intermediate products in the
coordinate comparisons of an adaptive round. -/
theorem testAt_bits (hn : 0 < n) {S : Solver n} (hS : Sized S) (j : ℕ)
    (w : Fin n → ℕ) (i : Fin n) :
    let b := bits n j
    let Y := centre b w
    TestFits (3 * outputBits n b (2*b) + 2*b + 9) (gapDen n j) (2^b)
      (.ofRat (S b Y).1) (.ofRat (S b (shift Y i (stepQ n j))).1)
      (.ofRat (S b (shift Y i (-stepQ n j))).1) := by
  intro b Y
  have bound (s : ℚ) (hs : s = 0 ∨ s = stepQ n j ∨ s = -stepQ n j) :
      Bounded (Cost.ofRat (S b (shift Y i s)).1) (2 ^ outputBits n b (2*b)) :=
    hS _ _ _ _ (denom_pos hn j) (denom_le hn j)
      (aligned_of_rat_grid (query_grid hn w i hs))
  exact adaptive_compare_bits hn j (by simpa [Adaptive.shift] using bound 0 (.inl rfl))
    (bound _ (.inr (.inl rfl))) (bound _ (.inr (.inr rfl)))

end LinearZero.LossBits
