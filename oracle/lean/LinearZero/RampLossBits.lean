module

public import LinearZero.RampApproxGrid

/-!
# Integer evaluation and comparison of ramp losses

A tick stores the grid numerator and the cumulative count. All knots of one
path use a common denominator `D`. We keep signed integer numerators with
positive, unreduced denominators throughout the path calculation. Empty bins
cost zero and introduce no denominator factors.

`Nat.size` counts magnitude bits. A signed numerator or cross product needs
one additional sign bit.
-/

@[expose] public section
namespace LinearZero.LossBits
open FreeCuts

abbrev Tick := ℕ × ℕ

noncomputable def decode (D : ℕ) (a : Tick) : Knot := ((a.1 : ℝ)/D, a.2)

structure Cost where
  num : ℤ
  den : ℕ
deriving Repr, DecidableEq

def Cost.zero : Cost := ⟨0, 1⟩

def Cost.cross (p q : Cost) : ℤ := p.num * q.den

def Cost.add (p q : Cost) : Cost :=
  ⟨p.cross q + q.cross p, p.den * q.den⟩

/-- Exact comparison of the two fractions, including equality. -/
def Cost.le (p q : Cost) : Bool := decide (p.cross q ≤ q.cross p)

noncomputable def Cost.real (p : Cost) : ℝ := (p.num:ℝ)/p.den

/-- A bin from `a` to `b` contains `k` observations and has width `d / D`. -/
def term (n D : ℕ) (a b : Tick) : Cost :=
  let d := b.1 - a.1
  let k := b.2 - a.2
  ⟨((k^2 * D^2 : ℕ) : ℤ) - ((2*k*n*d*(a.1+b.1) : ℕ) : ℤ), n^2 * D * d⟩

/-- Evaluate a list of grid knots by integer arithmetic alone. -/
def eval (n D : ℕ) : List Tick → Cost
  | a :: b :: t =>
    let q := eval n D (b :: t)
    if a.2 < b.2 then (term n D a b).add q else q
  | _ => Cost.zero

/-- Common bound for the two magnitudes of a valid fraction. -/
structure Bounded (p : Cost) (B : ℕ) : Prop where
  pos : 0 < p.den
  den : p.den ≤ B
  num : p.num.natAbs ≤ B

variable {A B n D : ℕ} {p q : Cost} {a b : Tick}

theorem Bounded.cross (hp : Bounded p A) (hq : Bounded q B) :
    (p.cross q).natAbs ≤ A * B := by
  rw [Cost.cross, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul hp.num hq.den

theorem Bounded.add (hp : Bounded p A) (hq : Bounded q B) :
    Bounded (p.add q) (2 * A * B) := by
  refine ⟨Nat.mul_pos hp.pos hq.pos, (Nat.mul_le_mul hp.den hq.den).trans ?_, ?_⟩
  · rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by decide)
  · exact (Int.natAbs_add_le _ _).trans
      ((Nat.add_le_add (hp.cross hq) (hq.cross hp)).trans_eq (by ring))

theorem Cost.add_real (hp : 0 < p.den) (hq : 0 < q.den) :
    (p.add q).real = p.real + q.real := by
  simp only [Cost.real, Cost.add, Cost.cross]
  push_cast
  field_simp

theorem Cost.le_iff (hp : 0 < p.den) (hq : 0 < q.den) :
    p.le q = true ↔ p.real ≤ q.real := by
  rw [Cost.le, decide_eq_true_eq, Cost.real, Cost.real,
    div_le_div_iff₀ (by positivity) (by positivity), Cost.cross, Cost.cross]
  norm_cast

theorem term_real (hn : 0 < n) (hD : 0 < D)
    (hab : a.1 < b.1) (hb : b.1 ≤ D) (hc : a.2 ≤ b.2) :
    (term n D a b).real = binLoss ramp n (decode D a) (decode D b) := by
  have h₀ : 0 ≤ (decode D a).1 := by simp only [decode]; positivity
  have h₁ : (decode D b).1 ≤ 1 := by
    simp only [decode, div_le_one (by positivity : (0:ℝ) < D)]
    exact_mod_cast hb
  have h₂ : (decode D a).1 < (decode D b).1 := by
    simp only [decode, div_lt_div_iff_of_pos_right (by positivity : (0:ℝ) < D)]
    exact_mod_cast hab
  rw [Cone.bin_formula hn h₀ h₂ h₁]
  have hdiff : (a.1:ℝ) < b.1 := by exact_mod_cast hab
  have hd := sub_pos.mpr hdiff
  simp only [Cost.real, term, decode]
  push_cast [Nat.cast_sub hab.le, Nat.cast_sub hc]
  rw [← sub_div (b.1:ℝ)]
  field_simp

/-- Both products before subtraction, and the denominator, fit the same bound. -/
theorem term_products (ha : a.1 ≤ D) (hb : b.1 ≤ D) (hk : b.2 ≤ n) :
    let d := b.1 - a.1
    let k := b.2 - a.2
    k^2 * D^2 ≤ 4*n^2*D^2 ∧ 2*k*n*d*(a.1+b.1) ≤ 4*n^2*D^2 ∧
      n^2 * D * d ≤ 4*n^2*D^2 := by
  intro d k
  have h₁ : d ≤ D := (Nat.sub_le _ _).trans hb
  have h₂ : k ≤ n := (Nat.sub_le _ _).trans hk
  have h₃ : n^2*D^2 ≤ 4*n^2*D^2 := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by decide)
  refine ⟨le_trans ?_ h₃, ?_, le_trans ?_ h₃⟩
  · gcongr
  · calc
      _ ≤ 2*n*n*D*(D+D) := by gcongr
      _ = _ := by ring
  · rw [sq D, ← mul_assoc]
    gcongr

theorem term_bounded (hn : 0 < n) (hD : 0 < D)
    (hab : a.1 < b.1) (hb : b.1 ≤ D) (hk : b.2 ≤ n) :
    Bounded (term n D a b) (4*n^2*D^2) := by
  obtain ⟨h₁,h₂,h₃⟩ := term_products (a := a) (b := b) (hab.le.trans hb) hb hk
  have hd := Nat.sub_pos_of_lt hab
  refine ⟨by simp only [term]; positivity, h₃, ?_⟩
  simp only [term]
  omega


variable {P Q : List Tick} {X : Fin n → ℝ}

/-- All consecutive path segments satisfy these hypotheses. The segment need
not start at zero or exhaust the sample. -/
structure Valid (n D : ℕ) (P : List Tick) : Prop where
  bound : ∀ a ∈ P, a.1 ≤ D ∧ a.2 ≤ n
  chain : P.IsChain fun a b => a.1 < b.1 ∧ a.2 ≤ b.2

theorem valid_of_segment (hD : 0 < D) {u v : List Knot}
    (hp : IsPartition X (u ++ P.map (decode D) ++ v)) : Valid n D P := by
  have hd : (0:ℝ) < D := by positivity
  refine ⟨?_, ?_⟩
  · intro a ha
    have hm : decode D a ∈ u ++ P.map (decode D) ++ v := by
      rw [List.mem_append, List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨a,ha,rfl⟩))
    have hu := (hp.mem_Icc _ hm).2
    simp only [decode, div_le_one hd] at hu
    exact ⟨by exact_mod_cast hu, (hp.count _ hm).2.trans (upto_le _ _)⟩
  · have hc := (List.isChain_append.mp (List.isChain_append.mp hp.chain).1).2.1
    simpa only [List.isChain_map, decode, div_lt_div_iff_of_pos_right hd, Nat.cast_lt] using hc

theorem valid_of_partition (hD : 0 < D)
    (hp : IsPartition X (P.map (decode D))) : Valid n D P :=
  valid_of_segment (u := []) (v := []) hD (by simpa using hp)

theorem Valid.bins_le (hD : 0 < D) (hp : Valid n D P) :
    bins (P.map (decode D)) ≤ n := by
  have hc : (P.map (decode D)).IsChain (fun a b => a.1 < b.1 ∧ a.2 ≤ b.2) := by
    simpa only [List.isChain_map, decode, div_lt_div_iff_of_pos_right (by positivity : (0:ℝ)<D),
      Nat.cast_lt] using hp.chain
  have hu : ∀ a ∈ P.map (decode D), a.2 ≤ n := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (hp.bound _ hb).2
  cases h : P.map (decode D) with
  | nil => simp [bins]
  | cons a l =>
    rw [h] at hc hu
    exact le_trans (Nat.le_add_right _ _) ((bins_add_le _ _ hc).trans
      (hu _ (List.getLast_mem (by simp))))

/-- Both the exact reduced loss and an unreduced fraction bound for every
partial sum. Only occupied bins contribute to the exponent. -/
theorem eval_spec (hn : 0 < n) (hD : 0 < D) (hp : Valid n D P) :
    (eval n D P).real = loss ramp n (P.map (decode D)) ∧
    Bounded (eval n D P) ((8*n^2*D^2) ^ bins (P.map (decode D))) := by
  have hz : Bounded Cost.zero 1 := ⟨by decide, by decide, by decide⟩
  induction P with
  | nil => simpa [eval, loss, bins, Cost.zero, Cost.real] using hz
  | cons a P ih =>
    cases P with
    | nil => simpa [eval, loss, bins, Cost.zero, Cost.real] using hz
    | cons b P =>
      obtain ⟨⟨hab,hc⟩,ht⟩ := List.isChain_cons_cons.mp hp.chain
      obtain ⟨hb,hk⟩ := hp.bound b (by simp)
      obtain ⟨he,hs⟩ := ih ⟨fun p h => hp.bound p (List.mem_cons_of_mem _ h),ht⟩
      rw [eval, List.map_cons, List.map_cons, loss, bins]
      simp only [show ∀ z, (decode D z).2 = z.2 from fun _ => rfl]
      simp only [List.map_cons] at he hs
      rcases hc.eq_or_lt with hc|hc
      · have e : (decode D a).2 = (decode D b).2 := hc
        rw [ite_eq_right hc.not_lt, ite_eq_right hc.not_lt, binLoss_empty e, zero_add, zero_add]
        exact ⟨he,hs⟩
      · rw [ite_eq_left hc, ite_eq_left hc, pow_add, pow_one]
        have hf := term_bounded hn hD hab hb hk
        refine ⟨?_, ?_⟩
        · rw [Cost.add_real hf.pos hs.pos, term_real hn hD hab hb hc.le, he]
        · rw [show 8*n^2*D^2 = 2 * (4*n^2*D^2) by ring] at hs ⊢
          exact hf.add hs


/-- The magnitude bit bound is `budget n D + 1`, before any cancellation. -/
def budget (n D : ℕ) : ℕ := (3 + n.size * 2 + D.size * 2) * n

theorem base_bound (n D : ℕ) : 8*n^2*D^2 ≤ 2^(3 + n.size * 2 + D.size * 2) := by
  have hn : n ≤ 2^n.size := (Nat.size_le.mp le_rfl).le
  have hD : D ≤ 2^D.size := (Nat.size_le.mp le_rfl).le
  rw [pow_add, pow_add, pow_mul, pow_mul]
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hn _)) (Nat.pow_le_pow_left hD _)

theorem eval_bounded (hn : 0 < n) (hD : 0 < D) (hp : Valid n D P) :
    Bounded (eval n D P) (2 ^ budget n D) := by
  have h := (eval_spec hn hD hp).2
  have hu : (8*n^2*D^2) ^ bins (P.map (decode D)) ≤ 2 ^ budget n D := by
    rw [budget, pow_mul]
    exact (Nat.pow_le_pow_right (by positivity) (hp.bins_le hD)).trans
      (Nat.pow_le_pow_left (base_bound n D) _)
  exact ⟨h.pos, h.den.trans hu, h.num.trans hu⟩

theorem eval_bits (hn : 0 < n) (hD : 0 < D) (hp : Valid n D P) :
    (eval n D P).num.natAbs.size ≤ budget n D + 1 ∧
    (eval n D P).den.size ≤ budget n D + 1 := by
  have h := eval_bounded hn hD hp
  rw [← Nat.size_pow]
  exact ⟨Nat.size_le_size h.num, Nat.size_le_size h.den⟩

variable {E : ℕ}

/-- The left cross product uses the right denominator. Swap the paths to
bound the other product. Distinct paths may use different grids. -/
theorem cross_bits (hn : 0 < n) (hD : 0 < D) (hE : 0 < E)
    (hp : Valid n D P) (hq : Valid n E Q) :
    ((eval n D P).cross (eval n E Q)).natAbs.size ≤ budget n D + budget n E + 1 := by
  have h := (eval_bounded hn hD hp).cross (eval_bounded hn hE hq)
  rw [← Nat.size_pow, pow_add]
  exact Nat.size_le_size h

theorem eval_le_iff (hn : 0 < n) (hD : 0 < D) (hE : 0 < E)
    (hp : Valid n D P) (hq : Valid n E Q) :
    (eval n D P).le (eval n E Q) = true ↔
      loss ramp n (P.map (decode D)) ≤ loss ramp n (Q.map (decode E)) := by
  obtain ⟨h₁,b₁⟩ := eval_spec hn hD hp
  obtain ⟨h₂,b₂⟩ := eval_spec hn hE hq
  rw [Cost.le_iff b₁.pos b₂.pos, h₁, h₂]

/-- Equality is also a single integer comparison, including a tie between
different occupied counts. -/
theorem eval_eq_iff (hn : 0 < n) (hD : 0 < D) (hE : 0 < E)
    (hp : Valid n D P) (hq : Valid n E Q) :
    (eval n D P).cross (eval n E Q) = (eval n E Q).cross (eval n D P) ↔
      loss ramp n (P.map (decode D)) = loss ramp n (Q.map (decode E)) := by
  rw [le_antisymm_iff, le_antisymm_iff (a := loss ramp n _), ← eval_le_iff hn hD hE hp hq,
    ← eval_le_iff hn hE hD hq hp]
  simp only [Cost.le, decide_eq_true_eq]


/-- Normalize once, when a rational output is needed. -/
def Cost.rat (p : Cost) : ℚ := Rat.divInt p.num p.den

theorem Cost.rat_real (p : Cost) : (p.rat:ℝ) = p.real := by
  rw [Cost.rat, Cost.real, Rat.cast_divInt, Int.cast_natCast]

theorem Cost.rat_bounds (hp : 0 < p.den) :
    p.rat.num.natAbs ≤ p.num.natAbs ∧ p.rat.den ≤ p.den := by
  constructor
  · by_cases h : p.num = 0
    · simp [Cost.rat, h, Rat.divInt_eq_div]
    exact Int.natAbs_le_of_dvd_ne_zero
      (Rat.num_dvd _ (by positivity : (p.den:ℤ) ≠ 0)) h
  · apply Nat.le_of_dvd hp
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd p.num _)

/-- Rational reduced loss for grid knots, with a bound on the size of
each output component. -/
theorem rational_loss (hn : 0 < n) (hD : 0 < D) (hp : IsPartition X (P.map (decode D))) :
    let U := (eval n D P).rat
    (U:ℝ) = loss ramp n (P.map (decode D)) ∧
      U.num.natAbs.size ≤ budget n D + 1 ∧ U.den.size ≤ budget n D + 1 := by
  intro U
  have hv := valid_of_partition hD hp
  obtain ⟨he,h⟩ := eval_spec hn hD hv
  obtain ⟨h₁,h₂⟩ := Cost.rat_bounds h.pos
  obtain ⟨m₁,m₂⟩ := eval_bits hn hD hv
  exact ⟨(Cost.rat_real _).trans he, (Nat.size_le_size h₁).trans m₁, (Nat.size_le_size h₂).trans m₂⟩

/-! ## Common denominators for observations and grid points -/

/-- Observations are integral in units of `1 / E`. -/
def Aligned (X : Fin n → ℝ) (E : ℕ) : Prop :=
  ∀ i, ∃ z : ℤ, X i * E = z

theorem aligned_of_rat_grid {Y : Fin n → ℚ} (h : ∀ i, ∃ z : ℤ, Y i * E = z) :
    Aligned (fun i => (Y i:ℝ)) E := by
  intro i
  obtain ⟨z,hz⟩ := h i
  refine ⟨z, ?_⟩
  have H := congrArg (fun q : ℚ => (q:ℝ)) hz
  simpa using H

theorem aligned_of_dvd {Y : Fin n → ℚ} (h : ∀ i, (Y i).den ∣ E) :
    Aligned (fun i => (Y i:ℝ)) E := by
  apply aligned_of_rat_grid
  intro i
  obtain ⟨k,hk⟩ := h i
  refine ⟨(Y i).num * k, ?_⟩
  rw [hk, Nat.cast_mul, ← mul_assoc]
  conv_lhs => lhs; lhs; rw [← Rat.num_div_den (Y i)]
  rw [div_mul_cancel₀ _ (by positivity)]
  push_cast
  rfl

/-- A convenient choice for arbitrary rational data. The product costs at
most the sum of the individual denominator lengths, plus a spare bit. -/
theorem product_grid (Y : Fin n → ℚ) :
    let E := ∏ i, (Y i).den
    0 < E ∧ Aligned (fun i => (Y i:ℝ)) E ∧ E ≤ 2 ^ ∑ i, (Y i).den.size := by
  intro E
  refine ⟨Finset.prod_pos (fun _ _ => Rat.den_pos _),
    aligned_of_dvd (fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)), ?_⟩
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun i _ => (Nat.size_le.mp le_rfl).le

/-- Any `OnGrid` output can be encoded using the product denominator,
including clipped cuts that coincide with observations. -/
theorem encode_grid {K : List Knot} (hD : 0 < D) (hE : 0 < E)
    (hx : Aligned X E) (hp : IsPartition X K) (hg : Approx.OnGrid X D K) :
    ∃ P : List Tick, P.map (decode (D * E)) = K := by
  let pack (p : Knot) : Tick := (⌊p.1*(D*E:ℕ)⌋₊,p.2)
  refine ⟨K.map pack, ?_⟩
  rw [List.map_map]
  refine List.map_congr_left (g := id) ?_ |>.trans (List.map_id _)
  intro p h
  have e : ∃ z : ℤ, p.1 * (D*E:ℕ) = z := by
    rcases hg p h with ⟨i,hi⟩|⟨k,_,hk⟩
    · obtain ⟨z,hz⟩ := hx i
      refine ⟨z*D, ?_⟩
      rw [← hi, mul_comm D E, Nat.cast_mul, ← mul_assoc, hz]
      push_cast
      rfl
    · refine ⟨k*E, ?_⟩
      rw [hk, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      push_cast
      rfl
  obtain ⟨z,hz⟩ := e
  have hz₀ : 0 ≤ z := by
    have : (0:ℝ) ≤ z := hz ▸ mul_nonneg (hp.mem_Icc _ h).1 (Nat.cast_nonneg _)
    exact_mod_cast this
  have he : p.1 * (D*E:ℕ) = (z.toNat:ℝ) := by
    rw [hz]
    exact_mod_cast (Int.toNat_of_nonneg hz₀).symm
  refine Prod.ext ?_ rfl
  change (⌊p.1*(D*E:ℕ)⌋₊:ℝ) / (D*E:ℕ) = p.1
  rw [he, Nat.floor_natCast, div_eq_iff (by positivity), he]

/-- Grid magnitude bits for precision `b` and any input denominator `≤ 2^B`. -/
theorem denominator_bits (n b : ℕ) (he : E ≤ 2^B) :
    (Approx.denominator n b * E).size ≤ 12 + Nat.log 2 n + b + B := by
  have h := Nat.size_le_size (Nat.mul_le_mul_left (Approx.denominator n b) he)
  unfold Approx.denominator at *
  rw [← pow_add, Nat.size_pow] at h
  omega

/-- Size for one component of a loss on a rounded path. -/
def outputBits (n b B : ℕ) :=
  (3 + n.size * 2 + (12 + Nat.log 2 n + b + B) * 2) * n + 1

theorem budget_le (n b : ℕ) (he : E ≤ 2^B) :
    budget n (Approx.denominator n b * E) + 1 ≤ outputBits n b B := by
  unfold budget outputBits
  have := denominator_bits n b he
  gcongr


/-- A witness at precision `b` for any prescribed optimum. Its occupied
counts agree with the original. The evaluation is executable once the
grid path is supplied. Existence alone gives no algorithm for finding it. -/
theorem dyadic_bits {K : List Knot} (hn : 0 < n) (hk : IsOptimal ramp X K)
    (hE : 0 < E) (he : E ≤ 2^B) (hx : Aligned X E) (b : ℕ) :
    let F := Approx.denominator n b * E
    ∃ P : List Tick, Valid n F P ∧ IsPartition X (P.map (decode F)) ∧
      Approx.counts (P.map (decode F)) = Approx.counts K ∧ bins (P.map (decode F)) = bins K ∧
      let U := (eval n F P).rat
      (U:ℝ) = loss ramp n (P.map (decode F)) ∧
        0 ≤ (U:ℝ) - loss ramp n K ∧ (U:ℝ) - loss ramp n K < 1/(2:ℝ)^b ∧
        U.num.natAbs.size ≤ outputBits n b B ∧ U.den.size ≤ outputBits n b B := by
  intro F
  have hD : 0 < Approx.denominator n b := by unfold Approx.denominator; positivity
  have hF : 0 < F := Nat.mul_pos hD hE
  obtain ⟨Q,hq,hg,hc,hk',hlo,hhi⟩ := Approx.dyadic hn hk b
  obtain ⟨P,rfl⟩ := encode_grid hD hE hx hq hg
  obtain ⟨hl,h₁,h₂⟩ := rational_loss hn hF hq
  rw [← hl] at hlo hhi
  exact ⟨P, valid_of_partition hF hq, hq, hc, hk', hl, hlo, hhi,
    h₁.trans (budget_le n b he),h₂.trans (budget_le n b he)⟩

end LinearZero.LossBits
