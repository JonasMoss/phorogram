module

public import LinearZero.RampSplit
public import LinearZero.RampForce
public import FreeCuts.BalanceNull

/-!
# Recover the occupied bins of an optimal run backwards

`U` estimates the marginal loss at the right endpoint from above.
For a share `q`, the squared height estimate is `U - 2*q`. Round the
predicted width down as well. Both operations move the predicted start
to the right. A single invariant controls the accumulated displacement.
-/

noncomputable section
@[expose] public section
namespace LinearZero.Scan
open FreeCuts Rigid
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {a b c : Knot} {u v : List Knot} {U R : ℝ}

def tick (n : ℕ) : ℝ := mesh n / (512 * (n : ℝ))

def down (n : ℕ) (d : ℝ) : ℝ := (⌊d / tick n⌋₊ : ℝ) * tick n

def width (n : ℕ) (U q : ℝ) : ℝ := down n (q / √(U - 2*q))

theorem mesh_pos (hn : 0 < n) : 0 < mesh n := by unfold mesh; positivity

private theorem down_bounds (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    down n x ≤ x ∧ x - down n x ≤ tick n := by
  have h : 0 < tick n := div_pos (mesh_pos hn) (by positivity)
  unfold down
  refine ⟨(le_div_iff₀ h).mp (Nat.floor_le (div_nonneg hx h.le)), ?_⟩
  linarith [(div_lt_iff₀ h).mp (Nat.lt_floor_add_one (x / tick n))]

/-- The invariant at the end of a run yet to be decoded. -/
structure Estimate (n : ℕ) (b : Knot) (R U E : ℝ) : Prop where
  lower : E ≤ U
  upper : U ≤ E + mesh n / 2
  right : b.1 ≤ R
  error : U*(R - b.1) ≤ mesh n * (1-b.1)

/-- The arithmetic error in the width is paid from this bin's own length. -/
private theorem width_error (hn : 0 < n) {q g : ℝ}
    (hq : 1 / (n : ℝ) ≤ q) (hg : 0 < g) (h6 : g ≤ 6)
    (lo : g^2 ≤ U-2*q) (hi : U-2*q ≤ g^2 + mesh n/2) (hu : U-2*q ≤ 28) :
    width n U q ≤ q/g ∧
    (U-2*q)*(q/g - width n U q) ≤ mesh n * (q/g) := by
  have pn : (0:ℝ) < n := by positivity
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hG : 0 < U-2*q := (sq_pos_of_pos hg).trans_le lo
  set G := √(U-2*q)
  have eG : G^2 = U-2*q := Real.sq_sqrt hG.le
  have gG : g ≤ G := by nlinarith [Real.sqrt_nonneg (U-2*q)]
  have G0 := hg.trans_le gG
  have hd := down_bounds hn (div_nonneg hq0.le G0.le)
  refine ⟨hd.1.trans (div_le_div_of_nonneg_left hq0.le hg gG), ?_⟩
  have r : (U-2*q)*(q/g-q/G) ≤ mesh n / 2 * (q/g) := by
    rw [← eG]
    have hh : G*(G-g) ≤ mesh n / 2 := by nlinarith
    calc
      _ = G*(G-g)*(q/g) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
  have w : 1 / (6 * (n : ℝ)) ≤ q/g := by
    calc
      _ = (1 / (n : ℝ)) / 6 := by ring
      _ ≤ q / 6 := by gcongr
      _ ≤ _ := div_le_div_of_nonneg_left hq0.le hg h6
  have small : 28 * tick n ≤ mesh n / 2 * (q/g) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left w (by have := mesh_pos hn; positivity))
    unfold tick
    have := mesh_pos hn
    field_simp
    linarith
  have e := mul_le_mul hu hd.2 (sub_nonneg.mpr hd.1) (by norm_num)
  change (U-2*q)*(q/g - down n (q/G)) ≤ _
  linarith only [r,e,small]

/-- Enclose the trial start using only rounded quantities in the test. -/
def passes (X : Fin n → ℝ) (j : ℕ) (R U : ℝ) (i : ℕ) : Prop :=
  let q := share n i j
  let y := R - width n U q
  ∃ x : ℝ, (x,i) ∈ allowed X ∧ x ≤ y ∧ (U-2*q)*(y-x) ≤ mesh n

def pick (X : Fin n → ℝ) (j : ℕ) (R U : ℝ) : ℕ :=
  Nat.findGreatest (passes X j R U) (j-1)

private theorem trial (hn : 0 < n) (ho : IsOptimal ramp X (u ++ a :: b :: v))
    (est : Estimate n b R U (edge ramp n a b b.1))
    {i : ℕ} (hai : a.2 ≤ i) (hib : i < b.2) :
    let q := share n i b.2
    let g := √(height n a b ^ 2 + 2 * share n a.2 i)
    let t := b.1 - q/g
    let y := R - width n U q
    0 < g ∧ g^2 = height n a b ^ 2 + 2 * share n a.2 i ∧
      g^2 ≤ U - 2*q ∧ t ≤ y ∧ (U - 2*q)*(y-t) ≤ mesh n*(1-t) := by
  intro q g t y
  obtain ⟨a0,lt,b1,_⟩ := step ho.1
  have h := height_pos hn lt (hai.trans_lt hib)
  have e : edge ramp n a b b.1 = height n a b ^ 2 + 2 * share n a.2 b.2 := by
    rw [edge_right a0 lt b1, mul_assoc, height_mul hn lt]; rfl
  have sum : share n a.2 b.2 = share n a.2 i + q := by unfold q share; ring
  have ai : 0 ≤ share n a.2 i := by
    unfold share
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hai) (by positivity))
  have p : share n a.2 b.2 ≤ 1 := by
    have bn := (ho.1.count b (by simp)).2.trans (upto_le X b.1)
    have bd : (b.2:ℝ) / n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast bn)
    unfold share
    exact (sub_le_self _ (by positivity)).trans bd
  have q0 := share_lb hn hib
  have qp : 0 < q := lt_of_lt_of_le (by positivity) q0
  have g0 : 0 < g := by unfold g; positivity
  have ge : g^2 = height n a b ^ 2 + 2 * share n a.2 i := Real.sq_sqrt (by positivity)
  have h5 := height_bound hn ho
  have g27 : g^2 ≤ 27 := by nlinarith
  have h6 : g ≤ 6 := by nlinarith
  have l : g^2 ≤ U - 2*q := by linarith [est.lower]
  have r : U-2*q ≤ g^2 + mesh n/2 := by linarith [est.upper]
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have m : mesh n ≤ 1 := by
    have bnd : 1 / (n:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hn'
    unfold mesh
    nlinarith [show 0 ≤ 1 / (n:ℝ) by positivity]
  have w := width_error hn q0 g0 h6 l r (by linarith)
  refine ⟨g0, ge, l, sub_le_sub est.right w.1, ?_⟩
  have er := mul_le_mul_of_nonneg_right (show U-2*q ≤ U by linarith)
    (sub_nonneg.mpr est.right)
  unfold t y
  linarith only [est.error, er, w.2]


private theorem actual (hn : 0 < n) (ho : IsOptimal ramp X (u ++ a :: b :: v))
    (ha : a.2 < b.2) (est : Estimate n b R U (edge ramp n a b b.1)) :
    let q := share n a.2 b.2
    let y := R - width n U q
    a.1 ≤ y ∧ (U-2*q)*(y-a.1) ≤ mesh n * (1-a.1) := by
  obtain ⟨_,lt,_,_⟩ := step ho.1
  have eq : b.1 - share n a.2 b.2 / √(height n a b ^ 2 + 2 * share n a.2 a.2) = a.1 := by
    have h := height_pos hn lt ha
    rw [show share n a.2 a.2 = 0 by simp [share], mul_zero, add_zero, Real.sqrt_sq h.le,
      show share n a.2 b.2 = _ from (height_mul hn lt).symm, mul_div_cancel_left₀ _ h.ne']
    ring
  have ht := (trial hn ho est le_rfl ha).2.2.2
  rw [eq] at ht
  exact ht

/-- The first successful trial has the true cumulative count. -/
theorem pick_eq (hn : 0 < n) (ho : IsOptimal ramp X (u ++ a :: b :: v))
    (ha : a.2 < b.2) (est : Estimate n b R U (edge ramp n a b b.1)) :
    pick X b.2 R U = a.2 := by
  obtain ⟨a0,lt,_,_⟩ := step ho.1
  refine Nat.findGreatest_eq_iff.mpr ⟨by omega, fun _ => ?_, ?_⟩
  · have w := actual hn ho ha est
    exact ⟨a.1, ho.1.count a (by simp), w.1,
      w.2.trans (mul_le_of_le_one_right (mesh_pos hn).le (by linarith))⟩
  intro i ai ib hit
  have hib : i < b.2 := by omega
  obtain ⟨x,hx,hxy,herr⟩ := hit
  set q := share n i b.2
  set g := √(height n a b ^ 2 + 2 * share n a.2 i)
  obtain ⟨g0,ge,l,ty,te⟩ := trial hn ho est ai.le hib
  have hh := height_pos hn lt ha
  have hil := share_lb hn ai
  have gge : height n a b ≤ g := by nlinarith [show 0 < 1/(n:ℝ) by positivity]
  have t0 : 0 ≤ b.1 - q/g := by
    have hq : q ≤ height n a b * (b.1-a.1) := by
      rw [height_mul hn lt]
      unfold share at hil
      unfold q share
      linarith [show 0 < 1/(n:ℝ) by positivity]
    have : q/g ≤ b.1-a.1 := (div_le_iff₀ g0).mpr (by
      linarith [mul_le_mul_of_nonneg_right gge (sub_nonneg.mpr lt.le)])
    linarith
  apply exclude (z := (x,i)) hn ho hx ai hib g0 (by linarith)
  change g^2 * |b.1 - x - q/g| ≤ mesh n
  apply le_trans (mul_le_mul_of_nonneg_right l (abs_nonneg _))
  rw [← abs_of_nonneg (show 0 ≤ U - 2 * q from (sq_nonneg g).trans l), ← abs_mul, abs_le]
  have e := te.trans (mul_le_of_le_one_right (mesh_pos hn).le (sub_le_self _ t0))
  have pos := (sq_nonneg g).trans l
  constructor <;> linarith only [e,herr,mul_le_mul_of_nonneg_left hxy pos,
    mul_le_mul_of_nonneg_left ty pos]

private theorem advance (hn : 0 < n) (ho : IsOptimal ramp X (u ++ c :: a :: b :: v))
    (ha : a.2 < b.2) (est : Estimate n b R U (edge ramp n a b b.1))
    (hf : force ramp n c a b = 0) :
    let q := share n a.2 b.2
    Estimate n a (R - width n U q) (U - 4*q) (edge ramp n c a a.1) := by
  intro q
  have ho' : IsOptimal ramp X ((u ++ [c]) ++ a :: b :: v) := by simpa using ho
  obtain ⟨a0,lt,b1,_⟩ := step ho'.1
  have w := actual hn ho' ha est
  have e : edge ramp n a b b.1 = edge ramp n c a a.1 + 4*q := by
    unfold force at hf
    rw [edge_left a0 lt b1] at hf
    rw [edge_right a0 lt b1]
    unfold q share
    linarith [height_mul hn lt]
  refine ⟨by linarith [est.lower], by linarith [est.upper], w.1, ?_⟩
  have qp : 0 ≤ q := le_trans (by positivity) (share_lb hn ha)
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith : U-4*q ≤ U-2*q)
    (sub_nonneg.mpr w.1)) w.2

/-- Read the left counts from right to left. A prefix may stop at any bin. -/
def decode (X : Fin n → ℝ) : ℕ → ℕ → ℝ → ℝ → List ℕ
  | 0, _, _, _ => []
  | k+1, j, R, U =>
    let i := pick X j R U
    let q := share n i j
    i :: decode X k i (R - width n U q) (U - 4*q)

/-- A contiguous occupied run in an optimum, read from right to left.
The left end of the run may be constrained or free. -/
def Run (X : Fin n → ℝ) (b : Knot) (r : List Knot) : Prop :=
  (∃ u v, IsOptimal ramp X (u ++ (r.reverse ++ b :: v))) ∧
  (b :: r).IsChain (fun y x => x.2 < y.2) ∧
  ∀ z ∈ r.dropLast, ∀ i, X i ≠ z.1

theorem reconstruct (hn : 0 < n) {r : List Knot} (run : Run X b (a :: r))
    (est : Estimate n b R U (edge ramp n a b b.1)) :
    decode X (r.length + 1) b.2 R U = (a :: r).map Prod.snd := by
  induction r generalizing a b R U with
  | nil =>
    obtain ⟨⟨u,v,ho⟩,hc,_⟩ := run
    have h : IsOptimal ramp X (u ++ a :: b :: v) := by simpa using ho
    rw [List.isChain_cons_cons] at hc
    simp [decode, pick_eq hn h hc.1 est]
  | cons c r ih =>
    obtain ⟨⟨u,v,ho⟩,hc,hfree⟩ := run
    have h : IsOptimal ramp X ((u ++ r.reverse) ++ c :: a :: b :: v) := by
      simpa using ho
    have h' : IsOptimal ramp X (((u ++ r.reverse) ++ [c]) ++ a :: b :: v) := by
      simpa using h
    rw [List.isChain_cons_cons] at hc
    have hrun : Run X a (c :: r) := by
      refine ⟨⟨u,b :: v,by simpa using ho⟩,hc.2,?_⟩
      intro z hz
      exact hfree z (by simp [hz])
    obtain ⟨c0,ca,_,_⟩ := step h.1
    obtain ⟨_,ab,b1,_⟩ := step h'.1
    have hf := force_zero ramp_density hn h
      (ramp_continuousOn.continuousAt (Icc_mem_nhds (c0.trans_lt ca) (ab.trans_le b1)))
      (hfree a (by simp))
    have eq := pick_eq hn h' hc.1 est
    rw [decode]
    simp only [eq,List.map_cons,List.length_cons]
    exact congrArg (List.cons a.2) (ih hrun (advance hn h hc.1 est hf))


private theorem length_le {r : List Knot}
    (hc : (b :: r).IsChain fun y x => x.2 < y.2) : r.length ≤ b.2 := by
  induction r generalizing b with
  | nil => simp
  | cons a r ih =>
    rw [List.isChain_cons_cons] at hc
    exact Nat.succ_le_of_lt ((ih hc.2).trans_lt hc.1)

/-- The rational grid includes zero. Its upper endpoint is 27. -/
def grid (n k : ℕ) : ℝ := (k : ℝ) * (mesh n / 2)

private theorem start_grid (hn : 0 < n) (ho : IsOptimal ramp X (u ++ a :: b :: v))
    (ha : a.2 < b.2) : ∃ k ≤ 864*n^2,
      Estimate n b b.1 (grid n k) (edge ramp n a b b.1) := by
  obtain ⟨a0,lt,b1,_⟩ := step ho.1
  have hh := height_pos hn lt ha
  have h5 := height_bound hn ho
  have pn : 0 < (n : ℝ) := by positivity
  have bn := (ho.1.count b (by simp)).2.trans (upto_le X b.1)
  have h1 : (b.2:ℝ) / n ≤ 1 := (div_le_one pn).mpr (by exact_mod_cast bn)
  have h2 : 0 ≤ (a.2:ℝ) / n := by positivity
  have m := mesh_pos hn
  have d : 0 < mesh n / 2 := by linarith
  set E := edge ramp n a b b.1
  have e : E = height n a b ^ 2 + 2 * (height n a b * (b.1-a.1)) := by
    unfold E; rw [edge_right a0 lt b1]; ring
  have en : 0 ≤ E := by rw [e]; have := sub_pos.mpr lt; positivity
  have em : E ≤ 27 := by nlinarith [height_mul hn lt]
  refine ⟨⌈E / (mesh n / 2)⌉₊,Nat.ceil_le.mpr ((div_le_iff₀ d).mpr ?_),
    (div_le_iff₀ d).mp (Nat.le_ceil _),?_,le_rfl,?_⟩
  · push_cast
    apply em.trans
    unfold mesh
    field_simp
    norm_num
  · unfold grid
    linarith only [mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg en d.le)) d,
      div_mul_cancel₀ E d.ne']
  · rw [sub_self,mul_zero]
    exact mul_nonneg m.le (sub_nonneg.mpr b1)

/-- A table indexed by grid index and number of bins. Each output is a
list of cumulative counts in reverse order, excluding the known right end. -/
def table (X : Fin n → ℝ) (b : Knot) : Finset (List ℕ) :=
  (Finset.range (864*n^2+1) ×ˢ Finset.range (n+1)).image
    fun ij => decode X ij.2 b.2 b.1 (grid n ij.1)

theorem table_card (X : Fin n → ℝ) (b : Knot) :
    (table X b).card ≤ (864*n^2+1)*(n+1) := by
  unfold table
  exact Finset.card_image_le.trans (by simp)

theorem run_mem (hn : 0 < n) {r : List Knot} (hr : r ≠ []) (run : Run X b r) :
    r.map Prod.snd ∈ table X b := by
  cases r with
  | nil => contradiction
  | cons a r =>
    obtain ⟨u,v,h⟩ := run.1
    have ho : IsOptimal ramp X ((u ++ r.reverse) ++ a :: b :: v) := by simpa using h
    have ha := (List.isChain_cons_cons.mp run.2.1).1
    have bn := (ho.1.count b (by simp)).2.trans (upto_le X b.1)
    obtain ⟨k,hk,he⟩ := start_grid hn ho ha
    exact Finset.mem_image.mpr ⟨(k,(a :: r).length),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk),
        Finset.mem_range.mpr (Nat.lt_succ_of_le ((length_le run.2.1).trans bn))⟩,
      reconstruct hn run he⟩


/-- Right endpoints of maximal runs for distinct observations. -/
def ends (X : Fin n → ℝ) : Finset Knot :=
  insert (1,n) ((Finset.univ.image fun i => (X i, below X (X i))) ∪
    (Finset.univ.image fun i => (X i, upto X (X i))))

theorem ends_card (X : Fin n → ℝ) : (ends X).card ≤ 2*n+1 := by
  unfold ends
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Finset.card_union_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add (Finset.card_image_le.trans (by simp))
    (Finset.card_image_le.trans (by simp))

/-- Each record consists of a right endpoint and its decoded left counts.
The possible choices of a fixed or movable left endpoint are separate. -/
def records (X : Fin n → ℝ) : Finset (Knot × List ℕ) :=
  ((ends X) ×ˢ (Finset.range (864*n^2+1) ×ˢ Finset.range (n+1))).image
    fun e => (e.1, decode X e.2.2 e.1.2 e.1.1 (grid n e.2.1))

theorem records_card (X : Fin n → ℝ) :
    (records X).card ≤ (2*n+1)*((864*n^2+1)*(n+1)) := by
  unfold records
  apply Finset.card_image_le.trans
  simp only [Finset.card_product, Finset.card_range]
  exact Nat.mul_le_mul_right _ (ends_card X)

/-- The same finite set works simultaneously for every optimum. -/
theorem coverage (hn : 0 < n) (hX : Function.Injective X) {r : List Knot}
    (hr : r ≠ []) (run : Run X b r) (hb : b = (1,n) ∨ ∃ i, X i = b.1) :
    (b, r.map Prod.snd) ∈ records X := by
  have mem : b ∈ ends X := by
    rcases hb with rfl|⟨i,hi⟩
    · exact Finset.mem_insert_self _ _
    obtain ⟨u,v,h⟩ := run.1
    obtain ⟨l,r⟩ := h.1.count b (by simp)
    have bd := upto_le_succ hX b.1
    refine Finset.mem_insert_of_mem ?_
    apply Finset.mem_union.mpr
    rcases (show below X b.1 = b.2 ∨ upto X b.1 = b.2 by omega) with e|e
    · exact Or.inl (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Prod.ext hi (by simpa [hi])⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Prod.ext hi (by simpa [hi])⟩)
  obtain ⟨ij,hij,e⟩ := Finset.mem_image.mp (run_mem hn hr run)
  exact Finset.mem_image.mpr ⟨(b,ij),Finset.mem_product.mpr ⟨mem,hij⟩,Prod.ext rfl e⟩

end LinearZero.Scan
