module

public import LinearZero.RampBoxQ

/-!
# Bit sizes and trial counts for the rational ramp scan

The fuel of the decoder bounds the number of updates, but repeated rational
subtractions could still multiply denominators. In fact both running coordinates
live on fixed grids. For `U` the denominator divides `32 n²`. For `R` it divides
the least common multiple of the input denominators times `8192 n³`. These invariants hold
also for unsuccessful trials and for runs that do not encode an optimal path.
-/

@[expose] public section
namespace LinearZero.Scan.Q.Bits

variable {n D H i j k : ℕ} {X : Fin n → ℚ} {R U q r : ℚ}

def A (n : ℕ) := 32*n^2
def B (n : ℕ) := 8192*n^3
def common (X : Fin n → ℚ) := Finset.univ.lcm fun i => (X i).den

private theorem apos (hn : 0 < n) : 0 < A n := by unfold A; positivity
private theorem bpos (hn : 0 < n) : 0 < B n := by unfold B; positivity

theorem common_pos (X : Fin n → ℚ) : 0 < common X :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun _ _ => Rat.den_ne_zero _)

private theorem sub_scale {x y : ℚ} (hx : x.den ∣ D) (hy : y.den ∣ D) :
    (x-y).den ∣ D := (Rat.sub_den_dvd_lcm x y).trans (Nat.lcm_dvd hx hy)

private theorem div_scale (i D : ℕ) : ((i:ℚ)/D).den ∣ D := by
  have h := Rat.den_dvd i D
  rw [Rat.divInt_eq_div] at h
  push_cast at h
  exact_mod_cast h

private theorem mul_scale (k : ℕ) {x : ℚ} (h : x.den ∣ D) : (k*x : ℚ).den ∣ D := by
  apply (Rat.mul_den_dvd _ _).trans
  simpa using h

private theorem num_bound {x : ℚ} (hD : 0 < D) (hd : x.den ∣ D) (hx : |x| ≤ H) :
    x.num.natAbs ≤ H * D := by
  have h := hx
  conv_lhs at h => rw [← x.num_div_den]
  rw [abs_div,abs_of_pos (by positivity : (0:ℚ) < x.den),
    div_le_iff₀ (by positivity),← Int.cast_abs] at h
  have h' : x.num.natAbs ≤ H * x.den := by
    rw [← Int.ofNat_le,Int.natCast_natAbs,Int.natCast_mul]
    exact_mod_cast h
  exact h'.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd hD hd))

private theorem floor_bound (x : ℚ) : ⌊x⌋₊ ≤ x.num.natAbs := by
  have h : x ≤ (x.num.natAbs:ℚ) := by
    conv_lhs => rw [← x.num_div_den]
    rw [div_le_iff₀ (by positivity)]
    have h1 : (1:ℚ) ≤ x.den := by exact_mod_cast x.den_pos
    apply le_trans _ (le_mul_of_one_le_right (by positivity) h1)
    simpa using le_abs_self (x.num:ℚ)
  simpa only [Nat.floor_natCast] using Nat.floor_mono h

private theorem grid_eq (hn : 0 < n) (k : ℕ) : grid n k = (k:ℚ)/A n := by
  unfold grid mesh A
  push_cast
  field_simp
  ring

private theorem tick_eq (hn : 0 < n) : tick n = 1/(B n:ℚ) := by
  unfold tick mesh B
  push_cast
  field_simp
  ring

private theorem share_le (hn : 0 < n) (hi : i ≤ j) (hj : j ≤ n) :
    0 ≤ share n i j ∧ share n i j ≤ 1 := by
  unfold share
  constructor
  · exact sub_nonneg.mpr (by gcongr)
  · apply (sub_le_self _ (by positivity)).trans
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hj

private theorem share_den (n i j : ℕ) : (share n i j).den ∣ A n :=
  (sub_scale (div_scale j n) (div_scale i n)).trans
    (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) 32)

private theorem ticks (hn : 0 < n) (hi : i ≤ j) (hj : j ≤ n) :
    let x := share n i j / tick n
    x.den ∣ 1 ∧ |x| ≤ B n := by
  have hB := bpos hn
  have he : share n i j / tick n = share n i j * B n := by
    rw [tick_eq hn]
    field_simp
  have hq := share_le hn hi hj
  intro x
  unfold x
  rw [he]
  constructor
  · have e : share n i j * B n = ((8192 * n^2 * (j-i) : ℕ):ℚ) := by
      unfold share B
      push_cast [Nat.cast_sub hi]
      field_simp
    rw [e,Rat.den_natCast]
  · rw [abs_of_nonneg (mul_nonneg hq.1 (by positivity))]
    exact mul_le_of_le_one_left (by positivity) hq.2

/-- The rational expression rounded down before taking the integer square root. -/
def radicand (n : ℕ) (U q : ℚ) := (q/tick n)^2/(U-2*q)

private theorem delta_bound (hU : U.den ∣ A n) (hu : -4 ≤ U ∧ U ≤ 27)
    (hq : q.den ∣ A n) (h : 0 ≤ q ∧ q ≤ 1) :
    (U-2*q).den ∣ A n ∧ |U-2*q| ≤ 27 := by
  have h₂ := mul_scale 2 hq
  norm_num at h₂
  exact ⟨sub_scale hU h₂,abs_le.mpr (by constructor <;> linarith [hu.1,hu.2,h.1,h.2])⟩

/-- Even with zero or negative predicted squared height, both parts of
the reduced quotient are bounded before its floor is taken. -/
theorem radicand_bounds (hn : 0 < n) (hi : i ≤ j) (hj : j ≤ n)
    (hU : U.den ∣ A n) (hu : -4 ≤ U ∧ U ≤ 27) :
    let w := radicand n U (share n i j)
    w.num.natAbs ≤ (B n)^2 * A n ∧ w.den ≤ 27 * A n ∧
      ⌊w⌋₊ ≤ (B n)^2 * A n ∧ Nat.sqrt ⌊w⌋₊ ≤ 8*n*B n := by
  intro w
  let x := share n i j / tick n
  let y := U-2*share n i j
  obtain ⟨hd,hs⟩ := ticks hn hi hj
  have hxd : (x^2).den ∣ 1 := by
    rw [sq]
    exact (Rat.mul_den_dvd _ _).trans (by simpa using Nat.mul_dvd_mul hd hd)
  have hxn : (x^2).num.natAbs ≤ (B n)^2 := by
    have hx : |x^2| ≤ (((B n)^2:ℕ):ℚ) := by
      rw [abs_pow,Nat.cast_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hs _
    simpa using num_bound one_pos hxd hx
  obtain ⟨hyd,hy⟩ := delta_bound hU hu (share_den n i j) (share_le hn hi hj)
  have hyn : y.num.natAbs ≤ 27*A n := num_bound (apos hn) hyd (by norm_num;exact hy)
  have hyi : (y⁻¹).num.natAbs ≤ A n := by
    rw [Rat.num_inv,Int.natAbs_mul,Int.natAbs_natCast]
    have h1 : y.num.sign.natAbs ≤ 1 := by rw [Int.natAbs_sign]; split <;> decide
    exact (Nat.mul_le_mul_right _ h1).trans (by
      rw [one_mul]
      exact Nat.le_of_dvd (apos hn) hyd)
  have hyd' : (y⁻¹).den ≤ 27*A n := by
    rw [Rat.den_inv]
    split
    · have := apos hn
      omega
    · exact hyn
  have eq : w = x^2 * y⁻¹ := div_eq_mul_inv _ _
  have wn : w.num.natAbs ≤ (B n)^2 * A n := by
    rw [eq,Rat.mul_num]
    apply (Int.natAbs_ediv_le_natAbs _ _).trans
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hxn hyi
  have wd : w.den ≤ 27 * A n := by
    rw [eq]
    apply (Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _))
      (Rat.mul_den_dvd _ _)).trans
    simpa using Nat.mul_le_mul (Nat.le_of_dvd one_pos hxd) hyd'
  have fl := (floor_bound w).trans wn
  refine ⟨wn,wd,fl,?_⟩
  have ub : (B n)^2 * A n ≤ (8*n*B n)*(8*n*B n) := by
    unfold A
    nlinarith [Nat.zero_le ((B n)^2 * n^2)]
  exact (Nat.sqrt_le_sqrt (fl.trans ub)).trans_eq (Nat.sqrt_eq _)


theorem width_bounds (hn : 0 < n) (hi : i ≤ j) (hj : j ≤ n)
    (hU : U.den ∣ A n) (hu : -4 ≤ U ∧ U ≤ 27) :
    (width n U (share n i j)).den ∣ B n ∧ |width n U (share n i j)| ≤ 8*n := by
  obtain ⟨_,_,_,hw⟩ := radicand_bounds hn hi hj hU hu
  let w := Nat.sqrt ⌊radicand n U (share n i j)⌋₊
  rw [width]
  split
  · change ((w:ℚ)*tick n).den ∣ B n ∧ |(w:ℚ)*tick n| ≤ 8*n
    rw [tick_eq hn,← mul_div_assoc,mul_one]
    refine ⟨div_scale w _,?_⟩
    have h := bpos hn
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    exact_mod_cast hw
  · simp

/-- Invariant with `k` calls remaining. The lower bound on `U` uses
the remaining mass, so the decreases never total more than four. -/
structure Valid (X : Fin n → ℚ) (k j : ℕ) (R U : ℚ) : Prop where
  fuel : k ≤ n
  count : j ≤ n
  uScale : U.den ∣ A n
  uLower : -4 + 4*((j:ℚ)/n) ≤ U
  uUpper : U ≤ 27
  rScale : R.den ∣ common X * B n
  rSize : |R| ≤ 1 + 8*(n:ℚ)*(n-k)

theorem Valid.uBounds (h : Valid X k j R U) : -4 ≤ U ∧ U ≤ 27 :=
  ⟨(le_add_of_nonneg_right (by positivity)).trans h.uLower,h.uUpper⟩

private theorem end_bounds (hx : ∀ i, X i ∈ Set.Icc (0:ℚ) 1)
    (h : (R,j) ∈ ends X) : j ≤ n ∧ R.den ∣ common X ∧ |R| ≤ 1 := by
  have pt (i : Fin n) : (X i).den ∣ common X ∧ |X i| ≤ 1 :=
    ⟨Finset.dvd_lcm (Finset.mem_univ i),by rw [abs_of_nonneg (hx i).1];exact (hx i).2⟩
  simp only [ends,Finset.mem_insert,Finset.mem_union,Finset.mem_image,
    Finset.mem_univ,true_and,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨i,rfl,rfl⟩ | ⟨i,rfl,rfl⟩
  · simp
  · exact ⟨(Finset.card_le_univ _).trans_eq (Fintype.card_fin n),pt i⟩
  · exact ⟨(Finset.card_le_univ _).trans_eq (Fintype.card_fin n),pt i⟩

/-- All initial states in the definition of `records`, including
the row at zero energy and the endpoint at one. -/
theorem start_valid (hn : 0 < n) (hx : ∀ i, X i ∈ Set.Icc (0:ℚ) 1)
    (h : (R,j) ∈ ends X) (hf : k ≤ n) {r : ℕ} (hg : r ≤ 864*n^2) :
    Valid X k j R (grid n r) := by
  obtain ⟨hj,hR,hr⟩ := end_bounds hx h
  rw [grid_eq hn]
  refine ⟨hf,hj,div_scale _ _,?_,?_,dvd_mul_of_dvd_left hR _,?_⟩
  · have z : (j:ℚ)/n ≤ 1 := by rw [div_le_iff₀ (by positivity),one_mul];exact_mod_cast hj
    linarith [show 0 ≤ (r:ℚ)/A n by positivity]
  · have hp := apos hn
    rw [div_le_iff₀ (by positivity)]
    have t : r ≤ 27 * A n := by unfold A;linarith
    exact_mod_cast t
  · have f : (k:ℚ) ≤ n := by exact_mod_cast hf
    exact hr.trans (le_add_of_nonneg_right (by have := sub_nonneg.mpr f;positivity))

/-- A candidate can be tried regardless of whether it passes. This gives
bounds for the computed trial position even if the decoder rejects it. -/
theorem Valid.advance (h : Valid X (k+1) j R U) (hn : 0 < n) (hi : i ≤ j) :
    Valid X k i (R-width n U (share n i j)) (U-4*share n i j) := by
  obtain ⟨wd,ws⟩ := width_bounds hn hi h.count h.uScale h.uBounds
  have h₄ := mul_scale 4 (share_den n i j)
  norm_num at h₄
  refine ⟨(Nat.le_succ k).trans h.fuel,hi.trans h.count,sub_scale h.uScale h₄,?_,?_,
    sub_scale h.rScale (dvd_mul_of_dvd_right wd _),?_⟩
  · unfold share
    linarith [h.uLower]
  · linarith [h.uUpper,(share_le hn hi h.count).1]
  · have hr := h.rSize
    rw [Nat.cast_succ] at hr
    exact (abs_sub _ _).trans (by linarith)

/-- Input of one iteration. -/
structure State where
  j : ℕ
  R : ℚ
  U : ℚ
deriving DecidableEq

def State.chosen (s : State) (X : Fin n → ℚ) := pick X s.j s.R s.U

def State.next (s : State) (X : Fin n → ℚ) : State :=
  let i := s.chosen X
  let q := share n i s.j
  ⟨i,s.R-width n s.U q,s.U-4*q⟩

/-- One state per call which actually runs `pick`. -/
def trace (X : Fin n → ℚ) : ℕ → State → List State
  | 0, _ => []
  | k+1, s => s :: trace X k (s.next X)

theorem trace_decode (X : Fin n → ℚ) (k : ℕ) (s : State) :
    (trace X k s).map (fun t => t.chosen X) = decode X k s.j s.R s.U := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [trace,List.map_cons,ih,decode]
    rfl

theorem chosen_le (s : State) (X : Fin n → ℚ) : s.chosen X ≤ s.j :=
  (Nat.findGreatest_le (s.j-1)).trans (Nat.sub_le _ _)

theorem trace_valid (hn : 0 < n) {s t : State} (h : Valid X k s.j s.R s.U)
    (hm : t ∈ trace X k s) : ∃ f, Valid X (f+1) t.j t.R t.U := by
  induction k generalizing s with
  | zero => simp [trace] at hm
  | succ k ih =>
    rw [trace,List.mem_cons] at hm
    rcases hm with rfl|hm
    · exact ⟨k,h⟩
    exact ih (h.advance hn (chosen_le s X)) hm


/-! ## Uniform bounds on reduced rationals and natural numbers -/

/-- All magnitude bounds below use the same cap. -/
def cap (X : Fin n → ℚ) := (B n)^2 * A n * common X

theorem cap_eq (X : Fin n → ℚ) : cap X = 2^31 * n^8 * common X := by
  unfold cap B A
  ring

/-- Number of magnitude bits, excluding a separate sign. `b` bounds
the bit length of any shared denominator. -/
def bits (n b : ℕ) := 31 + 8*n.size + b

theorem cap_bits {b : ℕ} (h : common X ≤ 2^b) : (cap X).size ≤ bits n b := by
  rw [Nat.size_le,cap_eq,bits,pow_add,pow_add,mul_comm 8,pow_mul]
  have hn : n < 2^n.size := Nat.size_le.mp le_rfl
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h)
    (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left hn (by decide)) (by decide)) (by positivity))

theorem common_bits (X : Fin n → ℚ) :
    common X ≤ 2^(∑ i, (X i).den.size) := by
  have pos : 0 < ∏ i, (X i).den := Finset.prod_pos fun _ _ => Rat.den_pos _
  apply (Nat.le_of_dvd pos (Finset.lcm_dvd_prod _ _)).trans
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun _ _ => (Nat.size_le.mp le_rfl).le

theorem shared_cap_bits (hD : 0 < D) (hd : ∀ i, (X i).den ∣ D) :
    (cap X).size ≤ bits n D.size :=
  cap_bits ((Nat.le_of_dvd hD (Finset.lcm_dvd fun i _ => hd i)).trans
    (Nat.size_le.mp le_rfl).le)

def Fits (X : Fin n → ℚ) (x : ℚ) := x.num.natAbs ≤ cap X ∧ x.den ≤ cap X

theorem Fits.bits_le (h : Fits X q) :
    let b := bits n (∑ i, (X i).den.size)
    q.num.natAbs.size ≤ b ∧ q.den.size ≤ b :=
  ⟨(Nat.size_le_size h.1).trans (cap_bits (common_bits X)),
   (Nat.size_le_size h.2).trans (cap_bits (common_bits X))⟩

private theorem fit_scaled (hn : 0 < n)
    (hd : q.den ∣ A n * (common X * B n)) (h : |q| ≤ B n) : Fits X q := by
  have hA := apos hn
  have hB := bpos hn
  have hD := common_pos X
  have hpos : 0 < A n * (common X * B n) := by positivity
  have eq : B n * (A n * (common X * B n)) = cap X := by unfold cap;ring
  exact ⟨(num_bound hpos hd h).trans_eq eq, (Nat.le_of_dvd hpos hd).trans
    ((Nat.le_mul_of_pos_left _ hB).trans_eq eq)⟩

private theorem fit_A (hn : 0 < n) (hd : q.den ∣ A n) (h : |q| ≤ B n) : Fits X q :=
  fit_scaled hn (dvd_mul_of_dvd_left hd _) h

private theorem fit_R (hn : 0 < n) (hd : q.den ∣ common X * B n) (h : |q| ≤ B n) :
    Fits X q := fit_scaled hn (dvd_mul_of_dvd_right hd _) h

private theorem fit_square (hn : 0 < n) (hd : q.den ∣ 1) (h : |q| ≤ (B n:ℚ)^2) :
    Fits X q := by
  have ub : (B n)^2 ≤ cap X := (Nat.le_mul_of_pos_right _ (apos hn)).trans
    (Nat.le_mul_of_pos_right _ (common_pos X))
  have h' : |q| ≤ (((B n)^2 : ℕ):ℚ) := by simpa
  have h1 := num_bound one_pos hd h'
  rw [mul_one] at h1
  exact ⟨h1.trans ub,(Nat.le_of_dvd one_pos hd).trans
    ((show 1 ≤ (B n)^2 by have := bpos hn;exact Nat.succ_le_of_lt (by positivity)).trans ub)⟩

private theorem big (hn : 0 < n) :
    54*(1+8*(n:ℚ)^2) ≤ (B n:ℚ) ∧ 27 ≤ (B n:ℚ) ∧ 8*(n:ℚ) ≤ (B n:ℚ) := by
  have h : (1:ℚ) ≤ n := by exact_mod_cast hn
  have h' : (n:ℚ)^2 ≤ (n:ℚ)^3 := by nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (n:ℚ))]
  unfold B
  push_cast
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

private theorem fit_mesh (X : Fin n → ℚ) (hn : 0 < n) : Fits X (mesh n) ∧ Fits X (tick n) := by
  have ub := (big hn).2.1
  have e : mesh n = (2:ℚ)/A n := by
    unfold mesh A
    push_cast
    field_simp
    ring
  have hA : (1:ℚ) ≤ A n := by exact_mod_cast apos hn
  have hB : (1:ℚ) ≤ B n := by linarith
  rw [e,tick_eq hn]
  constructor
  · apply fit_A hn (by simpa using div_scale 2 (A n))
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    nlinarith
  · apply fit_R hn (dvd_mul_of_dvd_right (by simpa using div_scale 1 (B n)) _)
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    nlinarith

private theorem Valid.rBounds (h : Valid X k j R U) :
    |R| ≤ 1+8*(n:ℚ)^2 := by
  apply h.rSize.trans
  nlinarith [show (0:ℚ) ≤ n*k by positivity]

private theorem Valid.fitsR (h : Valid X k j R U) (hn : 0 < n) : Fits X R :=
  fit_R hn h.rScale (h.rBounds.trans (by linarith [(big hn).1,sq_nonneg (n:ℚ)]))

private theorem fit_share (hn : 0 < n) (hi : i ≤ j) (hj : j ≤ n) (X : Fin n → ℚ) :
    let q := share n i j
    Fits X q ∧ Fits X (2*q) ∧ Fits X (4*q) ∧
    Fits X (q/tick n) ∧ Fits X ((q/tick n)^2) := by
  intro q
  have hq := share_le hn hi hj
  have ub := (big hn).2.1
  have hd : q.den ∣ A n := share_den _ _ _
  obtain ⟨d,b⟩ := ticks hn hi hj
  refine ⟨fit_A hn hd ?_,fit_A hn ?_ ?_,fit_A hn ?_ ?_,fit_A hn (d.trans (one_dvd _)) b,
    fit_square hn ?_ ?_⟩
  · rw [abs_of_nonneg hq.1]; exact hq.2.trans (by linarith)
  · simpa using mul_scale 2 hd
  · rw [abs_mul,abs_of_nonneg hq.1];norm_num;linarith [hq.2]
  · simpa using mul_scale 4 hd
  · rw [abs_mul,abs_of_nonneg hq.1];norm_num;linarith [hq.2]
  · rw [sq]
    exact (Rat.mul_den_dvd _ _).trans (by simpa using Nat.mul_dvd_mul d d)
  · rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) b 2


private theorem Valid.fitsU (h : Valid X k j R U) (hn : 0 < n) : Fits X U := by
  obtain ⟨l,r⟩ := h.uBounds
  exact fit_A hn h.uScale (abs_le.mpr (by constructor <;> linarith [(big hn).2.1]))

private theorem fit_fraction (X : Fin n → ℚ) (hn : 0 < n) (hj : j ≤ n) :
    Fits X ((j:ℚ)/n) := by
  have d : n ∣ A n := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) 32
  apply fit_A hn ((div_scale j n).trans d)
  have ub : (j:ℚ)/n ≤ 1 := by rw [div_le_iff₀ (by positivity),one_mul];exact_mod_cast hj
  rw [abs_of_nonneg (by positivity)]
  linarith [(big hn).2.1]

private theorem radicand_fits (X : Fin n → ℚ) (hn : 0 < n) (hi : i ≤ j) (hj : j ≤ n)
    (hU : U.den ∣ A n) (hu : -4 ≤ U ∧ U ≤ 27) :
    let w := radicand n U (share n i j)
    Fits X w ∧ ⌊w⌋₊ ≤ cap X ∧ Nat.sqrt ⌊w⌋₊ ≤ cap X := by
  obtain ⟨wn,wd,fl,_⟩ := radicand_bounds hn hi hj hU hu
  have ub : (B n)^2 * A n ≤ cap X := Nat.le_mul_of_pos_right _ (common_pos X)
  have h1 : 27 ≤ B n := by exact_mod_cast (big hn).2.1
  have h2 : 27 ≤ (B n)^2 := by nlinarith
  exact ⟨⟨wn.trans ub,wd.trans ((Nat.mul_le_mul_right _ h2).trans ub)⟩,
    fl.trans ub,(Nat.sqrt_le_self _).trans (fl.trans ub)⟩

private theorem tested_point (h : Valid X k j R U) (hx : ∀ i, X i ∈ Set.Icc (0:ℚ) 1)
    {z : ℚ} (hz : z ∈ insert R (Finset.univ.image X)) :
    z.den ∣ common X * B n ∧ |z| ≤ 1+8*(n:ℚ)^2 := by
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact ⟨h.rScale,h.rBounds⟩
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  refine ⟨dvd_mul_of_dvd_left (Finset.dvd_lcm hi) _,?_⟩
  rw [abs_of_nonneg (hx i).1]
  exact (hx i).2.trans (le_add_of_nonneg_right (by positivity))

private theorem fit_test (hn : 0 < n) (h : Valid X k j R U)
    (hx : ∀ i, X i ∈ Set.Icc (0:ℚ) 1) {z : ℚ} (hz : z ∈ insert R (Finset.univ.image X))
    {d : ℚ} (hd : d.den ∣ A n) (hb : |d| ≤ 27) :
    Fits X z ∧ Fits X (R-z) ∧ Fits X (d*(R-z)) := by
  obtain ⟨zd,zb⟩ := tested_point h hx hz
  have d1 := sub_scale h.rScale zd
  have b1 : |R-z| ≤ 2*(1+8*(n:ℚ)^2) :=
    (abs_sub _ _).trans (by linarith [h.rBounds])
  have ub := (big hn).1
  refine ⟨fit_R hn zd (by linarith [sq_nonneg (n:ℚ)]),
    fit_R hn d1 (by linarith [sq_nonneg (n:ℚ)]),
    fit_scaled hn ((Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul hd d1)) ?_⟩
  rw [abs_mul]
  exact (mul_le_mul hb b1 (abs_nonneg _) (by norm_num)).trans (by linarith)

/-- The rational values in the trial for `i`. This includes the
intermediates of the square-root argument, the two possible next
coordinates, and the comparison against a point `z` in the finite test. -/
def operands (n i j : ℕ) (R U z : ℚ) : List ℚ :=
  let q := share n i j
  let w := width n U q
  let y := R-w
  [mesh n,tick n,R,U,(i:ℚ)/n,(j:ℚ)/n,q,2*q,4*q,q/tick n,(q/tick n)^2,
    U-2*q,radicand n U q,w,y,U-4*q,z,y-z,(U-2*q)*(y-z)]

/-- A single common bound covers all possible trial indices. Width is
bounded even in the branch where its rational expression is not evaluated. -/
theorem Valid.trial (h : Valid X (k+1) j R U) (hn : 0 < n)
    (hx : ∀ i, X i ∈ Set.Icc (0:ℚ) 1) (hi : i ≤ j) :
    let q := share n i j
    let w := radicand n U q
    ⌊w⌋₊ ≤ cap X ∧ Nat.sqrt ⌊w⌋₊ ≤ cap X ∧
      ∀ z ∈ insert (R - width n U q) (Finset.univ.image X),
        ∀ x ∈ operands n i j R U z, Fits X x := by
  obtain ⟨fr,fl,sq⟩ := radicand_fits X hn hi h.count h.uScale h.uBounds
  obtain ⟨fm,ft⟩ := fit_mesh X hn
  obtain ⟨fq,f2,f4,fd,fs⟩ := fit_share hn hi h.count X
  obtain ⟨d,b⟩ := delta_bound h.uScale h.uBounds (share_den n i j) (share_le hn hi h.count)
  obtain ⟨wd,wb⟩ := width_bounds hn hi h.count h.uScale h.uBounds
  have h' := h.advance hn hi
  refine ⟨fl,sq,?_⟩
  intro z hz
  obtain ⟨fz,fy,fc⟩ := fit_test hn h' hx hz d b
  simp only [operands,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff]
  exact ⟨fm,ft,h.fitsR hn,h.fitsU hn,fit_fraction X hn (hi.trans h.count),fit_fraction X hn h.count,
    fq,f2,f4,fd,fs,fit_A hn d (b.trans (big hn).2.1),fr,
    fit_R hn (dvd_mul_of_dvd_right wd _) (wb.trans (big hn).2.2),
    h'.fitsR hn,h'.fitsU hn,fz,fy,fc,fun _ => trivial⟩

/-- Exactly the finite domain mapped by `Q.records`. -/
def starts (X : Fin n → ℚ) := ends X ×ˢ (Finset.range (864*n^2+1) ×ˢ Finset.range (n+1))

abbrev Start := (ℚ × ℕ) × ℕ × ℕ

def initial (n : ℕ) (b : Start) : State := ⟨b.1.2,b.1.1,grid n b.2.1⟩

def visits (X : Fin n → ℚ) (b : Start) := trace X b.2.2 (initial n b)

theorem records_trace (X : Fin n → ℚ) :
    records X = (starts X).image fun b => (b.1,(visits X b).map (fun t => t.chosen X)) := by
  simp only [visits,trace_decode]
  rfl

theorem visit_valid (hn : 0 < n) (hx : ∀ i, X i ∈ Set.Icc (0:ℚ) 1)
    {b : Start} (hb : b ∈ starts X) {t : State} (ht : t ∈ visits X b) :
    ∃ f, Valid X (f+1) t.j t.R t.U := by
  simp only [starts,Finset.mem_product,Finset.mem_range,Nat.lt_succ_iff] at hb
  exact trace_valid hn (s := initial n b) (start_valid hn hx hb.1 hb.2.2 hb.2.1) ht

/-- The square-root argument, its integer square root, and each reduced
numerator and denominator in `operands` require at most `L` magnitude bits. -/
def TrialBits (X : Fin n → ℚ) (t : State) (i L : ℕ) : Prop :=
  let q := share n i t.j
  let w := radicand n t.U q
  ⌊w⌋₊.size ≤ L ∧ (Nat.sqrt ⌊w⌋₊).size ≤ L ∧
    ∀ z ∈ insert (t.R - width n t.U q) (Finset.univ.image X),
      ∀ x ∈ operands n i t.j t.R t.U z, x.num.natAbs.size ≤ L ∧ x.den.size ≤ L

private theorem trial_bits (hn : 0 < n) (hx : ∀ i, X i ∈ Set.Icc (0:ℚ) 1)
    {b : Start} (hb : b ∈ starts X) {t : State} (ht : t ∈ visits X b)
    (hi : i ≤ t.j) {L : ℕ} (ub : (cap X).size ≤ L) : TrialBits X t i L := by
  obtain ⟨k,h⟩ := visit_valid hn hx hb ht
  obtain ⟨hf,hs,ho⟩ := h.trial hn hx hi
  refine ⟨(Nat.size_le_size hf).trans ub,(Nat.size_le_size hs).trans ub,?_⟩
  intro z hz x h₁
  exact ⟨(Nat.size_le_size (ho z hz x h₁).1).trans ub,
    (Nat.size_le_size (ho z hz x h₁).2).trans ub⟩

/-- The magnitude bit length of every reduced numerator and denominator
in the scan is linear in the input denominator bits and `n.size`. The same
bound holds for the natural numbers passed to and returned by `Nat.sqrt`. -/
theorem scan_bits (hn : 0 < n) (hx : ∀ i, X i ∈ Set.Icc (0:ℚ) 1)
    {b : Start} (hb : b ∈ starts X) {t : State} (ht : t ∈ visits X b)
    (hi : i ≤ t.j) :
    TrialBits X t i (bits n (∑ r, (X r).den.size)) :=
  trial_bits hn hx hb ht hi (cap_bits (common_bits X))

/-- On a common input grid the bit bound depends only on the size
of its denominator, even when all the reduced denominators differ. -/
theorem scan_bits_shared (hn : 0 < n) (hx : ∀ i, X i ∈ Set.Icc (0:ℚ) 1)
    (hD : 0 < D) (hd : ∀ i, (X i).den ∣ D)
    {b : Start} (hb : b ∈ starts X) {t : State} (ht : t ∈ visits X b)
    (hi : i ≤ t.j) : TrialBits X t i (bits n D.size) :=
  trial_bits hn hx hb ht hi (shared_cap_bits hD hd)

/-- The inputs to cross multiplication in rational comparisons satisfy
the same bound. Each resulting integer has at most twice as many bits. -/
theorem Fits.cross_bits (hq : Fits X q) (hr : Fits X r) {L : ℕ} (h : (cap X).size ≤ L) :
    (q.num * r.den).natAbs.size ≤ 2*L := by
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.size_le,two_mul,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (hq.1.trans_lt (Nat.size_le.mp h))
    (hr.2.trans_lt (Nat.size_le.mp h))


/-! ## Counting actual trial indices

`search` implements the equations of `Nat.findGreatest` and records each
predicate call. Zero is a default and needs no test. A successful test
at index `i` leaves only indices strictly below `i` for later iterations.
-/

def search (P : ℕ → Prop) [DecidablePred P] : ℕ → ℕ × List ℕ
  | 0 => (0,[])
  | k+1 => if P (k+1) then (k+1,[k+1]) else
      let r := search P k
      (r.1,(k+1)::r.2)

theorem search_first (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    (search P k).1 = Nat.findGreatest P k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [search,Nat.findGreatest_succ]
    split <;> simp [ih]

theorem search_bound (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    (search P k).2.length + (search P k).1 ≤ k+1 ∧
    ∀ i ∈ (search P k).2, 0 < i ∧ i ≤ k := by
  induction k with
  | zero => simp [search]
  | succ k ih =>
    rw [search]
    split
    · simp; omega
    simp only [List.length_cons,List.forall_mem_cons]
    exact ⟨by omega, ⟨Nat.succ_pos _,le_rfl⟩,
      fun i hi => ⟨(ih.2 i hi).1,(ih.2 i hi).2.trans (Nat.le_succ _)⟩⟩

/-- The logged version of the inner loop records the pair of running
coordinates at which each unsuccessful or successful index was tried. -/
def State.searchAt (t : State) (X : Fin n → ℚ) :=
  search (passes X t.j t.R t.U) (t.j-1)

def State.tests (t : State) (X : Fin n → ℚ) :=
  (t.searchAt X).2.map fun i => (t,i)

theorem State.search_chosen (t : State) (X : Fin n → ℚ) :
    (t.searchAt X).1 = t.chosen X := search_first _ _

theorem State.test_bound (t : State) (X : Fin n → ℚ) :
    (t.tests X).length + t.chosen X ≤ t.j := by
  rw [← State.search_chosen,State.tests,List.length_map]
  obtain ⟨j,R,U⟩ := t
  cases j with
  | zero => exact le_rfl
  | succ j => exact (search_bound (passes X _ R U) j).1

/-- Returning the chosen indices and their trial log together makes
one call to `search` per iteration. -/
def logged (X : Fin n → ℚ) : ℕ → State → List ℕ × List (State × ℕ)
  | 0, _ => ([],[])
  | k+1,s =>
    let r := s.searchAt X
    let i := r.1
    let q := share n i s.j
    let rest := logged X k ⟨i,s.R-width n s.U q,s.U-4*q⟩
    (i :: rest.1,(r.2.map fun a => (s,a)) ++ rest.2)

theorem logged_eq (X : Fin n → ℚ) (k : ℕ) (s : State) :
    logged X k s = (decode X k s.j s.R s.U,(trace X k s).flatMap (fun t => t.tests X)) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [logged]
    dsimp only
    rw [State.search_chosen,ih,decode,trace,List.flatMap_cons]
    rfl

/-- A trial can be charged to a strictly smaller count than the last
one. Thus we have at most `j` trials over the entire run. -/
theorem logged_count (X : Fin n → ℚ) (k : ℕ) (s : State) :
    (logged X k s).2.length ≤ s.j := by
  rw [logged_eq]
  dsimp only
  induction k generalizing s with
  | zero => simp [trace]
  | succ k ih =>
    rw [trace,List.flatMap_cons,List.length_append]
    exact (Nat.add_le_add_left (ih (s.next X)) _).trans (s.test_bound X)

theorem logged_index {t s : State} (h : (t,i) ∈ (logged X k s).2) :
    t ∈ trace X k s ∧ 0 < i ∧ i < t.j := by
  rw [logged_eq] at h
  obtain ⟨r,hr,htr⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb,e⟩ := List.mem_map.mp htr
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  have hbb := (search_bound (passes X r.j r.R r.U) (r.j-1)).2 b hb
  exact ⟨hr,hbb.1,by omega⟩

/-- Every entry of the actual trial log meets the size bound. -/
theorem logged_bits (hn : 0 < n) (hx : ∀ i, X i ∈ Set.Icc (0:ℚ) 1)
    {b : Start} (hb : b ∈ starts X) {t : State}
    (h : (t,i) ∈ (logged X b.2.2 (initial n b)).2) :
    TrialBits X t i (bits n (∑ r, (X r).den.size)) := by
  obtain ⟨ht,_,hi⟩ := logged_index h
  exact scan_bits hn hx hb ht hi.le

theorem records_logged (X : Fin n → ℚ) :
    records X = (starts X).image fun b => (b.1,(logged X b.2.2 (initial n b)).1) := by
  simp only [logged_eq]
  rfl

private theorem ends_card (X : Fin n → ℚ) : (ends X).card ≤ 2*n + 1 := by
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Finset.card_union_le _ _).trans
  rw [two_mul]
  exact Nat.add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp))

private theorem ends_count (h : (R,j) ∈ ends X) : j ≤ n := by
  simp only [ends,Finset.mem_insert,Finset.mem_union,Finset.mem_image,
    Finset.mem_univ,true_and,Prod.mk.injEq] at h
  rcases h with ⟨_,rfl⟩ | ⟨i,_,rfl⟩ | ⟨i,_,rfl⟩
  · exact le_rfl
  · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Count all calls to `passes` when each row of `Q.records` is decoded
independently. This is a count of tests, excluding point comparisons and
integer arithmetic internal to one test. -/
theorem records_tests (X : Fin n → ℚ) :
    ∑ b ∈ starts X, (logged X b.2.2 (initial n b)).2.length ≤
      (2*n+1) * ((864*n^2+1)*(n+1)) * n := by
  refine (Finset.sum_le_card_nsmul _ _ n ?_).trans ?_
  · intro b hb
    exact (logged_count _ _ _).trans (ends_count (Finset.mem_product.mp hb).1)
  · rw [smul_eq_mul,starts,Finset.card_product,Finset.card_product,Finset.card_range,
      Finset.card_range]
    exact Nat.mul_le_mul_right n (Nat.mul_le_mul_right _ (ends_card X))

/-! ## Sharing all requested lengths at the same endpoint and energy -/

theorem decode_take {m : ℕ} (X : Fin n → ℚ) (h : k ≤ m) (j : ℕ) (R U : ℚ) :
    (decode X m j R U).take k = decode X k j R U := by
  induction k generalizing m j R U with
  | zero => simp [decode]
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [decode,decode]
      dsimp only
      rw [List.take_succ_cons,ih (Nat.le_of_succ_le_succ h)]

abbrev Cell := (ℚ × ℕ) × ℕ

def cells (X : Fin n → ℚ) := ends X ×ˢ Finset.range (864*n^2+1)

def cellState (n : ℕ) (c : Cell) := initial n (c.1,c.2,n)

/-- One full decode supplies every requested prefix at this cell. -/
def prefixes (X : Fin n → ℚ) (c : Cell) :=
  let s := cellState n c
  let path := decode X n s.j s.R s.U
  (Finset.range (n+1)).image fun k => (c.1,path.take k)

def sharedRecords (X : Fin n → ℚ) := (cells X).biUnion (prefixes X)

theorem shared_eq_records (X : Fin n → ℚ) : sharedRecords X = records X := by
  ext v
  simp only [sharedRecords,cells,prefixes,cellState,initial,records,
    Finset.mem_biUnion,Finset.mem_image,Finset.mem_product,
    Finset.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨e,r⟩,⟨he,hr⟩,k,hk,eq⟩
    refine ⟨(e,r,k),⟨he,hr,hk⟩,?_⟩
    rw [decode_take X hk] at eq
    exact eq
  · rintro ⟨⟨e,r,k⟩,⟨he,hr,hk⟩,eq⟩
    refine ⟨(e,r),⟨he,hr⟩,k,hk,?_⟩
    rw [decode_take X hk]
    exact eq

/-- The shared scan still produces exactly the real table. -/
theorem shared_records_real (X : Fin n → ℚ) :
    Scan.records (real X) = (sharedRecords X).image (fun p => (knot p.1,p.2)) := by
  rw [shared_eq_records,records_real]

theorem cells_card (X : Fin n → ℚ) : (cells X).card ≤ (2*n+1)*(864*n^2+1) := by
  rw [cells,Finset.card_product,Finset.card_range]
  exact Nat.mul_le_mul_right _ (ends_card X)

def cellLog (X : Fin n → ℚ) (c : Cell) := (logged X n (cellState n c)).2

theorem cell_bits (hn : 0 < n) (hx : ∀ i, X i ∈ Set.Icc (0:ℚ) 1)
    {c : Cell} (hc : c ∈ cells X) {t : State} (h : (t,i) ∈ cellLog X c) :
    TrialBits X t i (bits n (∑ r, (X r).den.size)) := by
  obtain ⟨he,hg⟩ := Finset.mem_product.mp hc
  apply logged_bits hn hx (b := (c.1,c.2,n)) _ h
  exact Finset.mem_product.mpr ⟨he,Finset.mem_product.mpr ⟨hg,Finset.mem_range.mpr (Nat.lt_succ_self _)⟩⟩

private theorem cell_count {c : Cell} (h : c ∈ cells X) : (cellLog X c).length ≤ n :=
  (logged_count _ _ _).trans (ends_count (Finset.mem_product.mp h).1)

/-- At most `n` calls to `passes` per cell, summing to a quartic bound
when one full trace is used for all lengths. -/
theorem shared_tests (X : Fin n → ℚ) :
    ∑ c ∈ cells X, (cellLog X c).length ≤ (2*n+1)*(864*n^2+1)*n := by
  apply (Finset.sum_le_card_nsmul _ _ n (fun _ hc => cell_count hc)).trans
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (cells_card X)

/-- The finite set quantified over by `passes` at logged trial `r`. -/
def points (X : Fin n → ℚ) (r : State × ℕ) : Finset ℚ :=
  insert (r.1.R - width n r.1.U (share n r.2 r.1.j)) (Finset.univ.image X)

theorem points_card (X : Fin n → ℚ) (r : State × ℕ) : (points X r).card ≤ n+1 := by
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    (Finset.card_image_le.trans (by simp)) _)

/-- Even checking all trial points, including after a feasible point
has been found, costs at most this many point tests. -/
theorem shared_points (X : Fin n → ℚ) :
    ∑ c ∈ cells X, ((cellLog X c).map (fun r => (points X r).card)).sum ≤
      (2*n+1)*(864*n^2+1)*n*(n+1) := by
  apply le_trans _ (Nat.mul_le_mul_right (n+1) (shared_tests X))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro c _
  apply (List.sum_le_length_nsmul _ (n+1) ?_).trans
  · rw [List.length_map,smul_eq_mul]
  · intro j hj
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hj
    exact points_card _ _

/-! ## One test per trial on a sorted sample

The counts reduce to two adjacent sample coordinates. The feasible point
nearest the prediction from the left suffices, even for a nonpositive
coefficient. No strict ordering or distinctness of the sample is needed.
-/

theorem below_iff (h : Monotone X) (a : Fin n) (z : ℚ) :
    below X z ≤ a.val ↔ z ≤ X a := by
  unfold below
  constructor
  · intro ha
    by_contra! hz
    have hl : Finset.Iic a ⊆ Finset.univ.filter (fun b => X b < z) := by
      intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h (Finset.mem_Iic.mp hb)).trans_lt hz⟩
    have hu := (Finset.card_le_card hl).trans ha
    rw [Fin.card_Iic] at hu
    omega
  · intro hz
    rw [← Fin.card_Iio a]
    apply Finset.card_le_card
    intro b hb
    apply Finset.mem_Iio.mpr
    by_contra! he
    exact ((hz.trans (h he)).not_gt (Finset.mem_filter.mp hb).2)

theorem upto_iff (h : Monotone X) (a : Fin n) (z : ℚ) :
    a.val + 1 ≤ upto X z ↔ X a ≤ z := by
  unfold upto
  constructor
  · intro ha
    by_contra! hz
    have hl : Finset.univ.filter (fun b => X b ≤ z) ⊆ Finset.Iio a := by
      intro b hb
      apply Finset.mem_Iio.mpr
      by_contra! he
      exact (hz.trans_le (h he)).not_ge (Finset.mem_filter.mp hb).2
    have hu := ha.trans (Finset.card_le_card hl)
    rw [Fin.card_Iio] at hu
    omega
  · intro hz
    rw [← Fin.card_Iic a]
    apply Finset.card_le_card
    intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h (Finset.mem_Iic.mp hb)).trans hz⟩

/-- Two sample accesses replace the entire finite existential in `passes`. -/
def single (X : Fin n → ℚ) (j : ℕ) (R U : ℚ) (i : ℕ) : Prop :=
  if h : 0 < i ∧ i < n then
    let q := share n i j
    let y := R - width n U q
    let z := min y (X ⟨i,h.2⟩)
    X ⟨i-1,by omega⟩ ≤ z ∧ (U-2*q)*(y-z) ≤ mesh n
  else False

instance (X : Fin n → ℚ) (j : ℕ) (R U : ℚ) : DecidablePred (single X j R U) :=
  fun i => by unfold single; split <;> (try dsimp) <;> infer_instance

theorem passes_single (h : Monotone X) (hi : 0 < i) (hin : i < n) (j : ℕ) (R U : ℚ) :
    passes X j R U i ↔ single X j R U i := by
  let a : Fin n := ⟨i,hin⟩
  let b : Fin n := ⟨i-1,by omega⟩
  let q := share n i j
  let y := R - width n U q
  let z := min y (X a)
  have hu : ∀ t, i ≤ upto X t ↔ X b ≤ t := by
    intro t
    have hb : b.val + 1 = i := Nat.sub_add_cancel hi
    simpa only [hb] using upto_iff h b t
  rw [single,dite_eq_left ⟨hi,hin⟩]
  change (∃ t ∈ insert y (Finset.univ.image X), (below X t ≤ a.val ∧ i ≤ upto X t) ∧
    t ≤ y ∧ (U-2*q)*(y-t) ≤ mesh n) ↔ X b ≤ z ∧ (U-2*q)*(y-z) ≤ mesh n
  simp only [hu,below_iff h]
  constructor
  · rintro ⟨t,_,⟨ht,hb⟩,hy,he⟩
    have htz : t ≤ z := le_min hy ht
    refine ⟨hb.trans htz,?_⟩
    rcases le_total 0 (U-2*q) with hd|hd
    · exact (mul_le_mul_of_nonneg_left (sub_le_sub_left htz _) hd).trans he
    · exact (mul_nonpos_of_nonpos_of_nonneg hd (sub_nonneg.mpr (min_le_left _ _))).trans
        (by unfold mesh; positivity)
  · rintro ⟨hb,he⟩
    refine ⟨z,?_,⟨min_le_right _ _,hb⟩,min_le_left _ _,he⟩
    unfold z
    apply min_rec
    · exact fun _ => Finset.mem_insert_self _ _
    · exact fun _ => Finset.mem_insert_of_mem (Finset.mem_image_of_mem X (Finset.mem_univ _))

/-- Substitution in the descending search preserves both the result and
the complete trial log, including failed trials. -/
theorem search_single (h : Monotone X) (hj : j ≤ n) (R U : ℚ) :
    search (passes X j R U) (j-1) = search (single X j R U) (j-1) := by
  suffices aux : ∀ k ≤ j-1, search (passes X j R U) k = search (single X j R U) k from
    aux _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro hk
    rw [search,search,ih (by omega)]
    simp only [passes_single h (Nat.succ_pos k) (by omega)]

/-- The logged decoder with `single` as its only test. -/
def sortedLogged (X : Fin n → ℚ) : ℕ → State → List ℕ × List (State × ℕ)
  | 0, _ => ([],[])
  | k+1,s =>
    let r := search (single X s.j s.R s.U) (s.j-1)
    let i := r.1
    let q := share n i s.j
    let rest := sortedLogged X k ⟨i,s.R-width n s.U q,s.U-4*q⟩
    (i :: rest.1,(r.2.map fun a => (s,a)) ++ rest.2)

theorem sortedLogged_eq (h : Monotone X) {s : State} (hj : s.j ≤ n) (k : ℕ) :
    sortedLogged X k s = logged X k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [sortedLogged,logged,← search_single h hj]
    dsimp only
    have hl : (s.searchAt X).1 ≤ n :=
      (s.search_chosen X).le.trans ((chosen_le s X).trans hj)
    rw [ih] <;> first | rfl | exact hl

def sortedCell (X : Fin n → ℚ) (c : Cell) := sortedLogged X n (cellState n c)

theorem sortedCell_eq (h : Monotone X) {c : Cell} (hc : c ∈ cells X) :
    sortedCell X c = logged X n (cellState n c) :=
  sortedLogged_eq h (ends_count (Finset.mem_product.mp hc).1) _

/-- One run per cell. Every requested length is read from the result. -/
def sortedRecords (X : Fin n → ℚ) :=
  (cells X).biUnion fun c =>
    let path := (sortedCell X c).1
    (Finset.range (n+1)).image fun k => (c.1,path.take k)

theorem sorted_records (h : Monotone X) : sortedRecords X = records X := by
  rw [← shared_eq_records]
  unfold sortedRecords sharedRecords
  apply Finset.biUnion_congr rfl
  intro c hc
  rw [sortedCell_eq h hc,logged_eq]
  rfl

theorem sorted_records_real (h : Monotone X) :
    Scan.records (real X) = (sortedRecords X).image (fun p => (knot p.1,p.2)) := by
  rw [sorted_records h,records_real]

/-- A quartic bound on the number of two-coordinate tests. -/
theorem sorted_tests (h : Monotone X) :
    ∑ c ∈ cells X, (sortedCell X c).2.length ≤ (2*n+1)*(864*n^2+1)*n := by
  refine le_trans (Finset.sum_le_sum ?_) (shared_tests X)
  intro c hc
  rw [sortedCell_eq h hc]
  exact le_rfl

theorem sorted_bits (h : Monotone X) (hn : 0 < n) (hx : ∀ i, X i ∈ Set.Icc (0:ℚ) 1)
    {c : Cell} (hc : c ∈ cells X) {s : State} (hm : (s,i) ∈ (sortedCell X c).2) :
    TrialBits X s i (bits n (∑ r, (X r).den.size)) := by
  rw [sortedCell_eq h hc] at hm
  exact cell_bits hn hx hc hm

/-! ## Sorting once preserves the table on arbitrarily labelled input -/

variable (X : Fin n → ℚ) (σ : Equiv.Perm (Fin n))

theorem below_relabel (z : ℚ) : below (X ∘ σ) z = below X z := by
  simp only [below,Finset.card_filter,Function.comp_apply]
  exact Equiv.sum_comp σ (fun i => if X i < z then 1 else 0)

theorem upto_relabel (z : ℚ) : upto (X ∘ σ) z = upto X z := by
  simp only [upto,Finset.card_filter,Function.comp_apply]
  exact Equiv.sum_comp σ (fun i => if X i ≤ z then 1 else 0)

theorem passes_relabel (j : ℕ) (R U : ℚ) (i : ℕ) :
    passes (X ∘ σ) j R U i ↔ passes X j R U i := by
  simp only [passes,Finset.image_comp,Finset.image_univ_of_surjective σ.surjective,
    below_relabel,upto_relabel]

theorem decode_relabel (k j : ℕ) (R U : ℚ) :
    decode (X ∘ σ) k j R U = decode X k j R U := by
  induction k generalizing j R U with
  | zero => rfl
  | succ k ih =>
    have he : pick (X ∘ σ) j R U = pick X j R U := by
      exact le_antisymm
        (Nat.findGreatest_mono (fun i => (passes_relabel X σ j R U i).mp) le_rfl)
        (Nat.findGreatest_mono (fun i => (passes_relabel X σ j R U i).mpr) le_rfl)
    rw [decode,decode,he]
    dsimp only
    rw [ih]

theorem ends_relabel : ends (X ∘ σ) = ends X := by
  have him (f : Fin n → ℚ × ℕ) : Finset.univ.image (fun i => f (σ i)) =
      Finset.univ.image f := by
    change Finset.univ.image (f ∘ σ) = _
    rw [Finset.image_comp,Finset.image_univ_of_surjective σ.surjective]
  simp only [ends,below_relabel,upto_relabel,Function.comp_apply]
  rw [him (fun i => (X i,below X (X i))),him (fun i => (X i,upto X (X i)))]

theorem records_relabel : records (X ∘ σ) = records X := by
  simp only [records,ends_relabel,decode_relabel]

def ordered (X : Fin n → ℚ) := X ∘ Tuple.sort X

theorem ordered_records : sortedRecords (ordered X) = records X :=
  (sorted_records (Tuple.monotone_sort X)).trans (records_relabel X _)

theorem ordered_records_real :
    Scan.records (real X) = (sortedRecords (ordered X)).image (fun p => (knot p.1,p.2)) := by
  rw [ordered_records,records_real]

theorem ordered_tests :
    ∑ c ∈ cells (ordered X), (sortedCell (ordered X) c).2.length ≤ (2*n+1)*(864*n^2+1)*n :=
  sorted_tests (Tuple.monotone_sort X)

theorem ordered_bits (hn : 0 < n) (hx : ∀ i, X i ∈ Set.Icc (0:ℚ) 1)
    {c : Cell} (hc : c ∈ cells (ordered X)) {s : State} (hm : (s,i) ∈ (sortedCell (ordered X) c).2) :
    TrialBits (ordered X) s i (bits n (∑ r, (X r).den.size)) := by
  rw [← Equiv.sum_comp (Tuple.sort X) (fun i => (X i).den.size)]
  exact sorted_bits (Tuple.monotone_sort X) hn (fun i => hx (Tuple.sort X i)) hc hm

end LinearZero.Scan.Q.Bits
