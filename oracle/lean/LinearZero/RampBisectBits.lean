module

public import LinearZero.RampBisectQ

/-!
# Bit bounds for anchored bisection

Write the masses and offsets as `P/n` and `C/n`, and the length as
`A/B`. The executable integer search represents an interval by
`[lo, hi] / (n² d)`. Each descent doubles `d`. All rounded widths
share the single output denominator `4096 n² 2^b`.

We compare each branch with the rational implementation and track
the sizes of the operands at every visited interval. The accounting
is for integer operations, independently of their implementation.
-/

@[expose] public section
namespace LinearZero.Approx.Bits

variable {n : ℕ}

/-- Integer data of a run, including padding. -/
structure Input (n : ℕ) where
  P : Fin n → ℕ
  C : Fin n → ℕ
  A : ℕ
  B : ℕ

structure Encodes (I : Input n) (D : Data n) (L : ℚ) : Prop where
  mass : ∀ i, D.p i = (I.P i:ℚ)/n
  offset : ∀ i, D.c i = (I.C i:ℚ)/n
  length : L = (I.A:ℚ)/I.B
  pos : 0 < I.B

structure Frame where
  lo : ℕ
  hi : ℕ
  d : ℕ

def start (n : ℕ) : Frame := ⟨1,25*n^2,1⟩

namespace Frame
variable (s : Frame)

def center := s.lo + s.hi

def twice := 2*s.d

def pushLo : Frame := ⟨s.center,2*s.hi,s.twice⟩
def pushHi : Frame := ⟨2*s.lo,s.center,s.twice⟩

def l (n : ℕ) : ℚ := s.lo / ((n:ℚ)^2 * s.d)
def u (n : ℕ) : ℚ := s.hi / ((n:ℚ)^2 * s.d)
def mid (n : ℕ) := (s.l n + s.u n)/2

structure Good (n : ℕ) : Prop where
  positive : 0 < s.d
  lower : s.d ≤ s.lo
  ordered : s.lo ≤ s.hi
  upper : s.hi ≤ 25*n^2*s.d

theorem start_good (hn : 0 < n) : (start n).Good n := by
  refine ⟨Nat.zero_lt_one,le_rfl,?_,by simp [start]⟩
  simp only [start]
  exact Nat.succ_le_of_lt (by positivity)

variable {s}
theorem Good.lo (h : s.Good n) : s.pushLo.Good n := by
  obtain ⟨hd,hl,ho,hu⟩ := h
  constructor <;> simp only [pushLo,center,twice] <;> linarith

theorem Good.hi (h : s.Good n) : s.pushHi.Good n := by
  obtain ⟨hd,hl,ho,hu⟩ := h
  constructor <;> simp only [pushHi,center,twice] <;> linarith

theorem pushLo_eq (n : ℕ) (s : Frame) :
    s.pushLo.l n = s.mid n ∧ s.pushLo.u n = s.u n := by
  simp only [pushLo,center,twice,l,u,mid,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> ring

theorem pushHi_eq (n : ℕ) (s : Frame) :
    s.pushHi.l n = s.l n ∧ s.pushHi.u n = s.mid n := by
  simp only [pushHi,center,twice,l,u,mid,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> ring

end Frame

def scale (n b : ℕ) : ℕ := 4096*n^2*2^b

theorem scale_eq (n b : ℕ) : (scale n b:ℚ) = Data.scale n b := by
  simp [scale,Data.scale]

structure Trace where
  out : Frame
  prior : List Frame

def Trace.add (s : Frame) (t : Trace) : Trace := ⟨t.out,s :: t.prior⟩

def Trace.visited (t : Trace) := t.out :: t.prior

namespace Input
variable (I : Input n)

/-- Numerator and denominator of the squared width in output ticks. -/
def num (b : ℕ) (s : Frame) (i : Fin n) := (scale n b * I.P i)^2 * s.twice

def den (s : Frame) (i : Fin n) := s.center + I.C i * n * s.twice

def ticks (b : ℕ) (s : Frame) (i : Fin n) := Nat.sqrt (I.num b s i / I.den s i)

def total (b : ℕ) (s : Frame) := ∑ i, I.ticks b s i

def walk (b : ℕ) : ℕ → Frame → Trace
  | 0, s => ⟨s,[]⟩
  | k+1, s =>
    let w := I.total b s
    if (s.hi-s.lo)*n*scale n b ≤ s.d then ⟨s,[]⟩
    else if I.A * scale n b < w * I.B then Trace.add s (walk b k s.pushLo)
    else if (w+n)*I.B < I.A * scale n b then Trace.add s (walk b k s.pushHi)
    else ⟨s,[]⟩

def search (b : ℕ) := I.walk b (Run.steps n b) (start n)

variable {I} {D : Data n} {L : ℚ} {s : Frame}

theorem den_pos (I : Input n) (h : s.Good n) (i : Fin n) : 0 < I.den s i :=
  Nat.add_pos_left (Nat.add_pos_left (h.positive.trans_le h.lower) _) _

theorem ratio_eq (hn : 0 < n) (h : Encodes I D L) (b : ℕ) (hs : s.Good n) (i : Fin n) :
    (Data.scale n b * D.p i)^2 / (s.mid n + D.c i) = (I.num b s i : ℚ)/I.den s i := by
  have hd := hs.positive
  have hpos := hd.trans_le hs.lower
  rw [h.mass,h.offset,← scale_eq]
  unfold Frame.mid Frame.l Frame.u num den Frame.twice Frame.center
  push_cast
  field_simp

theorem floor_eq (hn : 0 < n) (h : Encodes I D L) (b : ℕ) (hs : s.Good n) (i : Fin n) :
    ⌊(Data.scale n b * D.p i)^2 / (s.mid n + D.c i)⌋₊ = I.num b s i / I.den s i := by
  rw [ratio_eq hn h b hs,Nat.floor_div_eq_div]

theorem width_eq (hn : 0 < n) (h : Encodes I D L) (b : ℕ) (hs : s.Good n) (i : Fin n) :
    D.width b (s.mid n) i = (I.ticks b s i : ℚ) / scale n b := by
  rw [Data.width,floor_eq hn h b hs,scale_eq]
  rfl

theorem total_eq (hn : 0 < n) (h : Encodes I D L) (b : ℕ) (hs : s.Good n) :
    (∑ i, D.width b (s.mid n) i) = (I.total b s:ℚ) / scale n b := by
  simp only [total,Nat.cast_sum,Finset.sum_div,width_eq hn h b hs]

private theorem short_iff (hn : 0 < n) (b : ℕ) (hs : s.Good n) :
    (s.u n - s.l n)*(n:ℚ)^3 ≤ 1/Data.scale n b ↔
    (s.hi-s.lo)*n*scale n b ≤ s.d := by
  have hd := hs.positive
  have hz : 0 < scale n b := by unfold scale; positivity
  rw [← scale_eq,Frame.u,Frame.l,← sub_div,← Nat.cast_sub hs.ordered]
  field_simp
  norm_cast

private theorem low_iff (hn : 0 < n) (h : Encodes I D L) (b : ℕ) (w : ℕ) :
    L < (w:ℚ) / scale n b ↔ I.A * scale n b < w * I.B := by
  have hz : 0 < scale n b := by unfold scale; positivity
  rw [h.length,div_lt_div_iff₀ (by exact_mod_cast h.pos) (by positivity)]
  norm_cast

private theorem high_iff (hn : 0 < n) (h : Encodes I D L) (b : ℕ) (w : ℕ) :
    (w:ℚ) / scale n b + n / Data.scale n b < L ↔ (w+n)*I.B < I.A * scale n b := by
  have hz : 0 < scale n b := by unfold scale; positivity
  rw [h.length,← scale_eq,← add_div,div_lt_div_iff₀ (by positivity) (by exact_mod_cast h.pos)]
  norm_cast

theorem walk_eq (hn : 0 < n) (h : Encodes I D L) (b k : ℕ) (hs : s.Good n) :
    D.search b L k (s.l n) (s.u n) = (I.walk b k s).out.mid n := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have hw : (∑ i, D.width b ((s.l n + s.u n)/2) i) = (I.total b s:ℚ) / scale n b :=
      total_eq hn h b hs
    rw [Data.search,walk]
    simp only [short_iff hn b hs,hw,low_iff hn h b,high_iff hn h b]
    split
    · rfl
    split
    · have e := ih hs.lo
      rw [(s.pushLo_eq n).1,(s.pushLo_eq n).2] at e
      exact e
    split
    · have e := ih hs.hi
      rw [(s.pushHi_eq n).1,(s.pushHi_eq n).2] at e
      exact e
    · rfl

theorem walk_bound (I : Input n) (b k : ℕ) (hs : s.Good n) :
    (I.walk b k s).visited.length ≤ k+1 ∧
    ∀ r ∈ (I.walk b k s).visited, r.Good n ∧ r.d ≤ s.d * 2^k := by
  induction k generalizing s with
  | zero => simp [walk,Trace.visited,hs]
  | succ k ih =>
    have le : s.d ≤ s.d * 2^(k+1) := Nat.le_mul_of_pos_right _ (by positivity)
    have stop : (Trace.mk s []).visited.length ≤ k+1+1 ∧
        ∀ r ∈ (Trace.mk s []).visited, r.Good n ∧ r.d ≤ s.d * 2^(k+1) := by
      simp [Trace.visited,hs,le]
    have descend (s' : Frame) (he : s'.d = 2*s.d) (h : s'.Good n) :
        (Trace.add s (I.walk b k s')).visited.length ≤ k+1+1 ∧
        ∀ r ∈ (Trace.add s (I.walk b k s')).visited, r.Good n ∧ r.d ≤ s.d * 2^(k+1) := by
      obtain ⟨count,hg⟩ := ih h
      have hd : s'.d * 2^k = s.d * 2^(k+1) := by rw [he,pow_succ]; ring
      rw [hd] at hg
      constructor
      · exact Nat.succ_le_succ count
      · intro r hr
        simp only [Trace.add,Trace.visited,List.mem_cons] at hr
        rcases hr with h|rfl|h
        · exact hg _ (List.mem_cons.mpr (.inl h))
        · exact ⟨hs,le⟩
        · exact hg _ (List.mem_cons.mpr (.inr h))
    simp only [walk]
    split
    · exact stop
    split
    · exact descend s.pushLo rfl hs.lo
    split
    · exact descend s.pushHi rfl hs.hi
    · exact stop

theorem search_bound (I : Input n) (hn : 0 < n) (b : ℕ) :
    (I.search b).visited.length ≤ Run.steps n b + 1 ∧
    ∀ r ∈ (I.search b).visited, r.Good n ∧ r.d ≤ 2^(Run.steps n b) := by
  have h := I.walk_bound b (Run.steps n b) (Frame.start_good hn)
  simpa only [search, start,one_mul] using h

theorem widths_eq (hn : 0 < n) (h : Encodes I D L) (b : ℕ) (i : Fin n) :
    D.widths b L i = (I.ticks b (I.search b).out i:ℚ)/scale n b := by
  have e := walk_eq hn h b (Run.steps n b) (Frame.start_good hn)
  have lo : (start n).l n = 1/(n:ℚ)^2 := by simp [Frame.l,start]
  have hi : (start n).u n = 25 := by simp [Frame.u,start]; field_simp
  rw [lo,hi] at e
  rw [Data.widths,e]
  exact width_eq hn h b ((I.search_bound hn b).2 _ List.mem_cons_self).1 i

theorem total_mass (hn : 0 < n) (h : Encodes I D L) : ∑ i, I.P i ≤ n := by
  have e := D.total
  simp only [h.mass,← Finset.sum_div,← Nat.cast_sum] at e
  exact_mod_cast (div_le_one (by positivity : 0 < (n:ℚ))).mp e

theorem mass_le (hn : 0 < n) (h : Encodes I D L) (i : Fin n) : I.P i ≤ n :=
  (Finset.single_le_sum (f := I.P) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
    (total_mass hn h)

/-- The integer square root is only applied to numbers at most
`(scale n b * Pᵢ)^2`, even at the smallest admissible squared height. -/
theorem radicand_le (I : Input n) (b : ℕ) (hs : s.Good n) (i : Fin n) :
    I.num b s i / I.den s i ≤ (scale n b * I.P i)^2 := by
  have h : s.twice ≤ I.den s i := by
    have hd := hs.lower
    have hl := hs.ordered
    unfold den Frame.center Frame.twice
    omega
  apply Nat.div_le_of_le_mul
  rw [num,mul_comm]
  exact Nat.mul_le_mul_right _ h

theorem ticks_le (I : Input n) (b : ℕ) (hs : s.Good n) (i : Fin n) :
    I.ticks b s i ≤ scale n b * I.P i := by
  have e := Nat.sqrt_le_sqrt (I.radicand_le b hs i)
  rw [sq,Nat.sqrt_eq] at e
  exact e

theorem subtotal_le (hn : 0 < n) (h : Encodes I D L) (b : ℕ) (hs : s.Good n)
    (S : Finset (Fin n)) : ∑ i ∈ S, I.ticks b s i ≤ scale n b * n := by
  refine (Finset.sum_le_sum fun i _ => I.ticks_le b hs i).trans ?_
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left _
    ((Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans (total_mass hn h))

/-- A single integer over the common scale represents every partial sum. -/
theorem widths_sum (hn : 0 < n) (h : Encodes I D L) (b : ℕ) (S : Finset (Fin n)) :
    (∑ i ∈ S, D.widths b L i) = (↑(∑ i ∈ S, I.ticks b (I.search b).out i):ℚ)/scale n b ∧
    (∑ i ∈ S, I.ticks b (I.search b).out i) ≤ scale n b * n := by
  constructor
  · simp only [widths_eq hn h b,Nat.cast_sum,Finset.sum_div]
  · exact subtotal_le hn h b ((I.search_bound hn b).2 _ List.mem_cons_self).1 S

end Input

/-- The leading 23 bits cover `50 * 2^17`, and the factor seven
accounts for the initial `n²` and bisection depth `5 clog₂ n`. -/
def word (n b t : ℕ) := b + 23 + 7*Nat.clog 2 n + t

def budget (n b t : ℕ) := 5 * word n b t + 1

private theorem scalar_bounds (n b t : ℕ) :
    let M := 2^word n b t
    2 ≤ M ∧ 2^t ≤ M ∧ 4*n ≤ M ∧ scale n b ≤ M ∧ 50*n^2*2^(Run.steps n b) ≤ M := by
  intro M
  let g := Nat.clog 2 n
  have hn : n ≤ 2^g := Nat.le_pow_clog (by decide) _
  have h (j : ℕ) (hj : j ≤ b + 23 + 7*g + t) : 2^j ≤ M :=
    Nat.pow_le_pow_right (by decide) hj
  refine ⟨h 1 (by omega),h t (by omega),?_,?_,?_⟩
  · calc
      _ ≤ 2^2 * 2^g := Nat.mul_le_mul_left 4 hn
      _ ≤ M := by rw [← pow_add]; apply h; omega
  · calc
      _ ≤ 2^12 * (2^g)^2 * 2^b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2))
      _ ≤ M := by rw [← pow_mul,← pow_add,← pow_add]; apply h; omega
  · calc
      _ ≤ 2^6 * (2^g)^2 * 2^(Run.steps n b) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hn 2))
      _ ≤ M := by
        rw [← pow_mul,← pow_add,← pow_add]
        apply h
        change 6 + g*2 + (b+17+5*g) ≤ _
        omega

private theorem size_of_power {x k w : ℕ} (hk : k ≤ 5) (hx : x ≤ (2^w)^k) :
    x.size ≤ 5*w+1 := by
  rw [Nat.size_le,pow_succ]
  have hm := hx.trans (Nat.pow_le_pow_right (by positivity : 0 < 2^w) hk)
  rw [← pow_mul,mul_comm w] at hm
  exact hm.trans_lt (by have : 0 < 2^(5*w) := by positivity
                        omega)

private theorem add_bound {M x y j : ℕ} (hm : 2 ≤ M) (hx : x ≤ M^j) (hy : y ≤ M^j) :
    x+y ≤ M^(j+1) := by
  rw [pow_succ]
  exact (Nat.add_le_add hx hy).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hm)

namespace Input

variable {I : Input n} {D : Data n} {L : ℚ} {s : Frame}

/-- Bounds cover the endpoint updates, integer quotient, integer square
root, all partial sums, and both sides of the three stopping tests. -/
structure Bounded (I : Input n) (b W : ℕ) (s : Frame) : Prop where
  scaleBits : (scale n b).size ≤ W
  lo : (2*s.lo).size ≤ W
  hi : (2*s.hi).size ≤ W
  center : s.center.size ≤ W
  twice : s.twice.size ≤ W
  common : (n^2*s.twice).size ≤ W
  mass : ∀ i, (I.P i).size ≤ W
  offset : ∀ i, (I.C i).size ≤ W
  shifted : ∀ i, (scale n b * I.P i).size ≤ W
  num : ∀ i, (I.num b s i).size ≤ W
  den : ∀ i, (I.den s i).size ≤ W
  sqrtInput : ∀ i, (I.num b s i / I.den s i).size ≤ W
  ticks : ∀ i, (I.ticks b s i).size ≤ W
  subtotal : ∀ S : Finset (Fin n), (∑ i ∈ S, I.ticks b s i).size ≤ W
  gap : ((s.hi-s.lo)*n*scale n b).size ≤ W
  target : (I.A*scale n b).size ≤ W
  low : (I.total b s*I.B).size ≤ W
  high : ((I.total b s+n)*I.B).size ≤ W

theorem bounded (hn : 0 < n) (h : Encodes I D L) (hC : ∀ i, I.C i ≤ 4*n)
    {t : ℕ} (ha : I.A.size ≤ t) (hb : I.B.size ≤ t)
    (b : ℕ) (hs : s.Good n) (hd : s.d ≤ 2^Run.steps n b) : Bounded I b (budget n b t) s := by
  let M := 2^word n b t
  obtain ⟨hm,ht,h4,hS,h50⟩ := scalar_bounds n b t
  have hM : 1 ≤ M := one_le_two.trans hm
  have hA : I.A ≤ M := (Nat.size_le.mp ha).le.trans ht
  have hB : I.B ≤ M := (Nat.size_le.mp hb).le.trans ht
  have hnM : n ≤ M := (Nat.le_mul_of_pos_left n (by decide : 0 < 4)).trans h4
  have hP (i) : I.P i ≤ M := (mass_le hn h i).trans hnM
  have hO (i) : I.C i ≤ M := (hC i).trans h4
  have hhi : 2*s.hi ≤ M := by
    calc
      _ ≤ 2*(25*n^2*s.d) := Nat.mul_le_mul_left _ hs.upper
      _ = 50*n^2*s.d := by ring
      _ ≤ _ := (Nat.mul_le_mul_left _ hd).trans h50
  have hlow : 2*s.lo ≤ M := (Nat.mul_le_mul_left _ hs.ordered).trans hhi
  have hd2 : s.twice ≤ M := (Nat.mul_le_mul_left 2 hs.lower).trans hlow
  have hmid : s.center ≤ M := by unfold Frame.center; omega
  have hsingle {x} (hx : x ≤ M) : x.size ≤ budget n b t :=
    size_of_power (k := 1) (by decide) (by rwa [pow_one])
  have hs2 (i) : scale n b * I.P i ≤ M^2 := by
    rw [sq]; exact Nat.mul_le_mul hS (hP i)
  have hsum (S : Finset (Fin n)) : (∑ i ∈ S, I.ticks b s i) ≤ M^2 :=
    (subtotal_le hn h b hs S).trans (by rw [sq]; exact Nat.mul_le_mul hS hnM)
  have hw : I.total b s ≤ M^2 := hsum Finset.univ
  refine ⟨hsingle hS,hsingle hlow,hsingle hhi,hsingle hmid,hsingle hd2,?_,
    fun i => hsingle (hP i),fun i => hsingle (hO i),fun i => size_of_power (by decide) (hs2 i),
    ?_,?_,?_,?_,fun S => size_of_power (by decide) (hsum S),?_,?_,?_,?_⟩
  · exact size_of_power (k := 3) (by decide)
      (show n^2*s.twice ≤ M^3 by rw [pow_succ M]; exact Nat.mul_le_mul (Nat.pow_le_pow_left hnM 2) hd2)
  · intro i
    have he : I.num b s i ≤ M^5 := by
      calc
        _ ≤ (M^2)^2 * M := Nat.mul_le_mul (Nat.pow_le_pow_left (hs2 i) 2) hd2
        _ = _ := by ring
    exact size_of_power (by decide) he
  · intro i
    have he : I.den s i ≤ M^4 := by
      refine add_bound (j := 3) hm (hmid.trans (le_self_pow₀ hM (by decide))) ?_
      rw [pow_succ,sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (hO i) hnM) hd2
    exact size_of_power (by decide) he
  · intro i
    have he := (I.radicand_le b hs i).trans (Nat.pow_le_pow_left (hs2 i) 2)
    rw [← pow_mul] at he
    exact size_of_power (by decide) he
  · intro i
    exact size_of_power (by decide) ((I.ticks_le b hs i).trans (hs2 i))
  · have he : s.hi-s.lo ≤ M := by omega
    exact size_of_power (k := 3) (by decide)
      (show (s.hi-s.lo)*n*scale n b ≤ M^3 by
        rw [pow_succ M,sq]; exact Nat.mul_le_mul (Nat.mul_le_mul he hnM) hS)
  · exact size_of_power (k := 2) (by decide)
      (show I.A * scale n b ≤ M^2 by rw [sq]; exact Nat.mul_le_mul hA hS)
  · exact size_of_power (k := 3) (by decide)
      (show I.total b s*I.B ≤ M^3 by rw [pow_succ]; exact Nat.mul_le_mul hw hB)
  · have he : I.total b s+n ≤ M^3 := add_bound hm hw (hnM.trans (le_self_pow₀ hM (by decide)))
    exact size_of_power (k := 4) (by decide)
      (show (I.total b s+n)*I.B ≤ M^4 by rw [pow_succ]; exact Nat.mul_le_mul he hB)

end Input

/-- Convert a nonnegative rational whose denominator divides `n`
to its numerator over `n`. -/
def scaled (n : ℕ) (q : ℚ) := q.num.natAbs * (n/q.den)

def encode (D : Data n) (L : ℚ) : Input n where
  P i := scaled n (D.p i)
  C i := scaled n (D.c i)
  A := L.num.natAbs
  B := L.den

private theorem num_eq {q : ℚ} (hq : 0 ≤ q) : (q.num.natAbs:ℚ) = q * q.den := by
  rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq),Rat.mul_den_eq_num]

theorem scaled_eq (hn : 0 < n) {q : ℚ} (hq : 0 ≤ q) (hd : q.den ∣ n) :
    q = (scaled n q:ℚ)/n := by
  rw [eq_div_iff (by positivity),scaled,Nat.cast_mul,num_eq hq,mul_assoc,
    ← Nat.cast_mul,Nat.mul_div_cancel' hd]

variable {D : Data n} {L : ℚ}

theorem encode_eq (hn : 0 < n) (hp : ∀ i, (D.p i).den ∣ n)
    (hc : ∀ i, (D.c i).den ∣ n) (hL : 0 ≤ L) : Encodes (encode D L) D L := by
  refine ⟨fun i => scaled_eq hn (D.mass i) (hp i),
    fun i => scaled_eq hn (D.offset i) (hc i),?_,L.den_pos⟩
  simp only [encode,num_eq hL,mul_div_cancel_right₀ _ (by positivity : (L.den:ℚ) ≠ 0)]

def lengthBits (L : ℚ) := max L.num.natAbs.size L.den.size

/-- The bound is linear in `b`, the bit length of the target length
and `clog₂ n`. The trace has at most one more frame than the number
of allowed halvings. We charge three comparisons per frame and one
extra batch of square roots for returning the widths. -/
theorem anchored (hn : 0 < n) (hp : ∀ i, (D.p i).den ∣ n)
    (hc : ∀ i, (D.c i).den ∣ n) (h4 : ∀ i, D.c i ≤ 4) (hL : 0 ≤ L) (b : ℕ) :
    let I := encode D L
    let T := I.search b
    (∀ i, D.widths b L i = (I.ticks b T.out i:ℚ)/scale n b) ∧
    T.visited.length ≤ Run.steps n b + 1 ∧
    3*T.visited.length ≤ 3*(Run.steps n b + 1) ∧
    n*(T.visited.length+1) ≤ n*(Run.steps n b + 2) ∧
    ∀ s ∈ T.visited, s.Good n ∧ s.d ≤ 2^Run.steps n b ∧
      I.Bounded b (budget n b (lengthBits L)) s := by
  intro I T
  have h : Encodes I D L := encode_eq hn hp hc hL
  have hC (i) : I.C i ≤ 4*n := by
    have h' := h4 i
    rw [h.offset,div_le_iff₀ (by positivity)] at h'
    exact_mod_cast h'
  obtain ⟨hcount,hs⟩ := I.search_bound hn b
  refine ⟨Input.widths_eq hn h b,hcount,Nat.mul_le_mul_left _ hcount,
    Nat.mul_le_mul_left _ (Nat.succ_le_succ hcount),fun s hmem => ?_⟩
  obtain ⟨hg,hd⟩ := hs s hmem
  exact ⟨hg,hd,Input.bounded hn h hC (le_max_left ..) (le_max_right ..) b hg hd⟩

/-- The integer partial sums retain the original reconstruction guarantee
for any anchored run satisfying the stated scalar equation. -/
theorem certified_ticks (hn : 0 < n) (hp : ∀ i, (D.p i).den ∣ n)
    (hc : ∀ i, (D.c i).den ∣ n) (hL : 0 ≤ L) (b : ℕ)
    {z : ℝ} (hz : z ∈ Set.Icc (Run.base n) 25) (hlen : D.real.len z = L)
    (S : Finset (Fin n)) :
    let I := encode D L
    let t := ∑ i ∈ S, I.ticks b (I.search b).out i
    t ≤ scale n b * n ∧ |(t:ℝ)/scale n b - (∑ i ∈ S, D.real.exactWidth z i)| ≤ 2*n/mesh n b := by
  intro I t
  obtain ⟨he,hb⟩ := Input.widths_sum hn (encode_eq hn hp hc hL) b S
  have h := D.certified hn b L hz hlen S
  rw [he,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast] at h
  exact ⟨hb,h⟩

/-- The actual normalized rationals stored by `Data.search`. -/
def Small (q : ℚ) (W : ℕ) : Prop := q.num.natAbs.size ≤ W ∧ q.den.size ≤ W

private theorem small_div {a d W : ℕ} (hd : 0 < d) (ha : a.size ≤ W) (hb : d.size ≤ W) :
    Small ((a:ℚ)/d) W := by
  let q := (a:ℚ)/d
  have hv : q.den ∣ d := by
    have h := Rat.den_dvd a d
    rw [Rat.divInt_eq_div] at h
    push_cast at h
    exact_mod_cast h
  have hq : 0 ≤ q := by unfold q; positivity
  have he : q.num.natAbs * d = a * q.den := by
    have h : (q.num.natAbs:ℚ)*d = (a:ℚ)*q.den := by
      rw [num_eq hq,mul_right_comm,show q * d = a from div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast h
  have hu := Nat.le_of_dvd hd hv
  have hl := Nat.le_of_mul_le_mul_right (he.trans_le (Nat.mul_le_mul_left _ hu)) hd
  exact ⟨(Nat.size_le_size hl).trans ha,(Nat.size_le_size hu).trans hb⟩

structure Stored (D : Data n) (b W : ℕ) (s : Frame) : Prop where
  lo : Small (s.l n) W
  hi : Small (s.u n) W
  mid : Small (s.mid n) W
  gap : Small ((s.u n - s.l n)*(n:ℚ)^3) W
  quotient : ∀ i, Small ((Data.scale n b * D.p i)^2 / (s.mid n + D.c i)) W
  width : ∀ i, Small (D.width b (s.mid n) i) W
  subtotal : ∀ S : Finset (Fin n), Small (∑ i ∈ S, D.width b (s.mid n) i) W
  adjusted : Small ((∑ i, D.width b (s.mid n) i) + n/Data.scale n b) W

theorem Input.Bounded.stored {I : Input n} {s : Frame} {b W : ℕ}
    (h : I.Bounded b W s) (hn : 0 < n) (he : Encodes I D L) (hs : s.Good n) :
    Stored D b W s := by
  have hd := hs.positive
  have hscale : 0 < scale n b := by unfold scale; positivity
  have twice : s.d ≤ s.twice := by unfold Frame.twice; omega
  have hden : (n^2*s.d).size ≤ W := (Nat.size_le_size (Nat.mul_le_mul_left _ twice)).trans h.common
  have hd' : s.d.size ≤ W := (Nat.size_le_size twice).trans h.twice
  constructor
  · rw [Frame.l,← Nat.cast_pow,← Nat.cast_mul]
    exact small_div (by positivity) ((Nat.size_le_size (by omega : s.lo ≤ 2*s.lo)).trans h.lo) hden
  · rw [Frame.u,← Nat.cast_pow,← Nat.cast_mul]
    exact small_div (by positivity) ((Nat.size_le_size (by omega : s.hi ≤ 2*s.hi)).trans h.hi) hden
  · have hx : s.mid n = (s.center:ℚ)/(↑(n^2*s.twice):ℚ) := by
      unfold Frame.mid Frame.l Frame.u Frame.center Frame.twice
      push_cast
      ring
    rw [hx]
    exact small_div (by unfold Frame.twice; positivity) h.center h.common
  · have hx : (s.u n - s.l n)*(n:ℚ)^3 = (↑((s.hi-s.lo)*n):ℚ)/s.d := by
      rw [Frame.u,Frame.l,← sub_div,Nat.cast_mul,Nat.cast_sub hs.ordered]
      field_simp
    rw [hx]
    exact small_div hd
      ((Nat.size_le_size (Nat.le_mul_of_pos_right _ hscale)).trans h.gap) hd'
  · intro i
    rw [Input.ratio_eq hn he b hs]
    exact small_div (I.den_pos hs i) (h.num i) (h.den i)
  · intro i
    rw [Input.width_eq hn he b hs]
    exact small_div hscale (h.ticks i) h.scaleBits
  · intro S
    simp only [Input.width_eq hn he b hs,← Finset.sum_div,← Nat.cast_sum]
    exact small_div hscale (h.subtotal S) h.scaleBits
  · rw [Input.total_eq hn he b hs,← scale_eq,← add_div,← Nat.cast_add]
    exact small_div hscale
      ((Nat.size_le_size (Nat.le_mul_of_pos_right _ he.pos)).trans h.high) h.scaleBits

/-- Bounds for both the trace and the rational implementation hold
with the same budget on every interval it visits. -/
theorem rational_bits (hn : 0 < n) (hp : ∀ i, (D.p i).den ∣ n)
    (hc : ∀ i, (D.c i).den ∣ n) (h4 : ∀ i, D.c i ≤ 4) (hL : 0 ≤ L) (b : ℕ) :
    ∀ s ∈ ((encode D L).search b).visited, Stored D b (budget n b (lengthBits L)) s := by
  intro s hs
  obtain ⟨hg,_,hb⟩ := (anchored hn hp hc h4 hL b).2.2.2.2 s hs
  exact hb.stored hn (encode_eq hn hp hc hL) hg


/-- Intervals in call order, using the rational tests of `Data.search`. -/
def calls (D : Data n) (b : ℕ) (L : ℚ) : ℕ → ℚ → ℚ → List (ℚ × ℚ)
  | 0, l, u => [(l,u)]
  | k+1, l, u =>
    let x := (l+u)/2
    let t := ∑ i, D.width b x i
    (l,u) :: (if (u-l)*(n:ℚ)^3 ≤ 1/Data.scale n b then []
      else if L < t then calls D b L k x u
      else if t+n/Data.scale n b < L then calls D b L k l x
      else [])

/-- Every decision agrees, including exact equalities in the stopping
tests, so the two traces agree on all intervals, in order. -/
theorem Input.calls_eq {I : Input n} {s : Frame} (hn : 0 < n) (h : Encodes I D L)
    (b k : ℕ) (hs : s.Good n) :
    let T := I.walk b k s
    calls D b L k (s.l n) (s.u n) =
      (T.prior ++ [T.out]).map (fun r => (r.l n, r.u n)) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    have hw : (∑ i, D.width b ((s.l n + s.u n)/2) i) = (I.total b s:ℚ) / scale n b :=
      total_eq hn h b hs
    simp only [calls,walk,short_iff hn b hs,hw,low_iff hn h b,high_iff hn h b]
    split
    · rfl
    split
    · have e := ih hs.lo
      rw [(s.pushLo_eq n).1,(s.pushLo_eq n).2] at e
      exact congrArg (List.cons (s.l n,s.u n)) e
    split
    · have e := ih hs.hi
      rw [(s.pushHi_eq n).1,(s.pushHi_eq n).2] at e
      exact congrArg (List.cons (s.l n,s.u n)) e
    · rfl

theorem rational_calls (hn : 0 < n) (hp : ∀ i, (D.p i).den ∣ n)
    (hc : ∀ i, (D.c i).den ∣ n) (h4 : ∀ i, D.c i ≤ 4) (hL : 0 ≤ L) (b : ℕ) :
    let path := calls D b L (Run.steps n b) (1/(n:ℚ)^2) 25
    path.length ≤ Run.steps n b + 1 ∧
    ∀ p ∈ path, ∃ s : Frame, p = (s.l n,s.u n) ∧ Stored D b (budget n b (lengthBits L)) s := by
  have he := Input.calls_eq hn (encode_eq hn hp hc hL) b (Run.steps n b) (Frame.start_good hn)
  have lo : (start n).l n = 1/(n:ℚ)^2 := by simp [Frame.l,start]
  have hi : (start n).u n = 25 := by simp [Frame.u,start]; field_simp
  rw [lo,hi] at he
  dsimp only
  rw [he]
  constructor
  · simpa only [List.length_map,List.length_append,List.length_nil,Nat.zero_add,
      Trace.visited,List.length_cons,Input.search] using ((encode D L).search_bound hn b).1
  · intro p h
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
    exact ⟨s,rfl,rational_bits hn hp hc h4 hL b _
      (by simpa [Trace.visited,Input.search,or_comm] using hs)⟩

end LinearZero.Approx.Bits
