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

theorem floor_eq (hn : 0 < n) (h : Encodes I D L) (b : ℕ) (hs : s.Good n) (i : Fin n) :
    ⌊(Data.scale n b * D.p i)^2 / (s.mid n + D.c i)⌋₊ = I.num b s i / I.den s i := by
  have hd := hs.positive
  have hpos := hd.trans_le hs.lower
  have e : (Data.scale n b * D.p i)^2 / (s.mid n + D.c i) =
      (I.num b s i : ℚ) / I.den s i := by
    rw [h.mass,h.offset,← scale_eq]
    unfold Frame.mid Frame.l Frame.u num den Frame.twice Frame.center
    push_cast
    field_simp
  rw [e,Nat.floor_div_eq_div]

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
end LinearZero.Approx.Bits
