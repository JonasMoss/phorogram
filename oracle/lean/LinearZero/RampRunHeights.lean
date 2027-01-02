module

public import LinearZero.RampFilterCoverage

/-! # The common squared-height parameter along an optimal free run -/

noncomputable section
@[expose] public section
namespace LinearZero.GridPath
open FreeCuts Rigid Set

variable {n : ℕ} {X : Fin n → ℝ} {a c z : Knot} {u m v : List Knot}

def level (n : ℕ) (p q : Knot) :=
  height n p q ^ 2 - 2 * ((p.2:ℝ) + q.2) / n

theorem level_eq (hn : 0 < n) (ho : IsOptimal ramp X (u ++ a :: c :: z :: v))
    (hf : ∀ i, X i ≠ c.1) : level n a c = level n c z := by
  have ho' : IsOptimal ramp X ((u ++ [a]) ++ c :: z :: v) := by simpa using ho
  obtain ⟨a0,ac,c1,_⟩ := step ho.1
  obtain ⟨c0,cz,z1,_⟩ := step ho'.1
  have h := force_zero ramp_density hn ho
    (ramp_continuousOn.continuousAt (Icc_mem_nhds (a0.trans_lt ac) (cz.trans_le z1))) hf
  rw [force,edge_left c0 cz z1,edge_right a0 ac c1] at h
  unfold level
  simp only [add_div,mul_add,mul_div_assoc]
  linarith [height_mul hn ac,height_mul hn cz]

def point (a : Knot) (m : List Knot) (z : Knot) (i : ℕ) :=
  (a :: (m ++ [z])).getD i z

@[simp] theorem point_zero : point a m z 0 = a := rfl

@[simp] theorem point_succ (i : ℕ) : point a (c :: m) z (i+1) = point c m z i := rfl

theorem point_last {i : ℕ} (h : m.length < i) : point a m z i = z := by
  induction m generalizing a i with
  | nil =>
    cases i with
    | zero => omega
    | succ i =>
      cases i with
      | zero => rfl
      | succ j => simp [point]
  | cons c m ih =>
    simp only [List.length_cons] at h
    cases i with
    | zero => omega
    | succ i => exact ih (by omega)

theorem run_level (hn : 0 < n) (ho : IsOptimal ramp X (u ++ a :: (m ++ z :: v)))
    (hf : ∀ p ∈ m, ∀ i, X i ≠ p.1)
    (hc : (a :: (m ++ [z])).IsChain (fun p q => p.2 < q.2))
    (i : ℕ) (hi : i ≤ m.length) :
    let p := point a m z i
    let q := point a m z (i+1)
    level n p q = level n a (point a m z 1) ∧ p.1 < q.1 ∧ p.2 < q.2 := by
  induction m generalizing a u i with
  | nil =>
    have : i = 0 := by simpa using hi
    subst i
    exact ⟨rfl,(step ho.1).2.1,(List.isChain_cons_cons.mp hc).1⟩
  | cons c m ih =>
    obtain ⟨hlt,ht⟩ := List.isChain_cons_cons.mp hc
    cases i with
    | zero => exact ⟨rfl,(step ho.1).2.1,hlt⟩
    | succ i =>
      have hr := ih (u := u ++ [a]) (a := c) (by simpa using ho)
        (fun p hp => hf p (by simp [hp])) ht i (by simpa using hi)
      have he : level n a c = level n c (point c m z 1) := by
        cases m with
        | nil => exact level_eq hn ho (hf c (by simp))
        | cons p m => exact level_eq hn ho (hf c (by simp))
      exact ⟨hr.1.trans he.symm,hr.2⟩

theorem run_bracket (hn : 0 < n) (ho : IsOptimal ramp X (u ++ a :: (m ++ z :: v)))
    (hc : (a :: (m ++ [z])).IsChain (fun p q => p.2 < q.2)) :
    height n a (point a m z 1) ^ 2 ∈ Icc (Approx.Run.base n) 25 := by
  suffices ∀ q l, IsOptimal ramp X (u ++ a :: q :: l) → a.2 < q.2 →
      height n a q ^ 2 ∈ Icc (Approx.Run.base n) 25 by
    cases m <;> exact this _ _ ho (List.isChain_cons_cons.mp hc).1
  intro q l h hl
  have lo := Scan.height_lb hn h hl
  have hu := Scan.height_bound hn h
  have hp : 0 < 1/(n:ℝ) := by positivity
  unfold Approx.Run.base
  rw [← one_pow 2 (M := ℝ),← div_pow]
  constructor <;> nlinarith

open Adaptive

/-- The padded array of cumulative counts used in a reconstruction job. -/
def cumulative (a : Knot) (m : List Knot) (z : Knot) (i : ℕ) := (point a m z i).2

theorem exact_width (hn : 0 < n) (ho : IsOptimal ramp X (u ++ a :: (m ++ z :: v)))
    (hf : ∀ p ∈ m, ∀ i, X i ≠ p.1)
    (hc : (a :: (m ++ [z])).IsChain (fun p q => p.2 < q.2))
    (hm : Monotone (cumulative a m z)) (hb : ∀ i, cumulative a m z i ≤ n)
    (i : Fin n) :
    (runData hn _ hm hb).real.exactWidth (height n a (point a m z 1)^2) i =
      (point a m z (i.val+1)).1 - (point a m z i.val).1 := by
  let f := cumulative a m z
  have hle : f i.val ≤ f (i.val+1) := hm (Nat.le_succ _)
  have hle' : f 0 + f 1 ≤ f i.val + f (i.val+1) :=
    Nat.add_le_add (hm (Nat.zero_le _)) (hm (by omega))
  have hp : (runData hn _ hm hb).real.p i =
      (f (i.val+1):ℝ)/n - (f i.val:ℝ)/n := by
    simp only [Approx.Data.real,runData,Rat.cast_div,Rat.cast_natCast,
      Nat.cast_sub hle,sub_div,f]
  by_cases hi : i.val ≤ m.length
  · obtain ⟨he,lt,inc⟩ := run_level hn ho hf hc i.val hi
    let p := point a m z i.val
    let q := point a m z (i.val+1)
    have hi0 := height_pos hn lt inc
    have hoe : height n a (point a m z 1)^2 + (runData hn _ hm hb).real.c i =
        height n p q ^ 2 := by
      change height n a (point a m z 1)^2 + (((offset f i.val : ℚ)/n : ℚ):ℝ) = _
      rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,offset,Nat.cast_mul,
        Nat.cast_sub hle',Nat.cast_add,Nat.cast_add]
      unfold level at he
      simp only [p,q,f,cumulative,point_zero,Nat.cast_ofNat]
      linear_combination -he
    rw [Approx.Run.exactWidth,hoe,Real.sqrt_sq hi0.le,hp,div_eq_iff hi0.ne',mul_comm]
    exact (height_mul hn lt).symm
  · have e := point_last (a := a) (z := z) (lt_of_not_ge hi)
    have e' := point_last (a := a) (z := z) (m := m) (i := i.val+1) (by omega)
    simp [Approx.Run.exactWidth,hp,f,cumulative,e,e']

theorem telescope {w : Fin n → ℝ} {p : ℕ → ℝ}
    (h : ∀ i, w i = p (i.val+1) - p i.val) {i : ℕ} (hi : i ≤ n) :
    ∑ j ∈ suffixSet n i, w j = p n - p i := by
  rw [suffixSet,List.sum_toFinset w (List.nodup_finRange n).drop]
  induction hi using Nat.decreasingInduction with
  | self => rw [List.drop_eq_nil_of_le (by simp)]; simp
  | of_succ i hi ih =>
    rw [List.drop_eq_getElem_cons (by simpa using hi : i < (List.finRange n).length),
      List.map_cons,List.sum_cons,ih,h]
    simp

theorem suffix_exact (hn : 0 < n) (ho : IsOptimal ramp X (u ++ a :: (m ++ z :: v)))
    (hf : ∀ p ∈ m, ∀ i, X i ≠ p.1)
    (hc : (a :: (m ++ [z])).IsChain (fun p q => p.2 < q.2))
    (hm : Monotone (cumulative a m z)) (hb : ∀ i, cumulative a m z i ≤ n)
    {i : ℕ} (hi : i ≤ n) :
    z.1 - (point a m z i).1 =
      ∑ j ∈ suffixSet n i, (runData hn _ hm hb).real.exactWidth
        (height n a (point a m z 1)^2) j := by
  have chain := (List.isChain_map Prod.snd).mpr hc
  have hp := List.isChain_iff_pairwise.mp chain
  simp only [List.map_cons,List.map_append] at hp
  have h := count_span (i := a.2) (l := m.map Prod.snd) (j := z.2) hp
  rw [List.length_map] at h
  have hz := hb (m.length+1)
  simp only [cumulative,point_last (Nat.lt_succ_self m.length)] at hz
  rw [telescope (p := fun k => (point a m z k).1) (exact_width hn ho hf hc hm hb) hi]
  rw [point_last (show m.length < n by omega)]

end LinearZero.GridPath
