module

public import LinearZero.RampSplit
public import LinearZero.RampCone

/-!
# Moving a ramp histogram

Transport all knots by an increasing map taking one labelled sample to the other.
This preserves even the unoccupied intervals. A low loss bounds the heights of
occupied bins. We use the exact remainder for a reciprocal to estimate the loss
after transport.
-/

open Set Filter Topology
noncomputable section
@[expose] public section
namespace LinearZero.GapMove
open FreeCuts Rigid

variable {n : ℕ} {X Y : Fin n → ℝ} {a b : Knot} {P Q u v : List Knot} {s : ℝ}

private theorem energy (hn : 0 < n) (h : IsPartition X (u ++ a :: b :: v)) :
    height n a b * ((b.2:ℝ)/n - (a.2:ℝ)/n) ≤
      binLoss ramp n a b + 4 * ((b.2:ℝ)/n - (a.2:ℝ)/n) := by
  obtain ⟨a0,ab,b1,hc⟩ := step h
  have hp : 0 ≤ (b.2:ℝ)/n - (a.2:ℝ)/n :=
    sub_nonneg.mpr (by gcongr)
  rw [Cone.bin_formula hn a0 ab b1]
  have hpw := height_mul hn ab
  have he : ((b.2:ℝ)/n - (a.2:ℝ)/n)^2 / (b.1-a.1) =
      height n a b * ((b.2:ℝ)/n - (a.2:ℝ)/n) := by
    rw [← hpw, div_eq_iff (sub_pos.mpr ab).ne']
    ring
  rw [he]
  nlinarith [mul_nonneg hp (show 0 ≤ 2 - (a.1+b.1) by linarith)]

private theorem positive_cost (hn : 0 < n) (h : IsPartition X (u ++ a :: b :: v)) :
    0 ≤ binLoss ramp n a b + 4 * ((b.2:ℝ)/n - (a.2:ℝ)/n) := by
  obtain ⟨_,ab,_,hc⟩ := step h
  exact le_trans (mul_nonneg (height_nonneg hn ab hc) (sub_nonneg.mpr (by gcongr))) (energy hn h)

private theorem right (hn : 0 < n) (h : IsPartition X (u ++ a :: v)) :
    0 ≤ loss ramp n (a :: v) + 4 * (1 - (a.2:ℝ)/n) := by
  induction v generalizing a u with
  | nil =>
    have ha : a = (1,n) := by simpa using h.last
    simp [ha,loss,div_self (show (n:ℝ) ≠ 0 by positivity)]
  | cons b v ih =>
    have h' := ih (u := u ++ [a]) (a := b) (by simpa using h)
    rw [loss]
    linarith [positive_cost hn h]

private theorem left (hn : 0 < n) (h : IsPartition X (u ++ a :: v)) :
    0 ≤ loss ramp n (u ++ [a]) + 4 * ((a.2:ℝ)/n) := by
  induction u using List.reverseRecOn generalizing a v with
  | nil =>
    have ha : a = (0,0) := by simpa using h.first
    simp [ha,loss]
  | append_singleton u b ih =>
    have h' : IsPartition X (u ++ b :: a :: v) := by simpa using h
    rw [List.append_assoc, List.singleton_append, loss_append u b [a]]
    simp only [loss]
    linarith [positive_cost hn h', ih h']

/-- The loss in `FreeCuts` omits the constant `4/3`. Its being nonpositive is
enough for these bounds, with no optimality assumption. -/
theorem size_control (hn : 0 < n) (h : IsPartition X (u ++ a :: b :: v))
    (hl : loss ramp n (u ++ a :: b :: v) ≤ 0) (hab : a.2 < b.2) :
    height n a b ≤ 4*n ∧ 1/(4*(n:ℝ)^2) ≤ b.1-a.1 := by
  obtain ⟨_,ab,_,_⟩ := step h
  have hc := right (u := u ++ [a]) (a := b) (v := v) hn (by simpa using h)
  have he : height n a b * ((b.2:ℝ)/n - (a.2:ℝ)/n) ≤ 4 := by
    rw [loss_append u a (b :: v),loss] at hl
    linarith [energy hn h, left hn h]
  have lb : 1/(n:ℝ) ≤ (b.2:ℝ)/n - (a.2:ℝ)/n := Scan.share_lb hn hab
  have hh := (mul_le_mul_of_nonneg_left lb (height_pos hn ab hab).le).trans he
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)] at hh
  refine ⟨hh, ?_⟩
  rw [← height_mul hn ab] at lb
  have z := lb.trans (mul_le_mul_of_nonneg_right hh (sub_pos.mpr ab).le)
  rw [div_le_iff₀ (by positivity)] at z ⊢
  linarith


/-- Extend a finite correspondence by taking a maximum of increasing rays.
Choose their common positive slope small enough that each ray lies below
the observations to its right. -/
private theorem extend {I : Type} [Fintype I] (x y : I → ℝ)
    (ord : ∀ i j, x i < x j ↔ y i < y j)
    (hs : ∀ i, |y i - x i| ≤ s) (s0 : 0 ≤ s) :
    ∃ f : ℝ → ℝ, StrictMono f ∧ (∀ i, f (x i) = y i) ∧ ∀ t, |f t - t| ≤ s := by
  classical
  have hr : ∀ᶠ m in 𝓝[>] (0:ℝ), ∀ i j, x i ≤ x j → y i + m*(x j - x i) ≤ y j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : x i < x j
    · have c : Continuous fun m : ℝ => y i + m*(x j - x i) := by fun_prop
      have z : y i + 0*(x j - x i) < y j := by simpa using (ord i j).mp h
      filter_upwards [(c.continuousWithinAt (s := Ioi 0) (x := 0)).eventually
        (gt_mem_nhds z)] with m hm
      exact fun _ => hm.le
    · apply Eventually.of_forall
      intro m h'
      have le := not_lt.mp (fun h : y j < y i => h'.not_gt ((ord j i).mpr h))
      simpa [le_antisymm h' (not_lt.mp h)] using le
  have mz : ∀ᶠ m in 𝓝[>] (0:ℝ), 0 < m := self_mem_nhdsWithin
  obtain ⟨m,hm,hm0,hm1⟩ := (hr.and (mz.and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))))).exists
  have m0 : 0 < m := hm0
  have m1 : m < 1 := hm1
  let A (t : ℝ) := insert (t - s) ((Finset.univ.filter fun i => x i ≤ t).image
    fun i => y i + m*(t-x i))
  have ne (t) : (A t).Nonempty := ⟨t-s, by simp [A]⟩
  let f (t : ℝ) := (A t).max' (ne t)
  have lo (t) : t - s ≤ f t := Finset.le_max' _ _ (by simp [A])
  have ray (t) (i : I) (h : x i ≤ t) : y i + m*(t-x i) ≤ f t :=
    Finset.le_max' (A t) _ (by
      simp only [A,Finset.mem_insert,Finset.mem_image,Finset.mem_filter]
      exact Or.inr ⟨i,⟨Finset.mem_univ _,h⟩,rfl⟩)
  have cases' (t : ℝ) : f t = t-s ∨ ∃ i, x i ≤ t ∧ y i + m*(t-x i) = f t := by
    have h : f t ∈ A t := Finset.max'_mem _ _
    simpa [A] using h
  refine ⟨f, ?_, ?_, ?_⟩
  · intro a b h
    rcases cases' a with ha | ⟨i,hi,e⟩
    · linarith [lo b]
    · exact (show f a < y i + m*(b-x i) by nlinarith).trans_le (ray b i (hi.trans h.le))
  · intro j
    apply le_antisymm _ (by simpa using ray (x j) j le_rfl)
    rcases cases' (x j) with h | ⟨i,hi,e⟩
    · linarith [(abs_le.mp (hs j)).1]
    · rw [← e]
      exact hm i j hi
  · intro t
    refine abs_le.mpr ⟨by linarith [lo t], ?_⟩
    rcases cases' t with h | ⟨i,hi,e⟩
    · linarith
    · nlinarith [(abs_le.mp (hs i)).2]

private def ends (X : Fin n → ℝ) : Bool ⊕ Fin n → ℝ
  | .inl false => 0
  | .inl true => 1
  | .inr i => X i

structure Move (X Y : Fin n → ℝ) (s : ℝ) (f : ℝ → ℝ) : Prop where
  mono : StrictMono f
  zero : f 0 = 0
  one : f 1 = 1
  samples : ∀ i, f (X i) = Y i
  disp : ∀ t, |f t - t| ≤ s

theorem exists_move (hn : 0 < n) (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hy : ∀ i, Y i ∈ Ioo (0:ℝ) 1) (ord : ∀ i j, X i < X j ↔ Y i < Y j)
    (hs : ∀ i, |Y i - X i| ≤ s) : ∃ f, Move X Y s f := by
  have s0 := (abs_nonneg _).trans (hs ⟨0,hn⟩)
  have o : ∀ i j, ends X i < ends X j ↔ ends Y i < ends Y j := by
    rintro ((_ | _) | i) ((_ | _) | j) <;> simp [ends,ord,(hx _).1,(hx _).2,(hy _).1,(hy _).2,
      not_lt.mpr (hx _).1.le,not_lt.mpr (hx _).2.le,not_lt.mpr (hy _).1.le,not_lt.mpr (hy _).2.le]
  have close : ∀ i, |ends Y i - ends X i| ≤ s := by
    rintro ((_ | _) | i) <;> simp [ends,s0,hs]
  obtain ⟨f,m,e,d⟩ := extend _ _ o close s0
  exact ⟨f,m,e (.inl false),e (.inl true),fun i => e (.inr i),d⟩


def move (f : ℝ → ℝ) (a : Knot) : Knot := (f a.1,a.2)

variable {f : ℝ → ℝ}

theorem Move.partition (hf : Move X Y s f) (h : IsPartition X P) :
    IsPartition Y (P.map (move f)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [List.isChain_map]
    exact h.chain.imp fun _ _ hab => ⟨hf.mono hab.1,hab.2⟩
  · simp [List.head?_map,h.first,move,hf.zero]
  · simp [List.getLast?_map,h.last,move,hf.one]
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    simpa only [move,below,upto,← hf.samples,hf.mono.lt_iff_lt,hf.mono.le_iff_le] using h.count a ha

theorem bins_move (f : ℝ → ℝ) (P : List Knot) : bins (P.map (move f)) = bins P := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    cases P with
    | nil => rfl
    | cons b P =>
      rw [List.map_cons] at ih
      simp only [List.map_cons,bins,ih]
      rfl

private theorem reciprocal {w w' h r : ℝ} (_hw : 0 < w) (hw' : 0 < w')
    (hp : h*w = r) :
    r^2/w' = r^2/w - h^2*(w'-w) + (h^2*(w'-w)^2)/w' := by
  rw [← hp]
  field_simp
  ring

private theorem bounds {w w' h p x y : ℝ} (hn : 0 < n) (s0 : 0 ≤ s)
    (hs : s ≤ 1/(16*(n:ℝ)^2)) (hw : 1/(4*(n:ℝ)^2) ≤ w)
    (hh : 0 ≤ h) (hu : h ≤ 4*n) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (dx : |x| ≤ s) (dy : |y| ≤ s) (e : w'-w = y-x) :
    let r := (h^2*(w'-w)^2)/w'
    r ≤ 4096*(n:ℝ)^4*s^2 ∧ - h^2*(w'-w) - 2*p*(x+y) + r ≤ 256*(n:ℝ)^2*s := by
  intro r
  have m : (1:ℝ) ≤ n := by exact_mod_cast hn
  have N : 1 ≤ (n:ℝ)^2 := by nlinarith
  have w0 : 1/(8*(n:ℝ)^2) ≤ w' := by
    have h1 : 1 / (4*(n:ℝ)^2) = 4*(1/(16*(n:ℝ)^2)) := by field_simp; norm_num
    have h2 : 1 / (8*(n:ℝ)^2) = 2*(1/(16*(n:ℝ)^2)) := by field_simp; norm_num
    linarith [(abs_le.mp dx).2,(abs_le.mp dy).1]
  have sq : h^2 ≤ 16*(n:ℝ)^2 := by nlinarith
  have del : |w'-w| ≤ 2*s := by
    rw [e]
    linarith [abs_sub w' w, abs_sub y x]
  have dsq : (w'-w)^2 ≤ 4*s^2 := by
    nlinarith [sq_abs (w'-w),abs_nonneg (w'-w)]
  have hr : r ≤ 512*(n:ℝ)^4*s^2 := by
    apply le_trans (div_le_div₀ (by positivity) (mul_le_mul sq dsq (sq_nonneg _) (by positivity))
      (by positivity) w0)
    apply le_of_eq
    field_simp
    ring
  have h1 : -h^2*(w'-w) ≤ 32*(n:ℝ)^2*s := by
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp del).1 (sq_nonneg h),
      mul_le_mul_of_nonneg_right sq s0]
  have h2 : -2*p*(x+y) ≤ 4*s := by
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp dx).1 hp,
      mul_le_mul_of_nonneg_left (abs_le.mp dy).1 hp]
  have h3 : r ≤ 32*(n:ℝ)^2*s := by
    rw [le_div_iff₀ (by positivity)] at hs
    linarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ (n:ℝ)^2*s by positivity)]
  constructor
  · linarith [show 0 ≤ (n:ℝ)^4*s^2 by positivity]
  · linarith [mul_le_mul_of_nonneg_right N s0]


/-- Linear change of one bin under transport. -/
def linear (n : ℕ) (f : ℝ → ℝ) (a b : Knot) :=
    edge ramp n a b a.1 * (f a.1 - a.1) - edge ramp n a b b.1 * (f b.1 - b.1)

private theorem one_bin (hn : 0 < n) (h : IsPartition X (u ++ a :: b :: v))
    (hl : loss ramp n (u ++ a :: b :: v) ≤ 0)
    (hf : Move X Y s f) (hs : s ≤ 1/(16*(n:ℝ)^2)) :
    let cost := binLoss ramp n (move f a) (move f b) - binLoss ramp n a b
    let k : ℝ := if a.2 < b.2 then 1 else 0
    cost ≤ linear n f a b + k * (4096*(n:ℝ)^4*s^2) ∧ cost ≤ k * (256*(n:ℝ)^2*s) := by
  intro cost k
  obtain ⟨a0,ab,b1,hc⟩ := step h
  unfold linear
  rw [edge_left a0 ab b1,edge_right a0 ab b1]
  rcases hc.eq_or_lt with he | ho
  · have hz : height n (move f a) (move f b) = 0 := height_empty he
    simp [cost,binLoss,height_empty he,hz,k,he.not_lt]
  have hp : 0 ≤ (b.2:ℝ)/n - (a.2:ℝ)/n := sub_nonneg.mpr (by gcongr)
  have hbn := (h.count b (by simp)).2.trans (upto_le _ _)
  have hp1 : (b.2:ℝ)/n - (a.2:ℝ)/n ≤ 1 := by
    apply sub_le_self _ (by positivity) |>.trans
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hbn
  obtain ⟨hu,hw⟩ := size_control hn h hl ho
  obtain ⟨q,l⟩ := bounds (w' := f b.1 - f a.1) hn ((abs_nonneg _).trans (hf.disp 0))
    hs hw (height_pos hn ab ho).le hu hp hp1 (hf.disp a.1) (hf.disp b.1) (by ring)
  have a0' : 0 ≤ (move f a).1 := hf.zero ▸ hf.mono.monotone a0
  have b1' : (move f b).1 ≤ 1 := hf.one ▸ hf.mono.monotone b1
  have ab' : (move f a).1 < (move f b).1 := hf.mono ab
  have hrec := reciprocal (sub_pos.mpr ab) (sub_pos.mpr (hf.mono ab)) (height_mul hn ab)
  dsimp [cost,k]
  rw [ite_eq_left ho, Cone.bin_formula hn a0' ab' b1', Cone.bin_formula hn a0 ab b1]
  simp only [move, hrec,one_mul]
  constructor
  · linear_combination q + 2*(f a.1 - a.1 + (f b.1 - b.1)) * height_mul hn ab
  · linarith only [l]

/-- Linear term summed over a placement. -/
def variation (n : ℕ) (f : ℝ → ℝ) : List Knot → ℝ
  | a :: b :: t => linear n f a b + variation n f (b :: t)
  | _ => 0

private theorem tail_bounds (hn : 0 < n) (h : IsPartition X (u ++ P))
    (hl : loss ramp n (u ++ P) ≤ 0) (hf : Move X Y s f) (hs : s ≤ 1/(16*(n:ℝ)^2)) :
    let cost := loss ramp n (P.map (move f)) - loss ramp n P
    cost ≤ variation n f P + bins P * (4096*(n:ℝ)^4*s^2) ∧
    cost ≤ bins P * (256*(n:ℝ)^2*s) := by
  induction P generalizing u with
  | nil => simp [loss,variation,bins]
  | cons a P ih =>
    cases P with
    | nil => simp [loss,variation,bins]
    | cons b P =>
      obtain ⟨q,l⟩ := one_bin hn h hl hf hs
      obtain ⟨q',l'⟩ := ih (u := u ++ [a]) (by simpa using h) (by simpa using hl)
      simp only [List.map_cons,loss,variation,bins,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      simp only [List.map_cons] at q' l'
      constructor
      · linarith only [q,q']
      · linarith only [l,l']


theorem move_bounds (hn : 0 < n) (h : IsPartition X P) (hl : loss ramp n P ≤ 0)
    (hf : Move X Y s f) (hs : s ≤ 1/(16*(n:ℝ)^2)) :
    loss ramp n (P.map (move f)) ≤ loss ramp n P + variation n f P + 4096*(n:ℝ)^5*s^2 ∧
    loss ramp n (P.map (move f)) ≤ loss ramp n P + 256*(n:ℝ)^3*s := by
  obtain ⟨q,l⟩ := tail_bounds (u := []) hn h hl hf hs
  have hb : (bins P:ℝ) ≤ n := by exact_mod_cast h.bins_le
  have s0 := (abs_nonneg _).trans (hf.disp 0)
  constructor
  · linarith only [q,mul_le_mul_of_nonneg_right hb (show 0 ≤ 4096*(n:ℝ)^4*s^2 by positivity)]
  · linarith only [l,mul_le_mul_of_nonneg_right hb (show 0 ≤ 256*(n:ℝ)^2*s by positivity)]

/-- Transport preserves the entire list of cumulative counts, hence every
occupied bin share. The displacement error bound is uniform over such placements. -/
theorem transport (hn : 0 < n) (h : IsPartition X P) (hl : loss ramp n P ≤ 0)
    (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hy : ∀ i, Y i ∈ Ioo (0:ℝ) 1)
    (ord : ∀ i j, X i < X j ↔ Y i < Y j)
    (hs : ∀ i, |Y i - X i| ≤ s) (hsmall : s ≤ 1/(16*(n:ℝ)^2)) :
    ∃ Q, IsPartition Y Q ∧ Q.map Prod.snd = P.map Prod.snd ∧ bins Q = bins P ∧
      loss ramp n Q ≤ loss ramp n P + 256*(n:ℝ)^3*s := by
  obtain ⟨f,hf⟩ := exists_move hn hx hy ord hs
  exact ⟨_, hf.partition h, by rw [List.map_map]; rfl, bins_move f P,
    (move_bounds hn h hl hf hsmall).2⟩

/-- Compare with the single bin of height one. -/
theorem uniform_bound (hn : 0 < n) (h : IsOptimal ramp X P) : loss ramp n P ≤ -1 := by
  have p : IsPartition X [(0,0),(1,n)] := by
    refine ⟨by simp,rfl,rfl,?_⟩
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact h.1.count _ (List.mem_of_head? h.1.first)
    · exact h.1.count _ (List.mem_of_getLast? h.1.last)
  apply le_trans (h.2 _ p)
  rw [loss, Cone.bin_formula hn (by simp) (by simp) (by simp)]
  norm_num [div_self (show (n:ℝ) ≠ 0 by positivity),loss]

theorem lower_bound (hn : 0 < n) (h : IsPartition X P) : -4 ≤ loss ramp n P := by
  cases P with
  | nil => norm_num [loss]
  | cons a P =>
    have ha : a = (0,0) := by simpa using h.first
    subst a
    have e := right (u := []) hn h
    simp only [Nat.cast_zero,zero_div,sub_zero] at e
    linarith

/-- One-sided estimate for any low-loss competitor. At scales exceeding the
transport radius an optimum can be used as the new competitor. -/
theorem optimal_le (hn : 0 < n) (h : IsPartition X P) (hl : loss ramp n P ≤ 0)
    (h' : IsOptimal ramp Y Q) (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hy : ∀ i, Y i ∈ Ioo (0:ℝ) 1) (ord : ∀ i j, X i < X j ↔ Y i < Y j)
    (hs : ∀ i, |Y i - X i| ≤ s) :
    loss ramp n Q ≤ loss ramp n P + 256*(n:ℝ)^3*s := by
  rcases le_total s (1/(16*(n:ℝ)^2)) with hsmall | hlarge
  · obtain ⟨R,hr,_,_,hb⟩ := transport hn h hl hx hy ord hs hsmall
    exact (h'.2 R hr).trans hb
  · rw [div_le_iff₀ (by positivity)] at hlarge
    have m : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith [uniform_bound hn h',lower_bound hn h,
      mul_le_mul_of_nonneg_right hlarge (Nat.cast_nonneg (α := ℝ) n)]

/-- A global Lipschitz estimate on each region of fixed sample order. -/
theorem lipschitz (hn : 0 < n) (h : IsOptimal ramp X P) (h' : IsOptimal ramp Y Q)
    (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hy : ∀ i, Y i ∈ Ioo (0:ℝ) 1)
    (ord : ∀ i j, X i < X j ↔ Y i < Y j) (hs : ∀ i, |Y i - X i| ≤ s) :
    |loss ramp n Q - loss ramp n P| ≤ 256*(n:ℝ)^3*s := by
  have l := optimal_le hn h.1 (by linarith [uniform_bound hn h]) h' hx hy ord hs
  have r := optimal_le hn h'.1 (by linarith [uniform_bound hn h']) h hy hx
    (fun i j => (ord i j).symm) (s := s) (fun i => by rw [abs_sub_comm]; exact hs i)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end LinearZero.GapMove
