module
public import HistogramAIC.LikelihoodBroadFlow
import Mathlib.Tactic

/-! Consecutive rank groups for the broad motion on decoded records.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad

open PoissonGrid

variable {n N m c j : ℕ} {i : Fin (j+1)} {X : Sample n} {l r d : ℝ}

/-- With too few spacings or too many points, no internal boundary moves. -/
def splits (N m c : ℕ) := if N ≤ c then (N+1)/m-1 else 0

def slots (N m c : ℕ) (a : Fin (splits N m c+1)) :=
  (Finset.range (N+1)).filter fun t => min (t/m) (splits N m c) = a.val

def vertex (n N : ℕ) : ℕ → Node n
  | 0 => .inr false
  | t+1 => if h : t < n ∧ t < N then .inl ⟨t,h.1⟩ else .inr true

def edge (n N t : ℕ) : Edge n := (vertex n N t,vertex n N (t+1))

def plan (n N m c : ℕ) : Plan n (splits N m c) where
  group a := (slots N m c a).image (edge n N)
  boundary a := vertex n N ((a.val+1)*m)
  rank a := (a.val+1)*m
  count := N

theorem slot_unique (m c : ℕ) {t : ℕ} (ht : t ≤ N) :
    ∃! a, t ∈ slots N m c a := by
  refine ⟨⟨min (t/m) (splits N m c),by omega⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),rfl⟩,?_⟩
  exact fun _ h => Fin.ext (Finset.mem_filter.mp h).2.symm

theorem vertex_inj (hn : N ≤ n) :
    InjOn (vertex n N) ↑(Finset.range (N+1)) := by
  intro a ha b hb e
  replace ha := Finset.mem_range.mp ha
  replace hb := Finset.mem_range.mp hb
  cases a <;> cases b <;> simp [vertex] at e ⊢ <;> split_ifs at e <;> simp_all
  omega

theorem edge_inj (hn : N ≤ n) : InjOn (edge n N) ↑(Finset.range (N+1)) :=
  fun _ ha _ hb h => vertex_inj hn ha hb (congrArg Prod.fst h)

theorem group_unique (hn : N ≤ n) (m c : ℕ) {t : ℕ} (ht : t ≤ N) :
    ∃! a, edge n N t ∈ (plan n N m c).group a := by
  obtain ⟨a,ha,hu⟩ := slot_unique m c ht
  refine ⟨a,Finset.mem_image_of_mem _ ha,?_⟩
  intro b hb
  obtain ⟨u,hb,he⟩ := Finset.mem_image.mp hb
  have eq := edge_inj hn (Finset.mem_filter.mp hb).1 (Finset.mem_range.mpr (by omega)) he
  exact hu b (eq ▸ hb)

theorem slot_interval (hm : 0 < m) (hc : N ≤ c) (hs : m ≤ N+1)
    (a : Fin (splits N m c+1)) :
    slots N m c a = Finset.Ico (a.val*m)
      (if a.val = splits N m c then N+1 else (a.val+1)*m) := by
  have hq : 1 ≤ (N+1)/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa)
  have h : (a.val+1)*m ≤ N+1 := by
    rw [← Nat.le_div_iff_mul_le hm]
    have ha := a.isLt
    have he : splits N m c = (N+1)/m-1 := by simp [splits,hc]
    omega
  ext t
  simp only [slots,Finset.mem_filter,Finset.mem_range,Finset.mem_Ico,
    ← Nat.le_div_iff_mul_le hm]
  split
  · omega
  rw [← Nat.div_lt_iff_lt_mul hm]
  have aux : t/m < a.val+1 → t < N+1 :=
    fun h' => ((Nat.div_lt_iff_lt_mul hm).mp h').trans_le h
  omega

theorem group_size (hn : N ≤ n) (hm : 0 < m) (hc : N ≤ c) (hs : m ≤ N+1)
    (a : Fin (splits N m c+1)) :
    ((plan n N m c).group a).card ∈ Icc m (2*m) := by
  change ((slots N m c a).image (edge n N)).card ∈ _
  rw [Finset.card_image_of_injOn ((edge_inj hn).mono
    (show ↑(slots N m c a) ⊆ ↑(Finset.range (N+1)) from fun _ h => (Finset.mem_filter.mp h).1)),
    slot_interval hm hc hs,Nat.card_Ico,mem_Icc]
  split
  next e =>
    have hq : 1 ≤ (N+1)/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa)
    have hq' : splits N m c = (N+1)/m-1 := by simp [splits,hc]
    have he : (N+1)/m = a.val+1 := by omega
    have h₁ := (Nat.le_div_iff_mul_le hm).mp he.ge
    have h₂ := (Nat.div_lt_iff_lt_mul hm).mp (show (N+1)/m < a.val+1+1 by omega)
    simp only [Nat.add_mul,one_mul] at h₁ h₂
    omega
  rw [Nat.add_mul,one_mul]
  omega


structure Ordered (X : Sample n) (l : ℝ) : Prop where
  mono : Monotone X
  left : ∀ a, l < X a

theorem decoded (n : ℕ) (i : Fin (j+1)) (w : Batch) :
    Ordered (decode n (record i w)) (start i) := by
  rcases w with ⟨b,Y⟩
  change Ordered (decode n (record i (draw b Y))) (start i)
  have hy (u : Fin b) : start i < pad i Y u ∧ pad i Y u ≤ 2 := by
    have he := ((equal_blocks j).2 i).trans_le ((equal_blocks j).1.hi i)
    unfold pad
    split
    next h => exact ⟨h.1,h.2.trans (((equal_blocks j).1.hi i).trans (by norm_num))⟩
    exact ⟨by linarith,le_rfl⟩
  have eq (a : Fin n) (ha : a.val < b) :
      decode n (record i (draw b Y)) a =
        (pad i Y ∘ Tuple.sort (pad i Y)) ⟨a.val,ha⟩ :=
    congrFun (decode_record i Y) ⟨a.val,ha⟩
  constructor
  · intro a u hau
    change a.val ≤ u.val at hau
    by_cases hu : u.val < b
    · rw [eq u hu,eq a (hau.trans_lt hu)]
      exact Tuple.monotone_sort _ (show (⟨a.val,hau.trans_lt hu⟩ : Fin b) ≤ ⟨u.val,hu⟩ from hau)
    rw [Transport.padding i Y u (le_of_not_gt hu)]
    by_cases ha : a.val < b
    · rw [eq a ha]
      exact (hy _).2
    rw [Transport.padding i Y a (le_of_not_gt ha)]
  intro a
  by_cases ha : a.val < b
  · rw [eq a ha]
    exact (hy _).1
  rw [Transport.padding i Y a (le_of_not_gt ha)]
  exact ((equal_blocks j).2 i).trans_le (((equal_blocks j).1.hi i).trans (by norm_num))

theorem count_le (X : Sample n) (l r : ℝ) : binCount X l r ≤ n := by
  simp only [binCount,Finset.sum_boole,Nat.cast_id]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

theorem Ordered.rank (h : Ordered X l) (a : Fin n) (r : ℝ) :
    a.val < binCount X l r ↔ X a ≤ r := by
  let s := Finset.univ.filter fun u => X u ∈ Ioc l r
  have he : binCount X l r = s.card := by simp [binCount,s,Finset.sum_boole]
  rw [he]
  constructor
  · intro ha
    by_contra! hn
    have sub : s ⊆ Finset.Iio a := by
      intro u hu
      exact Finset.mem_Iio.mpr (lt_of_not_ge fun hau =>
        hn.not_ge ((h.mono hau).trans (Finset.mem_filter.mp hu).2.2))
    exact ha.not_ge ((Finset.card_le_card sub).trans_eq (Fin.card_Iio a))
  intro ha
  have sub : Finset.Iic a ⊆ s := fun u hu =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.left u,(h.mono (Finset.mem_Iic.mp hu)).trans ha⟩
  have hc := Finset.card_le_card sub
  rw [Fin.card_Iic] at hc
  omega

theorem Ordered.vertex_eq (h : Ordered X l) (a : Fin n) (ha : a.val < binCount X l r) :
    atNode l r X (vertex n (binCount X l r) (a.val+1)) = X a := by
  rw [vertex,dite_eq_left ⟨a.isLt,ha⟩]
  exact (show max l (min r (X a)) = X a by
    rw [min_eq_right ((h.rank a r).mp ha),max_eq_right (h.left a).le])

theorem Ordered.consecutive (h : Ordered X l) (hlr : l ≤ r) (m c : ℕ) :
    Consecutive (plan n (binCount X l r) m c) X l r := by
  intro a e he x hx
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
  have ht' := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
  simp only [cuts,Finset.mem_insert,Finset.mem_filter,Finset.mem_image] at hx
  rcases hx with rfl|rfl|⟨⟨u,_,rfl⟩,hu⟩
  · exact Or.inl (node_mem hlr X _).1
  · exact Or.inr (node_mem hlr X _).2
  have hu' := (h.rank u r).mpr hu.2
  by_cases H : t ≤ u.val
  · right
    let b : Fin n := ⟨t,H.trans_lt u.isLt⟩
    exact (h.vertex_eq b (H.trans_lt hu')).trans_le (h.mono (show b ≤ u from H))
  left
  cases t with
  | zero => omega
  | succ t =>
    have hn := count_le X l r
    let b : Fin n := ⟨t,by omega⟩
    exact (h.mono (show u ≤ b from Nat.le_of_lt_succ (lt_of_not_ge H))).trans_eq
      (h.vertex_eq b (by change t < _; omega)).symm


variable [NeZero n]

def choose (m c : ℕ) (hlr : l ≤ r) (hd : 0 < d) (X : Sample n) :=
  transport (plan n (binCount X l r) m c) hlr hd

theorem inactive (hlr : l ≤ r) (hd : 0 < d) (x t : ℝ)
    (off : c < binCount X l r ∨ binCount X l r + 1 < m) :
    (choose m c hlr hd X).motion X t x = x := by
  have he : splits (binCount X l r) m c = 0 := by
    unfold splits
    split
    next h => rw [Nat.div_eq_of_lt (off.resolve_left h.not_gt)]
    rfl
  apply Transport.fixed
  intro Y
  change field (plan n (binCount X l r) m c) l r d (Y,x) = 0
  unfold field
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro a _
  have := a.isLt
  omega

theorem selected_stable (m c : ℕ) (hd : 0 < d) (i : Fin (j+1)) (w : Batch) (t : ℝ) :
    let Z := decode n (record i w)
    Stable Z (start i) (stop i) ((choose m c ((equal_blocks j).2 i).le hd Z).motion Z t) :=
  motion_stable _ _ _ ((decoded n i w).consecutive ((equal_blocks j).2 i).le m c) t

theorem restart (m c : ℕ) (hlr : l ≤ r) (hd : 0 < d) (X : Sample n) (t : ℝ) :
    let D := choose m c hlr hd X
    choose m c hlr hd (D.motion X t ∘ X) = D := by
  let p := plan n (binCount X l r) m c
  let D := transport p hlr hd
  have hl : D.motion X t l = l := fixed p hlr hd X (.inl le_rfl) t
  have hr : D.motion X t r = r := fixed p hlr hd X (.inr le_rfl) t
  have he := count_eq (D.mono X t) X l r
  rw [hl,hr] at he
  change transport (plan n (binCount (D.motion X t ∘ X) l r) m c) hlr hd = D
  rw [he]

open MeasureTheory

omit [NeZero n] in
private theorem by_count {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (D : ℕ → Transport n) (F : Transport n → α → β) (hf : ∀ e, Measurable (F e))
    {Z : α → Sample n} (hz : Measurable Z) (l r : ℝ) :
    Measurable (fun x => F (D (binCount (Z x) l r)) x) := by
  let G : ℕ × α → β := fun z => F (D z.1) z.2
  have hg : Measurable G := measurable_from_prod_countable_right fun a => hf (D a)
  have hc : Measurable (fun X : Sample n => binCount X l r) :=
    count_meas measurable_const measurable_const
  exact hg.comp ((hc.comp hz).prodMk measurable_id)

theorem select_meas {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (m c : ℕ) (hlr : l ≤ r) (hd : 0 < d)
    (F : Transport n → α → β) (hf : ∀ D, Measurable (F D))
    {Z : α → Sample n} (hz : Measurable Z) :
    Measurable (fun x => F (choose m c hlr hd (Z x)) x) := by
  exact by_count (fun a => transport (plan n a m c) hlr hd) F hf hz l r

theorem path_meas (m c : ℕ) (hlr : l ≤ r) (hd : 0 < d) (t : ℝ) :
    Measurable (fun X : Sample n => (choose m c hlr hd X).motion X t ∘ X) :=
  select_meas m c hlr hd (fun D X => D.motion X t ∘ X) (fun D => D.measurable t) measurable_id

def move (n : ℕ) [NeZero n] (m c : ℕ) (hd : 0 < d) (i : Fin (j+1)) (t : ℝ) (w : Batch) :=
  (choose m c ((equal_blocks j).2 i).le hd (decode n (record i w))).shift i t w

theorem move_meas (n : ℕ) [NeZero n] (m c : ℕ) (hd : 0 < d) (i : Fin (j+1)) (t : ℝ) :
    Measurable (move n m c hd i t) :=
  select_meas m c ((equal_blocks j).2 i).le hd (fun D => D.shift i t)
    (fun D => D.shift_meas i t) ((decode_meas n).comp (record_meas i))

theorem move_inverse (n : ℕ) [NeZero n] (m c : ℕ) (hd : 0 < d) (i : Fin (j+1))
    (t : ℝ) (w : Batch) : move n m c hd i (-t) (move n m c hd i t w) = w := by
  let X := decode n (record i w)
  let D := choose m c ((equal_blocks j).2 i).le hd X
  have hs : D.Stops i := stops _ i hd
  have he : decode n (record i (D.shift i t w)) = D.motion X t ∘ X :=
    (D.decode_shift hs w t).trans (D.sample_eq X t).symm
  change (choose m c ((equal_blocks j).2 i).le hd
    (decode n (record i (D.shift i t w)))).shift i (-t) (D.shift i t w) = w
  rw [he,restart m c ((equal_blocks j).2 i).le hd X t]
  exact D.shift_inverse hs w t


omit [NeZero n] in
theorem boundary_range (hm : 0 < m) (a : Fin (splits N m c)) :
    1 ≤ (a.val+1)*m ∧ (a.val+1)*m ≤ N := by
  have ha := a.isLt
  unfold splits at ha
  split at ha
  · have h := (Nat.le_div_iff_mul_le hm).mp (show a.val+1+1 ≤ (N+1)/m by omega)
    rw [Nat.add_mul,one_mul] at h
    exact ⟨Nat.mul_pos (Nat.succ_pos _) hm,by omega⟩
  omega

omit [NeZero n] in
theorem Ordered.boundary_count (h : Ordered X l) (hm : 0 < m)
    (strict : ∀ a b, a < b → X b ≤ r → X a < X b)
    (a : Fin (splits (binCount X l r) m c)) :
    let p := plan n (binCount X l r) m c
    binCount X l (atNode l r X (p.boundary a)) = p.rank a := by
  let t := (a.val+1)*m
  have ha : 1 ≤ t ∧ t ≤ binCount X l r := boundary_range hm a
  have hn := count_le X l r
  let b : Fin n := ⟨t-1,by omega⟩
  have hb : b.val+1 = t := by change t-1+1 = t; omega
  have he : b.val < binCount X l r := by omega
  have hr := (h.rank b r).mp he
  change binCount X l (atNode l r X (vertex n (binCount X l r) t)) = t
  rw [← hb,h.vertex_eq b he]
  have hlo := (h.rank b (X b)).mpr le_rfl
  have hhi := count_le X l (X b)
  by_contra hne
  let u : Fin n := ⟨b.val+1,by omega⟩
  have hu : u.val < binCount X l (X b) := by change b.val+1 < _; omega
  have hx := (h.rank u (X b)).mp hu
  exact hx.not_gt (strict b u (show b.val < b.val+1 by omega) (hx.trans hr))


/-- In physical units dM is intensity minus the counting measure. -/
theorem residual_eq (a : ℕ) (l : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    n * residual l n a x = (Rate.mass n l x - a) / density x := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [residual,max_eq_right (show 1/2 ≤ density x by unfold density; linarith),
    ← mul_div_assoc,mul_sub,mul_div_cancel₀ _ hn,Rate.mass]

theorem Ordered.bridge_eq (h : Ordered X l) (hl : 0 ≤ l) (hlr : l ≤ r) (hm : 0 < m)
    (strict : ∀ a b, a < b → X b ≤ r → X a < X b)
    (a : Fin (splits (binCount X l r) m c)) :
    let p := plan n (binCount X l r) m c
    let x := atNode l r X (p.boundary a)
    n * bridge p l r X a =
      (Rate.mass n l x - binCount X l x) / density x -
      (x-l)/(r-l)*((Rate.mass n l r - binCount X l r) / density r) := by
  let p := plan n (binCount X l r) m c
  let x := atNode l r X (p.boundary a)
  have hx : 0 ≤ x := hl.trans (node_mem hlr X _).1
  have he : binCount X l x = p.rank a := h.boundary_count hm strict a
  change (n:ℝ) * (residual l n (p.rank a) x - (x-l)/(r-l)*residual l n p.count r) = _
  rw [mul_sub,mul_left_comm (n:ℝ) ((x-l)/(r-l)),residual_eq _ _ hx,
    residual_eq _ _ (hl.trans hlr),← he]
  rfl

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad
