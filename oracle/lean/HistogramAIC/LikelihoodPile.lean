module
public import HistogramAIC.LikelihoodIIDScan
import Mathlib.Tactic

/-! From fixed-sample spacings to observation-cut pairs.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate

variable {n p m : ℕ} {X : Sample n} {x y z l r : ℝ}

def rank (X : Sample n) (x : ℝ) := binCount X 0 x
def mass (n : ℕ) (x y : ℝ) := (n:ℝ)*(OracleCount.cdf y - OracleCount.cdf x)
def excess (X : Sample n) (x y : ℝ) := dev (binCount X x y) (mass n x y)
def obs (X : Sample n) (x : ℝ) := ∃ i, X i = x

structure Regular (X : Sample n) : Prop where
  inside : ∀ i, X i ∈ Ioo (0:ℝ) 1
  inj : Function.Injective X

theorem regular_ae (n : ℕ) : ∀ᵐ X ∂iid n, Regular X := by
  filter_upwards [linearLaw_pi_interior n,pi_ae_injective (μ:=linearLaw) n] with X h g
  exact ⟨h,g⟩

theorem Regular.mem (h : Regular X) (hx : obs X x) : x ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨i,rfl⟩ := hx
  exact h.inside i

theorem rank_le (X : Sample n) (x : ℝ) : rank X x ≤ n := by
  unfold rank binCount
  rw [Finset.sum_boole,Nat.cast_id]
  simpa using Finset.card_filter_le Finset.univ (fun i => X i ∈ Ioc 0 x)

theorem rank_mono (X : Sample n) : Monotone (rank X) := by
  intro a b h
  unfold rank binCount
  apply Finset.sum_le_sum
  intro i _
  simp only [mem_Ioc]
  split_ifs <;> first | omega | grind

theorem rank_step (hx : 0 ≤ x) (e : Bin X x y) :
    rank X y = rank X x + binCount X x y := count_add X hx e.lt.le

theorem sum_to (g : Sample n) (i : Fin n) :
    (∑ j ∈ Finset.range (i.val+1), get (spacing g) j) = g i * n := by
  obtain _ | n := n
  · exact Fin.elim0 i
  induction i using Fin.induction with
  | zero => simp [get,spacing]
  | succ i ih =>
    rw [Finset.sum_range_succ]
    change (∑ j ∈ Finset.range (i.castSucc.val+1), get (spacing g) j) + _ = _
    rw [ih,get,dite_eq_left i.succ.isLt]
    change g i.castSucc*↑(n+1:ℕ) + spacing g i.succ = _
    have he : spacing g i.succ = (g i.succ-g i.castSucc)*↑(n+1:ℕ) := by
      simp [spacing]; exact Or.inl rfl
    rw [he]
    ring

theorem Regular.sum_rank (h : Regular X) (hx : obs X x) :
    (∑ t ∈ Finset.range (rank X x), get (spacing (sortedMass X)) t) =
      OracleCount.cdf x * n := by
  let σ := Tuple.sort (fun i => OracleCount.cdf (X i))
  have hm : StrictMono (X ∘ σ) := by
    intro i j hij
    have he := Tuple.monotone_sort (fun i => OracleCount.cdf (X i)) hij.le
    have hl : X (σ i) ≤ X (σ j) :=
      (strictMonoOn_cdf.le_iff_le (Ioo_subset_Icc_self (h.inside _))
        (Ioo_subset_Icc_self (h.inside _))).mp he
    exact hl.lt_of_ne (fun ht => hij.ne (σ.injective (h.inj ht)))
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨u,rfl⟩ := σ.surjective i
  have hr : rank X (X (σ u)) = u.val+1 := by
    unfold rank binCount
    rw [← Equiv.sum_comp σ,Finset.sum_boole,Nat.cast_id]
    have e : Finset.univ.filter (fun i => X (σ i) ∈ Ioc 0 (X (σ u))) = Finset.Iic u := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_Ioc,Finset.mem_Iic,
        (h.inside (σ i)).1]
      exact hm.le_iff_le
    rw [e,Fin.card_Iic]
  rw [hr,sum_to]
  rfl

theorem Regular.segment (h : Regular X) (hx : obs X x) (hy : obs X y) (e : Bin X x y) :
    span (spacing (sortedMass X)) (rank X x) (rank X y) = mass n x y := by
  rw [span,Finset.sum_Ico_eq_sub _ (rank_mono X e.lt.le),h.sum_rank hx,h.sum_rank hy,mass]
  ring

theorem Regular.accepts (h : Regular X) (hx : obs X x) (hy : obs X y) (e : Bin X x y) :
    accept n 0 (binCount X x y) (mass n x y) := by
  have hn : 0 < (n:ℝ) := by obtain ⟨i,_⟩ := hx; exact_mod_cast i.pos
  have hl := (h.mem hx).1
  have hu := (h.mem hy).2
  have hc : 1 ≤ (binCount X x y:ℝ) := by exact_mod_cast e.count
  have he := rank_step hl.le e
  have hk : binCount X x y ≤ n := by have := rank_le X y; omega
  have hw := (div_le_iff₀ hn).mp e.width
  have ha : 1/2 ≤ mass n x y := by
    unfold mass OracleCount.cdf
    nlinarith [mul_nonneg hn.le (show 0 ≤ y^2-x^2 by nlinarith [e.lt])]
  refine ⟨hc,by exact_mod_cast hk,ha,?_,dev_nonneg (by linarith) (by linarith)⟩
  apply mul_le_of_le_one_right hn.le
  unfold OracleCount.cdf
  nlinarith [e.lt]

/-- Ordered pairs with disjoint interiors, allowing gaps and shared endpoints. -/
inductive Pile (X : Sample n) (p : ℕ) : ℝ → ℝ → ℕ → Prop
  | empty {l r : ℝ} : l ≤ r → Pile X p l r 0
  | add {l x y z r : ℝ} {m : ℕ} : l ≤ x → obs X x → obs X y → obs X z →
    Bin X x y → Bin X y z → (p:ℝ)+1 ≤ excess X x y + excess X y z →
    Pile X p z r m → Pile X p l r (m+1)

theorem Pile.ord (P : Pile X p l r m) : l ≤ r := by
  induction P with
  | empty h => exact h
  | add h _ _ _ e f _ _ ih => exact h.trans ((e.lt.trans f.lt).le.trans ih)

theorem Pile.indices (h : Regular X) (P : Pile X p l r m) {a N : ℕ}
    (start : a ≤ rank X l) (stop : rank X r ≤ a+N) :
    ∃ (S : Finset (Fin N)) (j k : Fin N → ℕ), m = S.card ∧
    (↑S : Set (Fin N)).PairwiseDisjoint (fun i => Ico (a+i.val-j i) (a+i.val+k i)) ∧
    ∀ i ∈ S, rank X l ≤ a+i.val-j i ∧ j i ≤ a+i.val ∧ a+i.val+k i ≤ n ∧
      exceeds p (a+i.val) (j i) (k i) (spacing (sortedMass X)) := by
  classical
  induction P with
  | empty => exact ⟨∅,0,0,rfl,by simp,by simp⟩
  | @add l x y z r m hl ox oy oz e f high tail ih =>
    have ha := rank_mono X hl
    have hb := rank_mono X (hl.trans (e.lt.trans f.lt).le)
    have hz := rank_mono X tail.ord
    obtain ⟨S,j,k,hm,dis,hs⟩ := ih (start.trans hb) stop
    have h1 := rank_step (h.mem ox).1.le e
    have h2 := rank_step (h.mem oy).1.le f
    have h3 := rank_le X z
    have h4 := f.count
    let i : Fin N := ⟨rank X y-a,by omega⟩
    have hi : a+i.val = rank X y := by
      have : i.val = rank X y-a := rfl
      omega
    have hstart : a+i.val-binCount X x y = rank X x := by omega
    have hstop : a+i.val+binCount X y z = rank X z := by omega
    have hn : i ∉ S := fun hh => by have := (hs i hh).1; omega
    let J := Function.update j i (binCount X x y)
    let K := Function.update k i (binCount X y z)
    have hd (u : Fin N) (hu : u ∈ S) :
        Disjoint (Ico (a+i.val-J i) (a+i.val+K i)) (Ico (a+u.val-J u) (a+u.val+K u)) := by
      have ne : u ≠ i := by rintro rfl; contradiction
      simp only [J,K,Function.update_self,Function.update_of_ne ne,hstop]
      exact disjoint_left.mpr fun a ha hb => (not_le.mpr ha.2) ((hs u hu).1.trans hb.1)
    refine ⟨insert i S,J,K,by rw [Finset.card_insert_of_notMem hn,hm],?_,?_⟩
    · intro u hu v hv ne
      rcases Finset.mem_insert.mp hu with rfl|a
      · exact hd v ((Finset.mem_insert.mp hv).resolve_left ne.symm)
      rcases Finset.mem_insert.mp hv with rfl|b
      · exact (hd u a).symm
      have hne : u ≠ i := by rintro rfl; contradiction
      have hne' : v ≠ i := by rintro rfl; contradiction
      simp only [Function.onFun,J,K,Function.update_of_ne hne,Function.update_of_ne hne']
      exact dis a b ne
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|a
    · simp only [J,K,Function.update_self,exceeds,hstart,hstop]
      simp only [hi,
        h.segment ox oy e,h.segment oy oz f]
      exact ⟨rank_mono X hl,by omega,h3,h.accepts ox oy e,h.accepts oy oz f,high⟩
    have hne : u ≠ i := by rintro rfl; contradiction
    simp only [J,K,Function.update_of_ne hne]
    exact ⟨(rank_mono X (hl.trans (e.lt.trans f.lt).le)).trans (hs u a).1,(hs u a).2⟩

theorem Pile.many_of (h : Regular X) (P : Pile X p l r m) {a N : ℕ}
    (start : a ≤ rank X l) (stop : rank X r ≤ a+N) :
    spacing (sortedMass X) ∈ many n p m a N := by
  obtain ⟨S,j,k,hc,hd,hh⟩ := P.indices h start stop
  exact ⟨S,j,k,hc.le,hd,fun i hi => (hh i hi).2⟩

theorem iid_observed [NeZero n] {M : ℕ} {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1)
    (size : log (2*(n:ℝ)*n) ≤ M*δ) (p m : ℕ) :
    (iid n).real {X | ∃ l r, Pile X p l r m} ≤
      exp 1 * √(n:ℝ) * (((n:ℝ)*charge p M δ)^m / m.factorial) := by
  refine le_trans ?_ (iid_pairs hd hu size p m 0 n)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [regular_ae n] with X h
  rintro ⟨l,r,P⟩
  exact P.many_of h (Nat.zero_le _) (by simpa using rank_le X r)

theorem Pile.extend (P : Pile X p l r m) {u : ℝ} (hu : u ≤ l) :
    Pile X p u r m := by
  cases P with
  | empty h => exact .empty (hu.trans h)
  | add h a b c e f g t => exact .add (hu.trans h) a b c e f g t

theorem Pile.trim (P : Pile X p l r m) {k : ℕ} (hk : k ≤ m) :
    Pile X p l r k := by
  induction P with
  | empty h =>
    obtain rfl := Nat.eq_zero_of_le_zero hk
    exact .empty h
  | add h a b c e f g t ih =>
    rcases hk.eq_or_lt with rfl|ht
    · exact .add h a b c e f g t
    exact (ih (Nat.le_of_lt_succ ht)).extend (h.trans (e.lt.trans f.lt).le)

/-- Charge routine pairs by increments of U. Every exception must be a
large-deviance pair of observation bins with additional cost at most C. -/
def Control (X : Sample n) (K : ℕ) (ok : ℝ → Prop) (p : ℕ) (a b C : ℝ)
    (U : ℝ → ℝ) (l r : ℝ) :=
  ∀ {x y z}, l ≤ x → z ≤ r → ok x → ok z → Bin X x y → Bin X y z →
    cap X K x y → cap X K y z → obs X y →
    let v := gain X x y + gain X y z - 2*a + b*(z-x)
    U z-U x < v → v ≤ U z-U x+C ∧ obs X x ∧ obs X z ∧
      (p:ℝ)+1 ≤ excess X x y + excess X y z

theorem select_pairs {K : ℕ} {ok : ℝ → Prop} {a b C v : ℝ} {U : ℝ → ℝ}
    (mono : Monotone U) (hc : Control X K ok p a b C U l r)
    (path : Pack X K ok a b l r v) :
    ∃ k, Pile X p l r k ∧ v ≤ U r-U l+C*k := by
  induction path with
  | empty h => exact ⟨0,.empty h,by simp [mono h]⟩
  | @add x y z l r t hx ox oz e f cx cz cut tail ih =>
    have hl := hx.trans (e.lt.trans f.lt).le
    obtain ⟨k,hk,hv⟩ := ih (fun h => hc (hl.trans h))
    have hu := mono hx
    have hz := mono (e.lt.trans f.lt).le
    rcases lt_or_ge (U z-U x) (gain X x y + gain X y z - 2*a + b*(z-x)) with h|h
    · obtain ⟨hb,ax,az,high⟩ := hc hx tail.ord ox oz e f cx cz cut h
      refine ⟨k+1,.add hx ax cut az e f high hk,?_⟩
      rw [max_eq_right (by linarith : 0 ≤ gain X x y + gain X y z - 2*a + b*(z-x))]
      push_cast
      linarith
    refine ⟨k,hk.extend hl,?_⟩
    linarith [max_le (sub_nonneg.mpr hz) h]

theorem iid_pack [NeZero n] {M : ℕ} {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1)
    (size : log (2*(n:ℝ)*n) ≤ M*δ) (p m : ℕ) :
    ∃ E : Set (Sample n), MeasurableSet E ∧
      (iid n).real E ≤ exp 1 * √(n:ℝ) *
        (((n:ℝ)*charge p M δ)^(m+1) / (m+1).factorial) ∧
      ∀ X ∉ E, ∀ {K : ℕ} {ok : ℝ → Prop} {a b C l r v : ℝ} {U : ℝ → ℝ},
        Monotone U → 0 ≤ C → Control X K ok p a b C U l r →
        Pack X K ok a b l r v → v ≤ U r-U l+C*m := by
  let A := {X : Sample n | ∃ l r, Pile X p l r (m+1)}
  refine ⟨toMeasurable (iid n) A,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [Measure.real_def,measure_toMeasurable]
    exact iid_observed hd hu size p (m+1)
  intro X h K ok a b C l r v U mono hC hc path
  obtain ⟨k,hk,hv⟩ := select_pairs mono hc path
  have hkm : k ≤ m := by
    by_contra! ht
    exact h (subset_toMeasurable (iid n) A ⟨l,r,hk.trim ht⟩)
  exact hv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hkm) hC))

/-- Scan every rank window at once. Its physical endpoints may be random. -/
theorem iid_blocks [NeZero n] {M : ℕ} {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1)
    (size : log (2*(n:ℝ)*n) ≤ M*δ) (p m N : ℕ) :
    (iid n).real {X | ∃ l r, 0 ≤ l ∧ binCount X l r ≤ N ∧ Pile X p l r m} ≤
      ((n:ℝ)+1)*(exp 1 * √(n:ℝ) * (((N:ℝ)*charge p M δ)^m / m.factorial)) := by
  let B := fun i : Fin (n+1) => {X : Sample n | spacing (sortedMass X) ∈ many n p m i N}
  have hb := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin (n+1)))
    (fun i => (iid n).real (B i)) _ (fun i _ => iid_pairs hd hu size p m i N)
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hb
  refine le_trans ?_ ((measureReal_iUnion_fintype_le (μ:=iid n) B).trans hb)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [regular_ae n] with X h
  rintro ⟨l,r,hl,hc,P⟩
  have ht : rank X r ≤ rank X l+N := by
    unfold rank
    rw [count_add X hl P.ord]
    omega
  exact mem_iUnion.mpr ⟨⟨rank X l,Nat.lt_succ_of_le (rank_le X l)⟩,P.many_of h le_rfl ht⟩

/-- The two jumps charge the only pairs that can use non-observation endpoints. -/
def ends (l r C t : ℝ) := (if l < t then C else 0) + (if r ≤ t then C else 0)

theorem ends_mono {C : ℝ} (hc : 0 ≤ C) (l r : ℝ) : Monotone (ends l r C) := by
  intro u v huv
  unfold ends
  split_ifs <;> linarith

/-- One-bin bounds suffice to meet the deterministic control hypothesis. -/
theorem control_of_bins {K : ℕ} {a b C : ℝ} {U : ℝ → ℝ}
    (mono : Monotone U) (hc : 0 ≤ C)
    (bd : ∀ {u v}, l ≤ u → v ≤ r → Bin X u v → cap X K u v →
      gain X u v + b*(v-u) - a ≤ C)
    (res : ∀ {u v}, l ≤ u → v ≤ r → obs X u → obs X v → Bin X u v → cap X K u v →
      gain X u v - excess X u v + b*(v-u) ≤ a-((p:ℝ)+1)/2 + (U v-U u)) :
    Control X K (allowed X l r) p a b (2*C) (U + ends l r (2*C)) l r := by
  intro x y z hl hr ox oz e f ce cf oy
  have he := e.lt
  have hf := f.lt
  have hx := he.trans hf
  have ht := mono hx.le
  have hj := ends_mono (by linarith : 0 ≤ 2*C) l r hx.le
  have hb := bd hl (hf.le.trans hr) e ce
  have hd := bd (hl.trans he.le) hr f cf
  simp only [Pi.add_apply]
  intro hv
  refine ⟨by linarith,?_⟩
  have ax : obs X x := by
    rcases ox with h|h|h
    · unfold ends at hv
      split_ifs at hv <;> linarith
    · linarith
    exact h
  have az : obs X z := by
    rcases oz with h|h|h
    · linarith
    · unfold ends at hv
      split_ifs at hv <;> linarith
    exact h
  have h1 := res hl (hf.le.trans hr) ax oy e ce
  have h2 := res (hl.trans he.le) hr oy az f cf
  exact ⟨ax,az,by linarith⟩

theorem iid_block_pack [NeZero n] {M : ℕ} {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1)
    (size : log (2*(n:ℝ)*n) ≤ M*δ) (p m N : ℕ) :
    ∃ E : Set (Sample n), MeasurableSet E ∧
      (iid n).real E ≤ ((n:ℝ)+1)*(exp 1 * √(n:ℝ) *
        (((N:ℝ)*charge p M δ)^(m+1) / (m+1).factorial)) ∧
      ∀ X ∉ E, ∀ {K : ℕ} {a b C l r t : ℝ} {U : ℝ → ℝ},
        0 ≤ l → binCount X l r ≤ N → Monotone U → 0 ≤ C →
        (∀ {u v}, l ≤ u → v ≤ r → Bin X u v → cap X K u v →
          gain X u v + b*(v-u) - a ≤ C) →
        (∀ {u v}, l ≤ u → v ≤ r → obs X u → obs X v → Bin X u v → cap X K u v →
          gain X u v - excess X u v + b*(v-u) ≤ a-((p:ℝ)+1)/2 + (U v-U u)) →
        Pack X K (allowed X l r) a b l r t →
          t ≤ U r-U l+2*C*(m+2) := by
  let A := {X : Sample n | ∃ l r, 0 ≤ l ∧ binCount X l r ≤ N ∧ Pile X p l r (m+1)}
  refine ⟨toMeasurable (iid n) A,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [Measure.real_def,measure_toMeasurable]
    exact iid_blocks hd hu size p (m+1) N
  intro X h K a b C l r t U hl hn mono hc bd res path
  have hj := ends_mono (by linarith : 0 ≤ 2*C) l r
  obtain ⟨k,hk,ht⟩ := select_pairs (mono.add hj) (control_of_bins mono hc bd res) path
  have hkm : k ≤ m := by
    by_contra! hm
    exact h (subset_toMeasurable (iid n) A ⟨l,r,hl,hn,hk.trim hm⟩)
  have hcost := mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ m by exact_mod_cast hkm) hc
  simp only [ends] at ht
  split_ifs at ht <;> linarith

/-- Centring removes the fitted height entirely from the remaining scan. -/
theorem residual_eq (e : Bin X x y) (hl : 0 ≤ x) (hr : y ≤ 1) :
    gain X x y - excess X x y =
      ∑ i, if X i ∈ Ioc x y then
        log (density ((x+y)/2)) - log (density (X i)) else 0 := by
  have ht := e.lt
  have hn : 0 < (n:ℝ) := by obtain ⟨i,_⟩ := e.occ; exact_mod_cast i.pos
  have hc : 0 < (binCount X x y:ℝ) := by exact_mod_cast (show 0 < binCount X x y from e.count)
  have hw := sub_pos.mpr ht
  let d := density ((x+y)/2)
  have hd : 0 < d := by unfold d density; linarith
  have hm : mass n x y = (n:ℝ)*(y-x)*d := by
    unfold mass OracleCount.cdf d density
    ring
  have hp : 0 < mass n x y := by rw [hm]; positivity
  have hh : Trade.ht X x y = (binCount X x y : ℝ) / mass n x y * d := by
    rw [hm,Trade.ht]
    field_simp
  have he : (n:ℝ)*(y-x)*Trade.ht X x y = binCount X x y := by
    unfold Trade.ht
    field_simp
  have hs : (∑ i, if X i ∈ Ioc x y then log d - log (density (X i)) else 0) =
      (binCount X x y:ℝ)*log d -
        (∑ i, if X i ≤ y then log (density (X i)) else 0) +
        (∑ i, if X i ≤ x then log (density (X i)) else 0) := by
    unfold binCount
    push_cast
    rw [Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [mem_Ioc]
    split_ifs <;> first | ring1 | grind
  rw [hs,gain,ite_eq_left ⟨hl,hr⟩,Trade.val,Trade.trial,he,hh,
    log_mul (div_pos hc hp).ne' hd.ne',excess,dev]
  unfold offset mass OracleCount.cdf
  ring

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate
