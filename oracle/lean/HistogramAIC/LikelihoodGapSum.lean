module
public import HistogramAIC.LikelihoodDilation
import Mathlib.Tactic

/-! Sum the local centred terms on the fitted path.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation

variable {n k : ℕ} [NeZero n] {X : Sample n}

theorem gap_sum (h : Valid (mle n k X) X) :
    gap k X = ∑ i, binGap X (left (mle n k X) X i) (right (mle n k X) X i) := by
  let c := mle n k X
  let a := bins h
  let I := fun i => Ioc (left c X i) (right c X i)
  let f := fun x => log (a.hist x / density x)
  have hf : Integrable f linearLaw := (a.fit 0).logInt
  have he (i : Fin (k+1)) (x : ℝ) (hx : x ∈ I i) :
      log (Trade.ht X (left c X i) (right c X i) / density x) = f x := by
    have h0 : x ∈ Ioc (0:ℝ) 1 := ⟨(a.lo i).trans_lt hx.1,hx.2.trans (a.hi i)⟩
    unfold f
    rw [a.hist_eq h0 (i:=i) hx]
    rfl
  have hs (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : (∑ i, (I i).indicator f x) = f x := by
    obtain ⟨i,hi,hu⟩ := cover h x hx
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),indicator_of_mem (show x ∈ I i from hi)]
    exact fun j _ hj => indicator_of_notMem (fun h' => hj (hu j h')) _
  have hi : (∑ i, ∫ x in I i, f x ∂linearLaw) = ∫ x, f x ∂linearLaw := by
    have eq (i) : (∫ x in I i, f x ∂linearLaw) = ∫ x, (I i).indicator f x ∂linearLaw :=
      (integral_indicator measurableSet_Ioc).symm
    simp_rw [eq]
    rw [← integral_finsetSum _ (fun i _ => hf.indicator measurableSet_Ioc)]
    exact integral_congr_ae (support.mono hs)
  have hb (i : Fin (k+1)) : binGap X (left c X i) (right c X i) =
      (∑ t, (I i).indicator f (X t)) - n * ∫ x in I i, f x ∂linearLaw := by
    unfold binGap
    dsimp only
    congr 1
    · apply Finset.sum_congr rfl
      intro t _
      by_cases ht : X t ∈ I i
      · rw [indicator_of_mem ht,ite_eq_left ht,he i _ ht]
      rw [indicator_of_notMem ht,ite_eq_right ht]
    · exact congrArg (fun v : ℝ => (n:ℝ)*v)
        (setIntegral_congr_fun measurableSet_Ioc (fun x hx => he i x hx))
  have hg : gap k X = (∑ t, f (X t)) - n * ∫ x, f x ∂linearLaw := by
    unfold gap train logRatio loss fitAt entry
    dsimp only
    rw [dite_eq_left h,sub_eq_add_neg,← mul_neg]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    rw [dite_eq_left h]
  rw [hg]
  change _ = ∑ i, binGap X (left c X i) (right c X i)
  simp_rw [hb]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hi,Finset.sum_comm]
  exact congrArg (fun v : ℝ => v - n * ∫ x, f x ∂linearLaw)
    (Finset.sum_congr rfl (fun t _ => (hs _ (h.1 t)).symm))

omit [NeZero n] in
theorem telescope {m : ℕ} {L R : Fin (m+1) → ℝ} (adj : Trade.Adj L R) (f : ℝ → ℝ) :
    (∑ i, (f (R i)-f (L i))) = f (R (Fin.last m))-f (L 0) := by
  induction m with
  | zero => simp [Fin.last]
  | succ m ih =>
    have h := ih (L:=fun i => L i.succ) (R:=fun i => R i.succ) (fun i => adj i.succ)
    rw [Fin.sum_univ_succ,h,Fin.succ_last]
    have he : L (Fin.succ 0) = R 0 := adj 0
    rw [he]
    ring

theorem train_sum (h : Valid (mle n k X) X) :
    train k X = ∑ i, gain X (left (mle n k X) X i) (right (mle n k X) X i) := by
  let c := mle n k X
  have he (i : Fin (k+1)) : gain X (left c X i) (right c X i) =
      Trade.val X (left c X i) (right c X i) + (offset X (right c X i)-offset X (left c X i)) := by
    rw [gain,ite_eq_left ⟨(Trade.edges h i).lo,(Trade.edges h i).hi⟩]
    ring
  have adj : Trade.Adj (left c X) (right c X) := fun i => by simp [left,right]
  change _ = ∑ i, gain X (left c X i) (right c X i)
  simp_rw [he]
  rw [Finset.sum_add_distrib,telescope adj,train_eq h]
  unfold c
  rw [Trade.value_eq h]
  simp only [left,right,Fin.cases_zero,Fin.lastCases_last]
  ring

omit [NeZero n] in
theorem rows {K : ℕ} {L R : Fin (k+1) → ℝ} (F : ℝ → ℝ → ℝ)
    (e : ∀ i, Trade.Edge X (L i) (R i)) (h : Trade.Adj L R)
    (hc : ∀ i, cap X K (L i) (R i)) :
    Seg X (cap X K) F (L 0) (R (Fin.last k)) (k+1) (∑ i, F (L i) (R i)) := by
  induction k with
  | zero =>
    simpa [Fin.last] using Seg.single (F:=F) ⟨(e 0).width,(e 0).occ⟩ (hc 0)
  | succ k ih =>
    have p := ih (L:=fun i => L i.succ) (R:=fun i => R i.succ)
      (fun i => e _) (fun i => h i.succ) (fun i => hc _)
    have ha : L (Fin.succ 0) = R 0 := h 0
    have cut : ∃ i, X i = R 0 := (e 0).stop.resolve_left (by
      have g := e (Fin.succ 0)
      linarith [g.lt,g.hi])
    rw [ha,Fin.succ_last] at p
    rw [Fin.sum_univ_succ]
    exact .cons ⟨(e 0).width,(e 0).occ⟩ (hc 0) cut p

section Retention
variable {m K : ℕ} {L R : Fin (m+1) → ℝ} {C h H : ℝ}

open scoped Classical in
def retained (U V : Fin (k+1) → ℝ) (x y : ℝ) : ℝ :=
  if ∃ i, U i = x ∧ V i = y then 1 else 0

def tally (a : List (ℝ × ℝ)) (F : ℝ → ℝ → ℝ) := (a.map (fun b => F b.1 b.2)).sum

omit [NeZero n] in
theorem store {x y z : ℝ} {F : ℝ → ℝ → ℝ} (p : Seg X (cap X K) F x y k z) :
    ∃ a, Chain X K x y k (tally a (gain X)) a ∧ tally a F = z := by
  induction p with
  | single e c => exact ⟨[(_,_)],by simpa [tally] using Chain.single e c,by simp [tally]⟩
  | @cons x u y k s e c cut _ ih =>
    obtain ⟨a,p,h⟩ := ih
    exact ⟨(x,u)::a,.cons e c cut p,by simp [tally] at h ⊢; rw [h]⟩

theorem retained_split (g : Good X L R k K C h H) :
    let c := mle n k X
    ∃ (q : Fin (m+1) → ℕ) (a : Fin (m+1) → List (ℝ × ℝ)),
      (∀ i, Chain X (2*K) (L i) (R i) (q i) (tally (a i) (gain X)) (a i)) ∧
      (∑ i, q i) + m = k+1 ∧
      ((k+1:ℕ):ℝ) ≤ (∑ i, tally (a i) (retained (left c X) (right c X))) + 5*m := by
  intro c
  let F := retained (left c X) (right c X)
  have h1 (i : Fin (k+1)) : F (left c X i) (right c X i) = 1 := by
    unfold F retained
    exact ite_eq_left ⟨i,rfl,rfl⟩
  have p := rows F (Trade.edges g.valid) (fun i => by simp [left,right]) g.small
  change Seg X _ _ (left c X 0) (right c X (Fin.last k)) _ (∑ i, F (left c X i) (right c X i)) at p
  simp only [h1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at p
  have hz : left c X 0 = 0 := by simp [left]
  have ho : right c X (Fin.last k) = 1 := by simp [right]
  rw [hz,ho,← g.grid.first,← g.grid.last] at p
  obtain ⟨q,v,ps,hq,hs⟩ := split_blocks p g.grid.adj g.strict g.mass
    (by norm_num : (0:ℝ) ≤ 1) (fun _ _ => by unfold F retained; split <;> norm_num)
  choose a ha he using fun i => store (ps i)
  refine ⟨q,a,ha,hq,?_⟩
  change _ ≤ (∑ i, tally (a i) F) + _
  simp_rw [he]
  simpa using hs

omit [NeZero n] in
private theorem account {F : ℝ → ℝ → ℝ} {U V : Fin (k+1) → ℝ}
    (edges : ∀ i, Trade.Edge X (U i) (V i))
    (caps : ∀ i, cap X K (U i) (V i))
    (bound : ∀ {x y}, 0 ≤ x → y ≤ 1 → Bin X x y → cap X (2*K) x y → |F x y| ≤ C)
    {q : Fin (m+1) → ℕ} {a : Fin (m+1) → List (ℝ × ℝ)}
    (grid : Grid.Ok L R)
    (paths : ∀ i, Chain X (2*K) (L i) (R i) (q i) (tally (a i) (gain X)) (a i))
    (hq : (∑ i, q i) + m = k+1)
    (hs : ((k+1:ℕ):ℝ) ≤ (∑ i, tally (a i) (retained U V)) + 5*m) :
    (∑ i, F (U i) (V i)) ≤ (∑ i, tally (a i) F) + 9*m*C := by
  let w := fun i => C-F (U i) (V i)
  let f := fun x i => if V i ≤ x then w i else 0
  let P := fun x => ∑ i, f x i
  have hw (i) : 0 ≤ w i := by
    have e := edges i
    have hc : cap X (2*K) (U i) (V i) := by have := caps i; unfold cap at *; omega
    exact sub_nonneg.mpr (abs_le.mp (bound e.lo e.hi ⟨e.width,e.occ⟩ hc)).2
  have mono (i) : Monotone fun x => f x i := by
    intro x y hxy
    dsimp only [f]
    split_ifs <;> first | exact le_rfl | exact hw i | linarith
  have step {x y} (hx : 0 ≤ x) (hy : y ≤ 1) (e : Bin X x y) (c : cap X (2*K) x y) :
      (2*retained U V x y-1)*C ≤ F x y + (P y-P x) := by
    unfold retained
    split
    · rename_i he
      obtain ⟨i,rfl,rfl⟩ := he
      have h : w i ≤ P (V i)-P (U i) := by
        unfold P
        rw [← Finset.sum_sub_distrib]
        have hh := Finset.single_le_sum (s:=Finset.univ)
          (f:=fun j => f (V i) j - f (U i) j)
          (fun j _ => sub_nonneg.mpr (mono j e.lt.le)) (Finset.mem_univ i)
        simpa [f,not_le.mpr e.lt] using hh
      unfold w at h
      linarith
    have h : P x ≤ P y := Finset.sum_le_sum fun i _ => mono i e.lt.le
    linarith [(abs_le.mp (bound hx hy e c)).1]
  have each {x y s b z} (p : Chain X (2*K) x y b s z) (hx : 0 ≤ x) (hy : y ≤ 1) :
      (2*tally z (retained U V) - b)*C ≤ tally z F + (P y-P x) := by
    induction p with
    | single e c => simpa [tally] using step hx hy e c
    | cons e c _ tail ih =>
      have hh := ih (hx.trans e.lt.le) hy
      simp only [tally,List.map_cons,List.sum_cons,Nat.cast_succ] at hh ⊢
      linarith [step hx (tail.lt.le.trans hy) e c]
  have sum := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => each (paths i) (grid.lo i) (grid.hi i))
  have p0 : P 0 = 0 := Finset.sum_eq_zero fun i _ =>
    ite_eq_right (not_le.mpr ((edges i).lo.trans_lt (edges i).lt))
  have p1 : P 1 = (↑(k+1:ℕ):ℝ)*C - ∑ i, F (U i) (V i) := by
    simp [P,f,fun i => (edges i).hi,w,Finset.sum_sub_distrib]
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.mul_sum,← Nat.cast_sum,
    Finset.sum_add_distrib,telescope grid.adj,grid.first,grid.last,p0,p1] at sum
  have hq' : (↑(∑ i, q i : ℕ):ℝ) + m = ↑(k+1:ℕ) := by exact_mod_cast hq
  have hc : 0 ≤ C := by
    have e := edges 0
    exact (abs_nonneg _).trans (bound e.lo e.hi ⟨e.width,e.occ⟩
      (by have := caps 0; unfold cap at *; omega))
  linarith [mul_le_mul_of_nonneg_right hs hc,congrArg (fun z : ℝ => z*C) hq']

omit [NeZero n] in
private theorem neg_tally (a : List (ℝ × ℝ)) (F : ℝ → ℝ → ℝ) :
    tally a (fun x y => -F x y) = -tally a F := by
  induction a with
  | nil => simp [tally]
  | cons b a ih =>
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    linarith

/-- Use one set of paths for training, the gap and both perturbations. -/
theorem paired_retained (g : Good X L R k K C h H) {D : ℝ}
    (bound : ∀ {x y}, 0 ≤ x → y ≤ 1 → Bin X x y → cap X (2*K) x y →
      |binGap X x y| ≤ D) :
    ∃ (q : Fin (m+1) → ℕ) (a : Fin (m+1) → List (ℝ × ℝ)),
      (∀ i, Chain X (2*K) (L i) (R i) (q i) (tally (a i) (gain X)) (a i)) ∧
      (∑ i, q i) + m = k+1 ∧
      ((k+1:ℕ):ℝ) ≤ (∑ i, tally (a i) (retained (left (mle n k X) X) (right (mle n k X) X))) + 5*m ∧
      train k X ≤ (∑ i, tally (a i) (gain X)) + 9*m*C ∧
      |gap k X - ∑ i, tally (a i) (binGap X)| ≤ 9*m*D := by
  obtain ⟨q,a,ps,hq,hs⟩ := retained_split g
  refine ⟨q,a,ps,hq,hs,?_,?_⟩
  · rw [train_sum g.valid]
    exact account (Trade.edges g.valid) g.small
      (fun _ _ e c => g.scan e (.inl (by unfold cap at *; omega))) g.grid ps hq hs
  rw [gap_sum g.valid]
  have lo := account (F:=fun x y => -binGap X x y) (C:=D)
    (Trade.edges g.valid) g.small
    (fun hx hy e c => by rw [abs_neg]; exact bound hx hy e c) g.grid ps hq hs
  simp only [neg_tally,Finset.sum_neg_distrib] at lo
  have hi := account (Trade.edges g.valid) g.small bound g.grid ps hq hs
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem paired_split (g : Good X L R k K C h H) {D : ℝ}
    (bound : ∀ {x y}, 0 ≤ x → y ≤ 1 → Bin X x y → cap X (2*K) x y →
      |binGap X x y| ≤ D) :
    ∃ (q : Fin (m+1) → ℕ) (a : Fin (m+1) → List (ℝ × ℝ)),
      (∀ i, Chain X (2*K) (L i) (R i) (q i) (tally (a i) (gain X)) (a i)) ∧
      (∑ i, q i) + m = k+1 ∧
      train k X ≤ (∑ i, tally (a i) (gain X)) + 9*m*C ∧
      |gap k X - ∑ i, tally (a i) (binGap X)| ≤ 9*m*D := by
  obtain ⟨q,a,ps,hq,_,hv,hg⟩ := paired_retained g bound
  exact ⟨q,a,ps,hq,hv,hg⟩

end Retention
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation
