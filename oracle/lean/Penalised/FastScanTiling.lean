module
public import Penalised.FastScanSign
import Mathlib.Tactic

/-! Cover the start-duration rectangle by squares in endpoint coordinates.
Trim both sides of each lower-bound square adjacent to the next cell. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanCompact
open MeasureTheory ProbabilityTheory Real Set
open OracleCount.Penalised.Local ScanCover ScanGrid ScanSquare

def cells (N A B : ℕ) := (Finset.range N) ×ˢ (Finset.Ico A B)
def base (p : ℝ) (i : ℕ) := (i+1:ℝ)*p
def entry (p q u : ℝ) (k : ℕ × ℕ) := box (base p k.1) (k.2*p) q u
def totalMass (N A B : ℕ) (p q u : ℝ) :=
  ∑ k ∈ cells N A B, wiener.real (entry p q u k)

variable {p q u a r M : ℝ} {N A B : ℕ}

theorem box_meas (a r q u : ℝ) : MeasurableSet (box a r q u) := by
  refine IsOpen.measurableSet (isOpen_iff_forall_mem_open.mpr ?_)
  rintro W ⟨i,j,he⟩
  exact ⟨{X : Path | u * √(r + (q*i+q*j)) < X (a+r+q*j) - X (a-q*i)},
    fun _ h => ⟨i,j,h⟩,isOpen_lt continuous_const (by fun_prop),he⟩

theorem mem_box {W : Path} {x y : ℝ} (hq : 0 < q)
    (hx : a-q ≤ x) (hx' : x ≤ a) (hy : a+r ≤ y) (hy' : y ≤ a+r+q)
    (he : u*√(y-x) < W y-W x) : W ∈ box a r q u := by
  let i : Time := ⟨(a-x)/q,div_nonneg (by linarith) hq.le,(div_le_one hq).mpr (by linarith)⟩
  let j : Time := ⟨(y-(a+r))/q,div_nonneg (by linarith) hq.le,(div_le_one hq).mpr (by linarith)⟩
  refine ⟨i,j,?_⟩
  rw [show q*i.val = a-x from mul_div_cancel₀ _ hq.ne',
    show q*j.val = y-(a+r) from mul_div_cancel₀ _ hq.ne',
    show r+(a-x+(y-(a+r))) = y-x by ring, add_sub_cancel,sub_sub_cancel]
  exact he

theorem cover (hp : 0 < p) (hp' : p ≤ 1) (u M : ℝ) :
    wiener.real (signed 1 M u) ≤
      totalMass (⌊M^2/p⌋₊+1) (⌊1/p⌋₊-2) (⌊M/p⌋₊+1) p p u := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ (entry p p u))
  rintro W ⟨s,d,hs,hs',hd,hd',he⟩
  let i := ⌊s/p⌋₊
  have hi : (i:ℝ)*p ≤ s := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hs hp.le))
  have hi' : s < base p i := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  let z := s+d-base p i
  have h₀ : 1-p ≤ z := by unfold z base; linarith
  have hz : 0 ≤ z := by linarith
  have hz' : z ≤ M := by unfold z; linarith
  let j := ⌊z/p⌋₊
  have hj : (j:ℝ)*p ≤ z := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hz hp.le))
  have hj' : z < ((j:ℝ)+1)*p := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have hlow : ⌊1/p⌋₊ ≤ j+2 := by
    have h : (⌊1/p⌋₊ : ℝ) ≤ (j:ℝ)+2 := by
      apply le_of_mul_le_mul_right _ hp
      linarith [(le_div_iff₀ hp).mp (Nat.floor_le (show 0 ≤ 1/p by positivity))]
    exact_mod_cast h
  refine mem_iUnion₂.mpr ⟨(i,j),Finset.mem_product.mpr ⟨Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hs' hp.le))),
    Finset.mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr hlow,Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right hz' hp.le))⟩⟩,?_⟩
  change W ∈ box (base p i) (j*p) p u
  unfold z at hj hj'
  exact mem_box (x := s) (y := s+d) hp (by unfold base; linarith) hi'.le
    (by linarith) (by linarith) (by simpa using he)

private theorem union_cost {ι : Type*} (E : ι → Set Path) (F : Set Path)
    (s : Finset ι) (hm : ∀ i, MeasurableSet (E i))
    (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → E i ∩ E j ⊆ F) :
    (∑ i ∈ s, wiener.real (E i)) - s.card*wiener.real F ≤
      wiener.real (⋃ i ∈ s, E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hle : E i ∩ (⋃ j ∈ s, E j) ⊆ F := by
      rintro W ⟨hw,h⟩
      obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp h
      exact hf i (by simp) j (by simp [hj]) (by rintro rfl; contradiction) ⟨hw,hj'⟩
    have hu := measureReal_union_add_inter₀' (μ := wiener) (t := ⋃ j ∈ s, E j)
      (hm i).nullMeasurableSet (measure_ne_top _ _) (measure_ne_top _ _)
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      Finset.set_biUnion_insert]
    have h' := ih (fun i hi j hj => hf i (Finset.mem_insert_of_mem hi) j
      (Finset.mem_insert_of_mem hj))
    linarith [measureReal_mono (μ := wiener) hle]


private theorem locate {k : ℕ × ℕ} {W : Path}
    (hq : 0 < q) (hp : q ≤ p) (hn : N*p ≤ M^2) (ha : 1 ≤ A*p)
    (hb : ((B:ℝ)+1)*p ≤ M) (hk : k ∈ cells N A B) (hw : W ∈ entry p q u k) :
    ∃ x y : ℝ, 0 ≤ x ∧ x ≤ M^2 ∧ 1 ≤ y-x ∧ y-x ≤ M ∧
      u * √(y-x) < W y - W x ∧
      base p k.1-q ≤ x ∧ x ≤ base p k.1 ∧
      base p k.1+k.2*p ≤ y ∧ y ≤ base p k.1+k.2*p+q := by
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hk
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hj
  have hi' : (k.1:ℝ)+1 ≤ N := by exact_mod_cast Finset.mem_range.mp hi
  have hl' : (A:ℝ) ≤ k.2 := by exact_mod_cast hl
  have hr' : (k.2:ℝ)+1 ≤ B := by exact_mod_cast hr
  have pp := (hq.trans_le hp).le
  obtain ⟨i,j,he⟩ := hw
  have h₁ := mul_le_of_le_one_right hq.le i.2.2
  have h₂ := mul_le_of_le_one_right hq.le j.2.2
  have h₃ := mul_nonneg hq.le i.2.1
  have h₄ := mul_nonneg hq.le j.2.1
  refine ⟨base p k.1-q*i,base p k.1 + k.2*p+q*j,?_,?_,?_,?_,?_,by linarith,
    by linarith,by linarith,by linarith⟩
  · unfold base
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k.1) pp]
  · unfold base
    linarith [mul_le_mul_of_nonneg_right hi' pp]
  · linarith [mul_le_mul_of_nonneg_right hl' pp]
  · linarith [mul_le_mul_of_nonneg_right hr' pp]
  · rw [show base p k.1+k.2*p+q*j - (base p k.1-q*i) = k.2*p+(q*i+q*j) by ring]
    exact he

private theorem apart {i j : ℕ} {x y : ℝ} (hp : 0 ≤ p) (hne : i ≠ j)
    (hx : base p i-q ≤ x) (hx' : x ≤ base p i)
    (hy : base p j-q ≤ y) (hy' : y ≤ base p j) :
    p-q ≤ |y-x| := by
  unfold base at *
  rcases lt_or_gt_of_ne hne with h|h
  · have hi : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hi hp,le_abs_self (y-x)]
  have hi : (j:ℝ)+1 ≤ i := by exact_mod_cast h
  linarith [mul_le_mul_of_nonneg_right hi hp,neg_le_abs (y-x)]

theorem pack (hq : 0 < q) (hp : q ≤ p) (hn : N*p ≤ M^2) (ha : 1 ≤ A*p)
    (hb : ((B:ℝ)+1)*p ≤ M) (hg : gap (M^2+M) u ≤ p-q) :
    totalMass N A B p q u - (cells N A B).card *
      wiener.real (collision (M^2+M) u 1 1 (gap (M^2+M) u)) ≤
      wiener.real (signed 1 M u) := by
  refine (union_cost (entry p q u) _ (cells N A B) (fun _ => box_meas ..) ?_).trans
    (measureReal_mono ?_)
  · rintro i hi j hj hne W ⟨h₁,h₂⟩
    obtain ⟨x,y,hx,hx',hxy,hxy',he,hl,hl',hr,hr'⟩ := locate hq hp hn ha hb hi h₁
    obtain ⟨z,t,hz,hz',hzt,hzt',hf,hu,hu',hv,hv'⟩ := locate hq hp hn ha hb hj h₂
    refine ⟨x,y,z,t,hx,by linarith,hxy,hz,by linarith,hzt,Or.inr (hg.trans ?_),
      by simpa using he,by simpa using hf⟩
    by_cases hij : i.1 = j.1
    · have hj' : i.2 ≠ j.2 := fun e => hne (Prod.ext hij e)
      rw [hij] at hr hr'
      have h := apart (x := y-base p j.1+(p-q)) (y := t-base p j.1+(p-q))
        (hq.le.trans hp) hj' (q := q) (by unfold base at *; linarith)
        (by unfold base at *; linarith) (by unfold base at *; linarith)
        (by unfold base at *; linarith)
      rw [add_sub_add_right_eq_sub,sub_sub_sub_cancel_right] at h
      exact h.trans (le_add_of_nonneg_left (abs_nonneg _))
    exact (apart (hq.le.trans hp) hij hl hl' hu hu').trans (le_add_of_nonneg_right (abs_nonneg _))
  intro W hw
  obtain ⟨i,hi,hwi⟩ := mem_iUnion₂.mp hw
  obtain ⟨x,y,hx,hx',hl,hr,he,_⟩ := locate hq hp hn ha hb hi hwi
  exact ⟨x,y-x,hx,hx',hl,hr,by simpa using he⟩

end OracleCount.Penalised.Extreme.Fast.ScanCompact
