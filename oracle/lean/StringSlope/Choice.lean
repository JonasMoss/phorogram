module

public import StringSlope.Rule
public import TautString.Measurable
import Mathlib.Tactic

/-! # The slope of the taut string is a measurable function of the sample

`exists_measurable_slope`: there is a function g X x, measurable in (X, x), that is the slope of a
taut string of X for every sample with distinct observations in (0,1). The path at the observations
is measurable in X (`exists_values`). For a fixed order π of the sample and a fixed set K of the
observations where the string has a knot, the knots and the slopes are measurable. There are
finitely many π and K. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.StringSlope
open GeneralPilot TautString

variable {n k m : ℕ} {X : Fin n → ℝ} {y V : ℕ → ℝ} {z ε : ℝ} {K : Finset ℕ}

/-! ### The slope for measurable knots -/

section joint
variable {t w : (Fin n → ℝ) → ℕ → ℝ} (ht : ∀ i, Measurable fun X => t X i)
  (hw : ∀ i, Measurable fun X => w X i)

include ht in
theorem cut_measurable (m a b j : ℕ) : Measurable fun X => cut m (t X) a b j := by
  unfold cut lo hi
  split_ifs
  · exact measurable_const
  · exact ((ht _).add (ht _)).div_const _
  · exact measurable_const
  · exact ((ht _).add (ht _)).div_const _
  · exact ht _

include hw in
theorem stretch_measurable (m a b : ℕ) : Measurable fun X => Stretch m (w X) a b := by
  have hl (i j : ℕ) : Measurable fun X => w X i < w X j :=
    measurableSet_setOfPred.mp (measurableSet_lt (hw i) (hw j))
  have hE (i : ℕ) : Measurable fun X => Ext m (w X) i := by
    unfold Ext
    exact .or measurable_const (.or measurable_const (.not (.iff (hl _ _) (hl _ _))))
  have e : (fun X => Stretch m (w X) a b) = fun X => a < b ∧ b < m ∧ Ext m (w X) a ∧ Ext m (w X) b ∧
      ∀ c, a < c → c < b → ¬ Ext m (w X) c := by
    funext X
    exact propext ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      h.2.2.2.2⟩⟩
  rw [e]
  exact .and measurable_const (.and measurable_const (.and (hE a) (.and (hE b)
    (.forall fun c => .imp measurable_const (.imp measurable_const (.not (hE c)))))))

theorem signed_measurable {s u v : (Fin n → ℝ) → ℝ} (hs : Measurable s) (hu : Measurable u)
    (hv : Measurable v) (z : ℝ) : Measurable fun X => signed X (s X) z (u X) (v X) := by
  classical
  have hm (i : Fin n) : MeasurableSet {X : Fin n → ℝ | X i ∈ Icc (u X) (v X)} :=
    (measurableSet_le hu (measurable_pi_apply i)).inter (measurableSet_le (measurable_pi_apply i) hv)
  have h1 : Measurable fun X => fit X (u X) (v X) := by
    simp only [fit, indicator_apply]
    refine ((hv.sub hu).pow_const 3).const_div 12 |>.mul
      ((Finset.measurable_fun_sum _ fun i _ => Measurable.ite (hm i) ?_ measurable_const).div_const _)
    exact (measurable_pi_apply i).sub ((hu.add hv).div_const _)
  have h2 : Measurable fun X => cnt X (u X) (v X) := by
    simp only [cnt, indicator_apply]
    exact Finset.measurable_fun_sum _ fun i _ => Measurable.ite (hm i) measurable_const measurable_const
  have h3 : Measurable fun X => se X (u X) (v X) :=
    (((h2.div_const _).const_mul 12).div_const _).sqrt.div ((hv.sub hu).pow_const 2)
  exact hs.mul (measurable_const.max ((hs.mul h1).add (h3.const_mul z)))

include ht hw in
/-- The slope is measurable in (X, x) if the knots and the slopes of the string are measurable. -/
theorem stringSlope_joint (k : ℕ) (z : ℝ) (m : ℕ) : Measurable fun p : (Fin n → ℝ) × ℝ =>
    stringSlope p.1 k z m (t p.1) (w p.1) p.2 := by
  classical
  have hd (a : ℕ) : Measurable fun X => dir (w X) a := by
    unfold dir
    exact Measurable.ite (measurableSet_lt (hw _) (hw _)) measurable_const measurable_const
  unfold stringSlope
  refine Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun b _ =>
    Finset.measurable_fun_sum _ fun j _ => Measurable.ite ?_
      ((signed_measurable (hd a) (cut_measurable ht m a b _) (cut_measurable ht m a b _) z).comp
        measurable_fst) measurable_const
  refine measurableSet_setOfPred.mpr (.and ((stretch_measurable hw m a b).comp measurable_fst)
    (.and measurable_const (.and measurable_const (measurableSet_setOfPred.mp ?_))))
  exact (measurableSet_le ((cut_measurable ht m a b j).comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_snd ((cut_measurable ht m a b (j+1)).comp measurable_fst))

end joint

/-! ### The knots -/

/-- 0, the elements of K, and all numbers from N on. -/
def Knot (N : ℕ) (K : Finset ℕ) (i : ℕ) : Prop := i = 0 ∨ N ≤ i ∨ i ∈ K

/-- They in increasing order. -/
def pos (N : ℕ) (K : Finset ℕ) (i : ℕ) : ℕ := Nat.nth (Knot N K) i

/-- The number of pieces. -/
def pieces (N : ℕ) (K : Finset ℕ) : ℕ := by classical exact Nat.count (Knot N K) N

theorem knot_inf (N : ℕ) (K : Finset ℕ) : (Set.ofPred (Knot N K)).Infinite :=
  (Set.Ici_infinite N).mono fun _ h => .inr (.inl h)

theorem pos_mono (N : ℕ) (K : Finset ℕ) : StrictMono (pos N K) := Nat.nth_strictMono (knot_inf N K)

theorem pos_zero (N : ℕ) (K : Finset ℕ) : pos N K 0 = 0 := Nat.nth_zero_of_zero (.inl rfl)

theorem pos_mem (N : ℕ) (K : Finset ℕ) (i : ℕ) : Knot N K (pos N K i) :=
  Nat.nth_mem_of_infinite (knot_inf N K) i

theorem pos_pieces (N : ℕ) (K : Finset ℕ) : pos N K (pieces N K) = N := by
  classical
  unfold pieces pos
  exact Nat.nth_count (.inr (.inl le_rfl))

theorem pos_gap {N i j : ℕ} (h1 : pos N K i < j) (h2 : j < pos N K (i+1)) : ¬ Knot N K j :=
  fun h => absurd (Nat.le_nth_of_lt_nth_succ h2 h) (not_le.mpr h1)

/-- K is the set of the observations where the slope changes. -/
def Kinks (n : ℕ) (s : ℕ → ℝ) (K : Finset ℕ) : Prop :=
  ∀ i, 0 < i → i < n+1 → (i ∈ K ↔ s (i-1) ≠ s i)

theorem kinks_const {s : ℕ → ℝ} (hK : Kinks n s K) {i j : ℕ} (h1 : pos (n+1) K i ≤ j)
    (h2 : j < pos (n+1) K (i+1)) (_ : pos (n+1) K (i+1) ≤ n+1) : s j = s (pos (n+1) K i) := by
  induction j, h1 using Nat.le_induction with
  | base => rfl
  | succ j h1 ih =>
    rw [← ih (by omega)]
    have h4 := pos_gap (K := K) (by omega) h2
    simp only [Knot, not_or] at h4
    have h5 := mt (hK (j+1) (by omega) (by omega)).mpr h4.2.2
    simpa using (not_not.mp h5).symm

theorem order_cdf (hO : Order X y) {j : ℕ} (hj : j < n) :
    loCdf X (y (j+1)) = j/n ∧ upCdf X (y (j+1)) = (j+1)/n := by
  have hc (r : ℕ) (hr : r ≤ n) (p : ℕ → Prop) [DecidablePred p] (hp : ∀ i < n, p i ↔ i < r) :
      ∑ i ∈ Finset.range n, (if p i then (1:ℝ) else 0) = r := by
    rw [Finset.sum_congr rfl fun i hi => by rw [if_congr (hp i (Finset.mem_range.mp hi)) rfl rfl],
      Finset.sum_boole, show (Finset.range n).filter (· < r) = Finset.range r by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]
  constructor
  · rw [loCdf, hO.sum fun x => if x < y (j+1) then 1 else 0,
      hc j hj.le _ fun i _ => by rw [hO.mono.lt_iff_lt]; omega]
  · rw [upCdf, hO.sum fun x => if x ≤ y (j+1) then 1 else 0,
      hc (j+1) hj _ fun i _ => by rw [hO.mono.le_iff_le]; omega]
    push_cast; ring

/-- The knots and the slopes of the string, from its values at the observations. -/
theorem taut_of_box (hV : InBox n ε y V) (hO : Order X y) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hn : 0 < n) (hε : 1/n ≤ 2*ε) (hK : Kinks n (cellSlope y V) K) :
    ∃ B v, IsString X ε B v ∧ Taut (upCdf X) (loCdf X) (path B v) ε (pieces (n+1) K)
      (fun i => y (pos (n+1) K i)) (fun i => cellSlope y V (pos (n+1) K i)) := by
  have hε0 : 0 ≤ ε := by have : 0 ≤ 1/(n:ℝ) := by positivity
                         linarith
  obtain ⟨B, v, hB, h1, h2⟩ := hV.string hO hn hε
  obtain ⟨_, _, T, -⟩ := hB.taut hX hn hε0
  have hP := cells_partition hO.mono hO.zero hO.one
  have hS : path B v = path (TautString.cells y (n+1)) (cellFn y V) := by funext x; rw [path, path, h1]
  have hm := pos_mono (n+1) K
  have hle {i : ℕ} (hi : i ≤ pieces (n+1) K) : pos (n+1) K i ≤ n+1 :=
    (hm.monotone hi).trans_eq (pos_pieces _ _)
  have hp : 0 < pieces (n+1) K := by
    by_contra h
    have h3 := pos_pieces (n+1) K
    rw [show pieces (n+1) K = 0 by omega, pos_zero] at h3
    omega
  refine ⟨B, v, hB, hp, fun i j h => hO.mono.monotone (hm.monotone h), fun i _ =>
    hO.mono (hm (Nat.lt_succ_self i)), by simp only [pos_zero, hO.zero],
    by simp only [pos_pieces, hO.one], fun i hi => ?_, T.left, T.right, T.low, T.high,
    fun i hi => ?_⟩
  · have key : ∀ j, pos (n+1) K i ≤ j → j ≤ pos (n+1) K (i+1) → ∀ x ∈ Icc (y (pos (n+1) K i)) (y j),
        path B v x = path B v (y (pos (n+1) K i)) +
          cellSlope y V (pos (n+1) K i) * (x - y (pos (n+1) K i)) := by
      intro j h3
      induction j, h3 using Nat.le_induction with
      | base => intro _ x hx; rw [le_antisymm hx.2 hx.1]; ring
      | succ j h3 ih =>
        intro h4 x hx
        have h5 := hle (i := i+1) hi
        have ih' := ih (by omega)
        rcases le_total x (y j) with h6 | h6
        · exact ih' x ⟨hx.1, h6⟩
        · have h7 := path_bin hP (cellFn y V) (TautString.mem_cells.mpr ⟨j, by omega, rfl⟩) (x := x) ⟨h6, hx.2⟩
          rw [← hS, cellFn_eq hO.mono, kinks_const hK h3 (by omega) h5] at h7
          simp only at h7
          rw [h7, ih' (y j) ⟨hO.mono.monotone h3, le_rfl⟩]; ring
    exact key _ (hm (Nat.lt_succ_self i)).le le_rfl
  · set j := pos (n+1) K (i+1) with hj
    have h3 : pos (n+1) K i < j := hm (Nat.lt_succ_self i)
    have h4 : j < n+1 := (hm hi).trans_eq (pos_pieces _ _)
    have h5 : j ∈ K := by
      rcases pos_mem (n+1) K (i+1) with h | h | h
      · omega
      · omega
      · exact h
    have h6 := (hK j (by omega) h4).mp h5
    obtain ⟨l, hl⟩ : ∃ l, j = l+1 := ⟨j-1, by omega⟩
    have h7 : cellSlope y V l = cellSlope y V (pos (n+1) K i) :=
      kinks_const hK (by omega) (by omega) (by omega)
    rw [hl, Nat.add_sub_cancel, h7] at h6
    have h8 := hV.2 l (by omega)
    have h9 := order_cdf hO (j := l) (by omega)
    simp only [hl]
    rw [h2 _ (by omega), h9.1, h9.2]
    rw [h7] at h8
    rcases lt_or_gt_of_ne h6 with h | h
    · refine .inl ⟨h, ?_⟩
      rw [h8.1 h]
      simp only [boxHi, Nat.succ_ne_zero, show l+1 ≤ n by omega, ite_false, ite_true]
      push_cast; ring
    · refine .inr ⟨h, ?_⟩
      rw [h8.2 h]
      simp only [boxLo, Nat.succ_ne_zero, show l+1 ≤ n by omega, ite_false, ite_true]
      push_cast; ring

/-- **A function of the taut string can be chosen measurable in (X, x).** Φ X m t w is a function
computed from the sample, the number of pieces, the knots and the slopes. -/
theorem exists_measurable_choice (hn : 0 < n) (hε : 1/n ≤ 2*ε)
    {Φ : (Fin n → ℝ) → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ}
    (hΦ : ∀ t w : (Fin n → ℝ) → ℕ → ℝ, (∀ i, Measurable fun X => t X i) →
      (∀ i, Measurable fun X => w X i) → ∀ m, Measurable fun p : (Fin n → ℝ) × ℝ =>
        Φ p.1 m (t p.1) (w p.1) p.2)
    (hL : ∀ X m t w, MemLp (Φ X m t w) 2 unitVol) :
    ∃ g : (Fin n → ℝ) → ℝ → ℝ, Measurable (fun p : (Fin n → ℝ) × ℝ => g p.1 p.2) ∧
      (∀ X, MemLp (g X) 2 unitVol) ∧
      ∀ X, TautString.Good X → ∃ B v m t w, IsString X ε B v ∧
        Taut (upCdf X) (loCdf X) (path B v) ε m t w ∧ g X = Φ X m t w := by
  classical
  choose V hVm hV using exists_values hn measurable_const fun _ => hε
  let σ (π : Equiv.Perm (Fin n)) (X : Fin n → ℝ) : ℕ → ℝ := cellSlope (knot X π) (V π X)
  have hy (π i) : Measurable fun X : Fin n → ℝ => knot X π i := knot_measurable π i
  have hσ (π i) : Measurable fun X => σ π X i := by
    have h (i : ℕ) : Measurable fun X => V π X i := (measurable_pi_apply i).comp (hVm π)
    exact ((h (i+1)).sub (h i)).div ((hy π (i+1)).sub (hy π i))
  let ks (X : Fin n → ℝ) : Finset ℕ :=
    (Finset.range (n+1)).filter fun i => σ (Tuple.sort X) X (i-1) ≠ σ (Tuple.sort X) X i
  let A (π : Equiv.Perm (Fin n)) (K : Finset ℕ) : Set (Fin n → ℝ) :=
    orderCell π ∩ {X | (Finset.range (n+1)).filter (fun i => σ π X (i-1) ≠ σ π X i) = K}
  have hA (π K) : MeasurableSet (A π K) := by
    refine (orderCell_measurable π).inter ?_
    have e : {X | (Finset.range (n+1)).filter (fun i => σ π X (i-1) ≠ σ π X i) = K} =
        {X | ∀ i, (i ∈ Finset.range (n+1) ∧ σ π X (i-1) ≠ σ π X i) ↔ i ∈ K} := by
      ext X; simp only [mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter]
    rw [e]
    exact measurableSet_setOfPred.mpr (.forall fun i => .iff (.and measurable_const (.not
      (measurableSet_setOfPred.mp (measurableSet_eq_fun (hσ π (i-1)) (hσ π i))))) measurable_const)
  let G (π : Equiv.Perm (Fin n)) (K : Finset ℕ) (X : Fin n → ℝ) : ℝ → ℝ :=
    Φ X (pieces (n+1) K) (fun i => knot X π (pos (n+1) K i))
      (fun i => σ π X (pos (n+1) K i))
  have hG (π K) : Measurable fun p : (Fin n → ℝ) × ℝ => G π K p.1 p.2 :=
    hΦ (fun X i => knot X π (pos (n+1) K i)) (fun X i => σ π X (pos (n+1) K i)) (fun i => hy π _)
      (fun i => hσ π _) _
  let g (X : Fin n → ℝ) (x : ℝ) : ℝ := ∑ π, ∑ K ∈ (Finset.range (n+1)).powerset,
    if X ∈ A π K then G π K X x else 0
  refine ⟨g, ?_, fun X => ?_, fun X hX => ?_⟩
  · exact Finset.measurable_fun_sum _ fun π _ => Finset.measurable_fun_sum _ fun K _ =>
      Measurable.ite (measurable_fst (hA π K)) (hG π K) measurable_const
  · refine memLp_finsetSum _ fun π _ => memLp_finsetSum _ fun K _ => ?_
    by_cases h : X ∈ A π K
    · simp only [h, ite_true]; exact hL X _ _ _
    · simp only [h, ite_false]; exact MemLp.zero
  · have hO := order_sort hX.1 hX.2
    have hc : X ∈ orderCell (Tuple.sort X) := ⟨hX, rfl⟩
    have hK : Kinks n (σ (Tuple.sort X) X) (ks X) := by
      intro i _ h2; simp [ks, h2]
    obtain ⟨B, v, hB, T⟩ := taut_of_box (hV _ X hc) hO hX.2 hn hε hK
    refine ⟨B, v, _, _, _, hB, T, ?_⟩
    funext x
    change (∑ π, ∑ K ∈ (Finset.range (n+1)).powerset, if X ∈ A π K then G π K X x else 0) =
      G (Tuple.sort X) (ks X) X x
    rw [Finset.sum_eq_single (Tuple.sort X), Finset.sum_eq_single (ks X)]
    · exact ite_eq_left ⟨hc, rfl⟩
    · exact fun K _ hne => ite_eq_right fun h => hne h.2.symm
    · exact fun h => absurd (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) h
    · exact fun π _ hne => Finset.sum_eq_zero fun K _ => ite_eq_right fun h => hne h.1.2.symm
    · exact fun h => absurd (Finset.mem_univ _) h

/-- **The slope of the taut string can be chosen measurable in (X, x).** -/
theorem exists_measurable_slope (hn : 0 < n) (hε : 1/n ≤ 2*ε) (k : ℕ) (z : ℝ) :
    ∃ g : (Fin n → ℝ) → ℝ → ℝ, Measurable (fun p : (Fin n → ℝ) × ℝ => g p.1 p.2) ∧
      (∀ X, MemLp (g X) 2 unitVol) ∧
      ∀ X, TautString.Good X → ∃ S m t w, Taut (upCdf X) (loCdf X) S ε m t w ∧ g X = stringSlope X k z m t w := by
  obtain ⟨g, h1, h2, h3⟩ := exists_measurable_choice hn hε
    (fun _ _ ht hw m => stringSlope_joint ht hw k z m) fun X m t w => stringSlope_memLp X k z m t w
  refine ⟨g, h1, h2, fun X hX => ?_⟩
  obtain ⟨B, v, m, t, w, -, T, e⟩ := h3 X hX
  exact ⟨_, m, t, w, T, e⟩

end OracleCount.StringSlope
