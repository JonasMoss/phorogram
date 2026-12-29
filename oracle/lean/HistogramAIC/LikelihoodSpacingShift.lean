module
public import HistogramAIC.LikelihoodSpacingTrace
public import HistogramAIC.LikelihoodTentBound
import Mathlib.Tactic
/-! Changes of the broad rank weights under one spacing shift.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section

namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices.Spacing

open Broad Rule.Change
variable {N n b c : ℕ} {X Y : Sample n} {l r t d : ℝ} {i j : Fin N}

/-- Shift all nodes strictly after spacing j's left endpoint, except the fixed block end. -/
def Moves (X Y : Sample n) (l r : ℝ) (j : Fin N) (t : ℝ) : Prop :=
  ∀ k : ℕ, Broad.pos Y l r N k = Broad.pos X l r N k +
    if j.val < k ∧ k ≤ N then t else 0

theorem Moves.node (h : Moves X Y l r j t) (k : ℕ) :
    |Broad.pos Y l r N k-Broad.pos X l r N k| ≤ |t| := by
  rw [h k,add_sub_cancel_left]
  split <;> simp

theorem Moves.width_eq (h : Moves X Y l r j t) (k : ℕ) :
    width l r Y (Broad.edge n N k) = width l r X (Broad.edge n N k) +
      (if k = j.val then t else 0) - (if k = N then t else 0) := by
  change Broad.pos Y l r N (k+1)-Broad.pos Y l r N k =
    (Broad.pos X l r N (k+1)-Broad.pos X l r N k)+_ - _
  rw [h,h]
  split_ifs <;> first | ring1 | omega

theorem Moves.weight_eq (h : Moves X Y l r j t) {k : ℕ} (ha : k ≠ j.val) (hb : k ≠ N) :
    Broad.weight l r Y (Broad.edge n N k) = Broad.weight l r X (Broad.edge n N k) := by
  simp only [Broad.weight,h.width_eq,ite_eq_right ha,ite_eq_right hb,add_zero,sub_zero]

theorem Moves.weight_le (h : Moves X Y l r j t) (k : ℕ) :
    |Broad.weight l r Y (Broad.edge n N k)-Broad.weight l r X (Broad.edge n N k)| ≤
      Rule.Change.slope*n*|t| := by
  unfold Broad.weight spacingWeight
  apply (global_switch.choose_spec.2 _ _).trans
  rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ slope_nonneg
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [h.width_eq]
  split_ifs <;> simp

theorem mass_sum (hn : N ≤ n) (a : Fin (splits N b c+1)) :
    Broad.mass (plan n N b c) l r X a =
      ∑ k ∈ slots N b c a, Broad.weight l r X (Broad.edge n N k) := by
  apply Finset.sum_image
  exact (edge_inj hn).mono (fun _ h => (Finset.mem_filter.mp h).1)

theorem Moves.mass_le (h : Moves X Y l r j t) (hn : N ≤ n) (a : Fin (splits N b c+1)) :
    |Broad.mass (plan n N b c) l r Y a-Broad.mass (plan n N b c) l r X a| ≤
      2*(Rule.Change.slope*n*|t|) := by
  let S := slots N b c a
  let F := fun k => |Broad.weight l r Y (Broad.edge n N k)-Broad.weight l r X (Broad.edge n N k)|
  rw [mass_sum hn,mass_sum hn,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  change ∑ k ∈ S, F k ≤ _
  have he : ∑ k ∈ S, F k = ∑ k ∈ S ∩ {j.val,N}, F k := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro k hk hne
    simp only [Finset.mem_inter,hk,true_and,Finset.mem_insert,Finset.mem_singleton,not_or] at hne
    simp [F,h.weight_eq hne.1 hne.2]
  rw [he]
  refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun _ _ _ => abs_nonneg _)).trans ?_
  rw [Finset.sum_insert (by simp [j.isLt.ne]),Finset.sum_singleton,two_mul]
  exact add_le_add (h.weight_le _) (h.weight_le _)


theorem member (b c : ℕ) (i : Fin N) : i.val ∈ slots N b c (group N b c i) :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),rfl⟩

def lastGroup (N b c : ℕ) : Fin (splits N b c+1) :=
  ⟨min (N/b) (splits N b c),Nat.lt_succ_of_le (min_le_right ..)⟩

theorem Moves.mass_eq (h : Moves X Y l r j t) (hn : N ≤ n)
    {a : Fin (splits N b c+1)} (hj : a ≠ group N b c j) (he : a ≠ lastGroup N b c) :
    Broad.mass (plan n N b c) l r Y a = Broad.mass (plan n N b c) l r X a := by
  rw [mass_sum hn,mass_sum hn]
  apply Finset.sum_congr rfl
  intro k hk
  have hu := (Finset.mem_filter.mp hk).2
  exact h.weight_eq (by rintro rfl; exact hj (Fin.ext hu.symm))
    (by rintro rfl; exact he (Fin.ext hu.symm))

theorem prod_change {ι : Type} (s : Finset ι) {u v D : ι → ℝ}
    (h : ∀ a ∈ s, Gate (D a) (u a) (v a)) :
    Gate (∑ a ∈ s, D a) (∏ a ∈ s, u a) (∏ a ∈ s, v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => constructor <;> simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

def switchRate (n : ℕ) (d : ℝ) := 4*Rule.Change.slope^2*n/d

theorem Moves.enable_le (h : Moves X Y l r j t) (hn : N ≤ n) (hd : 0 < d) (b c : ℕ) :
    Gate (switchRate n d*|t|) (enable (plan n N b c) l r d Y) (enable (plan n N b c) l r d X) := by
  let T := Rule.Change.slope * (2*(Rule.Change.slope*n*|t|)/d)
  let D := fun a => (if a = group N b c j then T else 0) +
    (if a = lastGroup N b c then T else 0)
  have hs := slope_nonneg
  have ht : 0 ≤ T := by unfold T; positivity
  unfold enable
  refine (prod_change _ (D:=D) ?_).mono ?_
  · intro a _
    have hu : Gate T
        (smoothTransition ((Broad.mass (plan n N b c) l r Y a-2*d)/d))
        (smoothTransition ((Broad.mass (plan n N b c) l r X a-2*d)/d)) := by
      apply Gate.switch
      rw [← sub_div,abs_div,abs_of_pos hd,sub_sub_sub_cancel_right]
      exact div_le_div_of_nonneg_right (h.mass_le hn a) hd.le
    by_cases hj : a = group N b c j
    · exact hu.mono (by unfold D; split_ifs <;> linarith)
    by_cases he : a = lastGroup N b c
    · exact hu.mono (by unfold D; split_ifs; linarith)
    refine ⟨hu.left,hu.right,?_⟩
    simp [h.mass_eq hn hj he,D,hj,he]
  simp only [D,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  unfold T switchRate
  exact le_of_eq (by ring)

theorem Moves.earlier (h : Moves X Y l r j t) (hn : N ≤ n)
    (hij : group N b c i < group N b c j) :
    Broad.mass (plan n N b c) l r Y (group N b c i) =
      Broad.mass (plan n N b c) l r X (group N b c i) ∧
    Broad.weight l r Y (Broad.edge n N i.val) = Broad.weight l r X (Broad.edge n N i.val) := by
  have he : group N b c j ≤ lastGroup N b c :=
    min_le_min_right _ (Nat.div_le_div_right j.isLt.le)
  exact ⟨h.mass_eq hn hij.ne (hij.trans_le he).ne,
    h.weight_eq (fun he => hij.ne (congrArg _ (Fin.ext he))) i.isLt.ne⟩


theorem delta_diff {k : ℕ} (p : Plan n k) (a : Fin (k+1)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u : Fin k, u.val ≤ a.val → |bridge p l r Y u-bridge p l r X u| ≤ B) :
    |delta p Y l r a-delta p X l r a| ≤ 2*B := by
  let A (Z : Sample n) := Fin.snoc (α:=fun _ : Fin (k+1) => ℝ) (bridge p l r Z) 0
  let C (Z : Sample n) := Fin.cons (α:=fun _ : Fin (k+1) => ℝ) 0 (bridge p l r Z)
  have ha : |A Y a-A X a| ≤ B := by
    cases a using Fin.lastCases with
    | last => simpa [A] using hB
    | cast j => simpa [A] using h j (by simp)
  have hc : |C Y a-C X a| ≤ B := by
    cases a using Fin.cases with
    | zero => simpa [C] using hB
    | succ j => simpa [C] using h j (by simp)
  change |(A Y a-C Y a)-(A X a-C X a)| ≤ _
  exact abs_le.mpr ⟨by linarith [abs_le.mp ha,abs_le.mp hc],
    by linarith [abs_le.mp ha,abs_le.mp hc]⟩

theorem Moves.earlier_delta (h : Moves X Y l r j t) (hb : 0 < b)
    {a : Fin (splits N b c+1)} (hj : a < group N b c j) :
    delta (plan n N b c) Y l r a = delta (plan n N b c) X l r a := by
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine (delta_diff _ _ (le_refl (0:ℝ)) ?_).trans (by simp)
  intro u hu
  have ht : (u.val+1)*b ≤ j.val := by
    apply (Nat.le_div_iff_mul_le hb).mp
    exact (Nat.succ_le_of_lt (hu.trans_lt hj)).trans (min_le_left ..)
  have he : atNode l r Y ((plan n N b c).boundary u) =
      atNode l r X ((plan n N b c).boundary u) := by
    simpa [plan,Broad.pos,ht.not_gt] using h ((u.val+1)*b)
  simp [bridge,he]

theorem Moves.delta_le (h : Moves X Y l r j t) (hlr : l ≤ r) {B D : ℝ}
    (hi : Initial (plan n N b c) X l r B D) (a : Fin (splits N b c+1)) :
    |delta (plan n N b c) Y l r a-delta (plan n N b c) X l r a| ≤ 18*|t| := by
  refine (delta_diff _ _ (by positivity : 0 ≤ 9*|t|) ?_).trans_eq (by ring)
  intro u _
  exact (hi.change hlr Y u).trans (mul_le_mul_of_nonneg_left
    (h.node ((u.val+1)*b)) (by norm_num))

def jump (X : Sample n) (l r d : ℝ) (N b c : ℕ) (i : Fin N) :=
  let p := plan n N b c
  Broad.velocity p X l r d (i.val+1) - Broad.velocity p X l r d i.val

theorem Moves.earlier_jump [NeZero n] (h : Moves X Y l r j t) (hn : N ≤ n) (hb : 0 < b)
    (hlr : l ≤ r) (hx : Monotone X) (hy : Monotone Y)
    (ha : enable (plan n N b c) l r d Y = enable (plan n N b c) l r d X)
    (hij : group N b c i < group N b c j) :
    jump Y l r d N b c i = jump X l r d N b c i := by
  obtain ⟨hm,hw⟩ := h.earlier hn hij
  unfold jump
  dsimp only
  rw [velocity_diff hn hlr hy (member b c i),velocity_diff hn hlr hx (member b c i),
    ha,hm,hw,h.earlier_delta hb hij]


def rate (n : ℕ) (d D E Q W : ℝ) :=
  ((D*E+Q) + D*(W + 2*Rule.Change.slope*n/d))/d

private theorem quotient {p q u v x y E Q D W : ℝ} (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ y)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hp : |p| ≤ D)
    (ha : |q-p| ≤ (D*E+Q)*|t|) (hb : |v-u| ≤ W*|t|)
    (hc : |y-x| ≤ 2*(Rule.Change.slope*n*|t|)) :
    |q*(v/y)-p*(u/x)| ≤ rate n d D E Q W*|t| := by
  have hx' := hd.trans_le hx
  have hy' := hd.trans_le hy
  have hD := (abs_nonneg _).trans hp
  have h0 : |u/x| ≤ 1/d := by
    rw [abs_div,abs_of_pos hx']
    exact div_le_div₀ zero_le_one hu hd hx
  have h1 : |u/x*(x-y)| ≤ 2*Rule.Change.slope*n/d*|t| := by
    rw [abs_mul,abs_sub_comm x]
    exact (mul_le_mul h0 hc (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h2 : |v-u+u/x*(x-y)| ≤ (W + 2*Rule.Change.slope*n/d)*|t| := by
    rw [add_mul]
    exact (abs_add_le ..).trans (add_le_add hb h1)
  have he : q*(v/y)-p*(u/x) = ((q-p)*v+p*(v-u+u/x*(x-y)))/y := by
    field_simp
    ring
  rw [he,abs_div,abs_of_pos hy',rate,div_mul_eq_mul_div _ d |t|,add_mul]
  have hu' := mul_le_mul hp h2 (abs_nonneg _) hD
  have ht : |(q-p)*v| ≤ (D*E+Q)*|t| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans ha
  rw [← abs_mul,← mul_assoc D] at hu'
  have h := (abs_add_le ..).trans (add_le_add ht hu')
  exact div_le_div₀ ((abs_nonneg _).trans h) h hd hy

theorem Moves.jump_le [NeZero n] (h : Moves X Y l r j t) (hn : N ≤ n)
    (hlr : l ≤ r) (hx : Monotone X) (hy : Monotone Y)
    (hd : 0 < d) {D E Q W : ℝ}
    (ha : Gate (E*|t|) (enable (plan n N b c) l r d Y) (enable (plan n N b c) l r d X))
    (hs : |delta (plan n N b c) X l r (group N b c i)| ≤ D)
    (hu : |delta (plan n N b c) Y l r (group N b c i)-
      delta (plan n N b c) X l r (group N b c i)| ≤ Q*|t|)
    (hw : |Broad.weight l r Y (Broad.edge n N i.val)-
      Broad.weight l r X (Broad.edge n N i.val)| ≤ W*|t|) :
    |jump Y l r d N b c i-jump X l r d N b c i| ≤ rate n d D E Q W*|t| := by
  unfold jump
  dsimp only
  rw [velocity_diff hn hlr hy (member b c i),velocity_diff hn hlr hx (member b c i),
    ← mul_assoc,← mul_assoc]
  refine quotient hd (le_max_left ..) (le_max_left ..) (switch_le _) (switch_le _) ?_ ?_ hw ?_
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.right).trans hs
  · let A := fun Z => enable (plan n N b c) l r d Z
    let F := fun Z => delta (plan n N b c) Z l r (group N b c i)
    change |A Y*F Y-A X*F X| ≤ _
    rw [show A Y*F Y-A X*F X = F X*(A Y-A X)+A Y*(F Y-F X) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,add_mul,mul_assoc D]
    exact add_le_add (mul_le_mul hs ha.change (abs_nonneg _) ((abs_nonneg _).trans hs))
      ((mul_le_of_le_one_left (abs_nonneg _) ha.left).trans hu)
  · have hs' := slope_nonneg
    exact (abs_max_sub_max_le_max ..).trans (max_le (by rw [sub_self,abs_zero]; positivity)
      (h.mass_le hn _))


theorem rate_nonneg (n : ℕ) (hd : 0 < d) {D E Q W : ℝ} (hD : 0 ≤ D)
    (hE : 0 ≤ E) (hQ : 0 ≤ Q) (hW : 0 ≤ W) : 0 ≤ rate n d D E Q W := by
  have := slope_nonneg
  unfold rate
  positivity

theorem Moves.ordinary [NeZero n] (h : Moves X Y l r j t) (hn : N ≤ n)
    (hlr : l ≤ r) (hx : Monotone X) (hy : Monotone Y) (hd : 0 < d)
    {B D : ℝ} (hi : Initial (plan n N b c) X l r B D)
    (ha : enable (plan n N b c) l r d Y = enable (plan n N b c) l r d X) (i : Fin N) :
    |jump Y l r d N b c i-jump X l r d N b c i| ≤
      rate n d D 0 18 (if i = j then Rule.Change.slope*n else 0)*|t| := by
  refine h.jump_le hn hlr hx hy hd ?_ (hi.increments _) (h.delta_le hlr hi _) ?_
  · have hg := h.enable_le hn hd b c
    exact ⟨hg.left,hg.right,by rw [ha]; simp⟩
  split
  · exact h.weight_le i.val
  rename_i hij
  simp [h.weight_eq (show i.val ≠ j.val from fun e => hij (Fin.ext e)) i.isLt.ne]

section Rough
variable [NeZero n]

theorem residual_bound {a : ℕ} {x : ℝ} (ha : a ≤ n) (hl : 0 ≤ l)
    (hx : l ≤ x) (hu : x ≤ 1) : |residual l n a x| ≤ 2 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have ht : (a:ℝ)/n ≤ 1 := (div_le_iff₀ hn).mpr (by simpa using (Nat.cast_le (α:=ℝ)).mpr ha)
  have hp : 0 ≤ (a:ℝ)/n := by positivity
  have hd : 1/2 ≤ max (1/2) (density x) := le_max_left ..
  rw [Broad.residual,abs_div,abs_of_pos (by linarith : 0 < max (1/2) (density x)),
    div_le_iff₀ (by linarith)]
  unfold cdf
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem bridge_bound (hn : N ≤ n) (hb : 0 < b) (hl : 0 ≤ l) (hr : r ≤ 1)
    (hlr : l < r) (a : Fin (splits N b c)) : |bridge (plan n N b c) l r X a| ≤ 4 := by
  let p := plan n N b c
  let x := atNode l r X (p.boundary a)
  have hx : x ∈ Icc l r := node_mem hlr.le X _
  have hu : p.rank a ≤ n := (boundary_range hb a).2.trans hn
  have hv : |(x-l)/(r-l)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hlr.le)),
      div_le_iff₀ (sub_pos.mpr hlr)]
    linarith [hx.2]
  unfold bridge
  apply (abs_sub ..).trans
  rw [abs_mul]
  exact (add_le_add (residual_bound hu hl hx.1 (hx.2.trans hr))
    ((mul_le_of_le_one_left (abs_nonneg _) hv).trans (residual_bound hn hl hlr.le hr))).trans
    (by norm_num)

theorem rough_delta (hn : N ≤ n) (hb : 0 < b) (hl : 0 ≤ l) (hr : r ≤ 1)
    (hlr : l < r) (a : Fin (splits N b c+1)) :
    |delta (plan n N b c) X l r a| ≤ 8 := by
  have hu := bridge_bound (X:=X) (c:=c) hn hb hl hr hlr
  unfold delta
  refine (abs_sub ..).trans ((add_le_add (b:=4) (d:=4) ?_ ?_).trans (by norm_num))
  · cases a using Fin.lastCases with
    | last => simp
    | cast u => simpa using hu u
  cases a using Fin.cases with
  | zero => simp
  | succ u => simpa using hu u



theorem Moves.rough (h : Moves X Y l r j t) (hn : N ≤ n) (hb : 0 < b)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r) (hx : Monotone X) (hy : Monotone Y)
    (hd : 0 < d) (c : ℕ) (i : Fin N) :
    |jump Y l r d N b c i-jump X l r d N b c i| ≤
      rate n d 8 (switchRate n d) (2*(8+2/(r-l))) (Rule.Change.slope*n)*|t| := by
  refine h.jump_le hn hlr.le hx hy hd (h.enable_le hn hd b c)
    (rough_delta hn hb hl hr hlr _) ?_ (h.weight_le _)
  have hp := sub_pos.mpr hlr
  rw [mul_assoc (2:ℝ)]
  apply delta_diff _ _ (by positivity)
  intro a _
  let p := plan n N b c
  let x := atNode l r X (p.boundary a)
  let y := atNode l r Y (p.boundary a)
  have hu : p.rank a ≤ n := (boundary_range hb a).2.trans hn
  have xx : x ∈ Icc l r := node_mem hlr.le X _
  have yy : y ∈ Icc l r := node_mem hlr.le Y _
  have ht : |y-x| ≤ |t| := h.node ((a.val+1)*b)
  have he : bridge p l r Y a - bridge p l r X a =
      (Broad.residual l n (p.rank a) y-Broad.residual l n (p.rank a) x) -
      (y-x)*(Broad.residual l n N r/(r-l)) := by
    unfold bridge x y
    change _ - _ / _ * Broad.residual l n N r - (_ - _ / _ * Broad.residual l n N r) = _
    ring
  change |bridge p l r Y a - bridge p l r X a| ≤ _
  rw [he]
  apply (abs_sub ..).trans
  rw [abs_mul,abs_div,abs_of_pos hp,add_mul,mul_comm (2/(r-l))]
  exact add_le_add ((residual_change (Icc_subset_Icc hl hr xx) (Icc_subset_Icc hl hr yy)
    (residual_bound hu hl xx.1 (xx.2.trans hr))).trans
    (mul_le_mul_of_nonneg_left ht (by norm_num)))
    (mul_le_mul ht (div_le_div_of_nonneg_right (residual_bound hn hl hlr.le hr) hp.le)
      (by positivity) (abs_nonneg _))

end Rough

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices.Spacing
