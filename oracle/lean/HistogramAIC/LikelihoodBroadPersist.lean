module
public import HistogramAIC.LikelihoodBroadSpeed
import Mathlib.Tactic

/-! Control of broad velocities and increments from the initial bridge.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad

variable {n N m c k t : ℕ} {X : Sample n} {l r d : ℝ}

variable {B D τ s : ℝ}

theorem share_mem (p : Plan n k) (X : Sample n) (l r x : ℝ) (hd : 0 < d)
    (i : Fin (k+1)) : share p l r d (X,x) i ∈ Icc (0:ℝ) 1 := by
  have hp : 0 < max d (mass p l r X i) := lt_of_lt_of_le hd (le_max_left _ _)
  unfold share
  dsimp only
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (smoothTransition.nonneg _) (le_max_left _ _)) hp.le
  apply (div_le_one hp).mpr
  apply le_trans _ (le_max_right _ _)
  exact Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right (smoothTransition.nonneg _)
    (max_le zero_le_one (min_le_left _ _))

theorem slot_order {a b : Fin (splits N m c+1)} {u v : ℕ}
    (h : a < b) (hu : u ∈ slots N m c a) (hv : v ∈ slots N m c b) : u+1 ≤ v := by
  have ha := (Finset.mem_filter.mp hu).2
  have hb := (Finset.mem_filter.mp hv).2
  by_contra! hn
  exact h.not_ge (show b.val ≤ a.val from hb.symm.trans_le
    ((min_le_min (Nat.div_le_div_right (show v ≤ u by omega)) le_rfl).trans_eq ha))

variable [NeZero n]

theorem share_order (hlr : l ≤ r) (h : Monotone X) (hd : 0 < d)
    (he : enable (plan n N m c) l r d X ≠ 0) (x : ℝ)
    {a b : Fin (splits N m c+1)} (hab : a < b) :
    share (plan n N m c) l r d (X,x) b ≤ share (plan n N m c) l r d (X,x) a := by
  let p := plan n N m c
  by_cases hx : ∀ e ∈ p.group b, x ≤ atNode l r X e.1
  · apply le_trans _ (share_mem p X l r x hd a).1
    have hz : share p l r d (X,x) b = 0 := by
      unfold share
      rw [Finset.sum_eq_zero,zero_div]
      exact fun e he => mul_eq_zero_of_right _ (ramp_left e (hx e he))
    exact hz.le
  push Not at hx
  obtain ⟨e,he',hx⟩ := hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he'
  apply le_trans (share_mem p X l r x hd b).2
  have hm : 2*d < mass p l r X a := enabled p hd he a
  change 1 ≤ share p l r d (X,x) a
  unfold share
  dsimp only
  rw [max_eq_right (by linarith : d ≤ mass p l r X a),one_le_div (by linarith)]
  apply Finset.sum_le_sum
  intro e hu
  by_cases hw : weight l r X e = 0
  · simp [hw]
  obtain ⟨u,hu',rfl⟩ := Finset.mem_image.mp hu
  have hr : atNode l r X (edge n N u).2 ≤ x :=
    (pos_mono hlr h N (slot_order hab hu' hv)).trans hx.le
  rw [ramp_right _ hw hr,mul_one]

omit [NeZero n] in
theorem telescope (f : Fin (k+1) → ℝ) :
    ∑ i : Fin k, (f i.castSucc - f i.succ) = f 0 - f (Fin.last k) := by
  rw [Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_castSucc f,Fin.sum_univ_succ f]

theorem field_bound (hlr : l ≤ r) (h : Monotone X) (hd : 0 < d) (hb : 0 ≤ B)
    (bound : ∀ a, |bridge (plan n N m c) l r X a| ≤ B) (x : ℝ) :
    |field (plan n N m c) l r d (X,x)| ≤ B := by
  let p := plan n N m c
  let f := share p l r d (X,x)
  change |enable p l r d X * ∑ i, bridge p l r X i * (f i.castSucc-f i.succ)| ≤ B
  by_cases he : enable p l r d X = 0
  · simpa [he] using hb
  have hg := enable_mem p X l r d
  rw [abs_mul,abs_of_nonneg hg.1]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) hg.2)
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ i : Fin (splits N m c), B * (f i.castSucc - f i.succ) := by
      apply Finset.sum_le_sum
      intro i _
      have hn : 0 ≤ f i.castSucc-f i.succ :=
        sub_nonneg.mpr (share_order hlr h hd he x Fin.castSucc_lt_succ)
      rw [abs_mul,abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_right (bound i) hn
    _ ≤ B := by
      rw [← Finset.mul_sum,telescope]
      exact mul_le_of_le_one_right hb ((sub_le_self _ (share_mem p X l r x hd _).1).trans
        (share_mem p X l r x hd _).2)


omit [NeZero n] in
theorem residual_mul {x : ℝ} (n a : ℕ) (l : ℝ) (hx : 0 ≤ x) :
    residual l n a x * density x = cdf x-cdf l-a/(n:ℝ) := by
  have he : 1/2 ≤ density x := by unfold density; linarith
  rw [residual,max_eq_right he,div_mul_cancel₀ _ (by linarith : density x ≠ 0)]

omit [NeZero n] in
theorem residual_change {a : ℕ} {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hb : |residual l n a x| ≤ 2) :
    |residual l n a y-residual l n a x| ≤ 8*|y-x| := by
  have h : (residual l n a y-residual l n a x)*density y =
      (y-x)*((1+y+x)/2-residual l n a x) := by
    have h₁ := residual_mul n a l hx.1
    have h₂ := residual_mul n a l hy.1
    unfold cdf density at h₁ h₂
    unfold density
    linear_combination h₂ - h₁
  have hv : |(1+y+x)/2-residual l n a x| ≤ 4 :=
    abs_le.mpr ⟨by linarith [hx.1,hy.1,(abs_le.mp hb).2],
      by linarith [hx.2,hy.2,(abs_le.mp hb).1]⟩
  have hp : 1/2 ≤ density y := by unfold density; linarith [hy.1]
  have hh := congrArg abs h
  rw [abs_mul,abs_mul,abs_of_pos (by linarith : 0 < density y)] at hh
  linarith [mul_le_mul_of_nonneg_left hv (abs_nonneg (y-x)),
    mul_le_mul_of_nonneg_left hp (abs_nonneg (residual l n a y-residual l n a x))]

structure Initial (p : Plan n k) (X : Sample n) (l r B D : ℝ) : Prop where
  left : 0 ≤ l
  right : r ≤ 1
  nonneg : 0 ≤ B
  slope : |residual l n p.count r / (r-l)| ≤ 1
  localBound : ∀ j, |residual l n (p.rank j) (atNode l r X (p.boundary j))| ≤ 2
  size : ∀ j, |bridge p l r X j| ≤ B
  increments : ∀ a, |delta p X l r a| ≤ D

variable {p : Plan n k} {Y : Sample n}

omit [NeZero n] in
theorem Initial.change (h : Initial p X l r B D) (hlr : l ≤ r) (Y : Sample n) (j : Fin k) :
    |bridge p l r Y j - bridge p l r X j| ≤
      9*|atNode l r Y (p.boundary j)-atNode l r X (p.boundary j)| := by
  let x := atNode l r X (p.boundary j)
  let y := atNode l r Y (p.boundary j)
  have mem (Z : Sample n) : atNode l r Z (p.boundary j) ∈ Icc (0:ℝ) 1 :=
    Icc_subset_Icc h.left h.right (node_mem hlr Z _)
  have he : bridge p l r Y j - bridge p l r X j =
      (residual l n (p.rank j) y-residual l n (p.rank j) x) -
      (y-x)*(residual l n p.count r/(r-l)) := by
    unfold bridge x y
    ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact (add_le_add (residual_change (mem X) (mem Y) (h.localBound j))
    (mul_le_of_le_one_right (abs_nonneg _) h.slope)).trans_eq (by unfold x y; ring)


omit [NeZero n] in
theorem node_diff (X Y : Sample n) (l r : ℝ) (a : Node n) :
    |atNode l r Y a-atNode l r X a| ≤ ‖Y-X‖ := by
  rcases a with i|(_|_)
  · have he : |Y i-X i| ≤ ‖Y-X‖ := by
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (Y-X) i
    simp only [atNode,clamp]
    rw [max_comm l,max_comm l]
    apply (abs_max_sub_max_le_abs _ _ _).trans
    have h := abs_le.mp he
    apply abs_le.mpr
    constructor <;> simp only [min_def] <;> split_ifs <;> linarith [h.1,h.2]
  · simp [atNode]
  simp [atNode]

omit [NeZero n] in
theorem Initial.delta_change (h : Initial p X l r B D) (hlr : l ≤ r) (Y : Sample n)
    (i : Fin (k+1)) : |delta p Y l r i| ≤ D + 18*‖Y-X‖ := by
  have hb (j : Fin k) : |bridge p l r Y j-bridge p l r X j| ≤ 9*‖Y-X‖ :=
    (h.change hlr Y j).trans (mul_le_mul_of_nonneg_left (node_diff _ _ _ _ _) (by norm_num))
  let A (Z : Sample n) := Fin.snoc (α:=fun _ : Fin (k+1) => ℝ) (bridge p l r Z) 0
  let C (Z : Sample n) := Fin.cons (α:=fun _ : Fin (k+1) => ℝ) 0 (bridge p l r Z)
  have ha : |A Y i-A X i| ≤ 9*‖Y-X‖ := by
    induction i using Fin.lastCases with
    | last => simp [A]
    | cast j => simpa [A] using hb j
  have hc : |C Y i-C X i| ≤ 9*‖Y-X‖ := by
    induction i using Fin.cases with
    | zero => simp [C]
    | succ j => simpa [C] using hb j
  have hx : |A X i-C X i| ≤ D := h.increments i
  change |A Y i-C Y i| ≤ _
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp ha,abs_le.mp hc,abs_le.mp hx]

theorem Initial.displacement (h : Initial (plan n N m c) X l r B D) (hm : Monotone X)
    (hlr : l ≤ r) (hd : 0 < d) (small : 18*τ ≤ 1) (hs : s ∈ Icc (-τ) τ) :
    ‖(transport (plan n N m c) hlr hd).points X s-X‖ ≤ 2*B*τ := by
  let p := plan n N m c
  let T := transport p hlr hd
  have hz : T.points X 0 = X := T.sampleBound.zero X
  have h0 : (0:ℝ) ∈ Icc (-τ) τ := by constructor <;> linarith [hs.1,hs.2]
  have hc : Continuous (T.points X) :=
    continuous_iff_continuousAt.mpr fun u => (T.sampleBound.deriv X u).continuousAt
  obtain ⟨t,ht,top⟩ := isCompact_Icc.exists_isMaxOn ⟨s,hs⟩
    (hc.sub (continuous_const (y:=X))).norm.continuousOn
  let M := ‖T.points X t-X‖
  have hM : 0 ≤ M := norm_nonneg _
  have hbound (u : ℝ) (hu : u ∈ Icc (-τ) τ) :
      ‖T.sampleField (T.points X u)‖ ≤ B+9*M := by
    have hp : Monotone (T.points X u) := by
      rw [← T.sample_eq]
      exact (T.mono X u).monotone.comp hm
    have hb := h.nonneg
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ B+9*M)).mpr
    intro i
    rw [Real.norm_eq_abs]
    refine field_bound (N:=N) (m:=m) (c:=c) hlr hp hd (by positivity) ?_ _
    intro j
    have hq : ‖T.points X u-X‖ ≤ M := top hu
    have hv := (h.change hlr (T.points X u) j).trans (mul_le_mul_of_nonneg_left
      ((node_diff _ _ _ _ _).trans hq) (by norm_num))
    have he := (abs_sub_abs_le_abs_sub _ _).trans hv
    linarith [h.size j]
  have df (u : ℝ) (_hu : u ∈ Icc (-τ) τ) :=
    (T.sampleBound.deriv X u).hasDerivWithinAt (s:=Icc (-τ) τ)
  have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le df hbound (convex_Icc _ _) h0 ht
  change ‖T.points X t-T.points X 0‖ ≤ (B+9*M)*‖t-0‖ at hv
  rw [hz,Real.norm_eq_abs,sub_zero] at hv
  have hb := h.nonneg
  have hi : M ≤ (B+9*M)*τ :=
    hv.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by positivity))
  exact (show ‖T.points X s-X‖ ≤ M from top hs).trans
    (by linarith [mul_le_mul_of_nonneg_right small hM])


theorem Initial.controlled (h : Initial (plan n N m c) X l r B D) (hm : Monotone X)
    (hlr : l ≤ r) (hd : 0 < d) (small : 18*τ ≤ 1) :
    Controlled (plan n N m c) X hlr hd (D+36*B*τ) τ := by
  intro u hu i
  exact (h.delta_change hlr _ i).trans (by linarith [h.displacement hm hlr hd small hu])

theorem Initial.velocity_bound (h : Initial (plan n N m c) X l r B D) (hm : Monotone X)
    (hlr : l ≤ r) (hd : 0 < d) (small : 18*τ ≤ 1) (hs : s ∈ Icc (-τ) τ) (x : ℝ) :
    let p := plan n N m c
    |field p l r d ((transport p hlr hd).points X s,x)| ≤ 2*B := by
  let T := transport (plan n N m c) hlr hd
  have hp : Monotone (T.points X s) := by
    rw [← T.sample_eq]
    exact (T.mono X s).monotone.comp hm
  have hb := h.nonneg
  apply field_bound hlr hp hd (by positivity)
  intro j
  have hv := (h.change hlr (T.points X s) j).trans (mul_le_mul_of_nonneg_left
    ((node_diff _ _ _ _ _).trans (h.displacement hm hlr hd small hs)) (by norm_num))
  have he := (abs_sub_abs_le_abs_sub _ _).trans hv
  linarith [h.size j,mul_le_mul_of_nonneg_right small hb]

theorem Initial.active (h : Initial (plan n N m c) X l r B D) (hn : N ≤ n) (hm : Monotone X)
    (hlr : l ≤ r) (hd : 0 < d) (small : 18*τ ≤ 1) (hs : s ∈ Icc (-τ) τ)
    (hw : Witnesses (plan n N m c) X l r d) (budget : (D+36*B*τ)/d*τ ≤ 1/(n:ℝ)) :
    let p := plan n N m c
    enable p l r d ((transport p hlr hd).points X s) = 1 :=
  Broad.active hn hm hlr hd (h.controlled hm hlr hd small) hs hw budget

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad
