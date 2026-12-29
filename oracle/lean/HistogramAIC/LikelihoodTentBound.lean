module
public import HistogramAIC.LikelihoodCellExtension
import Mathlib.Tactic
/-! Quantitative switch, product and tent bounds for the short transport.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section

namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Rule.Change

def clip (b x : ℝ) := max 0 (min b x)

theorem clip_diff (b c x y : ℝ) : |clip b x - clip c y| ≤ max |b-c| |x-y| := by
  unfold clip
  apply (abs_max_sub_max_le_max ..).trans
  exact max_le (by simp) (abs_min_sub_min_le_max ..)

theorem clipped (x : ℝ) : smoothTransition (clip 1 x) = smoothTransition x := by
  unfold clip
  rcases le_total x 0 with h|h
  · rw [max_eq_left ((min_le_right _ _).trans h),smoothTransition.zero_of_nonpos le_rfl,
      smoothTransition.zero_of_nonpos h]
  rw [max_eq_right (le_min zero_le_one h)]
  rcases le_total x 1 with k|k
  · rw [min_eq_right k]
  rw [min_eq_left k,smoothTransition.one_of_one_le le_rfl,smoothTransition.one_of_one_le k]

theorem global_switch :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ,
      |smoothTransition x-smoothTransition y| ≤ L*|x-y| := by
  have hc : ContDiff ℝ 1 smoothTransition := contDiff_iff_contDiffAt.mpr fun _ =>
    smoothTransition.contDiffAt
  obtain ⟨L,hL⟩ := hc.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (0:ℝ) 1) isCompact_Icc
  have h (x : ℝ) : clip 1 x ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨L,L.coe_nonneg,fun x y => ?_⟩
  have hh := hL.dist_le_mul (clip 1 x) (h x) (clip 1 y) (h y)
  rw [Real.dist_eq,Real.dist_eq,clipped,clipped] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ((clip_diff 1 1 x y).trans
    (max_le (by simp) le_rfl)) L.coe_nonneg)

def slope := global_switch.choose
theorem slope_nonneg : 0 ≤ slope := global_switch.choose_spec.1

structure Gate (d x y : ℝ) : Prop where
  left : |x| ≤ 1
  right : |y| ≤ 1
  change : |x-y| ≤ d

variable {a b x y d e : ℝ}

theorem switch_le (x : ℝ) : |smoothTransition x| ≤ 1 := by
  rw [abs_of_nonneg (smoothTransition.nonneg x)]
  exact smoothTransition.le_one x

theorem Gate.switch (h : |x-y| ≤ d) :
    Gate (slope*d) (smoothTransition x) (smoothTransition y) :=
  ⟨switch_le _,switch_le _,(global_switch.choose_spec.2 x y).trans
    (mul_le_mul_of_nonneg_left h slope_nonneg)⟩

theorem Gate.mul (h : Gate d x y) (k : Gate e a b) : Gate (d+e) (x*a) (y*b) := by
  refine ⟨by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) k.left).trans h.left,
    by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) k.right).trans h.right,?_⟩
  rw [show x*a-y*b=(x-y)*a+y*(a-b) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) k.left).trans h.change)
    ((mul_le_of_le_one_left (abs_nonneg _) h.right).trans k.change)


theorem Gate.mono (h : Gate d x y) (he : d ≤ e) : Gate e x y :=
  ⟨h.left,h.right,h.change.trans he⟩

theorem Gate.prod {ι : Type} (s : Finset ι) {u v : ι → ℝ}
    (h : ∀ i ∈ s, Gate d (u i) (v i)) :
    Gate (s.card*d) (∏ i ∈ s, u i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => constructor <;> simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem clip_div (ha : 0 < a) (x : ℝ) : clip 1 (x/a) = clip a x/a := by
  unfold clip
  rw [← max_div_div_right ha.le,← min_div_div_right ha.le,div_self ha.ne',zero_div]

theorem scaled (ha : 0 < a) (hb : 0 < b) (hx : |x-y| ≤ d) (hw : |a-b| ≤ d) :
    a * |smoothTransition (x/a)-smoothTransition (y/b)| ≤ slope*(d+d) := by
  have hu : |clip 1 (y/b)| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have hc : a * |clip 1 (x/a)-clip 1 (y/b)| ≤ d+d := by
    nth_rw 1 [← abs_of_pos ha]
    rw [← abs_mul]
    have eq : a*(clip 1 (x/a)-clip 1 (y/b)) =
        (clip a x-clip b y)+(b-a)*clip 1 (y/b) := by
      rw [clip_div ha,clip_div hb]
      field_simp
      ring
    rw [eq]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_sub_comm b]
    exact add_le_add ((clip_diff a b x y).trans (max_le hw hx))
      ((mul_le_of_le_one_right (abs_nonneg _) hu).trans hw)
  rw [← clipped (x/a),← clipped (y/b)]
  apply (mul_le_mul_of_nonneg_left (global_switch.choose_spec.2 _ _) ha.le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hc slope_nonneg


def height (a b x : ℝ) := max 0 (min (x-a) (2*b-a-x))

theorem height_le (a b x : ℝ) {t : ℝ} (ht : 0 ≤ t) (hw : b-a ≤ t) :
    |height a b x| ≤ t := by
  unfold height
  rw [abs_of_nonneg (le_max_left _ _)]
  apply max_le ht
  rcases le_total x b with h|h
  · exact min_le_of_left_le (by linarith)
  exact min_le_of_right_le (by linarith)

theorem tent_change (n : ℕ) [NeZero n] {u v : ℝ}
    (ha : |a-u| ≤ d) (hb : |b-v| ≤ d) (hx : |x-y| ≤ d) :
    |tent n a b x-tent n u v y| ≤ (4+16*slope)*d := by
  let w := max (1/(n:ℝ)) (b-a)
  let z := max (1/(n:ℝ)) (v-u)
  let r := 2*(2*b-a-x)
  let s := 2*(2*v-u-y)
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hw : 0 < w := lt_of_lt_of_le (by positivity : 0 < 1/(n:ℝ)) (le_max_left ..)
  have hz : 0 < z := lt_of_lt_of_le (by positivity : 0 < 1/(n:ℝ)) (le_max_left ..)
  have hd := (abs_nonneg _).trans ha
  obtain ⟨a₁,a₂⟩ := abs_le.mp ha
  obtain ⟨b₁,b₂⟩ := abs_le.mp hb
  obtain ⟨x₁,x₂⟩ := abs_le.mp hx
  have he : |height a b x-height u v y| ≤ 4*d := by
    apply (abs_max_sub_max_le_max ..).trans
    apply max_le (by rw [sub_self,abs_zero]; positivity)
    exact (abs_min_sub_min_le_max ..).trans (max_le (abs_le.mpr (by constructor <;> linarith))
      (abs_le.mpr (by constructor <;> linarith)))
  have hr : |r-s| ≤ 8*d := abs_le.mpr (by unfold r s; constructor <;> linarith)
  have hq : |w-z| ≤ 8*d :=
    (abs_max_sub_max_le_max ..).trans (max_le (by rw [sub_self,abs_zero]; positivity)
      (abs_le.mpr (by constructor <;> linarith)))
  let A := smoothTransition (r/w)
  let B := smoothTransition (s/z)
  change |height a b x*A-height u v y*B| ≤ _
  rw [show height a b x*A-height u v y*B =
    height a b x*(A-B)+(height a b x-height u v y)*B by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  refine (add_le_add ((mul_le_mul_of_nonneg_right
    (height_le a b x hw.le (le_max_right ..)) (abs_nonneg _)).trans (scaled hw hz hr hq))
    ((mul_le_of_le_one_right (abs_nonneg _) (show |B| ≤ 1 from switch_le _)).trans he)).trans_eq ?_
  ring


open Rate

variable {n : ℕ} {X Y : Sample n} {g : Rule} {L R : ℝ} {z : Index n}

structure Close (X Y : Sample n) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  first : ∀ j, X j ∈ Icc (0:ℝ) 2
  second : ∀ j, Y j ∈ Icc (0:ℝ) 2
  move : ∀ j, |X j-Y j| ≤ d

theorem Close.cdf_diff (h : Close X Y d) (j : Fin n) :
    |cdf (X j)-cdf (Y j)| ≤ 3*d := by
  rw [show cdf (X j)-cdf (Y j) = (X j-Y j)*((1+X j+Y j)/2) by unfold cdf; ring,abs_mul]
  have hu : |(1+X j+Y j)/2| ≤ 3 := abs_le.mpr
    ⟨by linarith [(h.first j).1,(h.second j).1],by linarith [(h.first j).2,(h.second j).2]⟩
  exact (mul_le_mul (h.move j) hu (abs_nonneg _) h.nonneg).trans_eq (mul_comm _ _)

theorem Close.mass_diff (h : Close X Y d) (z : Index n) :
    |mass n (X z.1) (X z.2)-mass n (Y z.1) (Y z.2)| ≤ 6*(n*d) := by
  unfold mass
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have h1 := abs_le.mp (h.cdf_diff z.1)
  have h2 := abs_le.mp (h.cdf_diff z.2)
  rw [show 6*((n:ℝ)*d) = n*(6*d) by ring]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem Close.log_diff (h : Close X Y d) (z : Index n) :
    |logMass z X-logMass z Y| ≤ 12*(n*d) := by
  let u (Z : Sample n) := max (1/2) (mass n (Z z.1) (Z z.2))
  have hu (Z : Sample n) : 1/2 ≤ u Z := le_max_left _ _
  have ht : |u X-u Y| ≤ 6*(n*d) := by
    have := h.nonneg
    exact (abs_max_sub_max_le_max ..).trans
      (max_le (by rw [sub_self,abs_zero]; positivity) (h.mass_diff z))
  have hk := log_lip (hu Y) (hu X)
  rw [abs_sub_comm] at hk
  change |log (u X)-log (u Y)| ≤ _
  exact abs_le.mpr ⟨by linarith,by linarith [log_lip (hu X) (hu Y)]⟩

theorem rank_bounds (he : g.eligible X L R z) :
    1 ≤ rankAt X z ∧ rankAt X z ≤ g.cap := by
  have hb : Bin X (X z.1) (X z.2) := ⟨he.2.2.2.1,z.2,he.2.2.1,le_rfl⟩
  unfold rankAt
  exact ⟨by exact_mod_cast hb.count,(Nat.cast_le.mpr he.2.2.2.2).trans g.bounds⟩

theorem Close.value_diff (h : Close X Y d) (he : g.eligible X L R z) :
    |value X z X-value X z Y| ≤ (12*g.cap+6)*(n*d) := by
  obtain ⟨hl,hr⟩ := rank_bounds he
  rw [show value X z X-value X z Y = rankAt X z*(logMass z Y-logMass z X) +
    (mass n (X z.1) (X z.2)-mass n (Y z.1) (Y z.2)) by unfold value; ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (zero_le_one.trans hl),abs_sub_comm (logMass z Y)]
  exact (add_le_add (mul_le_mul hr (h.log_diff z) (abs_nonneg _) (zero_le_one.trans g.large))
    (h.mass_diff z)).trans_eq (by ring)


def logBound (g : Rule) (n : ℕ) := log (3*(n:ℝ)) + g.cap

theorem log_bound (he : g.eligible X L R z) (hy : ∀ j, Y j ∈ Icc (0:ℝ) 2) :
    |logMass z Y-log (rankAt X z)| ≤ logBound g n := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast z.1.pos
  let u := max (1/2) (mass n (Y z.1) (Y z.2))
  have hl : 1/2 ≤ u := le_max_left _ _
  have hm : u ≤ 3*n := by
    apply max_le (by linarith)
    unfold mass
    rw [mul_comm (3:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold cdf
    nlinarith [(hy z.1).1,(hy z.2).1,(hy z.2).2]
  have hu : |log u| ≤ log (3*n) := by
    have hp : 0 < u := by linarith
    apply abs_le.mpr
    refine ⟨?_,log_le_log hp hm⟩
    have hi : u⁻¹ ≤ 3*n := (inv_le_iff_one_le_mul₀ hp).mpr (by nlinarith)
    have hh := log_le_log (inv_pos.mpr hp) hi
    rw [log_inv] at hh
    linarith
  obtain ⟨h1,h2⟩ := rank_bounds he
  apply (abs_sub _ _).trans
  apply add_le_add hu
  rw [abs_of_nonneg (log_nonneg h1)]
  linarith [log_le_sub_one_of_pos (show 0 < rankAt X z by linarith)]

theorem tent_bound (he : g.eligible X L R z) (x : ℝ) :
    |tent n (X z.1) (X z.2) x| ≤ R-L := by
  obtain ⟨h1,h2,h3,_⟩ := he
  unfold tent
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (switch_le _)).trans
    (height_le _ _ _ (by linarith) (by linarith))

def body (X : Sample n) (z : Index n) (Y : Sample n) (x : ℝ) :=
  (logMass z Y-log (rankAt X z)) * tent n (Y z.1) (Y z.2) x

theorem body_bound (he : g.eligible X L R z) (h : Close X Y d) (x : ℝ) :
    |body X z X x| ≤ logBound g n * (R-L) := by
  rw [body,abs_mul]
  have hl := log_bound he h.first
  exact mul_le_mul hl (tent_bound he x) (abs_nonneg _) ((abs_nonneg _).trans hl)

theorem Close.body_diff (h : Close X Y d) (he : g.eligible X L R z) (hx : |x-y| ≤ d) :
    |body X z X x-body X z Y y| ≤ (12*(n*(R-L))+logBound g n*(4+16*slope))*d := by
  let t := tent n (X z.1) (X z.2) x
  let u := tent n (Y z.1) (Y z.2) y
  have hn : NeZero n := ⟨z.1.pos.ne'⟩
  have hb := log_bound he h.second
  rw [show body X z X x-body X z Y y = (logMass z X-logMass z Y)*t +
    (logMass z Y-log (rankAt X z))*(t-u) by unfold body t u; ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul (h.log_diff z) (tent_bound he x) (abs_nonneg _)
    ((abs_nonneg _).trans (h.log_diff z))) (mul_le_mul hb
    (tent_change n (h.move z.1) (h.move z.2) hx) (abs_nonneg _) ((abs_nonneg _).trans hb))).trans_eq ?_
  ring


def pulseCost (g : Rule) (n : ℕ) (w k : ℝ) :=
  k * logBound g n * w + (12*w+logBound g n*(4+16*slope))

theorem Close.gated (h : Close X Y d) (he : g.eligible X L R z) (hx : |x-y| ≤ d)
    {k : ℝ} (hg : Gate (k*(n*d)) a b) :
    |a*body X z X x-b*body X z Y y| ≤ pulseCost g n (n*(R-L)) k * d := by
  rw [show a*body X z X x-b*body X z Y y =
    (a-b)*body X z X x+b*(body X z X x-body X z Y y) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul hg.change (body_bound he h x) (abs_nonneg _)
    ((abs_nonneg _).trans hg.change)) ((mul_le_of_le_one_left (abs_nonneg _) hg.right).trans
      (h.body_diff he hx))).trans_eq ?_
  unfold pulseCost
  ring

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Rule.Change
