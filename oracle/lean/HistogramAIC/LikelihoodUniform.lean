module
public import HistogramAIC.LikelihoodReward
import Mathlib.Tactic

/-! A polynomial grid of likelihood ratios for all intervals.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate

variable {n : ℕ} {l r v : ℝ}

def tilt (v k y : ℝ) := k*log v + (1-v)*y

def hit (n : ℕ) (l r v s : ℝ) := {X : Sample n |
  s ≤ tilt v (binCount X l r) (n*linearLaw.real (Ioc l r))}

theorem hit_prob (n : ℕ) (l r s : ℝ) (hv : 0 < v) :
    (iid n).real (hit n l r v s) ≤ exp (-s) := by
  let p := linearLaw.real (Ioc l r)
  let f := fun x : ℝ => (Ioc l r).indicator (fun _ => v-1) x + 1
  have hi : Integrable f linearLaw :=
    ((integrable_const _).indicator measurableSet_Ioc).add (integrable_const _)
  have he : (∫ x, f x ∂linearLaw) = p*(v-1)+1 := by
    unfold f
    rw [integral_add ((integrable_const _).indicator measurableSet_Ioc) (integrable_const _),
      integral_indicator_const _ measurableSet_Ioc,integral_const]
    simp [p]
  let Y := fun X : Sample n => ∏ i, f (X i)
  have hy : Integrable Y (iid n) :=
    Integrable.fintype_prod (f:=fun _ : Fin n => f) (fun _ => hi)
  have eq (X : Sample n) : Y X = exp ((binCount X l r:ℝ)*log v) := by
    unfold Y binCount
    push_cast
    rw [Finset.sum_mul,exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : X i ∈ Ioc l r <;> simp [f,h,exp_log hv]
  have hb : (∫ X, Y X ∂iid n) ≤ exp ((n:ℝ)*(p*(v-1))) := by
    unfold Y iid
    rw [integral_fintype_prod_eq_prod (fun _ : Fin n => f)]
    simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin,exp_natCast_mul]
    have hp : 0 ≤ p*(v-1)+1 := by
      rw [← he]
      apply integral_nonneg
      intro x
      by_cases h : x ∈ Ioc l r <;> simp [f,h,hv.le]
    exact pow_le_pow_left₀ hp (add_one_le_exp _) _
  let u := s + n*(p*(v-1))
  have sub : hit n l r v s ⊆ {X | exp u ≤ Y X} := by
    intro X h
    change s ≤ (binCount X l r:ℝ)*log v + (1-v)*(n*p) at h
    rw [mem_ofPred_eq,eq,exp_le_exp]
    unfold u
    linarith
  refine (measureReal_mono sub).trans ?_
  apply le_of_mul_le_mul_left _ (exp_pos u)
  rw [← exp_add,show u + -s = n*(p*(v-1)) by unfold u; ring]
  exact (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun X => by change 0 ≤ Y X; rw [eq]; positivity)) hy _).trans hb

private def rate (n : ℕ) (i : Fin (2*n*n+1)) : ℝ := ((i.val:ℝ)+1)/n

private theorem pick_rate {k y : ℝ} (hn : 0 < n) (hk : 0 ≤ k) (hkn : k ≤ n)
    (hy : 1/2 ≤ y) (hyn : y ≤ n) :
    ∃ i : Fin (2*n*n+1), rate n i ≤ 3*n ∧ dev k y ≤ tilt (rate n i) k y + 1 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hy0 : 0 < y := by linarith
  let a := k/y*n
  have ha : 0 ≤ a := by unfold a; positivity
  have hu : a ≤ 2*n*(n:ℝ) := by
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
    rw [div_le_iff₀ hy0]
    nlinarith
  have hf := Nat.floor_le ha
  have hi : ⌊a⌋₊ ≤ 2*n*n := by exact_mod_cast hf.trans hu
  let i : Fin (2*n*n+1) := ⟨⌊a⌋₊,Nat.lt_succ_of_le hi⟩
  have hn0 : 0 < (n:ℝ) := by positivity
  have he : rate n i * n = (⌊a⌋₊:ℝ)+1 := div_mul_cancel₀ _ hn0.ne'
  have hl : k/y ≤ rate n i := by
    apply le_of_mul_le_mul_right _ hn0
    rw [he]
    exact (Nat.lt_floor_add_one a).le
  have hr : rate n i ≤ k/y+1/n := by
    apply le_of_mul_le_mul_right _ hn0
    rw [he,add_mul,one_div_mul_cancel hn0.ne']
    exact add_le_add hf le_rfl
  refine ⟨i,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hn0
    rw [he]
    nlinarith
  have hb : rate n i*y ≤ k+1 := by
    have hh := mul_le_mul_of_nonneg_right hr hy0.le
    rw [add_mul,div_mul_cancel₀ _ hy0.ne',show 1/(n:ℝ)*y = y/n by ring] at hh
    linarith [(div_le_one hn0).mpr hyn]
  rcases hk.eq_or_lt with h|h
  · unfold dev tilt
    rw [← h] at hb ⊢
    nlinarith
  unfold dev tilt
  linarith [mul_le_mul_of_nonneg_left (log_le_log (div_pos h hy0) hl) hk]

private abbrev Nodes (n : ℕ) := Fin (12*n*n+1)
private def node (n : ℕ) (i : Nodes n) : ℝ := (i.val:ℝ)/(12*n*n)

private theorem nearby {x : ℝ} (hn : 0 < n) (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ i j : Nodes n, 0 ≤ node n i ∧ node n i ≤ x ∧ x ≤ node n j ∧ node n j ≤ 1 ∧
      node n j - node n i ≤ 1/(12*n*n) := by
  let d := 12*(n:ℝ)*n
  have hd : 0 < d := by unfold d; positivity
  have hu : x*d ≤ d := mul_le_of_le_one_left hd.le hx.2
  have ha := Nat.floor_le (mul_nonneg hx.1 hd.le)
  have hi : ⌊x*d⌋₊ ≤ 12*n*n := by unfold d at *; exact_mod_cast ha.trans hu
  have hj : ⌈x*d⌉₊ ≤ 12*n*n := Nat.ceil_le.mpr (by push_cast; exact hu)
  refine ⟨⟨_,Nat.lt_succ_of_le hi⟩,⟨_,Nat.lt_succ_of_le hj⟩,by unfold node; positivity,
    (div_le_iff₀ hd).mpr ha,(le_div_iff₀ hd).mpr (Nat.le_ceil _),
    (div_le_one hd).mpr (by exact_mod_cast (show (⌈x*d⌉₊:ℝ) ≤ d by simpa only [Nat.cast_mul,Nat.cast_ofNat] using (Nat.cast_le (α:=ℝ)).mpr hj)),?_⟩
  change (⌈x*d⌉₊:ℝ)/d - (⌊x*d⌋₊:ℝ)/d ≤ 1/d
  rw [← sub_div,div_le_div_iff_of_pos_right hd,sub_le_iff_le_add]
  have h : ⌈x*d⌉₊ ≤ 1+⌊x*d⌋₊ := Nat.ceil_le.mpr (by push_cast; linarith [Nat.lt_floor_add_one (x*d)])
  exact_mod_cast h

private theorem nested (X : Sample n) {a b : ℝ} (ha : a ≤ l) (h : l ≤ r) (hb : r ≤ b) :
    (binCount X l r:ℝ) ≤ binCount X a b := by
  rw [count_add X ha (h.trans hb),count_add X h hb]
  exact_mod_cast (show binCount X l r ≤ binCount X a l + (binCount X l r + binCount X r b) by omega)

private theorem close_mass {a b : ℝ} (hn : 0 < n) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hl : 0 ≤ l) (h : l ≤ r) (hr : r ≤ 1)
    (h1 : |a-l| ≤ 1/(12*n*n:ℝ)) (h2 : |b-r| ≤ 1/(12*n*n:ℝ)) :
    |(n:ℝ)*linearLaw.real (Ioc a b) - mass n l r| ≤ 1/(3*n) := by
  let d := 1/(12*n*n:ℝ)
  have lip {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (he : |x-y| ≤ d) :
      |cdf x-cdf y| ≤ 2*d := by
    have hp : 0 ≤ d := by unfold d; positivity
    have hh := mul_le_mul he (show |1+x+y| ≤ 4 by
      rw [abs_of_nonneg (by linarith [hx.1,hy.1])]; linarith [hx.2,hy.2]) (abs_nonneg _) hp
    rw [← abs_mul] at hh
    unfold cdf
    rw [abs_le] at *
    constructor <;> linarith
  have h3 := lip ⟨ha,hab.trans hb⟩ ⟨hl,h.trans hr⟩ h1
  have h4 := lip ⟨ha.trans hab,hb⟩ ⟨hl.trans h,hr⟩ h2
  have eq : linearLaw.real (Ioc a b) = cdf b-cdf a := by
    rw [affine_mass ha hab hb]
    unfold density cdf
    ring
  rw [eq,mass,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  have hz : (n:ℝ)*(4*d) = 1/(3*n) := by unfold d; field_simp; ring
  rw [← hz]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith

private abbrev Index (n : ℕ) := Nodes n × Nodes n × Fin (2*n*n+1)

private def test (n : ℕ) (s : ℝ) (i : Index n) :=
  hit n (node n i.1) (node n i.2.1) (rate n i.2.2) s

private theorem cover (X : Sample n) (hn : 0 < n) (hl : 0 ≤ l) (hr : r ≤ 1)
    (hw : 1/(n:ℝ) ≤ r-l) {s : ℝ} (hs : s+2 ≤ excess X l r) :
    X ∈ ⋃ i, test n s i := by
  have hn0 : 0 < (n:ℝ) := by positivity
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h : l ≤ r := by linarith [show 0 < 1/(n:ℝ) by positivity]
  have hk : binCount X l r ≤ n := by
    unfold binCount
    rw [Finset.sum_boole,Nat.cast_id]
    simpa using Finset.card_filter_le Finset.univ (fun i => X i ∈ Ioc l r)
  have hy : 1/2 ≤ mass n l r := by
    unfold mass cdf
    nlinarith [(div_le_iff₀ hn0).mp hw,mul_nonneg hn0.le (show 0 ≤ r^2-l^2 by nlinarith)]
  have hy' : mass n l r ≤ n := by
    apply mul_le_of_le_one_right hn0.le
    unfold cdf
    nlinarith
  obtain ⟨i,hi,hv⟩ := pick_rate hn (Nat.cast_nonneg _) (Nat.cast_le.mpr hk) hy hy'
  let v := rate n i
  have hv0 : 0 < v := by unfold v rate; positivity
  obtain ⟨a,b,ha,hal,hlb,hb,h1⟩ := nearby hn (show l ∈ Icc (0:ℝ) 1 from ⟨hl,h.trans hr⟩)
  obtain ⟨c,d,hc,hcr,hrd,hd,h2⟩ := nearby hn (show r ∈ Icc (0:ℝ) 1 from ⟨hl.trans h,hr⟩)
  have hs' : s+1 ≤ tilt v (binCount X l r) (mass n l r) := by
    unfold excess at hs
    linarith only [hs,hv]
  have transfer (u w : Nodes n) (hu : 0 ≤ node n u) (huw : node n u ≤ node n w)
      (hw' : node n w ≤ 1) (he : |node n u-l| ≤ 1/(12*n*n:ℝ))
      (hf : |node n w-r| ≤ 1/(12*n*n:ℝ))
      (ht : (binCount X l r:ℝ)*log v ≤ binCount X (node n u) (node n w)*log v) :
      X ∈ ⋃ i, test n s i := by
    refine mem_iUnion.mpr ⟨(u,w,i),?_⟩
    change s ≤ tilt v (binCount X (node n u) (node n w))
      (n*linearLaw.real (Ioc (node n u) (node n w)))
    have ht' : |1-v| ≤ 3*n := by
      change v ≤ _ at hi
      rw [abs_le]
      constructor <;> linarith
    have hm := mul_le_mul ht' (close_mass hn hu huw hw' hl h hr he hf)
      (abs_nonneg _) (by positivity)
    rw [← abs_mul,mul_one_div_cancel (by positivity : (3:ℝ)*n ≠ 0),abs_le] at hm
    unfold tilt at hs' ⊢
    linarith [hm.1]
  rcases le_total 1 v with hp|hp
  · exact transfer a d ha (hal.trans (h.trans hrd)) hd
      (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
      (mul_le_mul_of_nonneg_right (nested X hal h hrd) (log_nonneg hp))
  have hbc : node n b ≤ node n c := by
    have hg : 1/(12*n*n:ℝ) ≤ 1/(2*n:ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    rw [show (1:ℝ)/(2*n) = (1/n)/2 by ring] at hg
    linarith
  exact transfer b c (hl.trans hlb) hbc (hcr.trans hr)
    (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)
    (mul_le_mul_of_nonpos_right (nested X hlb hbc hcr) (log_nonpos hv0.le hp))

/-- The exceptional set is independent of the count cap and of all fitted endpoints. -/
theorem uniform_scan (n : ℕ) (hn : 0 < n) (s : ℝ) :
    ∃ E : Set (Sample n), MeasurableSet E ∧
      (iid n).real E ≤ (12*(n:ℝ)*n+1)^2*(2*n*n+1)*exp (-s) ∧
      ∀ X ∉ E, ∀ K, Scan X K (s+2) := by
  let A := ⋃ i, test n s i
  refine ⟨toMeasurable (iid n) A,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [Measure.real_def,measure_toMeasurable]
    refine (measureReal_iUnion_fintype_le (μ:=iid n) (test n s)).trans ?_
    calc
      _ ≤ ∑ _i : Index n, exp (-s) := by
        exact Finset.sum_le_sum (fun i _ => hit_prob n _ _ s
          (by unfold rate; positivity : 0 < rate n i.2.2))
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Index,Nodes,
          Fintype.card_prod,Fintype.card_fin]
        push_cast
        ring
  intro X hx K l r hl hr hw _
  exact le_of_not_gt (fun h => hx (subset_toMeasurable (iid n) A (cover X hn hl hr hw h.le)))

def scanLevel (n : ℕ) := log (507*(n:ℝ)^10) + 2

theorem scanLevel_pos (hn : 0 < n) : 0 < scanLevel n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu : 1 ≤ 507*(n:ℝ)^10 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h)
  exact add_pos_of_nonneg_of_pos (log_nonneg hu) (by norm_num)

/-- Simultaneous inputs to the two price tests, with no assumption on the fitted cuts. -/
theorem reward_event (n : ℕ) (hn : 0 < n) :
    ∃ E : Set (Sample n), MeasurableSet E ∧ (iid n).real E ≤ 1/(n:ℝ)^4 ∧
      ∀ X ∉ E, Regular X ∧ ∀ K, Scan X K (scanLevel n) ∧
        (∀ {u v}, Bin X u v → cap X K u v → |gain X u v| ≤ rewardBound n K (scanLevel n)) ∧
        (∀ {u v}, 0 ≤ u → v ≤ 1 → Bin X u v → cap X K u v →
          ∀ t ∈ Ioc u v, |opened X u t - n*trend u t| ≤ err K (scanLevel n)) := by
  obtain ⟨A,_,ha,hA⟩ := uniform_scan n hn (log (507*(n:ℝ)^10))
  let B := {X : Sample n | ¬Regular X}
  have hz : iid n B = 0 := regular_ae n
  refine ⟨toMeasurable (iid n) (A ∪ B),measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [Measure.real_def,measure_toMeasurable]
    have hle := measure_union_le (μ:=iid n) A B
    rw [hz,add_zero] at hle
    refine (ENNReal.toReal_mono (measure_ne_top _ _) hle).trans (ha.trans ?_)
    rw [exp_neg,exp_log (by positivity)]
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h1 : 12*(n:ℝ)*n+1 ≤ 13*(n:ℝ)^2 := by nlinarith
    have h2 : 2*(n:ℝ)*n+1 ≤ 3*(n:ℝ)^2 := by nlinarith
    calc
      _ ≤ (13*(n:ℝ)^2)^2*(3*(n:ℝ)^2)*(507*(n:ℝ)^10)⁻¹ := by gcongr
      _ = _ := by field_simp; ring
  intro X hx
  have out := mt (subset_toMeasurable (iid n) (A ∪ B) (a:=X)) hx
  have reg : Regular X := by by_contra h; exact out (.inr h)
  refine ⟨reg,fun K => ?_⟩
  have hs : Scan X K (scanLevel n) := hA X (fun e => out (.inl e)) K
  exact ⟨hs,fun e c => hs.reward reg (scanLevel_pos hn).le e c,
    fun hu hv e c => hs.prefix reg (scanLevel_pos hn).le hu hv e c⟩

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate
