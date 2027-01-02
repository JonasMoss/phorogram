module
public import HistogramAIC.LikelihoodBroadScan
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! A positive fraction of large spacings in simultaneous rank windows.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad

open MeasureTheory ProbabilityTheory Rate

variable {n q : ℕ}

def fraction := exp (-6) / 4

theorem fraction_pos : 0 < fraction := by unfold fraction; positivity

def hits (s : Finset (Fin n)) (g : Sample n) := (s.filter fun i => 6 < g i).card

theorem hits_meas (s : Finset (Fin n)) : Measurable (hits s) := by
  have he : hits s = fun g => ∑ i ∈ s, if 6 < g i then (1:ℕ) else 0 := by
    funext g
    simp [hits,Finset.sum_boole]
  rw [he]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
      measurable_const measurable_const

theorem gaps_few (s : Finset (Fin n)) :
    (gaps n).real {g | (hits s g:ℝ) < fraction*s.card} ≤ exp (-fraction*s.card) := by
  have := isProbabilityMeasure_expMeasure zero_lt_one
  let μ := expMeasure 1
  have he : μ.real (Iic 6) = 1-exp (-6) := by
    unfold μ
    rw [← pdf_integral _ measurableSet_Iic,← cdf_expMeasure_eq_integral zero_lt_one,
      cdf_expMeasure_eq zero_lt_one,ite_eq_left (by norm_num),one_mul]
  let f (i : Fin n) (x : ℝ) := if i ∈ s then
    (Iic (6:ℝ)).indicator (fun _ => 1-exp (-1)) x + exp (-1) else 1
  have hi (i : Fin n) : Integrable (f i) μ := by
    by_cases h : i ∈ s
    · simp only [f,ite_eq_left h]
      exact ((integrable_const _).indicator measurableSet_Iic).add (integrable_const _)
    simp only [f,ite_eq_right h]
    exact integrable_const _
  have hpos (i : Fin n) (x : ℝ) : 0 ≤ f i x := by
    by_cases h : i ∈ s <;> by_cases hx : x ≤ 6 <;> simp [f,h,hx,(exp_pos _).le]
  have hb (i : Fin n) : (∫ x, f i x ∂μ) ≤ exp (if i ∈ s then -2*fraction else 0) := by
    by_cases h : i ∈ s
    · simp only [f,ite_eq_left h]
      rw [integral_add ((integrable_const _).indicator measurableSet_Iic) (integrable_const _),
        integral_indicator_const _ measurableSet_Iic,integral_const]
      simp only [smul_eq_mul,he,probReal_univ,one_mul]
      have h1 : exp (-1) ≤ 1/2 := by
        rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
        linarith [add_one_le_exp 1]
      apply le_trans _ (add_one_le_exp _)
      unfold fraction
      nlinarith [exp_pos (-6)]
    simp [f,h]
  let F (g : Sample n) := ∏ i, f i (g i)
  have hi' : Integrable F (gaps n) := Integrable.fintype_prod (f:=f) hi
  have heq (g : Sample n) : F g = exp (-(hits s g:ℝ)) := by
    have hh : -(hits s g:ℝ) = ∑ i, if i ∈ s ∧ 6 < g i then (-1:ℝ) else 0 := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      simp [hits]
      congr 1
      ext; simp
    rw [hh,exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i ∈ s <;> by_cases hx : 6 < g i <;> simp [f,h,hx,← not_lt]
  have hint : (∫ g, F g ∂gaps n) ≤ exp (-2*fraction*s.card) := by
    unfold F gaps
    rw [integral_fintype_prod_eq_prod f]
    apply (Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => integral_nonneg (hpos i)) (fun i _ => hb i)).trans
    rw [← exp_sum,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
      Finset.filter_mem_eq_inter,Finset.univ_inter]
    exact le_of_eq (by rw [mul_comm (s.card:ℝ)])
  let u := exp (-fraction*s.card)
  have hs : {g | (hits s g:ℝ) < fraction*s.card} ⊆ {g | u ≤ F g} := by
    intro g hg
    change (hits s g:ℝ) < _ at hg
    change u ≤ F g
    unfold u
    rw [heq,exp_le_exp]
    linarith
  apply (measureReal_mono hs).trans
  apply le_of_mul_le_mul_left _ (show 0 < u from exp_pos _)
  refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun g => ?_)) hi' u).trans ?_
  · rw [heq]; positivity
  unfold u
  rw [← exp_add]
  exact hint.trans_eq (by congr 1; ring)


def Abundant (X : Sample n) (q : ℕ) :=
  ∀ a b : Fin n, a.val+q ≤ b.val →
    fraction*q ≤ (hits (Finset.Ioc a b) (spacing (sortedMass X)):ℝ)

def failure (n q : ℕ) := (n:ℝ)^2 * (exp 1 * √(n:ℝ) * exp (-fraction*q))

theorem abundant_bound (n : ℕ) [NeZero n] (q : ℕ) :
    (iid n).real {X | ¬ Abundant X q} ≤ failure n q := by
  let A (p : Fin n × Fin n) : Set (Sample n) := {X |
    p.1.val+q ≤ p.2.val ∧ (hits (Finset.Ioc p.1 p.2) (spacing (sortedMass X)):ℝ) < fraction*q}
  have sub : {X : Sample n | ¬ Abundant X q} ⊆ ⋃ p, A p := by
    intro X h
    simp only [mem_ofPred,Abundant] at h
    push Not at h
    obtain ⟨a,b,hab,h⟩ := h
    exact mem_iUnion.mpr ⟨(a,b),hab,h⟩
  refine (measureReal_mono sub).trans ((measureReal_iUnion_fintype_le A).trans ?_)
  have bound (p : Fin n × Fin n) :
      (iid n).real (A p) ≤ exp 1 * √(n:ℝ) * exp (-fraction*q) := by
    by_cases h : p.1.val+q ≤ p.2.val
    · let S := Finset.Ioc p.1 p.2
      have hc : (q:ℝ) ≤ S.card := by unfold S; rw [Fin.card_Ioc]; exact_mod_cast (by omega : q ≤ _)
      have hs : A p ⊆ {X | (hits S (spacing (sortedMass X)):ℝ) < fraction*S.card} :=
        fun _ hx => hx.2.trans_le (mul_le_mul_of_nonneg_left hc fraction_pos.le)
      have hb : MeasurableSet {g | (hits S g:ℝ) < fraction*S.card} :=
        measurableSet_lt ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (hits_meas S)) measurable_const
      refine (measureReal_mono hs).trans ((Rate.iid_transfer hb).trans
        (mul_le_mul Rate.cost_bound ((gaps_few S).trans ?_) measureReal_nonneg (by positivity)))
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left hc (neg_nonpos.mpr fraction_pos.le))
    have he : A p = ∅ := by ext; simp [A,h]
    rw [he,measureReal_empty]
    positivity
  simpa [failure,sq] using Finset.sum_le_sum (s:=Finset.univ) (fun p _ => bound p)

theorem abundant_event (n : ℕ) [NeZero n] (q : ℕ) :
    ∃ E : Set (Sample n), MeasurableSet E ∧ (iid n).real E ≤ failure n q ∧
      ∀ X ∉ E, Abundant X q := by
  let bad := {X : Sample n | ¬ Abundant X q}
  refine ⟨toMeasurable (iid n) bad,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [Measure.real_def,measure_toMeasurable]
    exact abundant_bound n q
  exact fun _ h => by_contra fun ha => h (subset_toMeasurable _ _ ha)


open PoissonGrid
variable {X Y : Sample n} {j m c t : ℕ} {i : Fin (j+1)}

theorem rank_pos (reg : Regular X) (ho : Ordered Y (start i)) (he : Match i Y X)
    (ht : 1 ≤ t) (hu : t ≤ binCount Y (start i) (stop i)) :
    let x := pos Y (start i) (stop i) (binCount Y (start i) (stop i)) t
    obs X x ∧ rank X x = rank X (start i)+t := by
  have hn := count_le Y (start i) (stop i)
  let a : Fin n := ⟨t-1,by omega⟩
  have ha : a.val+1 = t := by dsimp [a]; omega
  have hle := (ho.rank a (stop i)).mp (by omega)
  have hc := he.count (le_refl _) hle
  obtain ⟨σ,hσ⟩ := he
  have ha' := hσ a (.inl ⟨ho.left a,hle⟩)
  have hr : binCount Y (start i) (Y a) = t := by
    have hl := (ho.rank a (Y a)).mpr le_rfl
    have hb := count_le Y (start i) (Y a)
    by_contra hne
    let b : Fin n := ⟨t,by omega⟩
    have hba : Y b ≤ Y a := (ho.rank b (Y a)).mp (by change t < _; omega)
    have hb' := hσ b (.inl ⟨ho.left b,hba.trans hle⟩)
    have hab : a < b := show a.val < t by omega
    exact hab.ne (σ.injective (reg.inj (ha'.symm.trans (((ho.mono hab.le).antisymm hba).trans hb'))))
  have hv : pos Y (start i) (stop i) (binCount Y (start i) (stop i)) t = Y a := by
    rw [← ha]
    exact ho.vertex_eq a (by omega)
  dsimp only
  rw [hv]
  refine ⟨⟨σ a,ha'.symm⟩,?_⟩
  unfold rank
  rw [count_add X ((equal_blocks j).1.lo i) (ho.left a).le,← hc,hr]

theorem big_edge [NeZero n] (reg : Regular X) (ho : Ordered Y (start i)) (he : Match i Y X)
    (ht : 1 ≤ t) (hu : t < binCount Y (start i) (stop i))
    (u : Fin n) (hoff : u.val = rank X (start i)+t)
    (hit : 6 < spacing (sortedMass X) u) :
    4/(n:ℝ) ≤ width (start i) (stop i) Y (edge n (binCount Y (start i) (stop i)) t) := by
  let N := binCount Y (start i) (stop i)
  let z := pos Y (start i) (stop i) N
  obtain ⟨hx,hr⟩ := rank_pos reg ho he ht hu.le
  obtain ⟨hy,hs⟩ := rank_pos reg ho he (show 1 ≤ t+1 by omega) hu
  have a := reg.sum_rank hx
  have b := reg.sum_rank hy
  rw [hr,← hoff] at a
  rw [hs,← Nat.add_assoc,← hoff,Finset.sum_range_succ,a,Rate.get,dite_eq_left u.isLt] at b
  have hm : 6 < (OracleCount.cdf (z (t+1))-OracleCount.cdf (z t))*n := by
    change OracleCount.cdf (z t)*n+spacing (sortedMass X) u = OracleCount.cdf (z (t+1))*n at b
    linarith
  have hlo : z t ≤ z (t+1) := pos_mono ((equal_blocks j).2 i).le ho.mono N (Nat.le_succ t)
  have hhi : z (t+1) ≤ 1 :=
    (node_mem ((equal_blocks j).2 i).le Y _).2.trans ((equal_blocks j).1.hi i)
  have hb : OracleCount.cdf (z (t+1))-OracleCount.cdf (z t) ≤ 3*(z (t+1)-z t)/2 := by
    unfold OracleCount.cdf
    nlinarith
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  change 4/(n:ℝ) ≤ z (t+1)-z t
  rw [div_le_iff₀ hn]
  linarith [mul_le_mul_of_nonneg_right hb hn.le]


theorem Abundant.witnesses [NeZero n] {d : ℝ}
    (many : Abundant X (m-2)) (reg : Regular X) (ho : Ordered Y (start i)) (he : Match i Y X)
    (hm : 2 ≤ m) (hs : m ≤ binCount Y (start i) (stop i)+1)
    (hc : binCount Y (start i) (stop i) ≤ c) (hd : 3*d ≤ fraction*((m-2:ℕ):ℝ)) :
    Witnesses (plan n (binCount Y (start i) (stop i)) m c) Y (start i) (stop i) d := by
  let N := binCount Y (start i) (stop i)
  let R := rank X (start i)
  have hn : N ≤ n := count_le _ _ _
  have hR : R+N ≤ n := by
    have h := rank_le X (stop i)
    unfold rank at h
    rw [count_add X ((equal_blocks j).1.lo i) ((equal_blocks j).2 i).le,
      ← he.count le_rfl le_rfl] at h
    exact h
  have hm' : 0 < m := by omega
  intro a
  have hsize : (a.val+1)*m ≤ N+1 := by
    rw [← Nat.le_div_iff_mul_le hm']
    have ha : a.val < splits N m c+1 := a.isLt
    have hq : 1 ≤ (N+1)/m := (Nat.le_div_iff_mul_le hm').mpr (by simpa)
    have hsp : splits N m c = (N+1)/m-1 := ite_eq_left hc
    omega
  rw [Nat.add_mul,one_mul] at hsize
  let L : Fin n := ⟨R+a.val*m,by omega⟩
  let H : Fin n := ⟨R+a.val*m+(m-2),by omega⟩
  have ha := many L H le_rfl
  refine (hd.trans ha).trans (Nat.cast_le.mpr ?_)
  let S := (Finset.Ioc L H).filter fun u => 6 < spacing (sortedMass X) u
  have bounds (u : Fin n) (hu : u ∈ S) :
      a.val*m < u.val-R ∧ u.val-R < N ∧ u.val = R+(u.val-R) ∧ u.val-R < (a.val+1)*m := by
    have hb := Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1
    change R+a.val*m < u.val ∧ u.val ≤ R+a.val*m+(m-2) at hb
    rw [Nat.add_mul,one_mul]
    omega
  apply Finset.card_le_card_of_injOn (fun u : Fin n => edge n N (u.val-R))
  · intro u hu
    obtain ⟨h₁,h₂,h₃,h₄⟩ := bounds u hu
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image_of_mem _ ?_,big_edge reg ho he (by omega) h₂ u h₃
      (Finset.mem_filter.mp hu).2⟩
    rw [slot_interval hm' hc hs,Finset.mem_Ico]
    exact ⟨h₁.le,by split <;> omega⟩
  intro u hu v hv h
  obtain ⟨_,h₁,h₂,_⟩ := bounds u hu
  obtain ⟨_,h₃,h₄,_⟩ := bounds v hv
  have eq := edge_inj hn (Finset.mem_range.mpr (by omega : u.val-R < N+1))
    (Finset.mem_range.mpr (by omega : v.val-R < N+1)) h
  exact Fin.ext (by omega)


theorem Window.lower [NeZero n] {l r J : ℝ} (w : Window X l r J)
    (hm : m + J ≤ (n:ℝ)*(r-l)/4) : m ≤ binCount X l r := by
  have he := (abs_le.mp (w.basic le_rfl le_rfl w.wide)).1
  have hu : (r-l)/2 ≤ OracleCount.cdf r-OracleCount.cdf l := by
    unfold OracleCount.cdf
    nlinarith [w.left,w.lt]
  unfold Rate.mass at he
  apply Nat.cast_le (α:=ℝ) |>.mp
  nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) n),
    sq_sqrt w.level,sq_sqrt (Nat.cast_nonneg (α:=ℝ) (binCount X l r)),
    sq_nonneg (√J-√(binCount X l r:ℝ))]

theorem activation_event (n : ℕ) [NeZero n] (m : ℕ) (hm : 2 ≤ m) :
    ∃ E : Set (Sample n), MeasurableSet E ∧
      (iid n).real E ≤ 1/(n:ℝ)^4 + failure n (m-2) ∧
      ∀ X ∉ E, Regular X ∧ Scan X n (scanLevel n) ∧ ∀ j (i : Fin (j+1)) (c : ℕ) (d τ : ℝ) (hd : 0 < d),
        let L := stop i-start i
        let J := scanLevel n
        let B := 2*noise n c J
        let D := bridgeBudget n c (2*m) J L
        1/(n:ℝ) ≤ L → 2*n*L+7*J ≤ c → noise n c J ≤ L → m+J ≤ n*L/4 →
        3*d ≤ fraction*((m-2:ℕ):ℝ) → 18*τ ≤ 1 → (D+36*B*τ)/d*τ ≤ 1/(n:ℝ) →
        let Y := decode n (record i (draw n X))
        let N := binCount Y (start i) (stop i)
        let p := plan n N m c
        Initial p Y (start i) (stop i) B D ∧ Witnesses p Y (start i) (stop i) d ∧
          ∀ s ∈ Icc (-τ) τ, enable p (start i) (stop i) d
            ((choose m c ((equal_blocks j).2 i).le hd Y).points Y s) = 1 := by
  obtain ⟨A,hA,hp,he⟩ := Rate.reward_event n (NeZero.pos n)
  obtain ⟨F,hF,hq,hf⟩ := abundant_event n (m-2)
  refine ⟨A ∪ F,hA.union hF,(measureReal_union_le _ _).trans (add_le_add hp hq),?_⟩
  intro X hx
  obtain ⟨reg,h⟩ := he X fun ha => hx (.inl ha)
  refine ⟨reg,(h n).1,?_⟩
  intro j i c d τ hd L J B D hw hc hs hlow hfrac ht hbudget
  have hj := (scanLevel_pos (NeZero.pos n)).le
  have w := decode_window (h n).1 hj hw
  have hb := w.block_cap hc
  have hb' := ((decode_match i X).count le_rfl le_rfl).symm.trans_le hb
  have ho := decoded n i (draw n X)
  have hi := decode_initial (h n).1 reg hj (show 0 < m by omega) hw hb' hs
  have hwit := (hf X fun ha => hx (.inr ha)).witnesses reg ho (decode_match i X) hm
    ((w.lower hlow).trans (Nat.le_succ _)) hb hfrac
  exact ⟨hi,hwit,fun _ hu => hi.active (count_le _ _ _) ho.mono ((equal_blocks j).2 i).le
    hd ht hu hwit hbudget⟩

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad
