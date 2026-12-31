module
public import HistogramAIC.LikelihoodBias
import Mathlib.Tactic

/-! Realising simultaneous moves with observation cuts.
See oracle/notes/likelihood-count.md, "A lower bound on perfect optimism". -/
open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Grid

variable {n j : ℕ} {X : Sample n} {L R : Fin (j+1) → ℝ} {u v t a b : ℝ}

def pot (X : Sample n) (a b t : ℝ) :=
  Trade.trial X 0 t a - Trade.trial X 0 t b

theorem decompose (h : Ok L R) (g : Fin (j+1) → ℝ) (X : Sample n) :
    (∑ i, Trade.trial X (L i) (R i) (g i)) =
    (∑ i : Fin j, pot X (g i.castSucc) (g i.succ) (R i.castSucc)) +
      Trade.trial X 0 1 (g (Fin.last j)) := by
  have he (i) : Trade.trial X (L i) (R i) (g i) =
      Trade.trial X 0 (R i) (g i) - Trade.trial X 0 (L i) (g i) := by
    rw [Trade.add_trial (h.lo i) (h.ord i)]
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Fin.sum_univ_castSucc,
    Fin.sum_univ_succ (fun i => Trade.trial X 0 (L i) (g i)),h.first,h.last]
  have ha : ∀ i : Fin j, L i.succ = R i.castSucc := h.adj
  have hz : Trade.trial X 0 0 (g 0) = 0 := by simp [Trade.trial,binCount]
  simp_rw [ha,hz,pot,Finset.sum_sub_distrib]
  ring

theorem shift (X : Sample n) (a b : ℝ) (hu : 0 ≤ u) (hv : u ≤ v) :
    pot X a b v = pot X a b u + n*(v-u)*(b-a) -
      (Real.log b-Real.log a)*binCount X u v := by
  unfold pot
  rw [Trade.add_trial hu hv,Trade.add_trial hu hv X b]
  unfold Trade.trial
  ring

def Near (X : Sample n) (v t : ℝ) := ∃ i, X i ∈ Ioc (t-v) t

theorem snap_one (hv : 0 < v) (hu : v ≤ u) (ht : 2*u ≤ t)
    (hab : a ≤ b) (hg : Real.log a ≤ Real.log b)
    (h0 : Near X v t) (hl : Near X v (t-u)) (hr : Near X v (t+u)) :
    ∃ i, t-2*u ≤ X i ∧ X i ≤ t+2*u ∧
      pot X a b t + benefit t u (Real.log b-Real.log a) (b-a) X ≤
        pot X a b (X i) + n*v*(b-a) := by
  have choose (z : ℝ) (hz : t-u ≤ z) (hz' : z ≤ t+u) (h : Near X v z) :
      ∃ i, t-2*u ≤ X i ∧ X i ≤ t+2*u ∧ pot X a b z ≤ pot X a b (X i) + n*v*(b-a) := by
    obtain ⟨i,hi,hi'⟩ := h
    refine ⟨i,by linarith,by linarith,?_⟩
    rw [shift X a b (by linarith : 0 ≤ X i) hi']
    have hq := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show z-X i ≤ v by linarith) (Nat.cast_nonneg (α:=ℝ) n))
      (sub_nonneg.mpr hab)
    linarith [mul_nonneg (sub_nonneg.mpr hg) (Nat.cast_nonneg (α:=ℝ) (binCount X (X i) z))]
  have hz := choose t (by linarith) (by linarith) h0
  have h1 := choose (t+u) (by linarith) le_rfl hr
  have h2 := choose (t-u) le_rfl (by linarith) hl
  have hR := shift X a b (by linarith : 0 ≤ t) (by linarith : t ≤ t+u)
  have hL := shift X a b (by linarith : 0 ≤ t-u) (by linarith : t-u ≤ t)
  unfold benefit
  rcases max_choice (n*u*(b-a)+ -(Real.log b-Real.log a)*binCount X t (t+u)) 0 with hr|hr <;>
    rcases max_choice (-(n*u*(b-a))+(Real.log b-Real.log a)*binCount X (t-u) t) 0 with hl|hl <;>
    rw [hr,hl] <;> rw [max_def] <;> split <;>
    first | exact (by obtain ⟨i,h,h',e⟩ := hz; exact ⟨i,h,h',by linarith⟩)
          | exact (by obtain ⟨i,h,h',e⟩ := h1; exact ⟨i,h,h',by linarith⟩)
          | exact (by obtain ⟨i,h,h',e⟩ := h2; exact ⟨i,h,h',by linarith⟩)

theorem Ok.jumps (h : Ok L R) : ∑ i, jump L R i ≤ 1 := by
  have he := Fin.sum_univ_succ (height L R)
  rw [Fin.sum_univ_castSucc] at he
  unfold jump
  rw [Finset.sum_sub_distrib]
  linarith [(h.level 0).1,(h.level (Fin.last j)).2]

variable [NeZero n]

theorem snapped_valid (h : Ok L R) (hx : ∀ i, X i ∈ Ioc (0:ℝ) 1)
    (hv : v ≤ u) (hn : 1/(n:ℝ) ≤ u) (hw : ∀ i, 6*u ≤ R i-L i)
    (he : Near X v 1) {c : Cuts n j}
    (hc : ∀ i, R i.castSucc-2*u ≤ X (c i) ∧ X (c i) ≤ R i.castSucc+2*u) :
    Valid c X := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hp : 0 < u := lt_of_lt_of_le (by positivity) hn
  have hl (i) : left c X i ≤ L i+2*u := by
    cases i using Fin.cases with
    | zero => simp [left,h.first,hp.le]
    | succ i => simpa [left,h.adj i] using (hc i).2
  have hr (i) : R i-2*u ≤ right c X i := by
    cases i using Fin.lastCases with
    | last => simp [right,h.last,hp.le]
    | cast i => simpa [right] using (hc i).1
  have hw' (i) : 1/(n:ℝ) ≤ right c X i-left c X i := by
    linarith [hl i,hr i,hw i]
  refine ⟨hx,hw',?_⟩
  intro i
  cases i using Fin.lastCases with
  | last =>
    obtain ⟨p,hp'⟩ := he
    refine ⟨p,?_,by simpa [right] using (hx p).2⟩
    linarith [hl (Fin.last j),hw (Fin.last j),h.last,hp'.1]
  | cast i =>
    have ht := hw' i.castSucc
    simp only [right,Fin.lastCases_castSucc] at ht
    refine ⟨c i,?_,by simp [right]⟩
    linarith [show 0 < 1/(n:ℝ) by positivity]


theorem trial_le_train {c : Cuts n j} (hc : Valid c X) (g : Fin (j+1) → ℝ)
    (hg : ∀ i, 0 < g i) :
    (∑ i, Trade.trial X (left c X i) (right c X i) (g i)) -
      ∑ i, (Real.log (density (X i))-1) ≤ train j X := by
  have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    (Trade.edges hc i).opt (hg i)
  rw [Trade.value_eq hc] at he
  have hh := (entry_exact (reduced n) hc).2.2
  have ha (i : Fin n) : logRatio (fitAt n j) (X,X i) =
      Real.log ((entry (reduced n) j X).bins.hist (X i)) - Real.log (density (X i)) := by
    have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
    have hp : 0 < (entry (reduced n) j X).bins.hist (X i) :=
      lt_of_lt_of_le (by positivity) ((entry (reduced n) j X).bins.bounds (hc.1 i)).1
    exact Real.log_div hp.ne' (show density (X i) ≠ 0 by unfold density; linarith [(hc.1 i).1])
  unfold train
  simp_rw [ha]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]
  linarith

theorem realise_moves (h : Ok L R) (hx : ∀ i, X i ∈ Ioc (0:ℝ) 1)
    (hv : 0 < v) (hu : v ≤ step n) (hn : 1/(n:ℝ) ≤ step n)
    (hw : ∀ i, 6*step n ≤ R i-L i) (he : Near X v 1)
    (hh : ∀ i : Fin j, Near X v (R i.castSucc) ∧
      Near X v (R i.castSucc-step n) ∧ Near X v (R i.castSucc+step n)) :
    base L R X + moves L R X ≤ train j X + n*v := by
  let g := height L R
  have hp (i) : 0 < g i := pos (h.lo _) (h.ord _)
  have pick (i : Fin j) := snap_one hv hu
    (show 2*step n ≤ R i.castSucc by linarith [hw i.castSucc,h.lo i.castSucc])
    (show g i.castSucc ≤ g i.succ by
      unfold g height avg; linarith [h.adj i,h.ord i.castSucc,h.ord i.succ])
    (sub_nonneg.mp (h.increasing i)) (hh i).1 (hh i).2.1 (hh i).2.2
  choose c hc using pick
  have hc' := snapped_valid h hx hu hn hw he (c:=c) (fun i => ⟨(hc i).1,(hc i).2.1⟩)
  let a := bins hc'
  have ho : Ok (left c X) (right c X) :=
    ⟨rfl,by simp [right],fun i => by simp [left,right],a.lo,fun i => (a.wide i).le,a.hi⟩
  have hh' := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hc i).2.2)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at hh'
  have hj : ∑ i : Fin j, (g i.succ - g i.castSucc) ≤ 1 := h.jumps
  have htrain := trial_le_train hc' g hp
  rw [decompose ho] at htrain
  simp only [right,Fin.lastCases_castSucc] at htrain
  unfold base moves gamma jump
  rw [decompose h]
  unfold g at *
  linarith [mul_le_mul_of_nonneg_left hj (show 0 ≤ n*v by positivity)]


theorem coarse (h : Ok L R) (hx : ∀ i, X i ∈ Ioc (0:ℝ) 1)
    (hj : j+1 ≤ n) (hu : step n ≤ 1) :
    base L R X + moves L R X - train j X ≤ 10*(n:ℝ)^2*H n := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hn' : 0 ≤ (n:ℝ) := by positivity
  have hk : ((j+1:ℕ):ℝ) ≤ n := by exact_mod_cast hj
  have hj' : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
  have hs : 0 ≤ step n := by unfold step root; positivity
  have logs {z : ℝ} (hz : 1/2 ≤ z ∧ z ≤ 3/2) : -1 ≤ Real.log z ∧ Real.log z ≤ 1 := by
    have hp : 0 < z := by linarith [hz.1]
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hl
    have hb : z⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hp]; linarith [hz.1]
    constructor <;> linarith [hz.2,Real.log_le_sub_one_of_pos hp]
  have count (a b) : (binCount X a b : ℝ) ≤ n := by
    have hh : binCount X a b ≤ n := by
      unfold binCount
      simpa using Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n))
        (fun i => if X i ∈ Ioc a b then (1:ℕ) else 0) 1 (fun i _ => by split <;> simp)
    exact_mod_cast hh
  have one (i) : Trade.trial X (L i) (R i) (height L R i) ≤ n := by
    have hp : 0 < height L R i := pos (h.lo _) (h.ord _)
    unfold Trade.trial
    exact (sub_le_self _ (mul_nonneg (mul_nonneg hn' (sub_nonneg.mpr (h.ord i))) hp.le)).trans
      ((mul_le_of_le_one_right (Nat.cast_nonneg _) (logs (h.level i)).2).trans (count _ _))
  have mov (i : Fin j) : benefit (R i.castSucc) (step n) (gamma L R i) (jump L R i) X ≤
      3*(n:ℝ) := by
    have hg : gamma L R i ≤ 2 := by
      unfold gamma
      linarith [(logs (h.level i.succ)).2,(logs (h.level i.castSucc)).1]
    have ha : 0 ≤ jump L R i := by
      unfold jump height avg; linarith [h.adj i,h.ord i.castSucc,h.ord i.succ]
    have hb : jump L R i ≤ 1 := by
      unfold jump; linarith [(h.level i.succ).2,(h.level i.castSucc).1]
    have hc := mul_le_of_le_one_right (mul_nonneg hn' hs) hb
    have hd := mul_le_of_le_one_right hn' hu
    unfold benefit
    refine max_le (max_le ?_ (by positivity)) (max_le ?_ (by positivity))
    · refine le_trans (add_le_of_nonpos_right
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (h.increasing i)) (by positivity))) ?_
      linarith
    apply le_trans (add_le_of_nonpos_left (neg_nonpos.mpr (by positivity)))
    exact (mul_le_mul hg (count _ _) (by positivity) (by norm_num)).trans (by linarith)
  have ho := Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => one i)
  have hm := Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ => mov i)
  have ht := Finset.sum_le_card_nsmul Finset.univ
    (fun i => -(Real.log (density (X i))-1)) 2 (fun i _ => by
      have hh := logs (z:=density (X i)) (by
        unfold density; constructor <;> linarith [(hx i).1,(hx i).2])
      linarith [hh.1])
  simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_neg_distrib] at ho hm ht
  have hh : 2 ≤ H n := by unfold H; linarith [Real.log_natCast_nonneg n]
  have hu' : (n:ℝ) ≤ n^2 := by nlinarith
  unfold base moves
  linarith [mul_le_mul_of_nonneg_right hk hn',mul_le_mul_of_nonneg_right hj' hn',
    mul_le_mul_of_nonneg_left hh (sq_nonneg (n:ℝ)),
    mul_le_mul_of_nonneg_right hu' (show 0 ≤ H n by linarith),(abs_le.mp (train_bound j hx)).1]


def emptyWindow (n : ℕ) (v t : ℝ) : Set (Sample n) :=
  univ.pi (fun _ => (Ioc (t-v) t)ᶜ)

omit [NeZero n] in
theorem meas_empty (n : ℕ) (v t : ℝ) : MeasurableSet (emptyWindow n v t) :=
  MeasurableSet.pi (to_countable _) (fun _ _ => measurableSet_Ioc.compl)

omit [NeZero n] in
theorem near_of_not_mem (h : X ∉ emptyWindow n v t) : Near X v t := by
  by_contra hh
  exact h (fun i _ hi => hh ⟨i,hi⟩)

def radius (n : ℕ) := 8*H n/n

theorem empty_prob (ht : radius n ≤ t) (ht' : t ≤ 1) :
    (iid n).real (emptyWindow n (radius n) t) ≤ 1/(n:ℝ)^4 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hv : 0 ≤ radius n := by unfold radius H; positivity
  have hm := (Blocks.mass (show 0 ≤ t-radius n by linarith)
    (show t-radius n ≤ t by linarith) ht').1
  rw [Measure.real_def,emptyWindow,iid,Measure.pi_pi,ENNReal.toReal_prod,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  change (linearLaw.real (Ioc (t-radius n) t)ᶜ)^n ≤ _
  have hh : linearLaw.real (Ioc (t-radius n) t)ᶜ ≤ Real.exp (-(radius n)/2) := by
    rw [measureReal_compl measurableSet_Ioc,probReal_univ]
    linarith [Real.add_one_le_exp (-(radius n)/2)]
  refine (pow_le_pow_left₀ measureReal_nonneg hh n).trans ?_
  rw [← Real.exp_natCast_mul]
  have he : 1/(n:ℝ)^4 = Real.exp (-((4:ℕ)*Real.log n)) := by
    rw [Real.exp_neg,Real.exp_natCast_mul,Real.exp_log hn,one_div]
  rw [he,Real.exp_le_exp]
  unfold radius H
  push_cast
  field_simp
  linarith

theorem good_event (h : Ok L R) (hj : j+1 ≤ n) (hv : radius n ≤ step n)
    (hw : ∀ i, 6*step n ≤ R i-L i) :
    ∃ B : Set (Sample n), MeasurableSet B ∧ (iid n).real B ≤ 4/(n:ℝ)^3 ∧
      ∀ X ∉ B, Near X (radius n) 1 ∧ ∀ i : Fin j,
        Near X (radius n) (R i.castSucc) ∧ Near X (radius n) (R i.castSucc-step n) ∧
        Near X (radius n) (R i.castSucc+step n) := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hn' : 0 < (n:ℝ) := by linarith
  have hp : 0 < step n := by unfold step root; positivity
  have ht : radius n ≤ 1 := by
    linarith [hw 0,h.lo 0,h.hi 0]
  let E := emptyWindow n (radius n)
  let F := fun i : Fin j => E (R i.castSucc) ∪ E (R i.castSucc-step n) ∪ E (R i.castSucc+step n)
  have meas (t) : MeasurableSet (E t) := meas_empty _ _ _
  refine ⟨E 1 ∪ ⋃ i, F i,(meas _).union (MeasurableSet.iUnion fun _ =>
    ((meas _).union (meas _)).union (meas _)),?_,?_⟩
  · have bound (i : Fin j) : (iid n).real (F i) ≤ 3/(n:ℝ)^4 := by
      have ha : radius n ≤ R i.castSucc-step n := by
        linarith [hw i.castSucc,h.lo i.castSucc]
      have hb : R i.castSucc+step n ≤ 1 := by
        linarith [hw i.succ,h.adj i,h.hi i.succ]
      have e0 := empty_prob (n:=n) (show radius n ≤ R i.castSucc by linarith) (h.hi _)
      have e1 := empty_prob ha (by linarith)
      have e2 := empty_prob (by linarith : radius n ≤ R i.castSucc+step n) hb
      unfold F E
      refine (measureReal_union_le _ _).trans
        ((add_le_add ((measureReal_union_le _ _).trans (add_le_add e0 e1)) e2).trans ?_)
      exact le_of_eq (by ring)
    refine (measureReal_union_le _ _).trans ((add_le_add (empty_prob ht le_rfl)
      ((measureReal_iUnion_fintype_le F).trans
        (Finset.sum_le_card_nsmul _ _ _ (fun i _ => bound i)))).trans ?_)
    rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hj' : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
    field_simp
    linarith
  intro X hx
  refine ⟨near_of_not_mem (fun he => hx (Or.inl he)),?_⟩
  intro i
  have hh : X ∉ F i := fun he => hx (Or.inr (mem_iUnion.mpr ⟨i,he⟩))
  exact ⟨near_of_not_mem (fun he => hh (Or.inl (Or.inl he))),
    near_of_not_mem (fun he => hh (Or.inl (Or.inr he))),
    near_of_not_mem (fun he => hh (Or.inr he))⟩


theorem expected_cost (h : Ok L R) (hu : step n ≤ 1) (hv : radius n ≤ step n)
    (hw : ∀ i, 6*step n ≤ R i-L i) :
    (∫ X, base L R X + moves L R X ∂iid n) - (∫ X, train j X ∂iid n) ≤ 48*H n := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hn' : 0 < (n:ℝ) := by linarith
  have hp : 1 ≤ H n := by unfold H; linarith [Real.log_natCast_nonneg n]
  have hr : 0 < radius n := by unfold radius H; positivity
  have he : (n:ℝ)*radius n = 8*H n := by unfold radius; field_simp
  have ht : 1/(n:ℝ) ≤ step n :=
    le_trans (div_le_div_of_nonneg_right (by linarith : 1 ≤ 8*H n) hn'.le) hv
  have hj : j+1 ≤ n := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      show 1/(n:ℝ) ≤ R i-L i by linarith [hw i])
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,h.widths,
      ← mul_div_assoc,div_le_iff₀ hn',mul_one,one_mul] at hh
    exact_mod_cast hh
  obtain ⟨B,hm,hb,hg⟩ := good_event h hj hv hw
  have hi : Integrable (moves L R) (iid n) := integrable_finsetSum _ fun i _ =>
    benefit_int _ _ _ _ _
  have hx : Integrable (fun X => base L R X + moves L R X) (iid n) :=
    (h.base_mean n).1.add hi
  have hz := ((integrable_const (μ:=iid n) (1:ℝ)).indicator hm).const_mul (10*(n:ℝ)^2*H n)
  have hs : ∀ᵐ X ∂iid n, base L R X + moves L R X - train j X ≤
      8*H n + (10*(n:ℝ)^2*H n)*B.indicator 1 X := by
    filter_upwards [linearLaw_pi_interior n] with X hX
    have hxi : ∀ i, X i ∈ Ioc (0:ℝ) 1 := fun i => Ioo_subset_Ioc_self (hX i)
    by_cases hbad : X ∈ B
    · rw [indicator_of_mem hbad,Pi.one_apply,mul_one]
      linarith [coarse h hxi hj hu]
    rw [indicator_of_notMem hbad,mul_zero]
    obtain ⟨h0,h1⟩ := hg X hbad
    linarith [realise_moves h hxi hr hv ht hw h0 h1]
  have ha := integral_mono_ae (hx.sub (train_int j)) ((integrable_const (8*H n)).add hz) hs
  rw [integral_sub' hx (train_int j),integral_add' (integrable_const _) hz,
    integral_const,probReal_univ,one_smul,integral_const_mul,← Pi.one_def,
    integral_indicator_one hm] at ha
  refine ha.trans (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 10*(n:ℝ)^2*H n by unfold H; positivity))) ?_)
  field_simp
  nlinarith

theorem snap : Snap := by
  have ht : Tendsto root atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have hs := small_logs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/5000000))
  filter_upwards [(tendsto_add_atTop_nat 1).eventually
    ((ht.eventually_ge_atTop 16).and hs)] with m hh
  intro n j L R h hw
  obtain ⟨hn,hb⟩ := hh
  change 16 ≤ root n at hn
  change H n^2 / root n < 1/5000000 at hb
  have hp : 1 ≤ H n := by unfold H; linarith [Real.log_natCast_nonneg n]
  have hq : 0 < root n := by linarith
  rw [div_lt_iff₀ hq] at hb
  have hsmall : 5000000*H n ≤ root n := by nlinarith
  have hv : radius n ≤ step n := by
    unfold radius step
    rw [← root_cube n]
    field_simp
    nlinarith
  have he := expected_cost h ((step_size hn).2.1.trans (by norm_num)) hv hw
  linarith

end Grid

/-- Uniform relative mean calibration for the clipped linear pilot plus
reduced RMG at w = 1/n. Here j indexes the count k = j+1. -/
theorem perfect_equivalence {c M ε : ℝ} (hc : 0 < c) (hM : 0 < M) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, let n := m+1
    ∀ j : ℕ, c*scale n ≤ (j+1:ℕ) → ((j+1:ℕ):ℝ) ≤ M*scale n →
      0 < perfect n j ∧ |meanEstimate n j / perfect n j - 1| < ε :=
  equivalence hM (moving_of_grid (Grid.comparison hc Grid.snap)) he

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean
