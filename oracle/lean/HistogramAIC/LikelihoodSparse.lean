module
public import HistogramAIC.LikelihoodTrace
import Mathlib.Tactic
/-! Trace bounds supported on observations that move.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section

namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices.Sparse

open MeasureTheory Metric

open scoped Matrix.Norms.Elementwise

open Trace
variable {m n : ℕ} {X : Sample m} {v : Sample m → Sample m}

theorem zero_deriv {f : Sample m → ℝ} (hf : DifferentiableAt ℝ f X)
    (ha : DifferentiableAt ℝ (fun Y => |f Y|) X) (hz : f X = 0) :
    fderiv ℝ f X = 0 := by
  have h : IsLocalMin (fun Y => |f Y|) X :=
    Eventually.of_forall fun Y => by simp [hz]
  have h' : IsLocalMin ((fun Y => |f Y|) - f) X :=
    Eventually.of_forall fun Y => by simpa [hz,sub_nonneg] using le_abs_self (f Y)
  have e := h'.fderiv_eq_zero
  rw [fderiv_sub ha hf,h.fderiv_eq_zero,zero_sub,neg_eq_zero] at e
  exact e

def Rows (v : Sample m → Sample m) (X : Sample m) :=
  ∀ j, v X j = 0 → ∀ u, fderiv ℝ v X u j = 0

theorem rows_ae (hv : LocallyLipschitz v) : ∀ᵐ X ∂volume, Rows v X := by
  have h (j : Fin m) : ∀ᵐ X ∂volume, DifferentiableAt ℝ (fun Y => |v Y j|) X :=
    DistanceCutoff.locally_ae (Rule.Lip.abs ((LipschitzWith.eval j).locallyLipschitz.comp hv))
  filter_upwards [Euler.vector_ae hv,ae_all_iff.mpr h] with X hd ha j hj u
  have e := zero_deriv (differentiableAt_pi.mp hd j) (ha j) hj
  rw [(hasFDerivAt_pi'.mp hd.hasFDerivAt j).fderiv] at e
  exact DFunLike.congr_fun e u

variable [NeZero n] (A : Config n) (d : Fin 2) (i : Activation.Block n)

theorem scheduled : ∀ᵐ X ∂iid m, Rows (velocity A d i) X := by
  have h (p : Index A d i m) := (iid_ac m).ae_le (rows_ae
    (DistanceCutoff.speed_lip p.val.1 p.val.2))
  filter_upwards [union_ae (m:=m) A d i,ae_all_iff.mpr h] with X hx hr
  obtain ⟨p,hp⟩ := mem_iUnion.mp hx
  have e := local_velocity A d i p hp
  unfold Rows
  rw [e.fderiv_eq,e.self_of_nhds]
  exact hr p

def moving (v : Sample m → Sample m) (X : Sample m) :=
  Finset.univ.filter fun j => v X j ≠ 0

theorem diag (v : Sample m → Sample m) (X : Sample m) (j : Fin m) :
    (jacobian v X * jacobian v X) j j =
      fderiv ℝ v X (fderiv ℝ v X (Pi.single j 1)) j := by
  unfold jacobian
  rw [← LinearMap.toMatrix'_mul,LinearMap.toMatrix'_apply]
  rfl

theorem energy_le (hx : ∀ j, X j ∈ Ioo (0:ℝ) 1) (hr : Rows v X) {K B : ℝ}
    (hk : ‖fderiv ℝ v X‖ ≤ K) (hb : ∀ j, |v X j| ≤ B) :
    energy v X ≤ (moving v X).card * (K^2 + (2*B)^2) := by
  have hn := (norm_nonneg _).trans hk
  unfold energy
  simp only [Matrix.trace,Matrix.diag_apply,diag,← Finset.sum_add_distrib]
  rw [← Finset.sum_subset (Finset.subset_univ (moving v X)) (by
    intro j _ hj
    have hz : v X j = 0 := by simpa [moving] using hj
    simp [hr j hz,drift,hz])]
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j _
  apply add_le_add
  · apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    apply (norm_le_pi_norm (fderiv ℝ v X (fderiv ℝ v X (Pi.single j 1))) j).trans
    apply ((fderiv ℝ v X).le_opNorm _).trans
    rw [sq]
    apply mul_le_mul hk _ (norm_nonneg _) hn
    apply ((fderiv ℝ v X).le_opNorm _).trans
    rwa [Pi.norm_single,norm_one,mul_one]
  have he : 0 < density (X j) := by unfold density; linarith [(hx j).1]
  rw [← sq_abs (drift v X j)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [drift,abs_div,abs_of_pos he,div_le_iff₀ he]
  unfold density
  nlinarith [hb j,abs_nonneg (v X j),(hx j).1]

open PoissonGrid Rate

omit [NeZero n] in
theorem observed (i : Activation.Block n) (X : Sample m) {k : Fin n}
    (hh : localSample i X k < 2) : ∃ j, X j = localSample i X k := by
  obtain ⟨a,ha⟩ := Transport.exists_pick (n:=n) i X
  have h : Transport.pick a X k = localSample i X k := congrFun ha k
  unfold Transport.pick at h
  cases he : a k <;> rw [he] at h
  case none => exact (hh.ne h.symm).elim
  case some j => exact ⟨j,h⟩

omit [NeZero n] in
theorem rank (i : Activation.Block n) (X : Sample m) (k : Fin n) {t : ℝ} (ht : t < 2) :
    localSample i X k ≤ t ↔ k.val < record i (draw m X) t := by
  by_cases hk : k.val < m
  · let j : Fin m := ⟨k.val,hk⟩
    change decode m (record i (draw m X)) j ≤ t ↔ j.val < _
    rw [decode_record,Function.comp_apply,← not_lt,← record_rank _ _ _ ht,not_le]
  rw [localSample,Transport.padding _ _ _ (le_of_not_gt hk)]
  classical
  have h : record i (draw m X) t ≤ m := by
    change (∑ a, if X a ∈ PoissonGrid.cell i t then (1:ℕ) else 0) ≤ _
    exact (Finset.sum_le_sum (fun a _ => show (if X a ∈ PoissonGrid.cell i t then 1 else 0) ≤ 1 by
      split <;> decide)).trans (by simp)
  exact iff_of_false ht.not_ge (by omega)

omit [NeZero n] in
theorem cumulative (i : Activation.Block n) (X : Sample m) {t : ℝ}
    (ht : t ≤ stop i) (hc : binCount X (start i) (stop i) ≤ n) :
    ∑ k, (if localSample i X k ≤ t then (1:ℕ) else 0) = binCount X (start i) t := by
  let q := binCount X (start i) t
  have hq : q ≤ n := by
    apply le_trans _ hc
    apply Finset.sum_le_sum
    intro j _
    simp only [mem_Ioc]
    split_ifs <;> grind
  have he : record i (draw m X) t = q := by
    unfold record PoissonGrid.cell
    rw [min_eq_right ht]
    unfold countIn q binCount
    apply Finset.sum_congr rfl
    intro j _
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  have ht' : t < 2 := lt_of_le_of_lt (ht.trans ((equal_blocks _).1.hi i)) (by norm_num)
  simp only [rank i X _ ht',he]
  change ∑ k : Fin n, (if k.val < q then (1:ℕ) else 0) = q
  rw [Fin.sum_univ_eq_sum_range fun k => if k < q then (1:ℕ) else 0]
  simp [show (Finset.range n).filter (· < q) = Finset.range q by
    ext; simp; omega]

omit [NeZero n] in
theorem count (i : Activation.Block n) (X : Sample m) {l r : ℝ}
    (hl : start i ≤ l) (hlr : l ≤ r) (hr : r ≤ stop i)
    (hc : binCount X (start i) (stop i) ≤ n) :
    binCount (localSample i X) l r = binCount X l r := by
  have h (Z : Sample n) :
      binCount Z l r + ∑ k, (if Z k ≤ l then (1:ℕ) else 0) =
        ∑ k, if Z k ≤ r then (1:ℕ) else 0 := by
    rw [binCount,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [mem_Ioc]
    split_ifs <;> grind
  apply Nat.add_right_cancel (m:=binCount X (start i) l)
  have he := h (localSample i X)
  rw [cumulative i X (hlr.trans hr) hc,cumulative i X hr hc] at he
  rw [he,binCount,binCount,binCount,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mem_Ioc]
  split_ifs <;> grind

abbrev slot (j : Fin (pieces n A.E)) := Ioc (lower A.E i j) (upper A.E i j)

theorem active {k : Fin m} (h : velocity A 1 i X k ≠ 0) :
    ∃ j, X k ∈ slot A i j ∧
      binCount (localSample i X) (lower A.E i j) (upper A.E i j) ≤ (ScorePair.cell A).limit ∧
      ∃ z, (ScorePair.cell A).eligible (localSample i X) (lower A.E i j) (upper A.E i j) z ∧
        (ScorePair.cell A).amplitude (localSample i X) (lower A.E i j) (upper A.E i j) z ≠ 0 := by
  classical
  let g := ScorePair.cell A
  let Y := localSample i X
  have ht : g.total Y (lower A.E i) (upper A.E i) (start i) (stop i) (Y,X k) ≠ 0 := by
    intro e
    apply h
    have hp := div_nonneg (radius_nonneg g.large) (Nat.cast_nonneg (α:=ℝ) n)
    change max (-(radius g.cap/n)) (min (radius g.cap/n)
      (g.total Y (lower A.E i) (upper A.E i) (start i) (stop i) (Y,X k))) = 0
    rw [e,min_eq_right hp,max_eq_right (neg_nonpos.mpr hp)]
  unfold Rule.total at ht
  obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  obtain ⟨z,_,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hj)
  split at hz
  · rename_i he
    obtain ⟨ha,hb⟩ := g.pulse_inside Y _ _ hz
    have hw : 0 < 1/(n:ℝ)+g.δ := by have := g.pos; positivity
    refine ⟨j,⟨by dsimp at ha; linarith,by dsimp at hb; linarith⟩,he.1,z,he.2,?_⟩
    have hl := ((equal_blocks _).1.lo i).trans ((layout (E:=A.E) i).inside j).1
    rw [Rule.pulse_self hl he.2] at hz
    intro e
    change g.amplitude Y _ _ z = 0 at e
    simp [profileAt,e] at hz
  contradiction

def Hot (l r : ℝ) (X : Sample m) : Prop :=
  start i < l ∧ r ≤ stop i ∧ l < r ∧ 1/(n:ℝ) ≤ r-l ∧
  n*(r-l) ≤ (ScorePair.cell A).cap ∧ binCount X l r ≤ (ScorePair.cell A).ranks ∧
  (ScorePair.cell A).threshold-1 ≤ Rate.dev (binCount X l r) (Rate.mass n l r)


theorem witness {k : Fin m} (h : velocity A 1 i X k ≠ 0)
    (hc : binCount X (start i) (stop i) ≤ n) :
    ∃ p : Fin m × Fin m, Hot A i (X p.1) (X p.2) X ∧
      ∃ j, X k ∈ slot A i j ∧ X p.1 ∈ slot A i j ∧
        binCount X (lower A.E i j) (upper A.E i j) ≤ (ScorePair.cell A).limit := by
  obtain ⟨j,hk,hj,z,he,ha⟩ := active A i h
  let g := ScorePair.cell A
  let Y := localSample i X
  obtain ⟨hl,hr⟩ := (layout (E:=A.E) i).inside j
  obtain ⟨a,b,c,d,e⟩ := he
  have hl' := hl.trans_lt a
  have hr' := b.le.trans hr
  have ht : Y z.2 < 2 := lt_of_le_of_lt (hr'.trans ((equal_blocks _).1.hi i)) (by norm_num)
  obtain ⟨u,hu⟩ := observed i X (c.trans ht)
  obtain ⟨v,hv⟩ := observed i X ht
  rw [count i X hl ((layout i).length j) hr hc] at hj
  refine ⟨(u,v),?_,j,hk,?_,hj⟩
  · simp only [hu,hv]
    rw [count i X hl'.le c.le hr' hc] at e
    refine ⟨hl',hr',c,d,?_,e,?_⟩
    · by_contra! hh
      have hp : 0 < g.cap := by linarith [g.large]
      have hf := smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hh.le) (half_pos hp).le)
      unfold g at hf
      simp [Rule.amplitude,hf] at ha
    rw [← count i X hl'.le c.le hr' hc]
    by_contra! hh
    have hf := smoothTransition.zero_of_nonpos
      (show Rule.score Y z-g.threshold+1 ≤ 0 by
        unfold Rule.score Rate.excess
        dsimp [Y,g]
        linarith)
    change g.amplitude Y _ _ z ≠ 0 at ha
    simp [Rule.amplitude,hf] at ha
  · simp only [hu]
    exact ⟨a,(c.trans b).le⟩


def event (p : Fin m × Fin m) : Set (Sample m) := {Y | Hot A i (Y p.1) (Y p.2) Y}

theorem support (hc : binCount X (start i) (stop i) ≤ n) :
    ((moving (velocity A 1 i) X).card : ℝ) ≤
      (ScorePair.cell A).limit * Insert.total (event A i) X := by
  classical
  let P := Finset.univ.filter fun p => X ∈ event A i p
  let B (p : Fin m × Fin m) := Finset.univ.filter fun k =>
    ∃ j, X k ∈ slot A i j ∧ X p.1 ∈ slot A i j ∧
      binCount X (lower A.E i j) (upper A.E i j) ≤ (ScorePair.cell A).limit
  have hb (p : Fin m × Fin m) : (B p).card ≤ (ScorePair.cell A).limit := by
    by_cases h : (B p).Nonempty
    · obtain ⟨k,hk⟩ := h
      obtain ⟨j,_,hj,hc'⟩ := (Finset.mem_filter.mp hk).2
      apply le_trans _ hc'
      simp only [binCount,Finset.sum_boole]
      apply Finset.card_le_card
      intro u hu
      obtain ⟨l,hl,hl',_⟩ := (Finset.mem_filter.mp hu).2
      have eq : l = j := by
        by_contra hn
        rcases (layout (E:=A.E) i).ordered l j hn with he|he
        · exact hj.1.not_ge (hl'.2.trans he)
        exact hl'.1.not_ge (hj.2.trans he)
      subst l
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩
    simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have hs : moving (velocity A 1 i) X ⊆ P.biUnion B := by
    intro k hk
    obtain ⟨p,hp,hj⟩ := witness A i (Finset.mem_filter.mp hk).2 hc
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have h := (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun p _ => hb p)))
  rw [Finset.sum_const,smul_eq_mul,mul_comm] at h
  have he : Insert.total (event A i) X = P.card := by
    simp [Insert.total,Set.indicator,P,Finset.sum_boole]
  rw [he]
  exact_mod_cast h


omit [NeZero n] in
theorem event_meas (p : Fin m × Fin m) : MeasurableSet (event A i p) := by
  have hi : Measurable (fun X : Sample m => X p.1) := measurable_pi_apply _
  have hj : Measurable (fun X : Sample m => X p.2) := measurable_pi_apply _
  have hc := PoissonGrid.count_meas hi hj
  have he : Measurable (fun X : Sample m =>
      dev (binCount X (X p.1) (X p.2)) (mass n (X p.1) (X p.2))) := by
    unfold dev mass cdf
    fun_prop
  simp only [event,Hot,ofPred_and]
  exact (measurableSet_lt measurable_const hi).inter ((measurableSet_le hj measurable_const).inter
    ((measurableSet_lt hi hj).inter ((measurableSet_le measurable_const (hj.sub hi)).inter
      ((measurableSet_le (measurable_const.mul (hj.sub hi)) measurable_const).inter
        ((measurableSet_le hc measurable_const).inter (measurableSet_le measurable_const he))))))

open Insert

theorem high (p : Fin m × Fin m) (h : X ∈ event A i p) :
    X ∈ window p.1 p.2 (Ioc (start i) (stop i)) ((ScorePair.cell A).cap/n) ∧
    HighAt n X (X p.1) (X p.2) (ScorePair.cell A).ranks (2*(ScorePair.cell A).cap)
      ((ScorePair.cell A).threshold-1) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hl := ((equal_blocks _).1.lo i).trans a.le
  have hr := b.trans ((equal_blocks _).1.hi i)
  have hw := (le_div_iff₀ hn).mpr ((mul_comm _ _).le.trans e)
  have hb : 1 ≤ binCount X (X p.1) (X p.2) := by
    unfold binCount
    exact le_trans (by simp [mem_Ioc,c] : 1 ≤ if X p.2 ∈ Ioc (X p.1) (X p.2) then 1 else 0)
      (Finset.single_le_sum (f:=fun j => if X j ∈ Ioc (X p.1) (X p.2) then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ p.2))
  refine ⟨⟨⟨a,c.le.trans b⟩,⟨hl,c.le.trans hr⟩,c,le_min hr (by linarith)⟩,
    hl,c.le,hr,Rule.mass_floor hn hl d,?_,hb,f,g⟩
  have hu : cdf (X p.2) - cdf (X p.1) ≤ 2*(X p.2-X p.1) := by
    unfold cdf
    nlinarith [mul_nonneg (sub_nonneg.mpr c.le) (show 0 ≤ 3-X p.1-X p.2 by linarith)]
  unfold mass
  linarith [mul_le_mul_of_nonneg_left hu hn.le]


def priceBound :=
  linearLaw.real (Ioc (start i) (stop i)) * (2*((ScorePair.cell A).cap/n)) *
    Insert.cost (ScorePair.cell A).ranks 2 (2*(ScorePair.cell A).cap) ((ScorePair.cell A).threshold-1-1)

theorem event_bound (p : Fin m × Fin m)
    (hshift : 2*(ScorePair.cell A).cap*|(n:ℝ)-m| ≤ n) :
    (iid m).real (event A i p) ≤ priceBound A i := by
  let g := ScorePair.cell A
  have hp : 1 ≤ 2*g.cap := by linarith [g.large]
  have hc : 0 < g.cap := by linarith [g.large]
  have hk := g.bounds.trans (show g.cap ≤ 2*g.cap by linarith)
  have hcost : 0 ≤ Insert.cost g.ranks 2 (2*g.cap) (g.threshold-1-1) := by unfold Insert.cost; positivity
  by_cases he : p.1 = p.2
  · have hz : event A i p = ∅ := eq_empty_of_forall_notMem fun X h =>
      (ne_of_lt (high A i p h).1.2.2.1) (congrArg X he)
    rw [hz,measureReal_empty]
    unfold priceBound
    exact mul_nonneg (mul_nonneg measureReal_nonneg (mul_nonneg (by norm_num)
      (div_nonneg hc.le (Nat.cast_nonneg _)))) hcost
  let S : Finset (Fin m) := {p.1,p.2}
  have hd : S.card ≤ 2 := by simp [S,he]
  have hn := NeZero.pos n
  refine le_trans (slice (S:=S) (event_meas A i p)
    (window_meas p.1 p.2 (measurableSet_Ioc (a:=start i) (b:=stop i)) (g.cap/n))
    hcost ?_ ?_) (mul_le_mul_of_nonneg_right (window_bound he measurableSet_Ioc
      (div_nonneg hc.le (Nat.cast_nonneg _))) hcost)
  · intro U V h
    simpa [Insert.window,mix,S,g] using (high A i p h).1
  intro U _
  refine le_trans ?_ (fixed_shift hn (e:=1) (by simpa using hshift) hp hk hd
    U (U p.1) (U p.2) (g.threshold-1))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro V h
  have ht := (high A i p h).2
  rw [show mix S (U,V) p.1 = U p.1 by simp [mix,S],
    show mix S (U,V) p.2 = U p.2 by simp [mix,S]] at ht
  exact ht

theorem pairs_mean (hshift : 2*(ScorePair.cell A).cap*|(n:ℝ)-m| ≤ n) :
    (∫ X, total (event A i) X ∂iid m) ≤ (m:ℝ)^2 * priceBound A i := by
  simpa [sq] using (total_bound (event_meas A i) (fun p => event_bound A i p hshift) 0).2


def overflow (m : ℕ) := {Y : Sample m | n < binCount Y (start i) (stop i)}

omit [NeZero n] in
theorem overflow_bound (hm : m * linearLaw.real (Ioc (start i) (stop i)) ≤ (n:ℝ)/4) :
    (iid m).real (overflow i m) ≤ exp (-(n/4:ℝ)) := by
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (hit_prob m (start i) (stop i) _ (by norm_num : (0:ℝ) < 2))
  intro Y hY
  have hh : (n:ℝ) ≤ binCount Y (start i) (stop i) :=
    Nat.cast_le.mpr (le_of_lt hY)
  have hl := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [log_inv] at hl
  change (n:ℝ)/4 ≤ Rate.tilt 2 _ _
  unfold Rate.tilt
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

theorem expected {f : Sample m → ℝ} {D : ℝ} (hd : 0 ≤ D) (hf : Integrable f (iid m))
    (h : ∀ᵐ Y ∂iid m, f Y ≤ (moving (velocity A 1 i) Y).card * D)
    (hm : m * linearLaw.real (Ioc (start i) (stop i)) ≤ (n:ℝ)/4)
    (hshift : 2*(ScorePair.cell A).cap*|(n:ℝ)-m| ≤ n) :
    (∫ Y, f Y ∂iid m) ≤
      ((ScorePair.cell A).limit * ((m:ℝ)^2 * priceBound A i) + exp (-(n/4:ℝ))*m)*D := by
  let B := overflow i m
  let W := B.indicator (fun _ => (m:ℝ))
  have hb : MeasurableSet B := measurableSet_lt measurable_const
    (PoissonGrid.count_meas measurable_const measurable_const)
  have hw : Integrable W (iid m) := (integrable_const _).indicator hb
  have ht : Integrable (total (event A i)) (iid m) :=
    integrable_finsetSum _ fun p _ => (integrable_const _).indicator (event_meas A i p)
  let L := ((ScorePair.cell A).limit:ℝ)
  have hl : 0 ≤ L := Nat.cast_nonneg _
  refine (integral_mono_ae hf (((ht.const_mul L).add hw).mul_const D) ?_).trans ?_
  · filter_upwards [h] with Y hy
    apply hy.trans
    apply mul_le_mul_of_nonneg_right _ hd
    by_cases he : Y ∈ B
    · have hp : 0 ≤ total (event A i) Y := Finset.sum_nonneg fun _ _ =>
        indicator_nonneg (fun _ _ => zero_le_one) _
      have hc : (moving (velocity A 1 i) Y).card ≤ m :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      simp only [Pi.add_apply,W,indicator_of_mem he]
      exact (Nat.cast_le.mpr hc).trans (le_add_of_nonneg_left (mul_nonneg hl hp))
    simp only [Pi.add_apply,W,indicator_of_notMem he,add_zero]
    exact support A i (le_of_not_gt he)
  simp only [Pi.add_apply]
  rw [integral_mul_const,integral_add (ht.const_mul L) hw,integral_const_mul]
  apply mul_le_mul_of_nonneg_right _ hd
  refine add_le_add (mul_le_mul_of_nonneg_left (pairs_mean A i hshift) hl) ?_
  unfold W
  rw [integral_indicator_const _ hb,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (overflow_bound i hm) (Nat.cast_nonneg _)


def factor (K : ℝ) := K^2 + (2*(radius (ScorePair.cell A).cap/n))^2

theorem short_point {K : ℝ}
    (hk : ∀ᵐ Y ∂iid m, ‖fderiv ℝ (velocity A 1 i) Y‖ ≤ K) :
    ∀ᵐ Y ∂iid m, energy (velocity A 1 i) Y ≤
      (moving (velocity A 1 i) Y).card * factor A K := by
  filter_upwards [hk,scheduled (m:=m) A 1 i,cover (m:=m) A 1 i] with Y hy hr hx
  obtain ⟨D,a,ha⟩ := hx
  refine energy_le (show Y ∈ fibre A 1 i D a from interior_subset ha).1 hr hy ?_
  intro j
  let g := ScorePair.cell A
  have hp := div_nonneg (radius_nonneg g.large) (Nat.cast_nonneg (α:=ℝ) n)
  let Z := localSample i Y
  change |max (-(radius g.cap/n)) (min (radius g.cap/n)
    (g.total Z (lower A.E i) (upper A.E i) (start i) (stop i) (Z,Y j)))| ≤ _
  exact abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hp) (min_le_left _ _)⟩


def base :=
  (ScorePair.cell A).limit * ((2*(n:ℝ))^2 * priceBound A i) + 8

theorem far {x y t : ℝ} (hx : 0 ≤ x) (ht : 1 ≤ t) (h : x ≤ t * |x-y|) :
    y*x ≤ 2*t^2*(y-x)^2 := by
  have ha := (le_abs_self (y-x)).trans (abs_sub_comm y x).le
  have hb := le_mul_of_one_le_left (abs_nonneg (x-y)) ht
  have hy : y ≤ 2*(t*|x-y|) := by linarith
  apply (mul_le_mul hy h hx (by positivity)).trans
  rw [show 2*(t*|x-y|)*(t*|x-y|) = 2*t^2*|x-y|^2 by ring,sq_abs]
  exact le_of_eq (by ring)

omit [NeZero n] in
theorem base_nonneg : 0 ≤ base A i := by
  have hp : 0 ≤ (ScorePair.cell A).cap := zero_le_one.trans (ScorePair.cell A).large
  unfold base priceBound Insert.cost
  positivity

theorem short_energy {K : ℝ}
    (hk : ∀ᵐ Y ∂iid m, ‖fderiv ℝ (velocity A 1 i) Y‖ ≤ K)
    (hm : linearLaw.real (Ioc (start i) (stop i)) ≤ 1/8) :
    (∫ Y, energy (velocity A 1 i) Y ∂iid m) ≤
      (base A i + 2*(2*(ScorePair.cell A).cap)^2/n*((m:ℝ)-n)^2) * factor A K := by
  let g := ScorePair.cell A
  have hd : 0 ≤ factor A K := by unfold factor; positivity
  have ht : 1 ≤ 2*g.cap := by linarith [g.large]
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hi := (Trace.moment_le A 1 i m).1
  by_cases h : 2*g.cap*|(n:ℝ)-m| ≤ n
  · have hmn : (m:ℝ) ≤ 2*n := by
      linarith [le_mul_of_one_le_left (abs_nonneg ((n:ℝ)-m)) ht,
        (abs_le.mp ((le_mul_of_one_le_left (abs_nonneg ((n:ℝ)-m)) ht).trans h)).1]
    have hsmall : m * linearLaw.real (Ioc (start i) (stop i)) ≤ (n:ℝ)/4 := by
      linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg m)]
    refine (expected A i hd hi (short_point A i hk) hsmall h).trans
      (mul_le_mul_of_nonneg_right (le_trans ?_ (le_add_of_nonneg_right (by positivity))) hd)
    unfold base
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hp : 0 ≤ (ScorePair.cell A).cap := zero_le_one.trans (ScorePair.cell A).large
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hmn _)
        (by unfold priceBound Insert.cost; positivity)
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp ((n:ℝ)/4)]
  have hfar := far hn.le ht (le_of_not_ge h)
  have hm' : (m:ℝ) ≤ 2*(2*g.cap)^2/n*((m:ℝ)-n)^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hn]
    exact hfar
  have hu : (∫ Y, energy (velocity A 1 i) Y ∂iid m) ≤ m * factor A K := by
    refine (integral_mono_ae hi (integrable_const ((m:ℝ)*factor A K)) ?_).trans_eq (by simp)
    filter_upwards [short_point A i hk] with Y hy
    exact hy.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))) hd)
  exact hu.trans (mul_le_mul_of_nonneg_right
    (hm'.trans (le_add_of_nonneg_left (base_nonneg A i))) hd)


open ProbabilityTheory

theorem weighted_energy {K : ℝ} (s : Finset ℕ)
    (hk : ∀ m : ℕ, ∀ᵐ Y ∂iid m, ‖fderiv ℝ (velocity A 1 i) Y‖ ≤ K)
    (hm : linearLaw.real (Ioc (start i) (stop i)) ≤ 1/8) :
    ∑ m ∈ s, MotionTest.weight n m *
      (∫ Y, energy (velocity A 1 i) Y ∂iid m) ≤
        (base A i + 2*(2*(ScorePair.cell A).cap)^2) * factor A K := by
  let Q := 2*(2*(ScorePair.cell A).cap)^2
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hw : HasSum (fun m => MotionTest.weight n m) 1 := by
    simpa only [MotionTest.weight,poissonMeasure_real_singleton] using
      hasSum_one_poissonMeasure (n:ℝ≥0)
  have hv : HasSum (fun m : ℕ => MotionTest.weight n m * ((m:ℝ)-n)^2) (n:ℝ) := by
    simpa only [MotionTest.weight,NNReal.coe_natCast] using Transfer.second (n:ℝ≥0)
  have hh := (((hw.mul_right (base A i)).add (hv.mul_right (Q/n))).mul_right (factor A K))
  rw [one_mul,mul_div_cancel₀ _ hn.ne'] at hh
  refine le_trans (b:=∑ m ∈ s, (MotionTest.weight n m * base A i +
      MotionTest.weight n m * ((m:ℝ)-n)^2 * (Q/n)) * factor A K) ?_ ?_
  · apply Finset.sum_le_sum
    intro m _
    refine (mul_le_mul_of_nonneg_left (short_energy A i (hk m) hm)
      (show 0 ≤ MotionTest.weight n m from measureReal_nonneg)).trans_eq ?_
    unfold Q
    ring
  refine (hh.summable.sum_le_tsum s ?_).trans_eq hh.tsum_eq
  intro m _
  have h1 : 0 ≤ MotionTest.weight n m := measureReal_nonneg
  have h2 := base_nonneg A i
  have h3 : 0 ≤ factor A K := by unfold factor; positivity
  dsimp [Q]
  positivity

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices.Sparse
