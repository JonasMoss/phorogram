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

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short.ScorePair.MotionTest.Choices.Sparse
