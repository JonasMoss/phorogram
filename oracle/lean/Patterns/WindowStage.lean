module
public import Patterns.WindowProfile
public import Patterns.WindowShift
import Mathlib.Tactic

/-! # Activate just one target tree at old leaves

See oracle/notes/split-patterns.md, section 7.2. Work in physical
coordinates. Stage n may graft the target at any old leaf contained
in one of the first n windows. This restricted choice is enough to
compare the unrestricted optima and avoids pruning mixed trees.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open MeasureTheory ProbabilityTheory Filter Set Grouping Real
open OracleCount.Penalised.Local
open scoped NNReal Topology

variable {ι κ : Type} {S : ι → Pattern} {T : κ → Pattern} {u : PTree T}
    {l r L c η ε g a s : ℝ} {w v : ℝ → ℝ} {n : ℕ}

def center (n : ℕ) : ℝ := 12*n+6

def Active (n : ℕ) (l r : ℝ) := ∃ j < n, center j - 1 ≤ l ∧ r ≤ center j + 1

open Classical in
def offer (u : PTree T) (n : ℕ) (w : ℝ → ℝ) (l r : ℝ) : ℝ :=
  if Active n l r then min (bill 1 w l r) (u.fold (bill 1 w) l r) else bill 1 w l r

def stage (S : ι → Pattern) (u : PTree T) (n : ℕ) (w : ℝ → ℝ) (l r : ℝ) :=
  ⨅ t : PTree S, t.fold (offer u n w) l r

theorem offer_nonneg : 0 ≤ offer u n w l r := by
  have hp : 0 ≤ bill 1 w l r := by unfold bill; positivity
  unfold offer
  split
  · exact le_min hp (Grouping.cost_nonneg one_pos _ _ _)
  · exact hp

theorem offer_le : offer u n w l r ≤ bill 1 w l r := by
  unfold offer
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem offer_decr : offer u (n+1) w l r ≤ offer u n w l r := by
  by_cases h : Active n l r
  · obtain ⟨j,hj,hb⟩ := h
    simp [offer,show Active n l r from ⟨j,hj,hb⟩,
      show Active (n+1) l r from ⟨j,by omega,hb⟩]
  · rw [show offer u n w l r = bill 1 w l r by simp [offer,h]]
    exact offer_le

theorem fold_offer_nonneg (t : PTree S) : 0 ≤ t.fold (offer u n w) l r := by
  induction t generalizing l r with
  | leaf => exact offer_nonneg
  | node i d ih =>
    rw [PTree.fold]
    exact Finset.sum_nonneg fun j _ => ih j

theorem stage_nonneg : 0 ≤ stage S u n w l r :=
  le_ciInf fold_offer_nonneg

theorem stage_le (t : PTree S) : stage S u n w l r ≤ t.fold (offer u n w) l r :=
  ciInf_le ⟨0,forall_mem_range.mpr fold_offer_nonneg⟩ t

theorem stage_decr : stage S u (n+1) w l r ≤ stage S u n w l r := by
  apply le_ciInf
  intro t
  exact (stage_le t).trans (t.fold_order fun _ _ => offer_decr)

theorem stage_zero : stage S u 0 w l r = localOpt S 1 l r w := by
  have h : offer u 0 w = bill 1 w := by funext x y; simp [offer,Active]
  simp only [stage,h,localOpt]

theorem stage_cut (i : ι) :
    stage S u n w l r ≤ ∑ j : Fin (S i).k,
      stage S u n w ((S i).knot l r j) ((S i).knot l r (j+1)) := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hk : 0 < ((S i).k:ℝ) := Nat.cast_pos.mpr (S i).kpos
  choose d hd using fun j : Fin (S i).k => exists_lt_of_ciInf_lt
    (show stage S u n w ((S i).knot l r j) ((S i).knot l r (j+1)) < _ from
      lt_add_of_pos_right _ (div_pos hδ hk))
  refine (stage_le (.node i d)).trans ?_
  rw [PTree.fold]
  refine ((Finset.sum_le_sum fun j _ => (hd j).le).trans_eq ?_)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ hk.ne']

theorem stage_graft (t : PTree S) : stage S u n w l r ≤ t.fold (stage S u n w) l r := by
  induction t generalizing l r with
  | leaf => exact le_rfl
  | node i d ih =>
    rw [PTree.fold]
    exact (stage_cut i).trans (Finset.sum_le_sum fun j _ => ih j)

/-- Relabel each old node by the corresponding new pattern. -/
theorem unrestricted_le (sub : range S ⊆ range T) :
    localOpt T 1 l r w ≤ stage S u n w l r := by
  have cut (i : ι) (x y : ℝ) : localOpt T 1 x y w ≤
      ∑ j : Fin (S i).k, localOpt T 1 ((S i).knot x y j) ((S i).knot x y (j+1)) w := by
    obtain ⟨k,hk⟩ := sub (mem_range_self i)
    have h := stage_cut (S := T) (l := x) (r := y) (n := 0) (u := u) (w := w) k
    simp only [stage_zero] at h
    rw [← hk]
    exact h
  apply le_ciInf
  intro t
  induction t generalizing l r with
  | leaf =>
    rw [PTree.fold,offer]
    have h : localOpt T 1 l r w ≤ bill 1 w l r := local_le one_pos .leaf
    split
    · exact le_min h (local_le one_pos u)
    · exact h
  | node i d ih =>
    rw [PTree.fold]
    exact (cut i l r).trans (Finset.sum_le_sum fun j _ => ih j)

variable [Finite ι]

theorem stage_measurable (S : ι → Pattern) (u : PTree T) (n : ℕ) (l r : ℝ) :
    Measurable (fun w => stage S u n w l r) := by
  have hu (x y : ℝ) : Measurable fun w => u.fold (bill 1 w) x y := by
    induction u generalizing x y with
    | leaf => simp only [PTree.fold,bill]; fun_prop
    | node i d ih => simp only [PTree.fold]; exact Finset.measurable_fun_sum _ fun j _ => ih j _ _
  apply Measurable.iInf
  intro t
  induction t generalizing l r with
  | leaf =>
    simp only [PTree.fold,offer]
    by_cases h : Active n l r
    · simp only [ite_eq_left h]
      exact Measurable.min (by unfold bill; fun_prop) (hu l r)
    · simp only [ite_eq_right h,bill]; fun_prop
  | node i d ih => simp only [PTree.fold]; exact Finset.measurable_fun_sum _ fun j _ => ih j _ _

#print axioms unrestricted_le
#print axioms stage_measurable

abbrev trajectory (W : Path) := path motion W

theorem trajectory_measurable : Measurable trajectory :=
  measurable_pi_iff.mpr fun _ => ContinuousMap.measurable_eval _

theorem stage_int (S : ι → Pattern) (u : PTree T) (n : ℕ) (L : ℝ) :
    Integrable (fun W => stage S u n (trajectory W) 0 L) wiener := by
  have hi : Integrable (fun W => bill 1 (trajectory W) 0 L) wiener :=
    (integrable_const _).add ((((wiener_brownian.hasLaw_sub L.toNNReal
      (0:ℝ).toNNReal).hasGaussianLaw.memLp_two.integrable_sq).div_const _).div_const _)
  apply hi.mono' ((stage_measurable S u n 0 L).comp trajectory_measurable).aestronglyMeasurable
  filter_upwards with W
  simp only [Function.comp_apply,Real.norm_of_nonneg stage_nonneg]
  exact (stage_le .leaf).trans offer_le

theorem physical_mean (S : ι → Pattern) (hL : 0 < L) :
    (∫ W, localOpt S 1 0 L (trajectory W) ∂wiener) = L * meanCost S motion wiener L := by
  have hb : IsBrownianReal motion wiener := wiener_brownian
  have hs := scaledPath_aemeasurable hb le_rfl hL (s := 0)
  have hm : Measurable (fun W => optimum S L (trajectory W)) :=
    (local_measurable S L 0 1).comp trajectory_measurable
  have hi := integral_map hs (hm.aestronglyMeasurable)
  rw [scaledPath_map hb le_rfl hL] at hi
  unfold meanCost
  rw [show (∫ W, optimum S L (path motion W) ∂wiener) = _ from hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [scaledPath_ae hb (s := 0) le_rfl hL] with W hw
  have hh (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      trajectory W (0+(L-0)*x) - trajectory W 0 =
      √(L-0) * trajectory (scaledPath motion 0 L W) x := by
    simp only [trajectory,path,motion,sub_zero,coe_toNNReal _ hx.1,hw x hx.1,
      mul_div_cancel₀ _ (sqrt_pos.mpr hL).ne']
  rw [scale_opt S 1 hL hh,sub_zero,one_mul]

#print axioms physical_mean

/-- A gain on activating one more block. The path is in physical units. -/
def saves (S : ι → Pattern) (u : PTree T) (n : ℕ) (L g : ℝ) : Set (ℝ → ℝ) :=
  {w | g ≤ stage S u n w 0 L - stage S u (n+1) w 0 L}

theorem saves_measurable : MeasurableSet (saves S u n L g) :=
  measurableSet_le measurable_const
    ((stage_measurable _ _ _ _ _).sub (stage_measurable _ _ _ _ _))

def Trials (S : ι → Pattern) (u : PTree T) (g q : ℝ) : Prop :=
  ∀ (L : ℝ) (n : ℕ), 12*((n:ℝ)+1) ≤ L →
    q ≤ wiener.real (trajectory ⁻¹' saves S u n L g)

def expected (S : ι → Pattern) (u : PTree T) (n : ℕ) (L : ℝ) :=
  ∫ W, stage S u n (trajectory W) 0 L ∂wiener

variable {q : ℝ}

theorem telescope_gain (hg : 0 < g) (h : Trials S u g q) (hn : 12*(n:ℝ) ≤ L) :
    (n:ℝ)*q*g ≤ expected S u 0 L - expected S u n L := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at hn ⊢
    have he := (saves_measurable (S := S) (u := u) (n := n) (L := L) (g := g)).preimage trajectory_measurable
    let E := trajectory ⁻¹' saves S u n L g
    have step : (∫ W, E.indicator (fun _ => g) W ∂wiener) ≤
        expected S u n L - expected S u (n+1) L := by
      unfold expected
      rw [← integral_sub (stage_int _ _ _ _) (stage_int _ _ _ _)]
      apply integral_mono ((integrable_const _).indicator he)
        ((stage_int _ _ _ _).sub (stage_int _ _ _ _))
      intro W
      by_cases hw : W ∈ E
      · rw [indicator_of_mem hw]
        exact hw
      · rw [indicator_of_notMem hw]
        exact sub_nonneg.mpr stage_decr
    rw [integral_indicator_const _ he,smul_eq_mul] at step
    have gain := (mul_le_mul_of_nonneg_right (h L n hn) hg.le).trans step
    linarith only [gain,ih (by linarith)]

variable [Finite κ]

theorem mean_gain (sub : range S ⊆ range T) (hg : 0 < g) (hq : 0 < q)
    (h : Trials S u g q) (hl : 24 ≤ L) :
    q*g/24 ≤ meanCost S motion wiener L - meanCost T motion wiener L := by
  have hL : 0 < L := by linarith
  let n := ⌊L/12⌋₊
  have hn : 12*(n:ℝ) ≤ L := by linarith [show (n:ℝ) ≤ L/12 from Nat.floor_le (by positivity)]
  have hn' : L/24 ≤ (n:ℝ) := by
    linarith [show L/12 < (n:ℝ)+1 from Nat.lt_floor_add_one _]
  have hi : expected T u 0 L ≤ expected S u n L := by
    apply integral_mono (stage_int _ _ _ _) (stage_int _ _ _ _)
    intro W
    dsimp only
    rw [stage_zero]
    exact unrestricted_le sub
  have bound := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn' hq.le) hg.le).trans
    ((telescope_gain hg h hn).trans (sub_le_sub_left hi _))
  simp only [expected,stage_zero,physical_mean _ hL] at bound
  apply le_of_mul_le_mul_left _ hL
  linarith only [bound]

variable [Nonempty ι] {P Q : ℝ → ℝ}

/-- A uniform one-block probability gives a uniform profile gap.
Only a period of the smaller menu is needed. -/
theorem profile_gain (sub : range S ⊆ range T) (hp : Profile S P) (hr : Profile T Q)
    (hg : 0 < g) (hq : 0 < q) (h : Trials S u g q) (x : ℝ) :
    Q x ≤ P x - q*g/24 := by
  let i := Classical.arbitrary ι
  let j : Fin (S i).k := ⟨0,(S i).kpos⟩
  let d := -log ((S i).p j)
  have hd : 0 < d := neg_pos.mpr (log_neg ((S i).pos j) ((S i).p_lt j))
  have hpd : Function.Periodic P d := hp.periods _ (AddSubgroup.subset_closure ⟨i,j,rfl⟩)
  have hqd : Function.Periodic Q d := by
    obtain ⟨k,hk⟩ := sub (mem_range_self i)
    apply hr.periods _ (AddSubgroup.subset_closure ⟨k,?_⟩)
    rw [hk]
    exact ⟨j,rfl⟩
  let D := fun n : ℕ => exp (x + n*d)
  have hD : Tendsto D atTop atTop := tendsto_exp_atTop.comp
    (tendsto_atTop_add_const_left _ x (tendsto_natCast_atTop_atTop.atTop_mul_const hd))
  have diff := (mean_profile hp hD).sub (mean_profile hr hD)
  have hle : q*g/24 - P x + Q x ≤ 0-0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds diff ?_
    filter_upwards [hD.eventually_ge_atTop 24] with n hn
    have hb := mean_gain sub hg hq h hn
    dsimp only [D]
    rw [log_exp,hpd.nat_mul n x,hqd.nat_mul n x]
    unfold D at hb
    linarith
  linarith

#print axioms telescope_gain
#print axioms profile_gain

end OracleCount.Patterns.Window
