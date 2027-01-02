module
public import FactorFour.Local
public import FactorFour.Noise
import Mathlib.Tactic

/-! Brownian motion minus the excess loss, over a small window around the best cuts. As the
scale grows its supremum tends to that of Brownian motion minus a quadratic form. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot HistogramAIC.Linear
variable {k : ℕ} {w η a : ℝ} {s : Fin (k+1) → ℝ} {P : Problem k} {Q : (Fin (k+1) → ℝ) → ℝ}

/-- A window around s in which cuts are feasible and different cuts stay apart. -/
structure Room (k : ℕ) (w : ℝ) (s : Fin (k+1) → ℝ) (η : ℝ) : Prop where
  pos : 0 < η
  mem : ∀ h, Moves h → ‖h‖ ≤ η → s + h ∈ Cuts k w
  apart : ∀ i j, i < j → s i + η ≤ s j - η

theorem exists_room {D : (Fin (k+1) → ℝ) → ℝ} (hw : 0 < w) (hb : BestFor D w s) : ∃ η, Room k w s η := by
  obtain ⟨ρ,hρ,h⟩ := near_mem hb
  have hs := hb.mem
  refine ⟨min (ρ/2) (w/2),lt_min (by positivity) (by positivity),fun v hv hn => h v hv ?_,?_⟩
  · linarith [hn.trans (min_le_left _ _)]
  · intro i j hij
    have hi : i ≠ Fin.last k := (hij.trans_le (Fin.le_last j)).ne
    have h1 := hs.2.2 (i.castPred hi)
    have h2 : (i.castPred hi).succ ≤ j := by
      exact Fin.castSucc_lt_iff_succ_le.mp (by simpa using hij)
    have h3 := mono hw.le hs h2
    simp only [Fin.castSucc_castPred] at h1
    linarith [min_le_right (ρ/2) (w/2)]

/-- Rational displacements in the window. -/
def Loc (k : ℕ) (η : ℝ) :=
  {h : Fin (k+1) → ℚ // Moves (fun j => (h j:ℝ)) ∧ ‖fun j => (h j:ℝ)‖ ≤ η}
instance : Countable (Loc k η) := by unfold Loc; infer_instance
def disp (h : Loc k η) : Fin (k+1) → ℝ := fun j => (h.val j:ℝ)
def zeroLoc (hη : 0 ≤ η) : Loc k η :=
  ⟨0,by simp [Moves],by
    have : (fun j : Fin (k+1) => (((0 : Fin (k+1) → ℚ) j : ℚ):ℝ)) = 0 := by funext j; simp
    rw [this,norm_zero]; exact hη⟩
@[simp] theorem disp_zero (hη : 0 ≤ η) : disp (k := k) (zeroLoc hη) = 0 := by
  funext j; simp [disp,zeroLoc]

def payoff (P : Problem k) (a : ℝ) (p : Paths k) (h : Fin (k+1) → ℝ) : ℝ :=
  ∑ j, P.coef j * B (p j) (a * (F P.f (P.s j + h j) - F P.f (P.s j))) - a^2 * excess P (P.s+h)

def limitValue (P : Problem k) (Q : (Fin (k+1) → ℝ) → ℝ) (p : Paths k)
    (u : Fin (k+1) → ℝ) : ℝ := ∑ j, P.coef j * B (p j) (ext P.f (P.s j) * u j) - Q u

def window (P : Problem k) (η a : ℝ) (p : Paths k) : ℝ :=
  ⨆ h : Loc k η, payoff P a p (disp h)

def peak (P : Problem k) (Q : (Fin (k+1) → ℝ) → ℝ) (p : Paths k) : ℝ :=
  ⨆ u : {u : Fin (k+1) → ℝ // Moves u}, limitValue P Q p u.val

theorem payoff_meas (a : ℝ) (h : Fin (k+1) → ℝ) : Measurable fun p => payoff P a p h :=
  (Finset.measurable_fun_sum _ fun j _ =>
    ((B_meas _).comp (measurable_pi_apply j)).const_mul _).sub_const _

theorem window_meas (a : ℝ) : Measurable (window P η a) :=
  Measurable.iSup fun _ => payoff_meas _ _

theorem excess_self : excess P P.s = 0 := sub_self _

theorem payoff_zero (a : ℝ) (p : Paths k) : payoff P a p 0 = 0 := by
  simp [payoff,excess_self]

/-- One integrable bound at every scale. -/
def Tame (P : Problem k) (η d D : ℝ) (p : Paths k) : Prop :=
  0 ≤ D ∧ ∀ a h, Moves h → ‖h‖ ≤ η → payoff P a p h ≤ D - d * (a * ‖h‖)^2

theorem exists_tame (hf : Density P.f) {c : ℝ} (hc : Coercive P w c) (hη : Room k w P.s η) :
    ∃ d > 0, ∃ D : Paths k → ℝ, Integrable D (paths k) ∧ ∀ᵐ p ∂paths k, Tame P η d (D p) p := by
  obtain ⟨M,hM,hl⟩ := F_lip hf
  let S := ∑ j, |P.coef j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let e := c/(2*M^2*(S+1))
  have he : 0 < e := by have := hc.1; positivity
  obtain ⟨D,hD,hb⟩ := path_bound he
  refine ⟨c/2,half_pos hc.1,fun p => ∑ j, |P.coef j| * |D (p j)|,?_,?_⟩
  · exact integrable_finsetSum _ fun j _ =>
      ((eval_mp j).integrable_comp_of_integrable hD.abs).const_mul _
  have hall : ∀ᵐ p ∂paths k, ∀ j, ∀ x, |B (p j) x| ≤ D (p j) + e*x^2 :=
    ae_all_iff.mpr fun j => (eval_mp j).quasiMeasurePreserving.ae hb
  filter_upwards [hall] with p hp
  refine ⟨Finset.sum_nonneg fun j _ => by positivity,fun a h hh hn => ?_⟩
  have h1 (j : Fin (k+1)) : P.coef j * B (p j) (a * (F P.f (P.s j + h j) - F P.f (P.s j))) ≤
      |P.coef j| * |D (p j)| + |P.coef j| * (e*(M^2*(a*‖h‖)^2)) := by
    rw [← mul_add]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((hp j _).trans (add_le_add (le_abs_self _)
      (mul_le_mul_of_nonneg_left ?_ he.le))) (abs_nonneg _)
    have h2 : |F P.f (P.s j + h j) - F P.f (P.s j)| ≤ M*‖h‖ := by
      have := hl (P.s j + h j) (P.s j)
      rw [add_sub_cancel_left] at this
      exact this.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm h j) hM.le)
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs] at h3
    rw [mul_pow]
    linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg a)]
  have h2 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j
  rw [Finset.sum_add_distrib,← Finset.sum_mul] at h2
  have h3 : S * (e*(M^2*(a*‖h‖)^2)) ≤ c/2*(a*‖h‖)^2 := by
    have : S*(e*M^2) ≤ c/2 := by
      have : S*(e*M^2) = (c/2)*(S/(S+1)) := by unfold e; field_simp
      rw [this]
      exact mul_le_of_le_one_right (half_pos hc.1).le ((div_le_one (by positivity)).mpr (by linarith))
    linarith [mul_le_mul_of_nonneg_right this (sq_nonneg (a*‖h‖))]
  have h4 := hc.2 _ (hη.mem h hh hn)
  rw [add_sub_cancel_left] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg a)
  unfold payoff
  change _ ≤ (∑ j, |P.coef j| * |D (p j)|) + S * _ at h2
  nlinarith

theorem Tame.le {d D : ℝ} {p : Paths k} (h : Tame P η d D p) (hd : 0 < d) (a : ℝ)
    (x : Loc k η) : payoff P a p (disp x) ≤ D :=
  (h.2 a _ x.2.1 x.2.2).trans (sub_le_self _ (by positivity))

theorem Tame.bdd {d D : ℝ} {p : Paths k} (h : Tame P η d D p) (hd : 0 < d) (a : ℝ) :
    BddAbove (range fun x : Loc k η => payoff P a p (disp x)) :=
  ⟨D,by rintro _ ⟨x,rfl⟩; exact h.le hd a x⟩

theorem window_nonneg {d D : ℝ} {p : Paths k} (h : Tame P η d D p) (hd : 0 < d)
    (hη : 0 ≤ η) (a : ℝ) : 0 ≤ window P η a p := by
  have := le_ciSup (h.bdd hd a) (zeroLoc hη)
  simpa [payoff_zero,window] using this

theorem window_le {d D : ℝ} {p : Paths k} (h : Tame P η d D p) (hd : 0 < d)
    (hη : 0 ≤ η) (a : ℝ) : window P η a p ≤ D :=
  have : Nonempty (Loc k η) := ⟨zeroLoc hη⟩
  ciSup_le fun x => h.le hd a x

/-- Rational displacements suffice. -/
theorem window_ge (hf : Density P.f) (hD : ContinuousOn P.D (Cuts k w)) (hη : Room k w P.s η)
    {d D : ℝ} {p : Paths k} (ht : Tame P η d D p) (hd : 0 < d) (a : ℝ)
    {h : Fin (k+1) → ℝ} (hh : Moves h) (hn : ‖h‖ < η) :
    payoff P a p h ≤ window P η a p := by
  by_contra! hlt
  have hp : Continuous (pin : (Fin (k+1) → ℝ) → Fin (k+1) → ℝ) := by
    refine continuous_pi fun j => ?_
    unfold pin
    split_ifs <;> fun_prop
  have hF : Continuous (F P.f) := prim_cont hf.h1.dens.cont
  have hc : ContinuousOn (fun v => payoff P a p (pin v)) (Metric.ball 0 η) := by
    unfold payoff
    refine ContinuousOn.sub (Continuous.continuousOn ?_) (ContinuousOn.const_mul
      ((hD.sub continuousOn_const).comp (continuous_const.add hp).continuousOn fun v hv => ?_) _)
    · refine continuous_finsetSum _ fun j _ => continuous_const.mul ((B_cont _).comp ?_)
      have := (continuous_apply j).comp hp
      simp only [Function.comp_def] at this
      fun_prop
    · exact hη.mem _ (pin_moves v) ((pin_norm v).trans (by simpa using (mem_ball_zero_iff.mp hv).le))
  have ho : IsOpen (Metric.ball (0 : Fin (k+1) → ℝ) η ∩
      (fun v => payoff P a p (pin v)) ⁻¹' Ioi (window P η a p)) :=
    hc.isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi
  have hdense : DenseRange (fun q : Fin (k+1) → ℚ => fun j => (q j:ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨q,hq1,hq2⟩ := hdense.exists_mem_open ho ⟨h,by simpa using hn,by simpa [pin_eq hh] using hlt⟩
  let r : Fin (k+1) → ℚ := fun j => if j = 0 ∨ j = Fin.last k then 0 else q j
  have hr : (fun j => (r j:ℝ)) = pin fun j => (q j:ℝ) := by
    funext j; unfold r pin; split_ifs <;> simp
  let x : Loc k η := ⟨r,hr ▸ pin_moves _,hr ▸ (pin_norm _).trans (by simpa using (mem_ball_zero_iff.mp hq1).le)⟩
  have hx : disp x = pin fun j => (q j:ℝ) := hr
  have h1 := le_ciSup (ht.bdd hd a) x
  rw [hx] at h1
  exact absurd h1 (not_le.mpr hq2)

end OracleCount.FactorFour
