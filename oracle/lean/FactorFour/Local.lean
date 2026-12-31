module
public import FactorFour.Gain
public import FactorFour.Taylor
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! The population loss near the best cuts: a positive quadratic form, and a global
quadratic lower bound. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.FactorFour
open GeneralPilot
variable {k n : ℕ} {w : ℝ} {s t : Fin (k+1) → ℝ} {f : ℝ → ℝ}

theorem BestCuts.mem (h : BestCuts f k w s) : s ∈ Cuts k w :=
  ⟨h.left,h.right,fun i => (h.wide i).le⟩

/-- Displacements that leave the end points in place. -/
def Moves (h : Fin (k+1) → ℝ) : Prop := h 0 = 0 ∧ h (Fin.last k) = 0

theorem Moves.smul {h : Fin (k+1) → ℝ} (hh : Moves h) (r : ℝ) : Moves (r • h) := by
  constructor <;> simp [hh.1,hh.2]

theorem moves_sub (hs : s ∈ Cuts k w) (ht : t ∈ Cuts k w) : Moves (t - s) := by
  constructor <;> simp [hs.1,hs.2.1,ht.1,ht.2.1]

/-- Set the end points of a displacement to zero. -/
def pin (h : Fin (k+1) → ℝ) (j : Fin (k+1)) : ℝ := if j = 0 ∨ j = Fin.last k then 0 else h j

theorem pin_moves (h : Fin (k+1) → ℝ) : Moves (pin h) := by constructor <;> simp [pin]
theorem pin_eq {h : Fin (k+1) → ℝ} (hh : Moves h) : pin h = h := by
  funext j
  unfold pin
  split_ifs with hj
  · rcases hj with rfl | rfl
    exacts [hh.1.symm,hh.2.symm]
  · rfl

theorem pin_norm (h : Fin (k+1) → ℝ) : ‖pin h‖ ≤ ‖h‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg h)).mpr fun j => ?_
  unfold pin
  split_ifs
  · simp
  · exact norm_le_pi_norm h j

/-- Cuts close to s are feasible. -/
theorem near_cuts (h0 : s 0 = 0) (h1 : s (Fin.last k) = 1)
    (hs : ∀ i : Fin k, w < s i.succ - s i.castSucc) :
    ∃ ρ > 0, ∀ h, Moves h → ‖h‖ < ρ → s + h ∈ Cuts k w := by
  have hv : ∀ᶠ h : Fin (k+1) → ℝ in 𝓝 0, ∀ i : Fin k, w < (s+h) i.succ - (s+h) i.castSucc := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous fun h : Fin (k+1) → ℝ => (s+h) i.succ - (s+h) i.castSucc := by fun_prop
    exact hc.continuousAt.eventually_const_lt (by simpa using hs i)
  obtain ⟨ρ,hρ,h⟩ := Metric.eventually_nhds_iff.mp hv
  refine ⟨ρ,hρ,fun v hv hn => ⟨?_,?_,fun i => (h (by simpa using hn) i).le⟩⟩
  · simp [h0,hv.1]
  · simp [h1,hv.2]

theorem near_mem (hb : BestCuts f k w s) :
    ∃ ρ > 0, ∀ h, Moves h → ‖h‖ < ρ → s + h ∈ Cuts k w := near_cuts hb.left hb.right hb.wide

/-- The reference loss is the smallest loss of any k-bin histogram, with any heights. -/
theorem BestCuts.smallest (hf : Density f) (hw : 0 < w) (hb : BestCuts f k w s)
    (ht : t ∈ Cuts k w) (c : Fin k → ℝ) : loss f (average f s) ≤ loss f (step t c) := by
  refine le_trans ?_ (average_best hw ht hf c)
  by_cases h : t = s
  · rw [h]
  · exact (hb.unique t ht h).le

/-- The loss as an explicit function of the cuts, up to a constant. -/
def energy (f : ℝ → ℝ) (t : Fin (k+1) → ℝ) : ℝ :=
  -∑ i : Fin k, (F f (t i.succ) - F f (t i.castSucc))^2 / (t i.succ - t i.castSucc)

theorem excess_energy (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) (ht : t ∈ Cuts k w) :
    excess f s t = energy f t - energy f s := by
  rw [excess,average_loss hf hw hs,average_loss hf hw ht,energy,energy]
  simp only [mass_eq hf hw.le hs,mass_eq hf hw.le ht,width]
  ring

theorem F_deriv (hf : Density f) (x : ℝ) : HasDerivAt (F f) (ext f x) x :=
  prim_deriv hf.h1.dens.cont x

theorem F_smooth (hf : Density f) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : ContDiffAt ℝ 2 (F f) x := by
  have h : ContDiffOn ℝ (1+1) (F f) (Ioo 0 1) := by
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun y _ => (F_deriv hf y).differentiableAt.differentiableWithinAt,by simp,?_⟩
    refine (hf.smooth.mono Ioo_subset_Icc_self).congr fun y hy => ?_
    rw [(F_deriv hf y).deriv,ext_eq (Ioo_subset_Icc_self hy)]
  exact (h.contDiffAt (isOpen_Ioo.mem_nhds hx)).of_le (by norm_num)

theorem inner (hw : 0 < w) (hs : s ∈ Cuts k w) {j : Fin (k+1)} (h0 : j ≠ 0)
    (h1 : j ≠ Fin.last k) : s j ∈ Ioo (0:ℝ) 1 := by
  have hm : StrictMono s := Fin.strictMono_iff_lt_succ.mpr fun i => by linarith [hs.2.2 i]
  exact ⟨hs.1.symm.trans_lt (hm (Fin.pos_iff_ne_zero.mpr h0)),
    (hm (Fin.lt_last_iff_ne_last.mpr h1)).trans_eq hs.2.1⟩

theorem energy_smooth (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) :
    ContDiffAt ℝ 2 (fun h => energy f (s + pin h)) 0 := by
  have hz : pin (0 : Fin (k+1) → ℝ) = 0 := pin_eq ⟨rfl,rfl⟩
  have hp (j : Fin (k+1)) : ContDiffAt ℝ 2 (fun h : Fin (k+1) → ℝ => (s + pin h) j) 0 := by
    simp only [Pi.add_apply,pin]
    split_ifs
    · exact contDiffAt_const
    · exact contDiffAt_const.add (ContDiff.contDiffAt (by fun_prop))
  have hF (j : Fin (k+1)) : ContDiffAt ℝ 2 (fun h : Fin (k+1) → ℝ => F f ((s + pin h) j)) 0 := by
    by_cases hj : j = 0 ∨ j = Fin.last k
    · simp only [Pi.add_apply,pin,hj,ite_true]
      exact contDiffAt_const
    · refine ContDiffAt.comp (g := F f) (0 : Fin (k+1) → ℝ) ?_ (hp j)
      rw [hz,add_zero]
      exact F_smooth hf (inner hw hs (fun h => hj (Or.inl h)) (fun h => hj (Or.inr h)))
  unfold energy
  refine (ContDiffAt.sum fun i _ => ?_).neg
  refine (((hF _).sub (hF _)).pow 2).div ((hp _).sub (hp _)) ?_
  rw [hz,add_zero]
  exact (width_pos hw hs i).ne'

/-- Second order expansion at the best cuts. -/
theorem expansion (hf : Density f) (hw : 0 < w) (hb : BestCuts f k w s) :
    ∃ Q : (Fin (k+1) → ℝ) → ℝ, Continuous Q ∧ (∀ (r : ℝ) h, Q (r • h) = r^2 * Q h) ∧
      (∀ h, Moves h → h ≠ 0 → 0 < Q h) ∧
      ∀ e > 0, ∃ ρ > 0, ∀ h, Moves h → ‖h‖ < ρ → |excess f s (s+h) - Q h| ≤ e*‖h‖^2 := by
  let Ψ := fun h => energy f (s + pin h)
  have hc : ContDiffAt ℝ 2 Ψ 0 := energy_smooth hf hw hb.mem
  have hz : pin (0 : Fin (k+1) → ℝ) = 0 := pin_eq ⟨rfl,rfl⟩
  have h0 : Ψ 0 = energy f s := by simp [Ψ,hz]
  obtain ⟨ρ,hρ,hn⟩ := near_mem hb
  have he (h : Fin (k+1) → ℝ) (hh : ‖h‖ < ρ) : excess f s (s + pin h) = Ψ h - Ψ 0 := by
    rw [h0,excess_energy hf hw hb.mem (hn _ (pin_moves h) ((pin_norm h).trans_lt hh))]
  have hmin : IsLocalMin Ψ 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : Fin (k+1) → ℝ) hρ] with h hh
    have hh' : ‖h‖ < ρ := by simpa using hh
    have h1 := he h hh'
    have h2 : 0 ≤ excess f s (s + pin h) := by
      by_cases heq : s + pin h = s
      · rw [heq,excess,sub_self]
      · exact sub_nonneg.mpr (hb.unique _ (hn _ (pin_moves h) ((pin_norm h).trans_lt hh')) heq).le
    linarith
  refine ⟨quad Ψ,quad_cont,quad_smul,fun v hv hv0 => ?_,fun e hpos => ?_⟩
  · have hc' := hb.curved v hv.1 hv.2 hv0
    have hev : (fun r : ℝ => loss f (average f (s + r • v))) =ᶠ[𝓝 0]
        fun r => Ψ (r • v) + (loss f (average f s) - energy f s) := by
      have hz : Tendsto (fun r : ℝ => ‖r • v‖) (𝓝 0) (𝓝 0) := by
        have : Continuous fun r : ℝ => ‖r • v‖ := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [hz.eventually_lt_const hρ] with r hr
      have := he (r • v) hr
      rw [pin_eq (hv.smul r),h0,excess] at this
      linarith
    rw [hev.iteratedDeriv_eq 2] at hc'
    have h2 : iteratedDeriv 2 (fun r : ℝ => Ψ (r • v) + (loss f (average f s) - energy f s)) 0 =
        iteratedDeriv 2 (fun r : ℝ => Ψ (r • v)) 0 := by
      simp only [iteratedDeriv_succ,iteratedDeriv_zero,deriv_add_const']
    rw [h2,second_line hc] at hc'
    linarith
  · obtain ⟨ρ',hρ',h⟩ := quad_approx hc hmin.fderiv_eq_zero hpos
    refine ⟨min ρ ρ',lt_min hρ hρ',fun v hv hlt => ?_⟩
    have := h v (hlt.trans_le (min_le_right _ _))
    rwa [← he v (hlt.trans_le (min_le_left _ _)),pin_eq hv] at this

theorem excess_cont (hf : Density f) (hw : 0 < w) (hs : s ∈ Cuts k w) :
    ContinuousOn (excess f s) (Cuts k w) := by
  have hF : Continuous (F f) := prim_cont hf.h1.dens.cont
  have : ContinuousOn (fun t => energy f t - energy f s) (Cuts k w) := by
    refine ContinuousOn.sub (ContinuousOn.neg (continuousOn_finsetSum _ fun i _ => ?_)) continuousOn_const
    refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) fun t ht => (width_pos hw ht i).ne'
  exact this.congr fun t ht => excess_energy hf hw hs ht

theorem cuts_compact (hw : 0 ≤ w) : IsCompact (Cuts k w) := by
  refine (isCompact_univ_pi fun _ : Fin (k+1) => isCompact_Icc (a := (0:ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun t ht j _ => mem01 hw ht j
  have : Cuts k w = {t | t 0 = 0} ∩ ({t | t (Fin.last k) = 1} ∩
      ⋂ i : Fin k, {t | w ≤ t i.succ - t i.castSucc}) := by ext t; simp [Cuts]
  rw [this]
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter ((isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)))

/-- A form that is positive on nonzero moves dominates the squared norm there. -/
theorem quad_lower {Q : (Fin (k+1) → ℝ) → ℝ} (hc : Continuous Q)
    (hs : ∀ (r : ℝ) h, Q (r • h) = r^2 * Q h) (hp : ∀ h, Moves h → h ≠ 0 → 0 < Q h) :
    ∃ c > 0, ∀ h, Moves h → c * ‖h‖^2 ≤ Q h := by
  let S := Metric.sphere (0 : Fin (k+1) → ℝ) 1 ∩ {h | h 0 = 0 ∧ h (Fin.last k) = 0}
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))
  have hpos : ∀ h ∈ S, 0 < Q h := fun h hh => hp h hh.2 (by
    rintro rfl; simpa using hh.1)
  obtain ⟨c,hc0,hcS⟩ : ∃ c > 0, ∀ h ∈ S, c ≤ Q h := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1,one_pos,by simp [he]⟩
    · obtain ⟨x,hx,hm⟩ := hS.exists_isMinOn hne hc.continuousOn
      exact ⟨Q x,hpos x hx,fun h hh => hm hh⟩
  refine ⟨c,hc0,fun h hh => ?_⟩
  rcases eq_or_ne h 0 with rfl | h0
  · have := hs 0 (0 : Fin (k+1) → ℝ)
    simp at this
    simp [this]
  have hn : 0 < ‖h‖ := norm_pos_iff.mpr h0
  have h1 := hcS (‖h‖⁻¹ • h) ⟨by simp [norm_smul,hn.ne'],hh.smul _⟩
  rw [hs,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity)] at h1
  exact h1

theorem coercive (hf : Density f) (hw : 0 < w) (hb : BestCuts f k w s) :
    ∃ c, Coercive f k w s c := by
  obtain ⟨Q,h1,h2,h3,h4⟩ := expansion hf hw hb
  obtain ⟨c,hc,hq⟩ := quad_lower h1 h2 h3
  obtain ⟨ρ,hρ,ha⟩ := h4 (c/2) (by positivity)
  let S := Cuts k w ∩ {t | ρ ≤ ‖t - s‖}
  have hS : IsCompact S := (cuts_compact hw.le).inter_right (isClosed_le (by fun_prop) (by fun_prop))
  obtain ⟨d,hd,hdS⟩ : ∃ d > 0, ∀ t ∈ S, d ≤ excess f s t := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1,one_pos,by simp [he]⟩
    · obtain ⟨x,hx,hm⟩ := hS.exists_isMinOn hne ((excess_cont hf hw hb.mem).mono inter_subset_left)
      refine ⟨excess f s x,sub_pos.mpr (hb.unique x hx.1 ?_),fun h hh => hm hh⟩
      rintro rfl
      have : ρ ≤ ‖x-x‖ := hx.2
      rw [sub_self,norm_zero] at this
      linarith
  refine ⟨min (c/2) d,lt_min (by positivity) hd,fun t ht => ?_⟩
  rcases lt_or_ge ‖t-s‖ ρ with h | h
  · have hm := moves_sub hb.mem ht
    have a := (abs_le.mp (ha _ hm h)).1
    rw [add_sub_cancel] at a
    have b := hq _ hm
    have := mul_le_mul_of_nonneg_right (min_le_left (c/2) d) (sq_nonneg ‖t-s‖)
    linarith
  · have h1 : ‖t-s‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => by
      have a := mem01 hw.le ht j
      have b := mem01 hw.le hb.mem j
      rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]; constructor <;> linarith [a.1,a.2,b.1,b.2]
    have h2 : ‖t-s‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
    have h3 := mul_le_mul (min_le_right (c/2) d) h2 (sq_nonneg _) hd.le
    linarith [hdS t ⟨ht,h⟩]

end OracleCount.FactorFour
