module
public import HistogramAIC.PathBound
import Mathlib.Tactic

/-! Parabolic Brownian optimisation on the expanding, nonlinear probability clock. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.Linear

abbrev Cut := Icc (1/10:ℚ) (9/10)
def x (t : Cut) : ℝ := t.val
def mid : Cut := ⟨1/2, by constructor <;> norm_num⟩
instance : Nonempty Cut := ⟨mid⟩
@[simp] theorem x_mid : x mid = 1/2 := by norm_num [x,mid]

theorem limits (t : Cut) : x t ∈ Icc (1/10:ℝ) (9/10) := by
  unfold x
  simpa using (show ((1/10 : ℚ) : ℝ) ≤ (t.val:ℝ) ∧ (t.val:ℝ) ≤ ((9/10 : ℚ) : ℝ) from
    ⟨Rat.cast_le.mpr t.property.1, Rat.cast_le.mpr t.property.2⟩)

def F (t : ℝ) := (t+t^2)/2
def time (a t : ℝ) := a * (F t - F (1/2))
def d (a t : ℝ) := a*(t-1/2)
theorem time_eq (a t : ℝ) : time a t = d a t * (1+(t-1/2)/2) := by
  unfold time F d
  ring

def payoff (p : Pair) (a t : ℝ) :=
  W p (time a t) - W p 0 - (d a t)^2/4

def window (a : ℝ) (p : Pair) := ⨆ t : Cut, payoff p a (x t)
def peak (p : Pair) := ⨆ u : ℝ, W p u - W p 0 - u^2/4
def constant := ∫ p, peak p ∂law

theorem window_meas (a : ℝ) : Measurable (window a) := by
  apply Measurable.iSup
  intro t
  have hw (u : ℝ) : Measurable (fun p => W p u) :=
    ((ContinuousMap.measurable_eval _).comp measurable_fst).add
      ((ContinuousMap.measurable_eval _).comp measurable_snd)
  exact ((hw _).sub (hw _)).sub_const _

theorem window_bdd (p : Pair) (a : ℝ) : BddAbove (range (fun t : Cut => payoff p a (x t))) := by
  have hc : Continuous (payoff p a) :=
    (((W_cont p).comp (show Continuous (time a) by unfold time F; fun_prop)).sub
      continuous_const).sub (by unfold d; fun_prop)
  exact (isCompact_Icc.image hc).bddAbove.mono (show _ ⊆ payoff p a '' Icc (1/10) (9/10)
    from by rintro _ ⟨t,rfl⟩; exact ⟨_,limits t,rfl⟩)

theorem window_ge (p : Pair) (a : ℝ) {t : ℝ} (ht : 1/10 < t) (ht' : t < 9/10) :
    payoff p a t ≤ window a p := by
  by_contra! h
  have hc : Continuous (payoff p a) :=
    (((W_cont p).comp (show Continuous (time a) by unfold time F; fun_prop)).sub
      continuous_const).sub (by unfold d; fun_prop)
  have he : {y | window a p < payoff p a y} ∩ Ioo (1/10) (9/10) ∈ 𝓝 t :=
    inter_mem (hc.continuousAt.tendsto.eventually_const_lt h) (Ioo_mem_nhds ht ht')
  obtain ⟨l,u,hlu,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp he
  obtain ⟨r,hrl,hru⟩ := exists_rat_btwn (hlu.1.trans hlu.2)
  have hr := hsub (show (r:ℝ) ∈ Ioo l u from ⟨hrl,hru⟩)
  let j : Cut := ⟨r,Rat.cast_le (K := ℝ) |>.mp (by simpa using hr.2.1.le),
    Rat.cast_le (K := ℝ) |>.mp (by simpa using hr.2.2.le)⟩
  exact (not_lt_of_ge (le_ciSup (f := fun j => payoff p a (x j)) (window_bdd p a) j)) hr.1

theorem window_nonneg (p : Pair) (a : ℝ) : 0 ≤ window a p := by
  have h := le_ciSup (f := fun j => payoff p a (x j)) (window_bdd p a) mid
  simpa [payoff,time,d,window] using h

def Controlled (p : Pair) := ∀ x, |W p x - W p 0| ≤ bound p + x^2/50

theorem payoff_le {p : Pair} (h : Controlled p) (a : ℝ) (t : Cut) :
    payoff p a (x t) ≤ bound p - d a (x t)^2/8 := by
  have ht := limits t
  have hl : time a (x t)^2 ≤ 4 * d a (x t)^2 := by
    rw [time_eq,mul_pow,mul_comm (4:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith [ht.1,ht.2, mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]
  unfold payoff
  linarith [(abs_le.mp (h (time a (x t)))).2,sq_nonneg (d a (x t))]

theorem window_dom (a : ℝ) : ∀ᵐ p ∂law, ‖window a p‖ ≤ bound p := by
  filter_upwards [W_bound] with p h
  rw [Real.norm_eq_abs,abs_of_nonneg (window_nonneg p a)]
  exact ciSup_le fun t => (payoff_le h a t).trans (sub_le_self _ (by positivity))

theorem window_int (a : ℝ) : Integrable (window a) law :=
  bound_int.mono' (window_meas a).aestronglyMeasurable (window_dom a)

theorem peak_bdd {p : Pair} (h : Controlled p) :
    BddAbove (range fun u => W p u - W p 0 - u^2/4) := by
  refine ⟨bound p,?_⟩
  rintro _ ⟨u,rfl⟩
  linarith [(abs_le.mp (h u)).2,sq_nonneg u]

theorem window_limit {p : Pair} (h : Controlled p) :
    Tendsto (fun a => window a p) atTop (𝓝 (peak p)) := by
  have hb := peak_bdd h
  have he (u : ℝ) : W p u - W p 0 - u^2/4 ≤ peak p :=
    le_ciSup (f := fun v => W p v - W p 0 - v^2/4) hb u
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro y hy
    obtain ⟨u,hu⟩ := exists_lt_of_lt_ciSup hy
    let t := fun a : ℝ => 1/2+u/a
    have ht : Tendsto t atTop (𝓝 (1/2)) := by
      simpa [t] using (tendsto_const_nhds (x := (1/2:ℝ))).add
        (((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)) |>.const_div_atTop u)
    have hd : Tendsto (fun a => d a (t a)) atTop (𝓝 u) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
      simp [d,t]; field_simp
    have ht' : Tendsto (fun a => time a (t a)) atTop (𝓝 u) := by
      simp_rw [time_eq]
      simpa using hd.mul (((ht.sub_const (1/2)).div_const 2).const_add 1)
    have hv : Tendsto (fun a => payoff p a (t a)) atTop
        (𝓝 (W p u - W p 0 - u^2/4)) :=
      (((W_cont p).continuousAt.tendsto.comp ht').sub_const _).sub ((hd.pow 2).div_const 4)
    filter_upwards [hv.eventually_const_lt hu, ht.eventually
      (Ioo_mem_nhds (by norm_num : (1/10:ℝ)<1/2) (by norm_num : (1/2:ℝ)<9/10))]
      with a ha hat
    exact ha.trans_le (window_ge p a hat.1 hat.2)
  · intro y hy
    let K := 8 * bound p + 1
    have hp : 0 ≤ peak p := by simpa using he 0
    have hK : 0 ≤ K := by unfold K; linarith [h 0,abs_nonneg (W p 0 - W p 0)]
    have ht : Tendsto (fun a : ℝ => peak p + K^3/a) atTop (𝓝 (peak p)) := by
      simpa using ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_div_atTop
        (K^3)).const_add (peak p)
    filter_upwards [ht.eventually_lt_const hy,eventually_gt_atTop (0:ℝ)] with a ha ha'
    refine lt_of_le_of_lt (ciSup_le ?_) ha
    intro t
    rcases le_total (payoff p a (x t)) 0 with h₀|h₀
    · exact h₀.trans (add_nonneg hp (by positivity))
    let v := d a (x t)
    have hv : v^2 ≤ 8*bound p := by linarith [payoff_le h a t]
    have hk : |v| ≤ K := by
      unfold K
      nlinarith [sq_nonneg (|v|-1),sq_abs v]
    have hu : time a (x t)^2/4 - v^2/4 ≤ K^3/a := by
      rw [le_div_iff₀ ha',time_eq]
      have id : ( (v * (1+(x t-1/2)/2))^2/4 - v^2/4)*a =
          v^3*((1+(x t-1/2)/4)/4) := by unfold v d; ring
      rw [id]
      have hl := limits t
      have h₁ := pow_le_pow_left₀ (abs_nonneg v) hk 3
      rw [← abs_pow] at h₁
      apply le_trans _ h₁
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith [hl.1,hl.2]))
    unfold payoff
    linarith [he (time a (x t))]

theorem window_mean {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => ∫ p, window (a n) p ∂law) atTop (𝓝 constant) :=
  tendsto_integral_of_dominated_convergence bound
    (fun _ => (window_meas _).aestronglyMeasurable) bound_int
    (fun _ => window_dom _) (W_bound.mono fun _ h => (window_limit h).comp ha)

end OracleCount.HistogramAIC.Linear
