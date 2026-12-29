module
public import HistogramAIC.LikelihoodSnap
import Mathlib.Tactic

/-! Uniform one-sample calibration. See oracle/notes/likelihood-count.md,
"Consistency of the random correction". -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean

variable {n : ℕ} [NeZero n] {c M : ℝ}

def windowAt (c M : ℝ) (n j : ℕ) : Prop :=
  c*scale n ≤ (j+1:ℕ) ∧ ((j+1:ℕ):ℝ) ≤ M*scale n

theorem window_lower (hc : 0 < c) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop, let n := m+1
      ∀ j, windowAt c M n j → δ*root n ≤ perfect n j := by
  obtain ⟨δ,_,hd,_,h⟩ := moving_of_grid (M:=M) (Grid.comparison hc Grid.snap)
  refine ⟨δ,hd,?_⟩
  filter_upwards [h] with m hm
  intro n j hj
  obtain ⟨b,_,hb,ht⟩ := hm j hj.1 hj.2
  rw [perfect_eq]
  linarith

/-- One random majorant for the whole count window. -/
def SmallOn (c M : ℝ) (f : ∀ n : ℕ, [NeZero n] → ℕ → Sample n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, let n := m+1
    ∃ B : Sample n → ℝ, Integrable B (iid n) ∧
      (∫ X, B X ∂iid n) ≤ ε*root n ∧
      ∀ᵐ X ∂iid n, 0 ≤ B X ∧ ∀ j, windowAt c M n j → |f n j X| ≤ B X

/-- Zero padding makes the maximum well defined even for empty windows. -/
def worst (c M : ℝ) (X : Sample n) : ℝ := by
  classical
  exact (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (NeZero.ne n))
    fun j => if windowAt c M n j then |estimate j X / perfect n j - 1| else 0

theorem worst_meas : Measurable (worst (n:=n) c M) := by
  classical
  let f (j : ℕ) : Sample n → ℝ :=
    if windowAt c M n j then fun X => |estimate j X / perfect n j - 1| else fun _ => 0
  have hm : Measurable ((Finset.range n).sup'
      (Finset.nonempty_range_iff.mpr (NeZero.ne n)) f) := by
    apply Finset.measurable_sup'
    intro j _
    unfold f
    split
    · simp only [← Real.norm_eq_abs]; exact (((meas_estimate j).div_const _).sub_const _).norm
    exact measurable_const
  convert hm using 1
  ext X
  simp only [worst, Finset.sup'_apply, f, ite_apply]

theorem worst_nonneg (X : Sample n) : 0 ≤ worst c M X := by
  classical
  unfold worst
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_range.mpr (NeZero.pos n)))
  split <;> simp

theorem consistency_of_small (hc : 0 < c)
    (h : SmallOn c M (fun n _ j X => estimate j X - perfect n j)) :
    Tendsto (fun m : ℕ => ∫ X, worst c M X ∂iid (m+1)) atTop (𝓝 0) := by
  obtain ⟨δ,hd,hl⟩ := window_lower hc M
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hl,h (ε/2*δ) (by positivity)] with m hm hb
  let n := m+1
  obtain ⟨B,hi,hu,ha⟩ := hb
  have hr : 0 < root n := by unfold root n; positivity
  have hp := mul_pos hd hr
  have bound : ∀ᵐ X ∂iid n, ‖worst c M X‖ ≤ B X / (δ*root n) := by
    filter_upwards [ha] with X hx
    rw [Real.norm_eq_abs,abs_of_nonneg (worst_nonneg X)]
    unfold worst
    apply Finset.sup'_le
    intro j _
    split
    · rename_i hj
      have hpos := hp.trans_le (hm j hj)
      rw [div_sub_one hpos.ne',abs_div,abs_of_pos hpos]
      exact (div_le_div_of_nonneg_right (hx.2 j hj) hpos.le).trans (div_le_div_of_nonneg_left hx.1 hp (hm j hj))
    exact div_nonneg hx.1 hp.le
  have hw := (hi.div_const (δ*root n)).mono' worst_meas.aestronglyMeasurable bound
  rw [Real.dist_eq,sub_zero,← Real.norm_eq_abs]
  refine lt_of_le_of_lt (norm_integral_le_integral_norm _ |>.trans
    (integral_mono_ae hw.norm (hi.div_const _) bound)) ?_
  rw [integral_div,div_lt_iff₀ hp]
  exact hu.trans_lt (by nlinarith [mul_pos he hp])

/-- Reprice a path of count k' using the mean minimiser p instead of
the sample price q. Only the product of the price and count changes matters. -/
theorem reprice {p q k k' F Wp Wq wp wq e : ℝ}
    (hs : Wq ≤ F-q*k'+e) (ho : wp+p*k ≤ wq+q*k)
    (hp : Wp ≤ wp+e) (hq : wq ≤ Wq+e)
    (hc : (p-q)*(k'-k) ≤ e) :
    Wp ≤ F-p*k'+4*e := by linarith

/-- W₊ and W₋ sum the two moved maxima. The same split path
is tested in both directions. The baseline is counted twice. -/
theorem secants {t e F W w Wp Wm wp wm z Z : ℝ}
    (ht : 0 < t) (_he : 0 ≤ e)
    (hs : W ≤ F+4*(t*e)) (hb : w ≤ W+t*e)
    (hp : Wp ≤ wp+t*e) (hm : Wm ≤ wm+t*e)
    (hf : 2*F+t*Z ≤ Wp+t*e) (hr : 2*F-t*Z ≤ Wm+t*e)
    (hz : wp-2*w = t*z) (hc : wp+wm-4*w ≤ t*e) :
    |Z-z| ≤ 13*e := by
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ ht
    linarith
  · apply le_of_mul_le_mul_left _ ht
    linarith [mul_nonneg ht.le _he]


/-- Fixed n. Prices are restricted to the mesh. Plus and minus refer
to sums across the two motions, base to a single unperturbed maximum. -/
structure BlocksAt (n : ℕ) where
  mesh : Finset ℝ
  step : ℝ
  pos : 0 < step
  base : Sample n → ℝ → ℝ
  plus : Sample n → ℝ → ℝ
  minus : Sample n → ℝ → ℝ
  w : ℝ → ℝ
  wp : ℝ → ℝ
  wm : ℝ → ℝ
  price : ℕ → ℝ
  mem : ∀ j, price j ∈ mesh
  opt : ∀ j, ∀ q ∈ mesh, w (price j)+price j*(j+1:ℕ) ≤ w q+q*(j+1:ℕ)

namespace BlocksAt

variable (D : BlocksAt n)
def center (j : ℕ) := (D.wp (D.price j)-2*D.w (D.price j))/D.step

def tests (X : Sample n) (j : ℕ) (e : ℝ) : Prop :=
  let t := D.step
  let p := D.price j
  let k : ℝ := (j+1:ℕ)
  (∀ r ∈ D.mesh, |D.base X r-D.w r| ≤ t*e) ∧
  D.plus X p ≤ D.wp p+t*e ∧ D.minus X p ≤ D.wm p+t*e ∧
  D.wp p+D.wm p-4*D.w p ≤ t*e ∧
  ∃ q ∈ D.mesh, ∃ F k' : ℝ,
    D.base X q ≤ F-q*k'+t*e ∧ (p-q)*(k'-k) ≤ t*e ∧
    2*(F-p*k')+t*gap j X ≤ D.plus X p+t*e ∧
    2*(F-p*k')-t*gap j X ≤ D.minus X p+t*e

theorem bound {X : Sample n} {j : ℕ} {e : ℝ} (he : 0 ≤ e)
    (h : D.tests X j e) : |gap j X-D.center j| ≤ 13*e := by
  obtain ⟨hb,hp,hm,hc,q,hq,F,k',hs,hk,hf,hr⟩ := h
  obtain ⟨h1,h2⟩ := abs_le.mp (hb _ (D.mem j))
  have h3 := (abs_le.mp (hb q hq)).1
  have ha := reprice hs (D.opt j q hq) (sub_le_iff_le_add'.mp h2)
    (show D.w q ≤ D.base X q+D.step*e by linarith) hk
  exact secants D.pos he ha (by linarith) hp hm hf hr
    (by unfold center; rw [mul_div_cancel₀ _ D.pos.ne']) hc

end BlocksAt

/-- On exceptional samples pay for the gap and deterministic centre
directly. No regularity of the chosen paths in X is required. -/
def BlockBounds (c M : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, let n := m+1
    ∃ (D : BlocksAt n) (B : Sample n → ℝ), Integrable B (iid n) ∧
      (∫ X, B X ∂iid n) ≤ ε*root n ∧
      ∀ᵐ X ∂iid n, 0 ≤ B X ∧ ∀ j, windowAt c M n j →
        D.tests X j (B X) ∨ |gap j X| + |D.center j| ≤ B X

theorem centered_gap (h : BlockBounds c M) :
    SmallOn c M (fun n _ j X => gap j X - perfect n j) := by
  intro ε he
  filter_upwards [h (ε/26) (by positivity)] with m hm
  let n := m+1
  obtain ⟨D,B,hi,hu,ha⟩ := hm
  let b := ∫ X, 13*B X ∂iid n
  have hi' := hi.const_mul (13:ℝ)
  have hb : 0 ≤ b := integral_nonneg_of_ae (ha.mono fun X hx => by
    exact mul_nonneg (by norm_num) hx.1)
  have hx : ∀ᵐ X ∂iid n, ∀ j, windowAt c M n j → |gap j X-D.center j| ≤ 13*B X := by
    filter_upwards [ha] with X hX
    intro j hj
    rcases hX.2 j hj with ht | ht
    · exact D.bound hX.1 ht
    linarith [abs_sub (gap j X) (D.center j), hX.1]
  have hp (j) (hj : windowAt c M n j) : |perfect n j-D.center j| ≤ b := by
    have hg := gap_int (n:=n) j
    have ht := integrable_const (μ:=iid n) (D.center j)
    have hle := (abs_integral_le_integral_abs).trans
      (integral_mono_ae (hg.sub ht).abs hi' (hx.mono fun X hX => hX j hj))
    rw [integral_sub' hg ht,integral_const,probReal_univ,one_smul] at hle
    exact hle
  refine ⟨_,hi'.add (integrable_const b),?_,?_⟩
  · rw [integral_add' hi' (integrable_const b), integral_const,probReal_univ,one_smul]
    unfold b
    simp only [integral_const_mul]
    linarith
  filter_upwards [ha,hx] with X hX hY
  change 0 ≤ 13*B X+b ∧ _
  refine ⟨by linarith [hX.1],?_⟩
  intro j hj
  change |gap j X-perfect n j| ≤ 13*B X+b
  refine (abs_sub_le _ (D.center j) _).trans (add_le_add (hY j hj) ?_)
  rw [abs_sub_comm]
  exact hp j hj

open GeneralPilot

/-- A single pilot error budget, including the event used for all missing counts. -/
theorem pilot_budget (hM : 0 < M) {ρ C : ℝ} (hC : 0 ≤ C)
    (hl : 1 ≤ Real.log n) (hr : M*scale n ≤ ρ*n) (hu : M*scale n ≤ n)
    {A : Set (Sample n)} (hm : MeasurableSet A) (ha : (iid n).real A ≤ C/n)
    (hx : ∀ X ∉ A, Blocks.Many X 1 ρ) :
    ∃ B : Sample n → ℝ, Integrable B (iid n) ∧
      (∫ X, B X ∂iid n) ≤ 29*M*scale n+(111+2*C)*H n^2 ∧
      ∀ᵐ X ∂iid n, 0 ≤ B X ∧ ∀ j, windowAt c M n j →
        |estimate j X-gap j X| ≤ B X + ((n:ℝ)*loss (fitAt n j) X)/H n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hh : 1 ≤ H n := by unfold H; linarith
  have hpos : 0 < H n := by linarith
  have hsc : 0 ≤ scale n := by unfold scale root factor; positivity
  have hi : Integrable (fun X => err X ^ 2) (iid n) := by
    apply ((mean_square (NeZero.pos n)).1.const_mul 144).mono'
      (by unfold err slope sampleMean; fun_prop)
    filter_upwards with X
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact slope_sq _
  have ht := integrable_const (μ:=iid n) (29*M*scale n)
  have hb := hi.const_mul ((2*H n^2+8)*n)
  have hs := (S_second n).1.div_const (n:ℝ)
  have hd := ((integrable_const (μ:=iid n) (1:ℝ)).indicator hm).const_mul (2*n*H n)
  refine ⟨_,((ht.add hb).add hs).add hd,?_,?_⟩
  · rw [integral_add' ((ht.add hb).add hs) hd, integral_add' (ht.add hb) hs,
      integral_add' ht hb, integral_const,probReal_univ,one_smul,
      integral_const_mul ((2*H n^2+8)*n),integral_div,integral_const_mul (2*n*H n),
      ← Pi.one_def,integral_indicator_one hm]
    have h1 := (le_div_iff₀ hn).mp (iid_slope_mse (NeZero.pos n))
    change (∫ X, err X^2 ∂iid n)*(n:ℝ) ≤ 11 at h1
    have h2 := (div_le_iff₀ hn).mpr (show (∫ X, S X^2 ∂iid n) ≤ 1*n by
      simpa using (S_second n).2)
    rw [le_div_iff₀ hn] at ha
    linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*H n^2+8 by positivity),
      mul_le_mul_of_nonneg_left ha hpos.le,
      mul_le_mul_of_nonneg_left (show H n ≤ H n^2 by nlinarith) hC,
      show 1 ≤ H n^2 by nlinarith]
  filter_upwards [linearLaw_pi_interior n] with X hX
  have hxi : ∀ i, X i ∈ Ioc (0:ℝ) 1 := fun i => Ioo_subset_Ioc_self (hX i)
  have h0 : 0 ≤ A.indicator (1 : Sample n → ℝ) X := by
    by_cases h : X ∈ A <;> simp [h]
  simp only [Pi.add_apply, ← Pi.one_def]
  refine ⟨by positivity,?_⟩
  intro j hj
  have hjn : j+1 ≤ n := by exact_mod_cast hj.2.trans hu
  have hmj : (missing n j).indicator (1 : Sample n → ℝ) X ≤ A.indicator 1 X := by
    by_cases h : X ∈ A
    · by_cases h' : X ∈ missing n j <;> simp [h,h']
    have hv := available hxi (hx X h) (j:=j)
      ((show (j:ℝ) ≤ (j+1:ℕ) by simp).trans (hj.2.trans hr))
    have h' : X ∉ missing n j := notMem_compl_iff.mpr hv
    simp [h,h']
  refine (dominates hjn hl (one_div_pos.mpr hpos) hxi).trans ?_
  unfold envelope
  rw [one_div,div_inv_eq_mul,inv_mul_eq_div]
  linarith [hj.2,mul_le_mul_of_nonneg_left hmj (show 0 ≤ 2*n*H n by positivity)]


/-- The loss part of the scan estimate needed by the pilot. -/
def LossScan (c M : ℝ) : Prop :=
  SmallOn c M (fun n _ j X => ((n:ℝ)*loss (fitAt n j) X)/H n)

theorem eventual_pilot (c : ℝ) (hM : 0 < M) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, let n := m+1
      ∃ B : Sample n → ℝ, Integrable B (iid n) ∧
        (∫ X, B X ∂iid n) ≤ ε/2*root n ∧
        ∀ᵐ X ∂iid n, 0 ≤ B X ∧ ∀ j, windowAt c M n j →
          |estimate j X-gap j X| ≤ B X + ((n:ℝ)*loss (fitAt n j) X)/H n := by
  obtain ⟨ρ,C,hr,hC,hA⟩ := Blocks.block_count (by norm_num : (0:ℝ)<1)
  have hall : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n ∧ M*scale n ≤ ρ*n ∧
      M*scale n ≤ n ∧ 29*M*scale n+(111+2*C)*H n^2 ≤ ε/2*root n := by
    filter_upwards [scales.1.eventually_ge_atTop 3, sublinear hM hr,
      sublinear hM zero_lt_one, scales.2.1.eventually_ge_atTop (29*M/(ε/4)),
      small_logs.eventually (gt_mem_nhds (show 0 < ε/4/(111+2*C) by positivity))]
      with n hl hu hv hf hs
    refine ⟨by unfold H at hl; linarith,hu,by simpa using hv,?_⟩
    have hp : 0 < H n := by linarith
    have hn : 0 < n := by
      by_contra! h0
      norm_num [Nat.eq_zero_of_le_zero h0,H] at hl
    have ht : 0 < root n := by unfold root; positivity
    have h1 : 29*M*scale n ≤ ε/4*root n := by
      unfold scale
      rw [← mul_div_assoc,div_le_iff₀ ((by positivity : 0 < 29*M/(ε/4)).trans_le hf)]
      rw [div_le_iff₀ (by positivity)] at hf
      linarith [mul_le_mul_of_nonneg_right hf ht.le]
    rw [div_lt_div_iff₀ ht (by positivity)] at hs
    linarith
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (hall.and hA)] with m ha
  obtain ⟨⟨hl,hu,hv,hb⟩,A,hme,hprob,hx⟩ := ha
  obtain ⟨B,hi,ht,hB⟩ := pilot_budget (c:=c) hM hC hl hu hv hme hprob hx
  exact ⟨B,hi,ht.trans hb,hB⟩

theorem pilot_small (hM : 0 < M) (h : LossScan c M) :
    SmallOn c M (fun _ _ j X => estimate j X - gap j X) := by
  intro ε he
  filter_upwards [h (ε/2) (by positivity),eventual_pilot c hM he] with m hm ha
  obtain ⟨B,hi,ht,hB⟩ := ha
  obtain ⟨R,hr',hs,hR⟩ := hm
  refine ⟨_,hi.add hr',?_,?_⟩
  · rw [integral_add' hi hr']
    linarith
  filter_upwards [hB,hR] with X h1 h2
  exact ⟨add_nonneg h1.1 h2.1,fun j hj => (h1.2 j hj).trans
    (add_le_add le_rfl ((le_abs_self _).trans (h2.2 j hj)))⟩

theorem small_add {f g : ∀ n : ℕ, [NeZero n] → ℕ → Sample n → ℝ}
    (hf : SmallOn c M f) (hg : SmallOn c M g) :
    SmallOn c M (fun n _ j X => f n j X + g n j X) := by
  intro ε he
  filter_upwards [hf (ε/2) (by positivity),hg (ε/2) (by positivity)] with m hm hn
  obtain ⟨B,hi,ht,hB⟩ := hm
  obtain ⟨R,hr,hs,hR⟩ := hn
  refine ⟨_,hi.add hr,?_,?_⟩
  · rw [integral_add' hi hr]
    linarith
  filter_upwards [hB,hR] with X h1 h2
  exact ⟨add_nonneg h1.1 h2.1,fun j hj =>
    (abs_add_le _ _).trans (add_le_add (h1.2 j hj) (h2.2 j hj))⟩

/-- Expected maximum relative error of the actual same-sample correction,
conditional on the two simultaneous block and loss estimates. -/
theorem random_consistency (hc : 0 < c) (hM : 0 < M)
    (hb : BlockBounds c M) (hl : LossScan c M) :
    Tendsto (fun m : ℕ => ∫ X, worst c M X ∂iid (m+1)) atTop (𝓝 0) := by
  apply consistency_of_small hc
  simpa only [sub_add_sub_cancel] using small_add (pilot_small hM hl) (centered_gap hb)


/-- The scan rate T log log n, using log factor for the iterated logarithm.
The failure set is shared by the full window. -/
def LossEvent (c M : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ m : ℕ in atTop, let n := m+1
    ∃ A : Set (Sample n), MeasurableSet A ∧ (iid n).real A ≤ K/n ∧
      ∀ᵐ X ∂iid n, X ∉ A → ∀ j, windowAt c M n j →
        (n:ℝ)*loss (fitAt n j) X ≤ K*Real.log (factor n)*scale n*H n

theorem loss_ceiling (j : ℕ) (X : Sample n) : loss (fitAt n j) X ≤ H n := by
  let a := fitAt n j X
  let g := a.bins.fit (slope (sampleMean X))
  change -(∫ x, Real.log (g.v x) ∂linearLaw) ≤ H n
  apply (neg_le_abs _).trans
  apply abs_integral_le_integral_abs.trans
  simpa using integral_mono_ae g.logInt.abs (integrable_const (H n))
    (support.mono fun x hx => (a.bins.log_bounds hx).2)

theorem scan_of_event (h : LossEvent c M) : LossScan c M := by
  obtain ⟨K,hK,h⟩ := h
  intro ε he
  have ht : Tendsto (fun n => Real.log (factor n)/factor n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp
      scales.2.1)
  have hr : Tendsto root atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have hall := (scales.2.1.eventually_ge_atTop 1).and
    ((ht.eventually (gt_mem_nhds (show 0 < ε/2/K by positivity))).and
      (hr.eventually_ge_atTop (K/(ε/2))))
  filter_upwards [h,(tendsto_add_atTop_nat 1).eventually hall] with m hm hh
  let n := m+1
  obtain ⟨A,ha,hp,hs⟩ := hm
  obtain ⟨hf,hl,hk⟩ := hh
  change 1 ≤ factor n at hf
  change Real.log (factor n)/factor n < ε/2/K at hl
  change K/(ε/2) ≤ root n at hk
  have hn : 0 < (n:ℝ) := by unfold n; positivity
  have hh : 0 < H n := by unfold H; positivity
  have hf' : 0 < factor n := by linarith
  let b := K*Real.log (factor n)*scale n
  have hb : 0 ≤ b := by
    have := Real.log_nonneg hf
    unfold b scale root
    positivity
  have hi := integrable_const (μ:=iid n) b
  have hi' := ((integrable_const (μ:=iid n) (1:ℝ)).indicator ha).const_mul (n:ℝ)
  refine ⟨_,hi.add hi',?_,?_⟩
  · rw [integral_add' hi hi',integral_const,probReal_univ,one_smul,
      integral_const_mul,← Pi.one_def,integral_indicator_one ha]
    rw [le_div_iff₀ hn] at hp
    rw [div_le_iff₀ (by positivity)] at hk
    have hb' : b ≤ ε/2*root n := by
      unfold b scale
      rw [← mul_div_assoc,div_le_iff₀ hf']
      rw [div_lt_div_iff₀ hf' hK] at hl
      linarith [mul_le_mul_of_nonneg_right hl.le (show 0 ≤ root n by unfold root; positivity)]
    linarith
  filter_upwards [hs] with X hX
  simp only [Pi.add_apply, ← Pi.one_def]
  have h0 : 0 ≤ A.indicator (1 : Sample n → ℝ) X := by
    by_cases h' : X ∈ A <;> simp [h']
  refine ⟨add_nonneg hb (mul_nonneg hn.le h0),?_⟩
  intro j hj
  have hloss : 0 ≤ loss (fitAt n j) X := (fitAt n j X).bins.kl_pos _
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hn.le hloss) hh.le)]
  by_cases hx : X ∈ A
  · rw [indicator_of_mem hx,Pi.one_apply,mul_one]
    exact ((div_le_iff₀ hh).mpr (mul_le_mul_of_nonneg_left (loss_ceiling j X) hn.le)).trans
      (le_add_of_nonneg_left hb)
  rw [indicator_of_notMem hx,mul_zero,add_zero,div_le_iff₀ hh]
  exact hX hx j hj

theorem random_of_event (hc : 0 < c) (hM : 0 < M)
    (hb : BlockBounds c M) (hl : LossEvent c M) :
    Tendsto (fun m : ℕ => ∫ X, worst c M X ∂iid (m+1)) atTop (𝓝 0) :=
  random_consistency hc hM hb (scan_of_event hl)

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean
