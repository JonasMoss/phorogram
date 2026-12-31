module
public import WidthPower.Whp
import Mathlib.Tactic

/-! The critical regime, and the order of the loss of every near-maximiser. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology MeasureTheory Penalised

variable {f : ℝ → ℝ} {w Δ : ℕ → ℝ} {a p c η ε : ℝ}

/-- Width c n^(-1/3), and a tolerance that is o(1/w) for a at most one and O(w^(a-2)) above. -/
structure Regime (a p c : ℝ) (w Δ : ℕ → ℝ) : Prop where
  a0 : 0 ≤ a
  p0 : 0 ≤ p
  c0 : 0 < c
  width : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)
  tol0 : ∀ n, 0 ≤ Δ n
  low : a ≤ 1 → Tendsto (fun n => w n*Δ n) atTop (𝓝 0)
  high : 1 < a → ∃ C : ℝ, ∀ᶠ n in atTop, Δ n ≤ C*w n^(a-2)

theorem Regime.pos (h : Regime a p c w Δ) : ∀ᶠ n in atTop, 0 < w n :=
  (width_window h.c0 zero_lt_one h.width).mono fun _ h => h.2.1

theorem Regime.width_zero (h : Regime a p c w Δ) : Tendsto w atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (width_window h.c0 (by positivity : 0 < ε/2) h.width)
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨-,h1,h2,-⟩ := hN n hn.le
  rw [Real.dist_eq,sub_zero,abs_of_pos h1]; linarith

theorem Regime.tol_zero (h : Regime a p c w Δ) : Tendsto (fun n => w n*Δ n) atTop (𝓝 0) := by
  rcases le_or_gt a 1 with ha|ha
  · exact h.low ha
  obtain ⟨C,hC⟩ := h.high ha
  have h1 : Tendsto (fun n => C*w n^(a-1)) atTop (𝓝 0) := by
    have := (h.width_zero.rpow_const (p := a-1) (.inr (by linarith))).const_mul C
    rwa [zero_rpow (by linarith),mul_zero] at this
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [h.pos] with n hn using mul_nonneg hn.le (h.tol0 n)
  · filter_upwards [h.pos,hC] with n hn h2
    refine (mul_le_mul_of_nonneg_left h2 hn.le).trans_eq ?_
    have : w n^(a-1) = w n^(a-2)*w n := by rw [← rpow_add_one hn.ne']; congr 1; ring
    rw [this]; ring

/-- Everything that is used about the sizes of n, w and the tolerance. -/
theorem Regime.scales (h : Regime a p c w Δ) : ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
    Scales a p (w n) (Δ n) ((n:ℝ)^(2/3:ℝ)) A n ∧ w n ≤ 1 ∧ Tol a (w n) (Δ n) A ∧
      n*w n ≤ A*(n:ℝ)^(2/3:ℝ) := by
  have hc := h.c0
  have hk := devC_pos a
  obtain ⟨C,hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, 1 < a → Δ n ≤ C*w n^(a-2) := by
    by_cases ha : 1 < a
    · obtain ⟨C,hC⟩ := h.high ha
      refine ⟨|C|,abs_nonneg _,?_⟩
      filter_upwards [hC,h.pos] with n h1 h2 _
      exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    · exact ⟨0,le_rfl,Eventually.of_forall fun n h' => (ha h').elim⟩
  refine ⟨(2*c)^2+2/c+2*c+C+1,by have := hC.1; positivity,?_⟩
  filter_upwards [width_window hc zero_lt_one h.width,hC.2,
    h.tol_zero.eventually_le_const (zero_lt_one),
    (rate_two hc h.width).eventually_ge_atTop (8*p/devC a),
    h.width.eventually_lt_const (show c < 2*c by linarith)] with n h1 h2 h3 h4 h5
  obtain ⟨n2,w0,w1,hnw,hsq,hinv⟩ := h1
  have hC0 := hC.1
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have q1 : 0 ≤ 2/c := by positivity
  have q2 : 0 ≤ (2*c)^2 := by positivity
  refine ⟨⟨hn0,h.a0,h.p0,w0,by positivity,by positivity,h.tol0 n,by linarith,by linarith,?_⟩,w1,
    ⟨fun _ => by linarith,fun ha => (h2 ha).trans ?_⟩,?_⟩
  · rw [div_le_iff₀ hk] at h4 ⊢
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have e : (n:ℝ)*w n = (n:ℝ)^(2/3:ℝ)*((n:ℝ)^(1/3:ℝ)*w n) := by
      rw [← mul_assoc,← rpow_add hn']; norm_num
    rw [e,mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem dens_top (hf : H1Density f) : ∃ U : ℝ, 0 < U ∧ ∀ x, ext f x ≤ U := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.dens.cont.continuousOn (s := Icc (0:ℝ) 1))
  refine ⟨|M|+1,by positivity,fun x => ?_⟩
  have h1 := hM _ (clip_mem x)
  have h2 : ext f x = ext f (max 0 (min x 1)) := by rw [ext_eq (clip_mem x)]; rfl
  rw [h2]
  exact (le_abs_self _).trans (h1.trans ((le_abs_self M).trans (by linarith)))

/-- The noise of all fine cells is of order n^(-2/3). -/
theorem noise_tight (hf : H1Density f) (h : Regime a p c w Δ) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ Ev f η (fun n X => ∃ y, NoiseBound f (w n) univ X y ∧
      (n:ℝ)^(2/3:ℝ)*y ≤ K) := by
  obtain ⟨U,hU,hUb⟩ := dens_top hf
  obtain ⟨K,hK,hn⟩ := noise_tail hf h.c0 h.width
  refine ⟨K*(U*2)/η,by positivity,?_⟩
  filter_upwards [hn,width_window h.c0 zero_lt_one h.width] with n h1 h2
  refine (h1 U 2 (K*(U*2)/η) hU.le zero_le_two (by positivity) univ (fun _ _ x _ => hUb x) ?_).trans
    (by field_simp; exact le_rfl)
  intro N hN
  exact (few_all h2.2.1 univ N hN).trans (by linarith [h2.2.2.1])

/-- The loss is of order n^(-2/3), for all near-maximisers at once. -/
theorem loss_tight (hf : H1Density f) (h : Regime a p c w Δ) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ Ev f η (fun n X => (∃ y, NoiseBound f (w n) univ X y ∧
      (n:ℝ)^(2/3:ℝ)*y ≤ K) ∧ ∀ B, NearMax (w n) (Δ n) (Extreme.Fast.criterion a p X) B →
        (n:ℝ)^(2/3:ℝ)*histLoss f X B ≤ K) := by
  obtain ⟨U,hU,hUb⟩ := dens_top hf
  obtain ⟨A,hA,hsc⟩ := h.scales
  obtain ⟨Y,hY,hy⟩ := noise_tight hf h (half_pos hη)
  obtain ⟨K,hK,hgap⟩ := crude_gap a p A (U+1) h.a0 h.p0 hA.le (by positivity)
  have hE : 0 ≤ h1Energy f := energy_nonneg _
  refine ⟨8*A*h1Energy f+2*Y+2*K+Y,by positivity,?_⟩
  refine (hy.and_whp hf hη (whp_flat hf h.c0 one_pos h.width)).mono hf ?_
  filter_upwards [hsc] with n hn X hX
  obtain ⟨hs,hw1,ht,-⟩ := hn
  obtain ⟨⟨y,hy1,hy2⟩,hflat⟩ := hX
  have hw := hs.w0
  refine ⟨⟨y,hy1,hy2.trans (by linarith [(by positivity : 0 ≤ 8*A*h1Energy f)])⟩,fun B hB => ?_⟩
  have hcap : HeightCap X (w n) (U+1) := fun l r h0 h1 h2 => hflat.cap hf hw hUb h0 h1 h2
  refine (crude_loss (y := y) hf hs hB (fun C hC => hgap hs hw1 ht hcap hC) fun C hC hCs => ?_).trans
    (by linarith)
  refine le_trans (Finset.sum_le_sum fun e he => ?_) (hy1 C hC hCs C Finset.Subset.rfl
    (fun _ _ => mem_univ _) (fun e => e.1) (fun e => e.2)
    fun e he => ⟨le_rfl,(hC.1.proper e he).2.1.le,le_rfl⟩)
  exact div_le_div_of_nonneg_left (sq_nonneg _) hw (hC.2 e he)

theorem rate_top : Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp tendsto_natCast_atTop_atTop

theorem whp_osc (hf : H1Density f) (h : Regime a p c w Δ) (hε : 0 < ε) :
    Whp f (fun n X => ∀ B, NearMax (w n) (Δ n) (Extreme.Fast.criterion a p X) B →
      State f a p (w n) ε X (Δ n) B) := by
  intro η hη
  obtain ⟨κ,hκ,hosc⟩ := osc_of_loss hf hε
  obtain ⟨K,hK,hl⟩ := loss_tight hf h hη
  refine hl.mono hf ?_
  filter_upwards [rate_top.eventually_ge_atTop (K/κ),rate_top.eventually_gt_atTop 0] with n h1 h2 X hX B hB
  have h3 := hX.2 B hB
  rw [div_le_iff₀ hκ] at h1
  have h4 : histLoss f X B ≤ κ := le_of_mul_le_mul_left (h3.trans h1) h2
  exact ⟨hB,hosc hB.valid.1 h4⟩

theorem Regime.slow (hf : H1Density f) (h : Regime a p c w Δ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Slow f (w n) ε := by
  obtain ⟨δ,hδ,-,hu⟩ := ext_uniform hf hε
  filter_upwards [h.width_zero.eventually_le_const (by positivity : 0 < δ/6)] with n hn x y hxy
  exact hu x y (by linarith)

end OracleCount.WidthPower
