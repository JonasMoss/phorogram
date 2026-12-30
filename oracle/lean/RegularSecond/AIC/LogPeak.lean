module
public import RegularSecond.AIC.LogAverage

/-! # Likelihood extremes relative to one count
See oracle/notes/regular-ranking.md sections 13.3 and 15.10. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}
variable {a : ℕ → ℝ} {R : ℕ → ℕ} {W : ℕ → Finset ℕ} {s t : ℝ}

def Peak (I : Finset ℕ) (x : ℕ → ℝ) (l e : ℝ) : Prop :=
  (∀ m ∈ I, x m ≤ l+e) ∧ ∃ m ∈ I, l-e ≤ x m

theorem Peak.move {I : Finset ℕ} {x y : ℕ → ℝ} {l e d : ℝ}
    (h : Peak I x l e) (u : ∀ m ∈ I, |y m - x m| ≤ d) :
    Peak I y l (e+d) := by
  obtain ⟨v,m,hm,w⟩ := h
  exact ⟨fun i hi => by linarith [v i hi,(abs_le.mp (u i hi)).2],
    m,hm,by linarith [(abs_le.mp (u m hm)).1]⟩

theorem combine {R : ℕ → ℕ} {E F G : ∀ n, Set (Fin (R n) → ℝ)}
    (u : Tendsto (fun n => (normalLaw (Fin (R n))).real (E n)) atTop (𝓝 0))
    (v : Tendsto (fun n => (normalLaw (Fin (R n))).real (F n)) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ w, w ∉ E n → w ∉ F n → w ∉ G n) :
    Tendsto (fun n => (normalLaw (Fin (R n))).real (G n)) atTop (𝓝 0) := by
  have lim := u.add v
  rw [add_zero] at lim
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ lim
  filter_upwards [h] with n hn
  refine (measureReal_mono ?_).trans (measureReal_union_le (E n) (F n))
  intro w hw
  by_contra h'
  exact hn w (fun a => h' (.inl a)) (fun b => h' (.inr b)) hw

theorem gain_pos (ha : Tendsto a atTop atTop) :
    ∀ᶠ n in atTop, 0 < gainScale a n := by
  filter_upwards [ha.eventually_gt_atTop 1, eventually_gt_atTop 0] with n h hn
  have := log_pos h
  have : 0 < a n := by linarith
  unfold gainScale
  positivity

def height (a : ℕ → ℝ) (p t : ℝ) (n : ℕ) := √(4 * residual t * p) * gainScale a n

theorem centered_peak (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (ha : Tendsto a atTop atTop)
    (cube : ∀ n : ℕ, a n ^ 3 = fisher f f' * n / 6) (hr : refines a R)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (hs : s ^ 2 = 1) (t : ℝ)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => (normalLaw (Fin (R n))).real
      {w | ¬ Peak (band a p n) (fun m => s * (fluct f n (R n) m t w -
        average f (band a p) t n (R n) w)) (height a p t n) (ε * gainScale a n)})
      atTop (𝓝 0) := by
  have hw := band_local ha hp hp1
  set H := √(4 * residual t * p)
  have hd := residual_pos t
  have hH : 0 < H := by unfold H; positivity
  set e := ε / (2*H)
  have ep : 0 < e := by positivity
  have eq : e*H = ε/2 := by unfold e; field_simp
  have lim := band_level ha hp hp1 t
  have up := (lim.const_mul (1+e)).eventually_lt_const
    (show (1+e)*H < H+ε by linarith)
  have lo := (lim.const_mul (1-e)).eventually (lt_mem_nhds
    (show H-ε < (1-e)*H by linarith))
  refine combine (win_upper hf hc hb ha cube hr hw hs t ep)
    (win_lower hf hc hb ha cube hr hw hs t ep) ?_
  filter_upwards [up,lo,gain_pos ha,ha.eventually_gt_atTop 0,eventually_gt_atTop 0]
    with n hu hl hg h1 hn w u v bad
  set D := √(a n / (2*(n:ℝ)^2) * residual t)
  have dp : 0 < D := by unfold D; positivity
  set L := gLevel (band a p n).card
  have eqm (m) : Y f a (band a p) s t n (R n) m w * D =
      s * (fluct f n (R n) m t w - average f (band a p) t n (R n) w) := by
    rw [Y, win_form, factor, average, mul_right_comm, div_mul_cancel₀ _ dp.ne']
  change (1+e)*(D*L/gainScale a n) < H+ε at hu
  change H-ε < (1-e)*(D*L/gainScale a n) at hl
  rw [← mul_div_assoc, div_lt_iff₀ hg] at hu
  rw [← mul_div_assoc, lt_div_iff₀ hg] at hl
  apply bad
  change ¬ ∃ i : ↥(band a p n), (1+e)*L < Y _ _ _ _ _ _ _ i w at u
  change ¬ ∀ i : ↥(band a p n), Y _ _ _ _ _ _ _ i w < (1-e)*L at v
  push Not at u v
  obtain ⟨i,hi⟩ := v
  unfold height
  constructor
  · intro m hm
    dsimp only
    rw [← eqm]
    refine (mul_le_mul_of_nonneg_right (u ⟨m,hm⟩) dp.le).trans ?_
    change (1+e)*L*D ≤ H*_+_
    linarith
  · refine ⟨i,i.2,?_⟩
    dsimp only
    rw [← eqm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hi dp.le)
    change H*_-_ ≤ (1-e)*L*D
    linarith

theorem anchored_peak (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (ha : Tendsto a atTop atTop)
    (cube : ∀ n : ℕ, a n ^ 3 = fisher f f' * n / 6) (hr : refines a R)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (hs : s ^ 2 = 1) (t : ℝ) {k : ℕ → ℕ}
    (hk : ∀ᶠ n in atTop, k n ∈ band a p n) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => (normalLaw (Fin (R n))).real
      {w | ¬ Peak (band a p n) (fun m => s * (fluct f n (R n) m t w -
        fluct f n (R n) (k n) t w)) (height a p t n) (ε * gainScale a n)})
      atTop (𝓝 0) := by
  have hw := band_local ha hp hp1
  have ep : 0 < ε/4 := by positivity
  have avg := average_small hf hc hb ha cube hr hw.close (hw.large.eventually_gt_atTop 0) t ep
  have pt := point_small hf hc hb ha cube hr hw hk t ep
  have err : Tendsto (fun n => (normalLaw (Fin (R n))).real
      {w | ε/2 * gainScale a n <
        |average f (band a p) t n (R n) w - fluct f n (R n) (k n) t w|}) atTop (𝓝 0) := by
    refine combine avg pt (Eventually.of_forall fun n w u v => ?_)
    simp only [Set.mem_ofPred_eq, not_lt] at *
    exact (abs_sub _ _).trans (by linarith)
  refine combine (centered_peak hf hc hb ha cube hr hp hp1 hs t (half_pos he))
    err (Eventually.of_forall fun n w h u => ?_)
  simp only [Set.mem_ofPred_eq, not_lt, not_not] at h u ⊢
  rw [show ε * gainScale a n = ε/2 * gainScale a n + ε/2 * gainScale a n by ring]
  apply h.move
  intro m _
  rw [← mul_sub, sub_sub_sub_cancel_left, abs_mul,
    show |s| = 1 by rw [← Real.sqrt_sq_eq_abs, hs, sqrt_one], one_mul]
  exact u

end OracleCount.RegularSecond.AIC.LogScore
