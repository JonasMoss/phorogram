module
public import RegularSecond.AIC.LogBridgePeak

/-! # Tilted score differences on the observed sample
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

theorem band_menu (h : 0 < fisher f f') {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∀ᶠ n in atTop, ∀ m ∈ band (optimum f f') p n, m ∈ menu n := by
  set C := (fisher f f'/6)^(1/3:ℝ)
  have cp : 0 < C := by unfold C; positivity
  filter_upwards [(band_local (optimum_top h) hp hp1).close 2,menu_facts,log_ge (2/C),
    log_ge (2*C),eventually_gt_atTop 0] with n h0 hf u v hn m hm
  have hm' := (h0 m hm).2
  have eq : optimum f f' n = C*(n:ℝ)^(1/3:ℝ) := by
    unfold optimum C
    rw [← mul_rpow (by positivity) (by positivity)]
    congr 1
    ring
  simp only [Nat.cast_ofNat,eq] at hm'
  set x := (n:ℝ)^(1/3:ℝ)
  have xp : 0 < x := by unfold x; positivity
  have b := abs_le.mp (show |(m:ℝ)-C*x| ≤ C*x/2 by linarith)
  rw [div_le_iff₀ cp] at u
  constructor
  · rw [div_le_iff₀ (by linarith [hf.1])]
    nlinarith [mul_le_mul_of_nonneg_left u xp.le,
      mul_le_mul_of_nonneg_right b.1 (show 0 ≤ log n by linarith [hf.1])]
  · nlinarith [mul_le_mul_of_nonneg_left v xp.le]

theorem coupling_small (D : ℝ) (h : 0 < fisher f f') {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, D*(n:ℝ)^(-(7/8):ℝ) ≤ ε * gainScale (optimum f f') n := by
  set C := (fisher f f'/6)^(1/3:ℝ)
  have cp : 0 < C := by unfold C; positivity
  filter_upwards [(tendsto_natCast_rpow (show (0:ℝ)<1/24 by norm_num)).eventually_ge_atTop
      ((2*D)/(ε*√C)), (tendsto_log_atTop.comp (optimum_top h)).eventually_ge_atTop 1,
      eventually_gt_atTop 0] with n u v hn
  have np : (0:ℝ) < n := by positivity
  have eq : optimum f f' n = C*(n:ℝ)^(1/3:ℝ) := by
    unfold optimum C
    rw [← mul_rpow (by positivity) (by positivity)]
    congr 1
    ring
  have ap : 0 < optimum f f' n := by rw [eq]; positivity
  have l : √C*(n:ℝ)^(1/6:ℝ) ≤ √(optimum f f' n * log (optimum f f' n)) := by
    refine le_trans (b := √(optimum f f' n)) ?_ (sqrt_le_sqrt (le_mul_of_one_le_right ap.le v))
    rw [eq, sqrt_mul cp.le, sqrt_eq_rpow ((n:ℝ)^_), ← rpow_mul np.le]
    norm_num
  rw [gainScale, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left l he.le)
  rw [div_le_iff₀ (by positivity)] at u
  calc
    _ = (2*D) * (n:ℝ)^(1/8:ℝ) := by
      rw [show (1/8:ℝ) = -(7/8)+1 by norm_num, rpow_add_one np.ne']
      ring
    _ ≤ ((n:ℝ)^(1/24:ℝ)*(ε*√C)) * (n:ℝ)^(1/8:ℝ) := by gcongr
    _ = _ := by
      rw [show (1/6:ℝ) = 1/24+1/8 by norm_num, rpow_add np]
      ring

/-- None selects classical AIC. Some b selects perfect correction with matching flag b. -/
def observed (f : ℝ → ℝ) (r : Option Bool) (t : ℝ) (m : ℕ) (X : Fin n → ℝ) :=
  (match r with
  | none => classical m X
  | some b => ideal f b m X) - t * kl f m X

theorem measurable_observed (r : Option Bool) : Measurable (@observed n f r t m) := by
  have h : Measurable (@data n m) := by
    apply Measurable.of_eval
    intro j
    let g : ℕ → Fin (n+1) := fun i => ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩
    convert (measurable_of_countable g).comp (measurable_count (1/m) 0 n (j.val:ℤ)) using 1
    funext X
    exact Fin.ext (min_eq_left (count_le _ _ X _)).symm
  have a (b : Bool) : Measurable (@train n b m) :=
    (measurable_of_countable (fun v : Fin m → Fin (n+1) =>
      -empirical m (masses v) (if b then evaluated n m (masses v) else masses v))).comp h
  have d : Measurable (@test n f m) :=
    (measurable_of_countable (fun v : Fin m → Fin (n+1) =>
      -empirical m (pr f m) (evaluated n m (masses v)))).comp h
  cases r <;> exact ((a _).add measurable_const).sub
    (measurable_const.mul (measurable_const.add d))

theorem measurable_failure {Ω : Type} [MeasurableSpace Ω] {x : Ω → ℕ → ℝ}
    (h : ∀ m, Measurable (fun w => x w m)) (I : Finset ℕ) (l e : ℝ) :
    MeasurableSet {w | ¬ Peak I (x w) l e} := by
  refine MeasurableSet.compl (s := {w | Peak I (x w) l e}) ?_
  change MeasurableSet ({w | ∀ m ∈ I, x w m ≤ l+e} ∩ {w | ∃ m ∈ I, l-e ≤ x w m})
  simp only [Set.ofPred_forall, Set.ofPred_exists]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le (h i) measurable_const).inter
    (MeasurableSet.iUnion fun i => by
      by_cases hi : i ∈ I
      · simpa only [hi,true_and] using
          (measurableSet_le (measurable_const (a := l-e)) (h i))
      · simp [hi])

theorem tracks_observed {X : Fin n → ℝ} {H : ℕ → ℝ} (u : tracks f M X H)
    (hm : m ∈ menu n) (r : Option Bool) (t : ℝ) :
    |observed f r t m X - (bridgeScore f n M m H - t * bridgeLoss f n M m H)| ≤
      (27 + 4*|t|)*(n:ℝ)^(-(7/8):ℝ) := by
  obtain ⟨a,b,d⟩ := u m hm
  have v := mul_le_mul_of_nonneg_left a (abs_nonneg t)
  rw [← abs_mul,mul_sub] at v
  unfold observed
  cases r with
  | none =>
    simp only
    rw [abs_le]
    constructor <;> linarith [abs_le.mp v,abs_le.mp b,abs_nonneg (classical m X - bridgeScore f n M m H)]
  | some j =>
    simp only
    rw [abs_le]
    constructor <;> linarith [abs_le.mp v,abs_le.mp (d j)]

theorem sample_peak (hf : UnitH1 f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) (r : Option Bool)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (hs : s ^ 2 = 1) (t : ℝ)
    {k : ℕ → ℕ} (hk : ∀ᶠ n in atTop, k n ∈ band (optimum f f') p n)
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => sampleLaw f n
      {X | ¬ Peak (band (optimum f f') p n) (fun m =>
        s * (observed f r t m X - observed f r t (k n) X - drift f n m (k n) t))
        (height (optimum f f') p t n) (ε * gainScale (optimum f f') n)})
      atTop (𝓝 0) := by
  have h := fisher_pos hf hc hb
  let a := optimum f f'
  let S (n : ℕ) : Set (ℕ → ℝ) := {H | ¬ Peak (band a p n)
    (fun m => s*(tiltedGap f n n.factorial m (k n) t H - drift f n m (k n) t))
    (height a p t n) (ε/2 * gainScale a n)}
  have lim := bridge_peak hf hc hb (optimum_top h) (optimum_cube h)
    (factorial_refines h) hp hp1 hs t hk (half_pos he)
  obtain ⟨A,hA,tr⟩ := transfer hf hc hb
  refine ennreal_add_zero (C := A) (w := fun n =>
    normalLaw (Fin n.factorial) (gcum f n n.factorial ⁻¹' S n)) ?_ ?_ lim
  · filter_upwards [tr,menu_facts,hk,band_menu h hp hp1,coupling_small (2*(27+4*|t|)) h (half_pos he),
      eventually_ge_atTop 1] with n trn facts hkn sub err hn
    have hd (m) (hm : m ∈ menu n) : m ∣ n.factorial :=
      Nat.dvd_factorial (facts.2 m hm).1 (facts.2 m hm).2
    refine le_trans (trn _ (Nat.factorial_pos n) hd _ (S n) ?_ ?_ ?_) ?_
    · refine measurable_failure (x := fun X m => s * (observed f r t m X -
        observed f r t (k n) X - drift f n m (k n) t)) ?_ _ _ _
      exact fun m => measurable_const.mul (((measurable_observed r).sub
        (measurable_observed r)).sub measurable_const)
    · unfold S
      refine measurable_failure (x := fun H m => s*(tiltedGap f n n.factorial m
        (k n) t H - drift f n m (k n) t)) ?_ _ _ _
      intro m
      unfold tiltedGap
      exact measurable_const.mul ((((measurable_bridgeScore _ _ _ _).sub
        (measurable_bridgeScore _ _ _ _)).sub (measurable_const.mul
        ((measurable_bridgeLoss _ _ _ _).sub (measurable_bridgeLoss _ _ _ _)))).sub
        measurable_const)
    · intro X bad _ H u good
      apply bad
      rw [show ε * gainScale (optimum f f') n =
        ε/2 * gainScale a n + ε/2 * gainScale a n by unfold a; ring]
      apply good.move
      intro m hm
      have v := tracks_observed u (sub m hm) r t
      have w := tracks_observed u (sub _ hkn) r t
      rw [← mul_sub,abs_mul,show |s| = 1 by rw [← sqrt_sq_eq_abs,hs,sqrt_one],one_mul]
      unfold tiltedGap
      refine le_trans ?_ err
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp v,abs_le.mp w]
    · refine add_le_add_left (ENNReal.ofReal_le_ofReal ?_) _
      exact div_le_div_of_nonneg_left hA.le (by positivity)
        (le_self_pow₀ (by exact_mod_cast hn) (by norm_num))
  · filter_upwards with n
    exact le_of_eq (ofReal_measureReal (measure_ne_top _ _)).symm

theorem rounded_mem (ha : Tendsto a atTop atTop) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, ⌈a n⌉₊ ∈ band a p n := by
  filter_upwards [ha.eventually_ge_atTop 1] with n hn
  have hw := one_le_rpow hn hp.le
  refine mem_Icc.mpr ⟨Nat.ceil_le_ceil (by linarith),Nat.le_floor ?_⟩
  linarith [Nat.ceil_lt_add_one (show 0 ≤ a n by linarith)]

end OracleCount.RegularSecond.AIC.LogScore
