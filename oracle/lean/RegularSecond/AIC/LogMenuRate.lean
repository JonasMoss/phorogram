module
public import RegularSecond.AIC.LogTail

/-! # Uniform approximation of all sample score differences
See oracle/notes/regular-ranking.md sections 13.2 and 15.13. -/
open MeasureTheory Real Finset Filter
open OracleCount.RegularSecond.Noise
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC.LogScore

variable {f f' : ℝ → ℝ} {m n M : ℕ} {c d : ℝ}

variable {k i j : ℕ}
variable {v : ℝ → ℝ} {A C : ℝ}

def radius (δ : ℝ) (n : ℕ) := (n:ℝ)^(1/6+δ:ℝ) / n

theorem radius_pos (hn : 0 < n) (δ : ℝ) : 0 < radius δ n := by unfold radius; positivity

theorem tail_radius {δ D : ℝ} (hδ : 0 < δ) (hd : 0 < D) :
    ∀ᶠ n in atTop, ∀ m ∈ menu n, 14 * log n * (D * √(vSize n m)) ≤ radius δ n := by
  filter_upwards [menu_facts,log_pow_le 4 (28*D) hδ,eventually_ge_atTop 1]
    with n u v hn m hm
  have np : (0:ℝ) < n := by positivity
  have lp : 1 ≤ log (n:ℝ) := by linarith [u.1]
  have l : 0 < log (n:ℝ) := by linarith
  have h : √m ≤ (n:ℝ)^(1/6:ℝ)*log n := by
    refine (sqrt_le_sqrt hm.2).trans ?_
    rw [sqrt_mul (by positivity),sqrt_eq_rpow ((n:ℝ)^_),← rpow_mul np.le,
      show (1/3:ℝ)*(1/2) = 1/6 by norm_num]
    gcongr
    exact (sqrt_le_iff.mpr ⟨l.le, by nlinarith⟩)
  calc
    _ ≤ 14*log n*(D*(2*log n^2*((n:ℝ)^(1/6:ℝ)*log n/n))) := by
      have b := (menu_size hn lp hm).1
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (b.trans ?_) hd.le)
        (by positivity)
      gcongr
    _ = (n:ℝ)^(1/6:ℝ) * (28*D*log n^4) / n := by ring
    _ ≤ radius δ n := by rw [radius,rpow_add np]; gcongr

theorem track_radius {δ : ℝ} (hδ : 0 < δ) (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, D*(n:ℝ)^(-(7/8):ℝ) ≤ radius δ n := by
  filter_upwards [(tendsto_natCast_rpow (show 0 < 1/24+δ by linarith)).eventually_ge_atTop D,
    eventually_gt_atTop 0] with n u hn
  have np : (0:ℝ) < n := by positivity
  refine (mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ (n:ℝ)^(-(7/8):ℝ))).trans_eq ?_
  rw [radius,eq_div_iff np.ne',← rpow_add np,← rpow_add_one np.ne']
  congr 1
  ring

theorem bias_radius (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    ∀ᶠ n in atTop, ∀ m ∈ menu n,
      |(1-t)*(bias f m - fisher f f' / (24*(m:ℝ)^2))| ≤ radius δ n := by
  obtain ⟨K,hK,b⟩ := bias_expansion hf hc hb
  filter_upwards [menu_eventual b,menu_facts,eventually_gt_atTop 0,
    menu_ge_pow (r := 5/6-δ) (by linarith) (show 0 < (|1-t|+1)*K by positivity)]
    with n u v hn w m hm
  have np : (0:ℝ) < n := by positivity
  have mp : (0:ℝ) < m := by exact_mod_cast (v.2 m hm).1
  rw [abs_mul]
  refine (mul_le_mul (show |1-t| ≤ |1-t|+1 by linarith) (u m hm)
    (abs_nonneg _) (by positivity)).trans ?_
  rw [← mul_div_assoc,radius,div_le_div_iff₀ (by positivity) np]
  calc
    _ = (n:ℝ)^(1/6+δ:ℝ) * ((|1-t|+1)*K*(n:ℝ)^(5/6-δ:ℝ)) := by
      rw [mul_left_comm,← rpow_add np,show (1/6+δ)+(5/6-δ)=1 by ring,rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (w m hm) (by positivity)

def fitsMenu (n : ℕ) (S R : ℕ → ℝ) (e : ℝ) :=
  ∀ m ∈ menu n, ∀ k ∈ menu n, |S m - S k - (R m - R k)| ≤ e

theorem fits_measurable {Ω : Type} [MeasurableSpace Ω] {S : Ω → ℕ → ℝ}
    (h : ∀ m, Measurable (fun w => S w m)) (R : ℕ → ℝ) (e : ℝ) :
    MeasurableSet {w | ¬ fitsMenu n (S w) R e} := by
  refine MeasurableSet.compl (s := {w | fitsMenu n (S w) R e}) ?_
  simp only [fitsMenu, Set.ofPred_forall]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le (((h m).sub (h k)).sub measurable_const).abs measurable_const

def leading (f f' : ℝ → ℝ) (n m : ℕ) :=
  fisher f f' / (24*(m:ℝ)^2) + m/(2*n:ℝ)

theorem bridge_fits (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    ∀ᶠ n in atTop, ∀ w : Fin n.factorial → ℝ,
      (∀ m ∈ menu n, |bridgeNoise f n n.factorial m t w| ≤ radius δ n) →
      fitsMenu n (fun m => bridgeScore f n n.factorial m (gcum f n n.factorial w) -
        t * bridgeLoss f n n.factorial m (gcum f n n.factorial w))
        (fun m => (1-t)*leading f f' n m) (4*radius δ n) := by
  filter_upwards [menu_facts,bias_radius hf hc hb hδ t,eventually_gt_atTop 0]
    with n u v hn w hw m hm k hk
  have hd (i) (hi : i ∈ menu n) := Nat.dvd_factorial (u.2 i hi).1 (u.2 i hi).2
  have eq := gap_eq hf.toUnitH1 hc hb (u.2 m hm).1 (u.2 k hk).1 (Nat.factorial_pos n)
    (hd m hm) (hd k hk) hn w t
  unfold tiltedGap at eq
  have m1 := abs_le.mp (hw m hm)
  have k1 := abs_le.mp (hw k hk)
  unfold bridgeNoise at m1 k1
  unfold leading
  rw [abs_le]
  constructor <;> linarith only [m1,k1,eq,abs_le.mp (v m hm),abs_le.mp (v k hk)]

theorem sample_rate (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) {δ : ℝ} (hδ : 0 < δ)
    (r : Option Bool) (t : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop,
      sampleLaw f n {X | ¬ fitsMenu n (fun m => observed f r t m X)
        (fun m => (1-t)*leading f f' n m) (6*radius δ n)} ≤
        ENNReal.ofReal (B/(n:ℝ)^12) := by
  obtain ⟨A,hA,tr⟩ := transfer hf.toUnitH1 hc hb
  obtain ⟨D,hd,tail⟩ := menu_tail hf.toUnitH1 hc hb t
  refine ⟨A+4*exp 1,by positivity,?_⟩
  filter_upwards [tr,tail,menu_facts,tail_radius hδ hd,track_radius hδ (27+4*|t|),
    bridge_fits hf hc hb hδ t,eventually_ge_atTop 1] with n trn bound facts price err fit hn
  have np : (1:ℝ) ≤ n := by exact_mod_cast hn
  have np' : (0:ℝ) < n := by linarith
  let S (H : ℕ → ℝ) (m : ℕ) := bridgeScore f n n.factorial m H -
    t * bridgeLoss f n n.factorial m H
  let E := {H | ¬ fitsMenu n (S H) (fun m => (1-t)*leading f f' n m) (4*radius δ n)}
  have dv (m) (hm : m ∈ menu n) : m ∣ n.factorial :=
    Nat.dvd_factorial (facts.2 m hm).1 (facts.2 m hm).2
  refine le_trans (trn _ (Nat.factorial_pos n) dv _ E ?_ ?_ ?_) ?_
  · exact fits_measurable (S := fun X m => observed f r t m X)
      (fun _ => measurable_observed r) _ _
  · exact fits_measurable (S := S) (fun _ => (measurable_bridgeScore _ _ _ _).sub
      (measurable_const.mul (measurable_bridgeLoss _ _ _ _))) _ _
  · intro X bad _ H u good
    apply bad
    intro m hm k hk
    have v (i) (hi : i ∈ menu n) : |observed f r t i X - S H i| ≤ radius δ n :=
      (tracks_observed u hi r t).trans err
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (v m hm),abs_le.mp (v k hk),
      abs_le.mp (good m hm k hk)]
  · rw [add_div,ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_left hA.le (by positivity)
        (pow_le_pow_right₀ np (by norm_num : 12 ≤ 18)))) ?_
    rw [← ofReal_measureReal]
    have w := bound (14*log n) (by have := facts.1; linarith)
    refine ENNReal.ofReal_le_ofReal ((measureReal_mono ?_).trans (w.trans ?_))
    · intro x bad
      by_contra a
      apply bad
      apply fit x
      intro m hm
      refine le_trans (le_of_not_gt ?_) (price m hm)
      exact fun b => a ⟨m,hm,b⟩
    · rw [exp_sub, show 14 * log (n:ℝ) = log ((n:ℝ)^14) by rw [log_pow]; norm_num,
        exp_log (by positivity)]
      calc
        _ ≤ (2*n^2:ℝ) * (2 * (exp 1 / (n:ℝ)^14)) := by gcongr; nlinarith
        _ = _ := by field_simp; norm_num

theorem joint_rate (hf : UnitDensity f f') (hc : 0 < c)
    (hb : ∀ x ∈ Set.Ioc (0:ℝ) 1, c ≤ f x) {δ : ℝ} (hδ : 0 < δ) (r : Option Bool) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, sampleLaw f n
      {X | ¬ (fitsMenu n (scores f r X) (leading f f' n) (6*radius δ n) ∧
        fitsMenu n (losses f X) (leading f f' n) (12*radius δ n))} ≤
        ENNReal.ofReal (B/(n:ℝ)^12) := by
  obtain ⟨A,ha,u⟩ := sample_rate hf hc hb hδ r 0
  obtain ⟨B,hb',v⟩ := sample_rate hf hc hb hδ r (-1)
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [u,v] with n h1 h2
  rw [add_div,ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add h1 h2))
  intro X bad
  by_contra h
  have u := not_not.mp (fun a => h (.inl a))
  have v := not_not.mp (fun a => h (.inr a))
  apply bad
  constructor
  · intro m hm k hk
    simpa only [scores,sub_zero,one_mul] using u m hm k hk
  · intro m hm k hk
    have a := abs_le.mp (u m hm k hk)
    have b := abs_le.mp (v m hm k hk)
    unfold observed at a b
    unfold losses
    rw [abs_le]
    constructor <;> linarith only [a,b]

end OracleCount.RegularSecond.AIC.LogScore
