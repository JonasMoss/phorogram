module
public import Penalised.FastScanCompact
import Mathlib.Tactic

/-! Varying thresholds from constant-threshold interval limits.
A common low threshold controls multiple counting. No independence
between the scans at different start intervals is required. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanSteps
open Filter Topology MeasureTheory Set Real ScanBlocks

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

def window (E : ℝ → ℝ → Set Ω) (a b : ℝ) (g : ℝ → ℝ) : Set Ω :=
  {ω | ∃ t ∈ Icc a b, ω ∈ E t (g t)}

def flat (E : ℝ → ℝ → Set Ω) (a b y : ℝ) := window E a b (fun _ => y)

variable {J : ℝ} {m : ℕ} {a : ℕ → ℝ}

structure Division (a : ℕ → ℝ) (m : ℕ) (J : ℝ) : Prop where
  first : a 0 = 0
  last : a m = J
  strict : StrictMono a

theorem Division.covers (h : Division a m J) (hm : 0 < m) {t : ℝ} (ht : t ∈ Icc 0 J) :
    ∃ i ∈ Finset.range m, t ∈ Icc (a i) (a (i+1)) := by
  have he : ∃ i : ℕ, t ≤ a (i+1) := ⟨m-1,by rw [Nat.sub_add_cancel hm,h.last];exact ht.2⟩
  let i := Nat.find he
  have hi : i ≤ m-1 := Nat.find_min' he (by rw [Nat.sub_add_cancel hm,h.last];exact ht.2)
  refine ⟨i,Finset.mem_range.mpr (by omega),?_,Nat.find_spec he⟩
  by_cases hz : i = 0
  · rw [hz,h.first]
    exact ht.1
  have hn : ¬ t ≤ a (i-1+1) := Nat.find_min he (show i-1 < i by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hn
  exact (lt_of_not_ge hn).le

theorem bounds (h : Division a m J) (hm : 0 < m)
    {E : ℝ → ℝ → Set Ω} (he : ∀ t, Antitone (E t))
    (meas : ∀ s t y, MeasurableSet (flat E s t y))
    {g : ℝ → ℝ} {lo hi : ℕ → ℝ} {b : ℝ}
    (hmin : ∀ i ∈ Finset.range m, b ≤ hi i)
    (hb : ∀ i ∈ Finset.range m, ∀ t ∈ Icc (a i) (a (i+1)), lo i ≤ g t ∧ g t ≤ hi i) :
    μ.real (flat E 0 J b) - (∑ i ∈ Finset.range m,
      (μ.real (flat E (a i) (a (i+1)) b) - μ.real (flat E (a i) (a (i+1)) (hi i)))) ≤
      μ.real (window E 0 J g) ∧
    μ.real (window E 0 J g) ≤ ∑ i ∈ Finset.range m,
      μ.real (flat E (a i) (a (i+1)) (lo i)) := by
  let S := fun i => flat E (a i) (a (i+1)) b \ flat E (a i) (a (i+1)) (hi i)
  have hc : flat E 0 J b ⊆ window E 0 J g ∪ ⋃ i ∈ Finset.range m, S i := by
    rintro ω ⟨t,ht,hw⟩
    obtain ⟨i,hi',ht'⟩ := h.covers hm ht
    by_cases hh : ω ∈ flat E (a i) (a (i+1)) (hi i)
    · obtain ⟨s,hs,hs'⟩ := hh
      have hl := Finset.mem_range.mp hi'
      exact Or.inl ⟨s,⟨h.first.ge.trans ((h.strict.monotone (Nat.zero_le i)).trans hs.1),
        hs.2.trans ((h.strict.monotone (show i+1 ≤ m from hl)).trans h.last.le)⟩,
        he s (hb i hi' s hs).2 hs'⟩
    exact Or.inr (mem_iUnion₂.mpr ⟨i,hi',⟨t,ht',hw⟩,hh⟩)
  constructor
  · rw [sub_le_iff_le_add]
    refine (measureReal_mono hc).trans ((measureReal_union_le _ _).trans
      (add_le_add le_rfl ((measureReal_biUnion_finset_le _ S).trans_eq ?_)))
    refine Finset.sum_congr rfl fun i hi' => measureReal_sdiff ?_ (meas ..)
    rintro ω ⟨t,ht,hw⟩
    exact ⟨t,ht,he t (hmin i hi') hw⟩
  let U := fun i => flat E (a i) (a (i+1)) (lo i)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ U)
  rintro ω ⟨t,ht,hw⟩
  obtain ⟨i,hi',ht'⟩ := h.covers hm ht
  exact mem_iUnion₂.mpr ⟨i,hi',t,ht',he t (hb i hi' t ht').1 hw⟩


def stepMass (a : ℕ → ℝ) (m : ℕ) (y : ℕ → ℝ) :=
  ∑ i ∈ Finset.range m, cStar * (a (i+1)-a i) * rare (y i)

variable {E : ℕ → ℝ → ℝ → Set Ω} {ρ : ℕ → ℝ}

structure IntervalLaw (μ : Measure Ω) (E : ℕ → ℝ → ℝ → Set Ω) (ρ : ℕ → ℝ) (J : ℝ) :
    Prop where
  pos : ∀ n, 0 < ρ n
  mono : ∀ n t, Antitone (E n t)
  meas : ∀ n s t y, MeasurableSet (flat (E n) s t y)
  limit : ∀ s t y, 0 ≤ s → s < t → t ≤ J →
    Tendsto (fun n => μ.real (flat (E n) s t y)/ρ n)
      atTop (𝓝 (cStar*(t-s)*rare y))

theorem step_limits (law : IntervalLaw μ E ρ J) (hj : 0 < J)
    (h : Division a m J) (hm : 0 < m)
    {g : ℕ → ℝ → ℝ} {lo hi : ℕ → ℝ} {b : ℝ}
    (hmin : ∀ i ∈ Finset.range m, b ≤ hi i)
    (hb : ∀ᶠ n in atTop, ∀ i ∈ Finset.range m,
      ∀ t ∈ Icc (a i) (a (i+1)), lo i ≤ g n t ∧ g n t ≤ hi i) :
    ∃ L U : ℕ → ℝ,
      Tendsto L atTop (𝓝 (stepMass a m hi)) ∧
      Tendsto U atTop (𝓝 (stepMass a m lo)) ∧
      ∀ᶠ n in atTop, L n ≤ μ.real (window (E n) 0 J (g n))/ρ n ∧
        μ.real (window (E n) 0 J (g n))/ρ n ≤ U n := by
  let F := fun (y : ℕ → ℝ) n => ∑ i ∈ Finset.range m,
    μ.real (flat (E n) (a i) (a (i+1)) (y i))/ρ n
  have ht (y : ℕ → ℝ) : Tendsto (F y) atTop (𝓝 (stepMass a m y)) := by
    refine tendsto_finsetSum _ fun i hi' => law.limit _ _ _ ?_
      (h.strict (Nat.lt_succ_self i)) ?_
    · exact h.first.ge.trans (h.strict.monotone (Nat.zero_le i))
    exact (h.strict.monotone (show i+1 ≤ m from Finset.mem_range.mp hi')).trans h.last.le
  have he : stepMass a m (fun _ => b) = cStar * (J-0) * rare b := by
    unfold stepMass
    rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_range_sub,h.first,h.last]
  have hl := (law.limit _ _ b le_rfl hj le_rfl).sub ((ht (fun _ => b)).sub (ht hi))
  rw [he, sub_sub_cancel] at hl
  refine ⟨_,_,hl,ht lo,?_⟩
  filter_upwards [hb] with n hn
  have hpair := bounds (μ := μ) h hm (law.mono n) (law.meas n) hmin hn
  have h₁ := div_le_div_of_nonneg_right hpair.1 (law.pos n).le
  have h₂ := div_le_div_of_nonneg_right hpair.2 (law.pos n).le
  simp only [sub_div,Finset.sum_div,Finset.sum_sub_distrib] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem stepMass_bounds {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 J))
    (h : Division a m J) {lo hi : ℕ → ℝ} {ε : ℝ}
    (hb : ∀ i ∈ Finset.range m, ∀ t ∈ Icc (a i) (a (i+1)),
       g t - 2*ε ≤ lo i ∧ hi i ≤ g t + 2*ε) :
    let I := cStar * ∫ t in (0:ℝ)..J, rare (g t)
    I * exp (-ε) ≤ stepMass a m hi ∧ stepMass a m lo ≤ I * exp ε := by
  intro I
  have hc : 0 < cStar := by unfold cStar; positivity
  have hI (i) (hi' : i < m) :
      IntervalIntegrable (fun t => rare (g t)) volume (a i) (a (i+1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (h.strict (Nat.lt_succ_self i)).le]
    have hsub : Icc (a i) (a (i+1)) ⊆ Icc 0 J := Icc_subset_Icc
      (h.first.ge.trans (h.strict.monotone (Nat.zero_le _)))
      ((h.strict.monotone (show i+1 ≤ m from hi')).trans h.last.le)
    unfold rare
    exact continuous_exp.comp_continuousOn ((hg.mono hsub).neg.div_const 2)
  have he (x : ℝ) : I * exp x = ∑ i ∈ Finset.range m, cStar *
      ∫ t in a i..a (i+1), rare (g t) * exp x := by
    simp_rw [intervalIntegral.integral_mul_const]
    rw [← Finset.mul_sum,← Finset.sum_mul,intervalIntegral.sum_integral_adjacent_intervals hI,
      h.first,h.last,← mul_assoc]
  rw [he,he]
  unfold stepMass
  constructor
  · refine Finset.sum_le_sum fun i hi' => ?_
    rw [mul_assoc,← smul_eq_mul (a (i+1)-a i),← intervalIntegral.integral_const]
    apply mul_le_mul_of_nonneg_left _ hc.le
    refine intervalIntegral.integral_mono_on (h.strict (Nat.lt_succ_self i)).le
      ((hI i (Finset.mem_range.mp hi')).mul_const _) intervalIntegrable_const ?_
    intro t ht
    unfold rare
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith [(hb i hi' t ht).2])
  refine Finset.sum_le_sum fun i hi' => ?_
  rw [mul_assoc,← smul_eq_mul (a (i+1)-a i),← intervalIntegral.integral_const]
  apply mul_le_mul_of_nonneg_left _ hc.le
  refine intervalIntegral.integral_mono_on (h.strict (Nat.lt_succ_self i)).le
    intervalIntegrable_const ((hI i (Finset.mem_range.mp hi')).mul_const _) ?_
  intro t ht
  unfold rare
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith [(hb i hi' t ht).1])


open ScanRecords

theorem window_limit (law : IntervalLaw μ E ρ J) (hj : 0 < J)
    {g : ℝ → ℝ} {G : ℕ → ℝ → ℝ} (hg : ContinuousOn g (Icc 0 J))
    (hG : TendstoUniformlyOn G g atTop (Icc 0 J)) :
    Tendsto (fun n => μ.real (window (E n) 0 J (G n))/ρ n) atTop
      (𝓝 (cStar * ∫ t in (0:ℝ)..J, rare (g t))) := by
  let I := cStar * ∫ t in (0:ℝ)..J, rare (g t)
  suffices hh : ∀ x y : ℝ, x < I → I < y → ∀ᶠ n in atTop,
      x < μ.real (window (E n) 0 J (G n))/ρ n ∧
        μ.real (window (E n) 0 J (G n))/ρ n < y by
    exact tendsto_order.mpr ⟨fun x hx =>
      (hh x (I+1) hx (by linarith)).mono fun _ h => h.1,
      fun y hy => (hh (I-1) y (by linarith) hy).mono fun _ h => h.2⟩
  intro x y hx hy
  have h₁ : Tendsto (fun ε : ℝ => I * exp (-ε)) (𝓝[>] 0) (𝓝 I) := by
    simpa using (show Continuous (fun ε : ℝ => I * exp (-ε)) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  have h₂ : Tendsto (fun ε : ℝ => I * exp ε) (𝓝[>] 0) (𝓝 I) := by
    simpa using (show Continuous (fun ε : ℝ => I * exp ε) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  obtain ⟨ε,hε,hx',hy'⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
    ((h₁.eventually (lt_mem_nhds hx)).and (h₂.eventually (gt_mem_nhds hy)))).exists
  change 0 < ε at hε
  have he := half_pos hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) _ he
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (div_pos hδ hj)
  have hw : J/((k:ℝ)+1) < δ := by
    simpa only [div_mul_eq_mul_div,one_mul] using (lt_div_iff₀ hj).mp hk
  let a := grid J k
  have h : Division a (k+1) J := ⟨start _ _,finish _ _,fun _ _ hij =>
    mul_lt_mul_of_pos_right (by exact_mod_cast hij) (by positivity)⟩
  let lo := fun i => g (a i) - ε
  let hi := fun i => g (a i) + ε
  have hclose (i) (hi' : i ∈ Finset.range (k+1)) (t) (ht : t ∈ Icc (a i) (a (i+1))) :
      t ∈ Icc 0 J ∧ |g t - g (a i)| < ε/2 := by
    obtain ⟨ha,hab,hb⟩ := step hj hi'
    have ht' : t ∈ Icc 0 J := ⟨ha.trans ht.1, ht.2.trans hb⟩
    refine ⟨ht',?_⟩
    rw [← Real.dist_eq]
    apply hd t ht' (a i) ⟨ha,hab.le.trans hb⟩
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have eq : a (i+1) = a i + J/((k:ℝ)+1) := by simp [a,grid,add_mul]
    linarith [ht.2]
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hj.le) hg
  have hmin (i) (hi' : i ∈ Finset.range (k+1)) : g z ≤ hi i := by
    obtain ⟨ha,hab,hb⟩ := step hj hi'
    exact (hz (show a i ∈ Icc 0 J from ⟨ha,hab.le.trans hb⟩)).trans
      (le_add_of_nonneg_right hε.le)
  have hs := stepMass_bounds hg h (lo := lo) (hi := hi) (ε := ε) (by
    intro i hi' t ht
    obtain ⟨hl,hu⟩ := abs_lt.mp (hclose i hi' t ht).2
    unfold lo hi
    constructor <;> linarith)
  obtain ⟨L,U,hL,hU,hb⟩ := step_limits law hj h (Nat.succ_pos _) (lo := lo) (g := G) hmin
    (by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hG _ he] with n hn
      intro i hi' t ht
      obtain ⟨ht',hc⟩ := hclose i hi' t ht
      obtain ⟨hl,hu⟩ := abs_lt.mp hc
      have hn' := hn t ht'
      rw [Real.dist_eq,abs_lt] at hn'
      unfold lo hi
      constructor <;> linarith [hn'.1, hn'.2])
  filter_upwards [hb,hL.eventually (lt_mem_nhds (lt_of_lt_of_le hx' hs.1)),
      hU.eventually (gt_mem_nhds (lt_of_le_of_lt hs.2 hy'))] with n hn hL' hU'
  exact ⟨lt_of_lt_of_le hL' hn.1,lt_of_le_of_lt hn.2 hU'⟩

end OracleCount.Penalised.Extreme.Fast.ScanSteps
