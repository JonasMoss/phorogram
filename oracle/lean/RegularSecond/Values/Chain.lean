module

public import RegularSecond.Values.Peak

/-! # The sequence of stages

Slopes are elements of L²[0,1]. A slope at distance at most 1/8 from the constant 1/4 is admissible,
if its primitive has the right mean. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Values

variable {h k u : ℝ → ℝ} {m n N : ℕ} {δ : ℝ}

/-- Lebesgue measure on [0,1]. -/
abbrev unitM : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

theorem norm_sq_toLp (hu : MemLp u 2 unitM) : ‖hu.toLp u‖ ^ 2 = ∫ x in Ioc (0:ℝ) 1, u x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [hx]; simp [pow_two]

theorem slopeEnergy_eq (hu : MemLp u 2 unitM) : slopeEnergy u = ‖hu.toLp u‖ ^ 2 := by
  rw [norm_sq_toLp hu, slopeEnergy, intervalIntegral.integral_of_le zero_le_one]

theorem prim_le (hu : MemLp u 2 unitM) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |prim u x| ≤ ‖hu.toLp u‖ := by
  have hs : Ioc 0 x ⊆ Icc (0:ℝ) 1 := fun y hy => ⟨hy.1.le, hy.2.trans hx.2⟩
  have h1 : MemLp u 2 (volume.restrict (Ioc 0 x)) := hu.mono_measure (Measure.restrict_mono hs le_rfl)
  have h2 := sq_setIntegral_le measure_Ioc_lt_top.ne h1
  have h3 : ∫ y in Ioc 0 x, u y ^ 2 ≤ ∫ y in Ioc (0:ℝ) 1, u y ^ 2 :=
    setIntegral_mono_set (hu.integrable_sq.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (.of_forall fun _ => sq_nonneg _) (Ioc_subset_Ioc_right hx.2).eventuallySubset
  rw [Real.volume_real_Ioc_of_le hx.1, sub_zero] at h2
  rw [prim, intervalIntegral.integral_of_le hx.1]
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_toLp hu]
  have : 0 ≤ ∫ y in Ioc 0 x, u y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  nlinarith [hx.2]

theorem memLp_const_unit (c : ℝ) : MemLp (fun _ : ℝ => c) 2 unitM := memLp_const c

theorem memLp_integrable (hu : MemLp u 2 unitM) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable u volume 0 x := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx.1]
  exact (hu.integrable one_le_two).mono_measure (Measure.restrict_mono (Icc_subset_Icc_right hx.2) le_rfl)

theorem prim_sub (hu : MemLp u 2 unitM) (hk : MemLp k 2 unitM) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    prim (u - k) x = prim u x - prim k x :=
  intervalIntegral.integral_sub (memLp_integrable hu hx) (memLp_integrable hk hx)

theorem prim_add (hu : MemLp u 2 unitM) (hk : MemLp k 2 unitM) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    prim (u + k) x = prim u x + prim k x :=
  intervalIntegral.integral_add (memLp_integrable hu hx) (memLp_integrable hk hx)

theorem prim_diff_le (hu : MemLp u 2 unitM) (hk : MemLp k 2 unitM) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |prim u x - prim k x| ≤ ‖hu.toLp u - hk.toLp k‖ := by
  rw [← prim_sub hu hk hx, ← MemLp.toLp_sub]; exact prim_le _ hx

/-- The slope 1/4. -/
def base : Lp ℝ 2 unitM := (memLp_const_unit (1 / 4)).toLp fun _ => 1 / 4

theorem norm_base : ‖base‖ = 1 / 4 := by
  have h1 := norm_sq_toLp (memLp_const_unit (1 / 4))
  have h2 : ‖base‖ ^ 2 = (1 / 4) ^ 2 := by rw [base, h1]; simp
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp h2

theorem continuousOn_prim (hu : MemLp u 2 unitM) : ContinuousOn (prim u) (Icc 0 1) := by
  have h1 : IntegrableOn u (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]; exact hu.integrable one_le_two
  have h2 := intervalIntegral.continuousOn_primitive_interval h1
  rwa [uIcc_of_le zero_le_one] at h2

theorem adm_of_near (hu : MemLp u 2 unitM) (h1 : ‖hu.toLp u - base‖ ≤ 1 / 8)
    (h2 : ∫ x in (0:ℝ)..1, prim u x = 1 / 8) : Adm u := by
  have key (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |prim u x - x / 4| ≤ 1 / 8 := by
    have := prim_diff_le hu (memLp_const_unit (1 / 4)) hx
    have e : prim (fun _ => 1 / 4) x = x / 4 := by simp [prim]; ring
    rw [e] at this
    exact this.trans h1
  refine ⟨hu, ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have i : IntervalIntegrable (prim u) volume 0 1 :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact continuousOn_prim hu)
    change ∫ x in (0:ℝ)..1, (7 / 8 + prim u x) = 1
    rw [intervalIntegral.integral_add (by simp) i, h2]; norm_num
  · have := (abs_le.mp (key x hx)).1
    change 1 / 2 ≤ 7 / 8 + prim u x
    linarith [hx.1]
  · have := (abs_le.mp (key x hx)).2
    change 7 / 8 + prim u x ≤ 3 / 2
    linarith [hx.2]
  · rw [slopeEnergy_eq hu]
    have h3 := norm_sub_norm_le base (hu.toLp u)
    rw [norm_sub_rev, norm_base] at h3
    have : 0 < ‖hu.toLp u‖ := by linarith
    positivity

/-- One stage together with the tolerance for the next one. -/
structure State where
  h : ℝ → ℝ
  tol : ℝ
  good : Good h
  pos : 0 < tol
  mean : ∫ x in (0:ℝ)..1, prim h x = 1 / 8
  near : ‖good.memLp.toLp h - base‖ + 2 * tol ≤ 1 / 8

/-- What a stage adds. -/
structure Link (P : (ℝ → ℝ) → ℝ → ℕ → ℕ → Prop) (s t : State) (N n : ℕ) : Prop where
  dist : ‖t.good.memLp.toLp t.h - s.good.memLp.toLp s.h‖ ≤ s.tol
  half : t.tol ≤ s.tol / 2
  tiny : t.tol ≤ s.tol * scale N
  large : 1 / s.tol ≤ N
  pos : 0 < n
  size : |slopeEnergy s.h * n / (6 * N ^ 3) - 1| ≤ s.tol
  prop : P t.h s.tol N n

theorem scale_pos (hN : 2 ≤ N) : 0 < scale N := by
  have h1 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have := log_pos (by linarith : (1:ℝ) < N)
  unfold scale; positivity

theorem State.tol_le (s : State) : s.tol ≤ 1 / 16 := by
  have := s.near; have := norm_nonneg (s.good.memLp.toLp s.h - base); linarith

theorem State.next (s : State) {P : (ℝ → ℝ) → ℝ → ℕ → ℕ → Prop}
    (hP : ∃ (k : ℝ → ℝ) (N n : ℕ), Stage s.h k s.tol N n ∧
      (Adm (fun t => s.h t + k t) → P (fun t => s.h t + k t) s.tol N n)) :
    ∃ (t : State) (N n : ℕ), Link P s t N n := by
  obtain ⟨k, N, n, S, hk⟩ := hP
  have kc := continuous_of_lip S.lip
  have km := memLp_of_continuous kc
  have hm := s.good.memLp
  have hd : MemLp (fun t => s.h t + k t) 2 unitM := hm.add km
  have e1 : hd.toLp _ - hm.toLp _ = km.toLp k := by
    rw [sub_eq_iff_eq_add, add_comm]; exact MemLp.toLp_add hm km
  have n1 : ‖hd.toLp _ - hm.toLp _‖ ≤ s.tol := by
    rw [e1]
    refine le_of_sq_le_sq ?_ s.pos.le
    rw [norm_sq_toLp km]; exact S.small
  have n2 : ‖hd.toLp _ - base‖ ≤ ‖hm.toLp _ - base‖ + s.tol := by
    have := norm_add_le (hd.toLp _ - hm.toLp _) (hm.toLp _ - base)
    rw [sub_add_sub_cancel] at this; linarith
  have hmean : ∫ x in (0:ℝ)..1, prim (fun t => s.h t + k t) x = 1 / 8 := by
    have i {u} (hu : MemLp u 2 unitM) : IntervalIntegrable (prim u) volume 0 1 :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact continuousOn_prim hu)
    have e : ∫ x in (0:ℝ)..1, prim (fun t => s.h t + k t) x = ∫ x in (0:ℝ)..1, (prim s.h x + prim k x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      exact prim_add hm km hx
    have e2 : ∫ x in (0:ℝ)..1, prim k x = 0 := S.mean
    rw [e, intervalIntegral.integral_add (i hm) (i km), e2, s.mean, add_zero]
  have hnear := s.near
  have hpos := s.pos
  have ha : Adm (fun t => s.h t + k t) := adm_of_near hd (by linarith) hmean
  have hg : Good (fun t => s.h t + k t) := by
    refine ⟨ha, ?_⟩
    obtain ⟨L, a0, a1⟩ := s.good.lip
    obtain ⟨K, b0, b1⟩ := S.lip
    refine ⟨L + K, by positivity, fun x y => ?_⟩
    rw [add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (a1 x y) (b1 x y))
  have hN : 2 ≤ N := by
    have h1 := S.large
    have h2 : (16:ℝ) ≤ 1 / s.tol := by
      rw [le_div_iff₀ hpos]; linarith [s.tol_le]
    exact_mod_cast (by linarith : (2:ℝ) ≤ N)
  have hsc := scale_pos hN
  refine ⟨⟨_, min (s.tol / 2) (s.tol * scale N), hg, by positivity, hmean, ?_⟩, N, n, n1,
    min_le_left _ _, min_le_right _ _, S.large, S.pos, S.size, hk ha⟩
  have := min_le_left (s.tol / 2) (s.tol * scale N)
  linarith

/-- The start. -/
def start : State where
  h := fun _ => 1 / 4
  tol := 1 / 16
  good := by
    refine ⟨adm_of_near (memLp_const_unit _) ?_ ?_, 0, le_rfl, by simp⟩
    · rw [base, sub_self, norm_zero]; norm_num
    · have (x : ℝ) : prim (fun _ => 1 / 4) x = x * (1 / 4) := by simp [prim]
      simp only [this]; simp; norm_num
  pos := by norm_num
  mean := by
    have (x : ℝ) : prim (fun _ => 1 / 4) x = x * (1 / 4) := by simp [prim]
    simp only [this]; simp; norm_num
  near := by
    change ‖base - base‖ + _ ≤ _
    rw [sub_self, norm_zero]; norm_num

/-- Low at even stages and High at odd ones. -/
def Kind (i : ℕ) : (ℝ → ℝ) → ℝ → ℕ → ℕ → Prop := if Even i then Low else High

theorem exists_chain : ∃ (s : ℕ → State) (N n : ℕ → ℕ), ∀ i, Link (Kind i) (s i) (s (i + 1)) (N i) (n i) := by
  have st (i : ℕ) (s : State) : ∃ (t : State) (N n : ℕ), Link (Kind i) s t N n := by
    refine s.next ?_
    unfold Kind
    split_ifs
    · exact low_stage s.good s.pos
    · exact high_stage s.good s.pos
  choose t N n h using st
  let s : ℕ → State := fun i => Nat.rec start (fun i s => t i s) i
  exact ⟨s, fun i => N i (s i), fun i => n i (s i), fun i => h i (s i)⟩

end OracleCount.RegularSecond.Values
