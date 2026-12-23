module

public import CountClt.LowerMean
public import CountClt.NormalInput
public import CountClt.NormalLimit
public import CountClt.WindowClt
public import CountClt.Transfer
public import CountClt.WaveHalf
import Mathlib.Tactic

/-! # The windows for the normal limit

Section 8 of `oracle/notes/clt-lean.md`. The interval [0,1] is cut into 2k windows of the same
probability (`HalfGrid`). The median q is one of the cut points, for all k. The centred counts of
the windows satisfy the hypotheses of the normal limit over windows (`HalfGrid.windows`). The count
minus the sum over the windows has a small variance for a fixed sample size (`HalfGrid.near_iid`)
and in the Poisson model (`HalfGrid.near_poisson`). `sd_cuts` is the step to a fixed sample size
with two cuts in place of the median. It serves the densities whose median is a critical point. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure

/-! ### Fourth moments -/

section moments
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

theorem memLp_four_iff (hX : AEStronglyMeasurable X P) :
    MemLp X 4 P ↔ Integrable (fun w => X w ^ 4) P := by
  rw [← integrable_norm_rpow_iff hX (by norm_num) (by norm_num)]
  refine integrable_congr (ae_of_all _ fun w => ?_)
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast, Even.pow_abs (by decide)]

theorem four_two [IsFiniteMeasure P] (hX : MemLp X 4 P) : MemLp X 2 P :=
  hX.mono_exponent (by norm_num)

/-- The fourth moment around the mean. -/
theorem centred_four [IsProbabilityMeasure P] (hX : MemLp X 4 P) :
    ∫ w, (X w - ∫ v, X v ∂P)^4 ∂P ≤ 16 * ∫ w, X w ^ 4 ∂P := by
  have i4 := (memLp_four_iff hX.aestronglyMeasurable).mp hX
  have h2 := four_two hX
  set m := ∫ v, X v ∂P
  have h1 : m^2 ≤ ∫ w, X w ^ 2 ∂P := by
    have := variance_nonneg X P
    rw [variance_eq_sub h2] at this
    simp only [Pi.pow_apply] at this; linarith
  have h3 : MemLp (fun w => X w ^ 2) 2 P := by
    refine (memLp_two_iff_integrable_sq (hX.aestronglyMeasurable.pow 2)).mpr ?_
    exact i4.congr (ae_of_all _ fun w => by simp only [Pi.pow_apply]; ring)
  have h4 : (∫ w, X w ^ 2 ∂P)^2 ≤ ∫ w, X w ^ 4 ∂P := by
    have := variance_nonneg (fun w => X w ^ 2) P
    rw [variance_eq_sub h3] at this
    simp only [Pi.pow_apply, ← pow_mul] at this; linarith
  have h5 : m^4 ≤ ∫ w, X w ^ 4 ∂P := by
    refine le_trans ?_ h4
    calc m^4 = (m^2)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (sq_nonneg m) h1 2
  have h6 (x : ℝ) : (x-m)^4 ≤ 8*x^4 + 8*m^4 := by
    have a1 : (x-m)^2 ≤ 2*x^2 + 2*m^2 := by nlinarith [sq_nonneg (x+m)]
    calc (x-m)^4 = ((x-m)^2)^2 := by ring
      _ ≤ (2*x^2 + 2*m^2)^2 := pow_le_pow_left₀ (sq_nonneg _) a1 2
      _ ≤ _ := by nlinarith [sq_nonneg (x^2-m^2)]
  calc _ ≤ ∫ w, (8*X w ^ 4 + 8*m^4) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun w => by positivity)
          ((i4.const_mul 8).add (integrable_const _)) (ae_of_all _ fun w => h6 (X w))
    _ = 8*(∫ w, X w ^ 4 ∂P) + 8*m^4 := by
        rw [integral_add (i4.const_mul 8) (integrable_const _), integral_const_mul]; simp
    _ ≤ _ := by linarith

end moments

section counts
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {n : ℕ} {f : ℝ → ℝ} {X : Batch → ℝ} {a b : ℝ}
  {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

omit [IsProbabilityMeasure μ] in
theorem size_cen [IsProbabilityMeasure μ] (w : Batch) : cen μ n univ w = (w.1:ℝ) - n := by
  rw [cen, countIn_eq]; simp

/-- The sample size: all we need of its moments. -/
theorem size_facts : MemLp (fun w : Batch => (w.1:ℝ)) 4 (poissonSample μ n) ∧
    ∫ w, (w.1:ℝ) ∂poissonSample μ n = n ∧ Var[fun w => (w.1:ℝ); poissonSample μ n] = n := by
  obtain ⟨h1, h2, h3, -⟩ := cen_moments (μ := μ) (n := n) (S := univ) .univ
  simp only [size_cen, probReal_univ, mul_one] at h1 h2 h3
  have hm : Measurable fun w : Batch => (w.1:ℝ) :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp measurable_size
  have h4 : MemLp (fun w : Batch => (w.1:ℝ) - n) 4 (poissonSample μ n) :=
    (memLp_four_iff (hm.sub_const _).aestronglyMeasurable).mpr h1
  have h5 : MemLp (fun w : Batch => (w.1:ℝ)) 4 (poissonSample μ n) :=
    (h4.add (memLp_const (n:ℝ))).ae_eq (ae_of_all _ fun w => by simp)
  have h6 : ∫ w, (w.1:ℝ) ∂poissonSample μ n = n := by
    rw [integral_sub (h5.integrable (by norm_num)) (integrable_const _)] at h2
    simp only [integral_const, probReal_univ, one_smul] at h2; linarith
  refine ⟨h5, h6, ?_⟩
  rw [variance_eq_integral hm.aemeasurable, h6, h3]

theorem IsWin.meas (hw : IsWin win) (hf : Continuous f) (hn : 0 < n) (hab : a < b) :
    Measurable (win f n a b) := (hw.measurable hf hn hab).mono (countField_le _) le_rfl

theorem IsWin.four (hw : IsWin win) (hf : Continuous f) (hn : 0 < n) (hab : a < b) :
    MemLp (win f n a b) 4 (poissonSample μ n) := by
  refine (size_facts (μ := μ) (n := n)).1.mono (hw.meas hf hn hab).aestronglyMeasurable
    (ae_of_all _ fun w => ?_)
  obtain ⟨h1, h2⟩ := hw.range hf hn hab w
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg (by positivity)]
  exact h2.trans (by exact_mod_cast countIn_le _ w)

omit [IsProbabilityMeasure μ] in
theorem memLp_iid (hX : MemLp X 4 (poissonSample μ n)) (hm : Measurable X) :
    MemLp (fun x => X (draw n x)) 4 (iidLaw μ n) := by
  refine (memLp_four_iff (hm.comp (measurable_draw n)).aestronglyMeasurable).mpr ?_
  exact integrable_iid (X := fun w => X w ^ 4) ((memLp_four_iff hm.aestronglyMeasurable).mp hX)

/-- The variance of a local statistic at a fixed sample size. -/
theorem local_var {A : Set ℝ} (hA : MeasurableSet A) (hp : μ.real A ≤ 1/2) (hn : 4 ≤ n)
    (hX : Measurable[countField A] X) (h2 : MemLp X 2 (poissonSample μ n)) :
    Var[fun x => X (draw n x); iidLaw μ n] ≤ 3*Var[X; poissonSample μ n] := by
  have hm : Measurable X := hX.mono (countField_le A) le_rfl
  have hc : AEStronglyMeasurable (fun x => X (draw n x)) (iidLaw μ n) :=
    (hm.comp (measurable_draw n)).aestronglyMeasurable
  set m := ∫ v, X v ∂poissonSample μ n with hm'
  have h3 := variance_sub_const hc m
  rw [← h3]
  refine (variance_le_expectation_sq (hc.sub aestronglyMeasurable_const)).trans ?_
  rw [variance_eq_integral hm.aemeasurable]
  have h5 : Measurable[countField A] fun w => (X w - m)^2 := by
    let _ : MeasurableSpace Batch := countField A
    exact (Measurable.sub_const hX m).pow_const 2
  exact local_transfer (X := fun w => (X w - m)^2) hA hp hn h5
    (fun w => sq_nonneg _) (h2.sub (memLp_const m)).integrable_sq

end counts

/-! ### Windows of equal probability -/

/-- 2k windows of the same probability, and q is one of the ends. -/
structure HalfGrid (f : ℝ → ℝ) (q : ℝ) (k : ℕ) (p : ℕ → ℝ) : Prop where
  mono : Monotone p
  zero : p 0 = 0
  half : p k = q
  one : p (2*k) = 1
  step : ∀ j < 2*k, ∫ x in p j..p (j+1), f x = 1/(2*k:ℝ)

variable {f : ℝ → ℝ} {lo hi Λ q x : ℝ} {k n : ℕ} {p : ℕ → ℝ}
  {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-- The median and the grids. -/
theorem exists_half (h : Bounds f lo hi Λ) (hf : Continuous f) (hd : H1Density f) :
    ∃ q ∈ Ioo (0:ℝ) 1, (∫ x in (0:ℝ)..q, f x) = 1/2 ∧ ∀ k : ℕ, 0 < k → ∃ p, HalfGrid f q k p := by
  have hI (a b : ℝ) := hf.intervalIntegrable (μ := volume) a b
  obtain ⟨r, r1, r2, r3, r4, r5⟩ := mass_grid h hf le_rfl zero_lt_one le_rfl hd.mass two_pos
  have hq := r5 1 one_le_two
  have uniq {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
      (e : ∫ x in (0:ℝ)..a, f x = ∫ x in (0:ℝ)..b, f x) : a ≤ b := by
    by_contra! hc
    have h1 := (h.mass hf hb.1 hc.le ha.2).1
    rw [← intervalIntegral.integral_interval_sub_left (hI 0 _) (hI 0 _), e, sub_self] at h1
    nlinarith [h.lo_pos]
  refine ⟨r 1, ⟨(r4 1).1.lt_of_ne fun e => ?_, (r4 1).2.lt_of_ne fun e => ?_⟩, ?_, fun k hk => ?_⟩
  · rw [← e, intervalIntegral.integral_same] at hq; norm_num at hq
  · rw [e, hd.mass] at hq; norm_num at hq
  · rw [hq]; norm_num
  · have hk' : (0:ℝ) < k := by exact_mod_cast hk
    obtain ⟨p, p1, p2, p3, p4, p5⟩ :=
      mass_grid h hf le_rfl zero_lt_one le_rfl hd.mass (J := 2*k) (by positivity)
    have e : ∫ x in (0:ℝ)..p k, f x = ∫ x in (0:ℝ)..r 1, f x := by
      rw [p5 k (by omega), hq]; push_cast; field_simp
    refine ⟨p, p1, p2, le_antisymm (uniq (p4 k) (r4 1) e) (uniq (r4 1) (p4 k) e.symm),
      p3 _ le_rfl, fun j hj => ?_⟩
    rw [← intervalIntegral.integral_interval_sub_left (hI 0 _) (hI 0 _), p5 j hj.le, p5 (j+1) hj]
    push_cast; ring

namespace HalfGrid

theorem mem (g : HalfGrid f q k p) {j : ℕ} (hj : j ≤ 2*k) : p j ∈ Icc (0:ℝ) 1 :=
  ⟨g.zero ▸ g.mono (Nat.zero_le j), g.one ▸ g.mono hj⟩

/-- The lengths of the windows. -/
theorem gap (g : HalfGrid f q k p) (h : Bounds f lo hi Λ) (hf : Continuous f) {j : ℕ}
    (hj : j < 2*k) : lo*(p (j+1) - p j) ≤ 1/(2*k:ℝ) ∧ 1/(2*k:ℝ) ≤ hi*(p (j+1) - p j) := by
  have := h.mass hf (g.mem hj.le).1 (g.mono (Nat.le_succ j)) (g.mem hj).2
  rwa [g.step j hj] at this

theorem lt (g : HalfGrid f q k p) {j : ℕ} (hj : j < 2*k) : p j < p (j+1) := by
  refine (g.mono (Nat.le_succ j)).lt_of_ne fun e => ?_
  have h1 := g.step j hj
  have : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have e' : p (j+1) = p j := e.symm
  rw [e', intervalIntegral.integral_same] at h1
  exact (by positivity : (0:ℝ) < 1/(2*k:ℝ)).ne h1

theorem cell (hp : p 0 ≤ x) : ∀ m : ℕ, x < p m → ∃ j < m, p j ≤ x ∧ x < p (j+1)
  | 0, h => absurd h hp.not_gt
  | m+1, h => by
    rcases lt_or_ge x (p m) with h1 | h1
    · obtain ⟨j, hj, h2⟩ := cell hp m h1
      exact ⟨j, by omega, h2⟩
    · exact ⟨m, by omega, h1, h⟩

/-- The regions of the windows. The first one has also the part of the line outside of [0,1). -/
def region (p : ℕ → ℝ) (K : ℕ) (a : Fin K) : Set ℝ :=
  Ico (p a) (p (a+1)) ∪ if a.1 = 0 then (Ico 0 1)ᶜ else ∅

/-- The centred count of a window. -/
def centred (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) (f : ℝ → ℝ) (n : ℕ) (p : ℕ → ℝ) (K : ℕ)
    (a : Fin K) (w : Batch) : ℝ :=
  win f n (p a) (p (a+1)) w - ∫ v, win f n (p a) (p (a+1)) v ∂poissonSample (densLaw f) n

end HalfGrid

/-- The points p 0 < … < p K divide [0,1] into K windows. -/
structure Cuts (p : ℕ → ℝ) (K : ℕ) : Prop where
  zero : p 0 = 0
  one : p K = 1
  lt : ∀ j < K, p j < p (j+1)

namespace Cuts
variable {K : ℕ}
open HalfGrid

theorem mono (g : Cuts p K) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ K) : p i ≤ p j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (g.lt j (by omega)).le

theorem mem (g : Cuts p K) {j : ℕ} (hj : j ≤ K) : p j ∈ Icc (0:ℝ) 1 :=
  ⟨g.zero ▸ g.mono (Nat.zero_le j) hj, g.one ▸ g.mono hj le_rfl⟩

theorem sub_unit (g : Cuts p K) {j : ℕ} (hj : j < K) : Ico (p j) (p (j+1)) ⊆ Ico 0 1 :=
  Ico_subset_Ico (g.mem hj.le).1 (g.mem hj).2

theorem region_mass (g : Cuts p K) (hd : H1Density f) (a : Fin K) :
    (densLaw f).real (region p K a) = ∫ x in p a..p (a+1), f x := by
  have := hd.prob
  have h1 : densLaw f (Ico (0:ℝ) 1)ᶜ = 0 := by
    have h1 : (densLaw f).real (Ico 0 1) = 1 := by
      rw [densLaw_mass hd le_rfl zero_le_one le_rfl]; exact hd.mass
    have h2 := probReal_compl_eq_one_sub (μ := densLaw f)
      (measurableSet_Ico (a := (0:ℝ)) (b := 1))
    rw [h1, sub_self] at h2
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h2
  have h2 : densLaw f (if a.1 = 0 then (Ico (0:ℝ) 1)ᶜ else ∅) = 0 := by
    split_ifs
    · exact h1
    · exact measure_empty
  rw [region, measureReal_congr (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr h2)),
    densLaw_mass hd (g.mem a.2.le).1 (g.lt a a.2).le (g.mem a.2).2]

theorem region_disj (g : Cuts p K) :
    Pairwise fun a b : Fin K => Disjoint (region p K a) (region p K b) := by
  have key (a b : Fin K) (hab : a.1 < b.1) : Disjoint (region p K a) (region p K b) := by
    rw [disjoint_left]
    intro x hx hx'
    have hb : b.1 ≠ 0 := by omega
    rw [region, ite_eq_right hb, union_empty] at hx'
    rcases hx with hx | hx
    · exact (hx.2.trans_le (g.mono hab b.2.le)).not_ge hx'.1
    · split_ifs at hx
      · exact hx (g.sub_unit b.2 hx')
      · exact hx
  intro a b hab
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
  · exact key a b h
  · exact (key b a h).symm

theorem region_cover (g : Cuts p K) (hK : 0 < K) : ⋃ a, region p K a = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
  by_cases hx : x ∈ Ico (0:ℝ) 1
  · obtain ⟨j, hj, h1⟩ := HalfGrid.cell (p := p) (x := x) (by rw [g.zero]; exact hx.1) K
      (by rw [g.one]; exact hx.2)
    exact ⟨⟨j, hj⟩, .inl h1⟩
  · exact ⟨⟨0, hK⟩, .inr (by simpa using hx)⟩

end Cuts

theorem region_measurable (p : ℕ → ℝ) (K : ℕ) (a : Fin K) :
    MeasurableSet (HalfGrid.region p K a) := by
  unfold HalfGrid.region
  split_ifs
  · exact measurableSet_Ico.union measurableSet_Ico.compl
  · exact measurableSet_Ico.union .empty

namespace HalfGrid

theorem cuts (g : HalfGrid f q k p) : Cuts p (2*k) := ⟨g.zero, g.one, fun _ hj => g.lt hj⟩

theorem region_disj (g : HalfGrid f q k p) :
    Pairwise fun a b : Fin (2*k) => Disjoint (region p (2*k) a) (region p (2*k) b) :=
  g.cuts.region_disj

theorem region_mass (g : HalfGrid f q k p) (hd : H1Density f) (a : Fin (2*k)) :
    (densLaw f).real (region p (2*k) a) = 1/(2*k:ℝ) := by
  rw [g.cuts.region_mass hd, g.step a a.2]

/-- The centred counts satisfy all hypotheses of the normal limit. -/
theorem windows (g : HalfGrid f q k p) (h : Bounds f lo hi Λ) (hf : Continuous f) (hd : H1Density f)
    [IsProbabilityMeasure (densLaw f)] {L M₄ : ℝ} (hn : 0 < n) (hk : 0 < k) (hL : 1 ≤ L)
    (k1 : (n:ℝ)^(1/3:ℝ)/(2*L) ≤ 2*k) (k2 : (2*k:ℝ) ≤ (n:ℝ)^(1/3:ℝ)/L) (hLhi : hi ≤ L)
    (hM : 0 ≤ M₄) (hw : IsWin win)
    (he : ∀ x z, 0 ≤ x → z ≤ 1 → 1*(n:ℝ)^(-(1/3):ℝ) ≤ z-x →
      ∫ w, win f n x z w ^ 4 ∂poissonSample (densLaw f) n ≤ M₄*((n:ℝ)^(2/3:ℝ)*(z-x))^4) :
    Windows (densLaw f) (16*(M₄*(2*L/lo)^4)) (1/(2*L)) n (region p (2*k))
      (centred win f n p (2*k)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  set T := (n:ℝ)^(1/3:ℝ) with hT
  have hT0 : 0 < T := by positivity
  have hL0 : 0 < L := by linarith
  have hlo := h.lo_pos
  have eT : (n:ℝ)^(-(1/3):ℝ) = T⁻¹ := Real.rpow_neg hn'.le _
  have e2 : (n:ℝ)^(2/3:ℝ) = T^2 := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have e4 : (n:ℝ)^(4/3:ℝ) = T^4 := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have mL (a : Fin (2*k)) := hw.four (μ := densLaw f) hf hn (g.lt a.2)
  refine ⟨?_, ?_, region_measurable _ _, g.cuts.region_disj, g.cuts.region_cover (by omega),
    fun a => ?_, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · push_cast; rw [one_div_mul_eq_div]; exact k1
  · push_cast
    refine k2.trans (div_le_div_of_nonneg_left hT0.le (by positivity) ?_)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [g.region_mass hd]
    push_cast
    have h1 : 1/(2*L) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact ⟨div_le_div_of_nonneg_right h1 (by positivity),
      one_div_le_one_div_of_le (by positivity) (mul_le_of_le_one_left (by positivity) h1)⟩
  · exact ((hw.measurable hf hn (g.lt a.2)).sub_const _).mono
      (countField_mono subset_union_left) le_rfl
  · unfold centred
    rw [integral_sub ((mL a).integrable (by norm_num)) (integrable_const _)]
    simp
  · have m1 := (mL a).sub
      (memLp_const (∫ v, win f n (p a) (p (a+1)) v ∂poissonSample (densLaw f) n))
    refine ⟨(memLp_four_iff m1.aestronglyMeasurable).mp m1, (centred_four (mL a)).trans ?_⟩
    obtain ⟨g1, g2⟩ := g.gap h hf a.2
    have g0 := sub_pos.mpr (g.lt a.2)
    set ℓ := p (a+1) - p a
    have h3 : 1*(n:ℝ)^(-(1/3):ℝ) ≤ ℓ := by
      rw [eT, one_mul, inv_le_iff_one_le_mul₀ hT0]
      have a1 : 1 ≤ hi*ℓ*(2*k) := (div_le_iff₀ (by positivity)).mp g2
      have a2 : hi*ℓ ≤ L*ℓ := mul_le_mul_of_nonneg_right hLhi g0.le
      have a3 : (2*k:ℝ)*L ≤ T := (le_div_iff₀ hL0).mp k2
      calc 1 ≤ hi*ℓ*(2*k) := a1
        _ ≤ L*ℓ*(2*k) := by gcongr
        _ = ℓ*(2*k*L) := by ring
        _ ≤ ℓ*T := by gcongr
    have h4 := he _ _ (g.mem a.2.le).1 (g.mem a.2).2 h3
    have h5 : T*ℓ ≤ 2*L/lo := by
      rw [le_div_iff₀ hlo]
      have a1 : lo*ℓ*(2*k) ≤ 1 := (le_div_iff₀ (by positivity)).mp g1
      have a2 : T ≤ 2*k*(2*L) := (div_le_iff₀ (by positivity)).mp k1
      calc T*ℓ*lo ≤ 2*k*(2*L)*ℓ*lo := by gcongr
        _ = (lo*ℓ*(2*k))*(2*L) := by ring
        _ ≤ 1*(2*L) := by gcongr
        _ = _ := one_mul _
    rw [e4]
    rw [e2] at h4
    calc _ ≤ 16*(M₄*(T^2*ℓ)^4) := by gcongr
      _ = 16*(M₄*((T*ℓ)^4*T^4)) := by ring
      _ ≤ 16*(M₄*((2*L/lo)^4*T^4)) := by gcongr
      _ = _ := by ring

/-! ### The rest -/

/-- The sum of the centred counts. -/
theorem total_eq (w : Batch) : total (centred win f n p (2*k)) w =
    ∑ a ∈ Finset.range (2*k), win f n (p a) (p (a+1)) w -
      ∑ a ∈ Finset.range (2*k), ∫ v, win f n (p a) (p (a+1)) v ∂poissonSample (densLaw f) n := by
  rw [total, ← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range fun a =>
    win f n (p a) (p (a+1)) w - ∫ v, win f n (p a) (p (a+1)) v ∂poissonSample (densLaw f) n]
  rfl

theorem sum_memLp (g : HalfGrid f q k p) (hf : Continuous f) [IsProbabilityMeasure (densLaw f)]
    (hn : 0 < n) (hw : IsWin win) {m i : ℕ} (hm : i + m ≤ 2*k) :
    MemLp (fun w => ∑ a ∈ Finset.range m, win f n (p (i+a)) (p (i+a+1)) w) 4
      (poissonSample (densLaw f) n) :=
  memLp_finsetSum _ fun a ha => hw.four hf hn (g.lt (by have := Finset.mem_range.mp ha; omega))

theorem sum_meas (g : HalfGrid f q k p) (hf : Continuous f) (hn : 0 < n) (hw : IsWin win) {m i : ℕ}
    (hm : i + m ≤ 2*k) : Measurable[countField (Ico (p i) (p (i+m)))]
      fun w => ∑ a ∈ Finset.range m, win f n (p (i+a)) (p (i+a+1)) w := by
  let _ : MeasurableSpace Batch := countField (Ico (p i) (p (i+m)))
  refine Finset.measurable_sum _ fun a ha => ?_
  have ha := Finset.mem_range.mp ha
  exact (hw.measurable hf hn (g.lt (by omega))).mono
    (countField_mono (Ico_subset_Ico (g.mono (by omega)) (g.mono (by omega)))) le_rfl

/-- The variance of the rest in the Poisson model. -/
theorem near_poisson (g : HalfGrid f q k p) (hf : Continuous f) [IsProbabilityMeasure (densLaw f)]
    (hn : 0 < n) (hw : IsWin win) :
    Var[fun w => win f n 0 1 w - total (centred win f n p (2*k)) w; poissonSample (densLaw f) n] =
      Var[fun w => win f n (p 0) (p (2*k)) w -
        ∑ a ∈ Finset.range (2*k), win f n (p a) (p (a+1)) w; poissonSample (densLaw f) n] := by
  have m1 := g.sum_memLp hf hn hw (m := 2*k) (i := 0) (by omega)
  simp only [zero_add] at m1
  have e : (fun w => win f n 0 1 w - total (centred win f n p (2*k)) w) = fun w =>
      (win f n 0 1 - fun w => ∑ a ∈ Finset.range (2*k), win f n (p a) (p (a+1)) w) w +
        ∑ a ∈ Finset.range (2*k), ∫ v, win f n (p a) (p (a+1)) v ∂poissonSample (densLaw f) n := by
    funext w
    rw [total_eq]; simp only [Pi.sub_apply]; ring
  rw [g.zero, g.one, e, variance_add_const
    ((hw.four hf hn zero_lt_one).sub m1).aestronglyMeasurable]
  rfl

/-- The standard deviation of the rest at a fixed sample size: one defect at the median, and the
defects of both halves. -/
theorem near_iid (g : HalfGrid f q k p) (hf : Continuous f) (hd : H1Density f)
    [IsProbabilityMeasure (densLaw f)] (hq : q ∈ Ioo (0:ℝ) 1)
    (hq2 : (∫ x in (0:ℝ)..q, f x) = 1/2) (hn : 4 ≤ n) (hw : IsWin win) {V E C : ℝ}
    (hC : ∀ D : Batch → ℝ, Measurable D →
      Integrable (fun w => D w ^ 4) (poissonSample (densLaw f) n) →
      (∫ X, D (draw n X) ^ 2 ∂iidLaw (densLaw f) n)^2 ≤
        C * √n * ∫ w, D w ^ 4 ∂poissonSample (densLaw f) n) (hC0 : 0 ≤ C)
    (hE : ∫ w, (win f n 0 1 w - win f n 0 q w - win f n q 1 w)^4 ∂poissonSample (densLaw f) n ≤ E)
    (h1 : Var[fun w => win f n (p 0) (p k) w - ∑ a ∈ Finset.range k, win f n (p a) (p (a+1)) w;
      poissonSample (densLaw f) n] ≤ V)
    (h2 : Var[fun w => win f n (p k) (p (k+k)) w -
      ∑ a ∈ Finset.range k, win f n (p (k+a)) (p (k+a+1)) w; poissonSample (densLaw f) n] ≤ V) :
    √Var[fun X => win f n 0 1 (draw n X) - total (centred win f n p (2*k)) (draw n X);
      iidLaw (densLaw f) n] ≤ √(√(C*√n*E)) + 2*√(3*V) := by
  have hn0 : 0 < n := by omega
  have hq1 : ∫ x in q..1, f x = 1/2 := by
    have hI (a b : ℝ) := hf.intervalIntegrable (μ := volume) a b
    rw [← intervalIntegral.integral_interval_sub_left (hI 0 _) (hI 0 _), hd.mass, hq2]; norm_num
  rw [g.zero, g.half] at h1
  rw [g.half, ← two_mul, g.one] at h2
  set D : Batch → ℝ := fun w => win f n 0 1 w - win f n 0 q w - win f n q 1 w with hD
  set T₁ : Batch → ℝ := fun w => win f n 0 q w - ∑ a ∈ Finset.range k, win f n (p a) (p (a+1)) w
    with hT₁
  set T₂ : Batch → ℝ := fun w => win f n q 1 w -
    ∑ a ∈ Finset.range k, win f n (p (k+a)) (p (k+a+1)) w with hT₂
  have s1 := g.sum_memLp hf hn0 hw (m := k) (i := 0) (by omega)
  have s2 := g.sum_memLp hf hn0 hw (m := k) (i := k) (by omega)
  have u2 := g.sum_meas hf hn0 hw (m := k) (i := k) (by omega)
  simp only [zero_add] at s1
  have u1 : Measurable[countField (Ico 0 q)]
      fun w => ∑ a ∈ Finset.range k, win f n (p a) (p (a+1)) w := by
    have := g.sum_meas hf hn0 hw (m := k) (i := 0) (by omega)
    rw [g.zero, zero_add, g.half] at this
    simpa only [zero_add] using this
  rw [← two_mul, g.half, g.one] at u2
  have mD : MemLp D 4 (poissonSample (densLaw f) n) :=
    ((hw.four hf hn0 zero_lt_one).sub (hw.four hf hn0 hq.1)).sub (hw.four hf hn0 hq.2)
  have m1 : MemLp T₁ 4 (poissonSample (densLaw f) n) := (hw.four hf hn0 hq.1).sub s1
  have m2 : MemLp T₂ 4 (poissonSample (densLaw f) n) := (hw.four hf hn0 hq.2).sub s2
  have fD : Measurable D :=
    ((hw.meas hf hn0 zero_lt_one).sub (hw.meas hf hn0 hq.1)).sub (hw.meas hf hn0 hq.2)
  have f1 : Measurable[countField (Ico 0 q)] T₁ := by
    let _ : MeasurableSpace Batch := countField (Ico 0 q)
    exact Measurable.sub (hw.measurable hf hn0 hq.1) u1
  have f2 : Measurable[countField (Ico q 1)] T₂ := by
    let _ : MeasurableSpace Batch := countField (Ico q 1)
    exact Measurable.sub (hw.measurable hf hn0 hq.2) u2
  have v1 := local_var measurableSet_Ico
    (by rw [densLaw_mass hd le_rfl hq.1.le hq.2.le, hq2]) hn f1 (four_two m1)
  have v2 := local_var measurableSet_Ico
    (by rw [densLaw_mass hd hq.1.le hq.2.le le_rfl, hq1]) hn f2 (four_two m2)
  have iD := four_two (memLp_iid mD fD)
  have i1 := four_two (memLp_iid m1 (f1.mono (countField_le _) le_rfl))
  have i2 := four_two (memLp_iid m2 (f2.mono (countField_le _) le_rfl))
  have vD : Var[fun X => D (draw n X); iidLaw (densLaw f) n] ≤ √(C*√n*E) := by
    refine (variance_le_expectation_sq iD.aestronglyMeasurable).trans (Real.le_sqrt_of_sq_le ?_)
    refine (hC D fD ((memLp_four_iff mD.aestronglyMeasurable).mp mD)).trans ?_
    gcongr
  have e : (fun X => win f n 0 1 (draw n X) - total (centred win f n p (2*k)) (draw n X)) =
      fun X => (((fun X => D (draw n X)) + fun X => T₁ (draw n X)) + fun X => T₂ (draw n X)) X +
        ∑ a ∈ Finset.range (2*k), ∫ v, win f n (p a) (p (a+1)) v ∂poissonSample (densLaw f) n := by
    funext X
    have h3 := Finset.sum_range_add (fun a => win f n (p a) (p (a+1)) (draw n X)) k k
    rw [← two_mul] at h3
    rw [total_eq, h3]
    simp only [Pi.add_apply, hD, hT₁, hT₂]; ring
  rw [e, variance_add_const ((iD.add i1).add i2).aestronglyMeasurable]
  have t1 := sd_add (iD.add i1) i2
  have t2 := sd_add iD i1
  have t3 := Real.sqrt_le_sqrt vD
  have t4 := Real.sqrt_le_sqrt (v1.trans (mul_le_mul_of_nonneg_left h1 (by norm_num)))
  have t5 := Real.sqrt_le_sqrt (v2.trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))
  exact t1.trans (by
    change √Var[fun w => D (draw n w) + T₁ (draw n w); iidLaw (densLaw f) n] + _ ≤ _
    linarith)

end HalfGrid

/-! ### Two cuts in place of the median -/

/-- **The standard deviation at a fixed sample size with two cuts.** The points q₁ and q₂ cut [0,1]
into parts of mass at most 1/2, the defects at q₁ and q₂ are small, and Sᵢ is a statistic of the
data in part i. The standard deviation of the count minus S₁ + S₂ + S₃ is at most √3 times the sum
of the three local ones in the Poisson model, up to ε√n. -/
theorem sd_cuts (hf : Continuous f) (hd : H1Density f) [IsProbabilityMeasure (densLaw f)]
    {q₁ q₂ : ℝ} (h0 : 0 < q₁) (h12 : q₁ < q₂) (h1 : q₂ < 1) (m1 : (∫ x in (0:ℝ)..q₁, f x) ≤ 1/2)
    (m2 : (∫ x in q₁..q₂, f x) ≤ 1/2) (m3 : (∫ x in q₂..1, f x) ≤ 1/2)
    (d1 : SmallDefect f 0 q₁ 1) (d2 : SmallDefect f q₁ q₂ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ win, IsWin win → ∀ S₁ S₂ S₃ : Batch → ℝ,
      Measurable[countField (Ico 0 q₁)] S₁ → Measurable[countField (Ico q₁ q₂)] S₂ →
      Measurable[countField (Ico q₂ 1)] S₃ → MemLp S₁ 2 (poissonSample (densLaw f) n) →
      MemLp S₂ 2 (poissonSample (densLaw f) n) → MemLp S₃ 2 (poissonSample (densLaw f) n) →
      √Var[fun X => win f n 0 1 (draw n X) - (S₁ (draw n X) + S₂ (draw n X) + S₃ (draw n X));
          iidLaw (densLaw f) n] ≤
        √3*(√Var[fun w => win f n 0 q₁ w - S₁ w; poissonSample (densLaw f) n] +
          √Var[fun w => win f n q₁ q₂ w - S₂ w; poissonSample (densLaw f) n] +
          √Var[fun w => win f n q₂ 1 w - S₃ w; poissonSample (densLaw f) n]) + ε*√n := by
  filter_upwards [d1.iid hf (ε := (ε/2)^2) (by positivity),
    d2.iid hf (ε := (ε/2)^2) (by positivity), eventually_ge_atTop 4]
    with n b1 b2 hn win hw S₁ S₂ S₃ f1 f2 f3 l1 l2 l3
  have hn0 : 0 < n := by omega
  have two {X : Batch → ℝ} (hm : Measurable X) (hX : MemLp X 2 (poissonSample (densLaw f) n)) :
      MemLp (fun x => X (draw n x)) 2 (iidLaw (densLaw f) n) := by
    refine (memLp_two_iff_integrable_sq (hm.comp (measurable_draw n)).aestronglyMeasurable).mpr ?_
    exact integrable_iid (X := fun w => X w ^ 2) hX.integrable_sq
  -- one part
  have part {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hm : (∫ x in u..v, f x) ≤ 1/2)
      {S : Batch → ℝ} (hS : Measurable[countField (Ico u v)] S)
      (lS : MemLp S 2 (poissonSample (densLaw f) n)) :
      MemLp (fun X => win f n u v (draw n X) - S (draw n X)) 2 (iidLaw (densLaw f) n) ∧
      √Var[fun X => win f n u v (draw n X) - S (draw n X); iidLaw (densLaw f) n] ≤
        √3*√Var[fun w => win f n u v w - S w; poissonSample (densLaw f) n] := by
    have a1 : Measurable[countField (Ico u v)] fun w => win f n u v w - S w := by
      let _ : MeasurableSpace Batch := countField (Ico u v)
      exact Measurable.sub (hw.measurable hf hn0 huv) hS
    have a2 : MemLp (fun w => win f n u v w - S w) 2 (poissonSample (densLaw f) n) :=
      (four_two (hw.four hf hn0 huv)).sub lS
    rw [← Real.sqrt_mul (by norm_num)]
    exact ⟨two (a1.mono (countField_le _) le_rfl) a2,
      Real.sqrt_le_sqrt (local_var (X := fun w => win f n u v w - S w) measurableSet_Ico
        (by rwa [densLaw_mass hd hu huv.le hv]) hn a1 a2)⟩
  -- one defect
  have cut {x y z : ℝ} (h : ∫ X, cutDefect win f n x y z (draw n X) ^ 2 ∂iidLaw (densLaw f) n ≤
      (ε/2)^2*n) : MemLp (fun X => cutDefect win f n x y z (draw n X)) 2 (iidLaw (densLaw f) n) ∧
      √Var[fun X => cutDefect win f n x y z (draw n X); iidLaw (densLaw f) n] ≤ ε/2*√n := by
    have a3 := two (cutDefect_meas (x := x) (y := y) (z := z) hw hf hn0)
      (cutDefect_memLp hw hf hn0)
    refine ⟨a3, (Real.sqrt_le_sqrt
      ((variance_le_expectation_sq a3.aestronglyMeasurable).trans h)).trans (le_of_eq ?_)⟩
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  obtain ⟨p1, p1'⟩ := part le_rfl h0 (h12.trans h1).le m1 f1 l1
  obtain ⟨p2, p2'⟩ := part h0.le h12 h1.le m2 f2 l2
  obtain ⟨p3, p3'⟩ := part (h0.trans h12).le h1 le_rfl m3 f3 l3
  obtain ⟨c1, c1'⟩ := cut (b1 win hw)
  obtain ⟨c2, c2'⟩ := cut (b2 win hw)
  have e : (fun X => win f n 0 1 (draw n X) -
      (S₁ (draw n X) + S₂ (draw n X) + S₃ (draw n X))) = fun X =>
      (((cutDefect win f n 0 q₁ 1 (draw n X) + cutDefect win f n q₁ q₂ 1 (draw n X)) +
        (win f n 0 q₁ (draw n X) - S₁ (draw n X))) +
        (win f n q₁ q₂ (draw n X) - S₂ (draw n X))) +
          (win f n q₂ 1 (draw n X) - S₃ (draw n X)) := by
    funext X
    simp only [cutDefect, seg_pos zero_lt_one, seg_pos h0, seg_pos (h12.trans h1), seg_pos h12,
      seg_pos h1]
    ring
  rw [e]
  have s1 := sd_add (((c1.add c2).add p1).add p2) p3
  have s2 := sd_add ((c1.add c2).add p1) p2
  have s3 := sd_add (c1.add c2) p1
  have s4 := sd_add c1 c2
  have s5 := s1.trans (add_le_add (s2.trans (add_le_add (s3.trans (add_le_add
    (s4.trans (add_le_add c1' c2')) p1')) p2')) p3')
  exact s5.trans (le_of_eq (by ring))

end OracleCount.CLT
