module

public import TameBins.EdgeSparseKnot
public import TameBins.EdgeSparseEvent
public import TameBins.NormalPieces
public import Count.PoissonWindow
import Mathlib.Tactic

/-!
# Sparse cells

`sparseCell : LineBound → SparseCell`. The mass of a sparse cell is between two constants, so all moments
of its number of observations `M` are bounded. The good event `Good` is that of `SparseKnot`: the cell has
one observation, away from its ends in the mass, and the guards hold on both sides. Then this
observation is a knot of all best lists over the cell. The event for the data in `[l,r]` is the same with
smaller constants in the guards. Its probability is a product, as the three parts use disjoint data.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.Edge.Sparse
open OracleCount (Batch poissonSample countIn)
open OracleCount.CLT (countField countIn_field countField_mono countField_le countIn_mono IsWin
  cen_moments)
open OracleCount.AlmostSure (countIn_union countIn_eq cnt)
open FreeCuts (Knot below upto)
open Rest (inside)

variable {f : ℝ → ℝ} {n m : ℕ} {I J : Set ℝ} {w : Batch} {X : Fin m → ℝ}
  {a b c d l r ρ ρ' B L R x y : ℝ}

/-! ## The density is continuous -/

theorem slow_cont (h : Slow f I) (hf : Density f) (hc : c ∈ I) (hd : d ∈ I) (h0 : 0 < c) :
    ContinuousOn f (Icc c d) := by
  have key : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, x ≤ y → |f x - f y| ≤ 2 * f c / c * (y - x) := by
    intro x hx y hy hxy
    have hxI := h.interval.out hc hd hx
    have hyI := h.interval.out hc hd hy
    have hx0 : 0 < x := h0.trans_le hx.1
    have hy0 : 0 < y := hx0.trans_le hxy
    have h1 := h.antitone hf hxI hyI hx0 hxy
    have h2 := h.antitone hf hc hxI h0 hx.1
    have h3 := h.rise x hxI y hyI hx0 hxy
    have h4 : f x * (x / y) ^ 2 ≤ f y := by
      have h5 : (x / y) ^ (2 : ℝ) ≤ (x / y) ^ (9 / 8 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hy0).2 hxy) (by norm_num)
      rw [Real.rpow_two, Real.div_rpow hx0.le hy0.le] at h5
      calc f x * (x / y) ^ 2 ≤ f x * (x ^ (9 / 8 : ℝ) / y ^ (9 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left h5 (hf.nonneg x)
        _ = f x * x ^ (9 / 8 : ℝ) / y ^ (9 / 8 : ℝ) := by ring
        _ ≤ f y := by rwa [div_le_iff₀ (Real.rpow_pos_of_pos hy0 _)]
    have hz : x / y ≤ 1 := (div_le_one hy0).2 hxy
    have hz0 : 0 ≤ x / y := by positivity
    rw [abs_of_nonneg (by linarith)]
    calc f x - f y ≤ f x * (1 - (x / y) ^ 2) := by linarith
      _ ≤ f x * (2 * (1 - x / y)) := by
        refine mul_le_mul_of_nonneg_left ?_ (hf.nonneg x); nlinarith [sq_nonneg (1 - x / y)]
      _ ≤ f c * (2 * (1 - x / y)) := by gcongr
      _ = 2 * f c / y * (y - x) := by field_simp
      _ ≤ 2 * f c / c * (y - x) := by
        have := hf.nonneg c
        gcongr
        exact hy.1
  have hK : 0 ≤ 2 * f c / c := by have := hf.nonneg c; positivity
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨2 * f c / c, hK⟩) fun x hx y hy => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq]
  change |f x - f y| ≤ 2 * f c / c * |x - y|
  rcases le_total x y with k | k
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 k)]; exact key x hx y hy k
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 k)]; exact key y hy x hx k

/-! ## The size -/

/-- The number of observations in the cell. -/
def num (c d : ℝ) (w : Batch) : ℝ := countIn (Icc c d) w

/-- A bound for the moments, if the mass is at most `R`. -/
def bound (R : ℝ) : ℝ := 1 + 8 * (3 * R ^ 2 + R + R ^ 4)

theorem num_moments [IsProbabilityMeasure (law f)] (hf : Density f) (hcd : c ≤ d)
    (hR : mass f n d - mass f n c ≤ R) :
    MemLp (num c d) 4 (poissonSample (law f) n) ∧
      ∫ w, (1 + num c d w ^ 4) ∂poissonSample (law f) n ≤ bound R := by
  have hm : Measurable (num c d) := (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
    (OracleCount.measurable_countIn measurableSet_Icc)
  have h4 : MemLp (num c d) 4 (poissonSample (law f) n) := by
    refine (OracleCount.CLT.size_facts (μ := law f) (n := n)).1.mono hm.aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [num, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.2 (OracleCount.AlmostSure.countIn_le _ w)
  refine ⟨h4, ?_⟩
  obtain ⟨c1, -, -, c4⟩ := cen_moments (μ := law f) (n := n) (S := Icc c d) measurableSet_Icc
  rw [mass_Icc hf n hcd] at c4
  set v := mass f n d - mass f n c
  have hv : 0 ≤ v := sub_nonneg.2 (mass_mono hf n hcd)
  have hle (w : Batch) : 1 + num c d w ^ 4 ≤ 1 + 8 * (OracleCount.CLT.cen (law f) n (Icc c d) w ^ 4 + v ^ 4) := by
    have e : num c d w = OracleCount.CLT.cen (law f) n (Icc c d) w + v := by
      rw [OracleCount.CLT.cen, mass_Icc hf n hcd, num]; ring
    rw [e]
    nlinarith [sq_nonneg (OracleCount.CLT.cen (law f) n (Icc c d) w - v), sq_nonneg (OracleCount.CLT.cen (law f) n (Icc c d) w + v),
      sq_nonneg (OracleCount.CLT.cen (law f) n (Icc c d) w ^ 2 - v ^ 2),
      mul_nonneg (sq_nonneg (OracleCount.CLT.cen (law f) n (Icc c d) w - v))
        (add_nonneg (sq_nonneg (OracleCount.CLT.cen (law f) n (Icc c d) w)) (sq_nonneg v)),
      sq_nonneg ((OracleCount.CLT.cen (law f) n (Icc c d) w - v) ^ 2)]
  have i1 : Integrable (fun w => OracleCount.CLT.cen (law f) n (Icc c d) w ^ 4 + v ^ 4)
      (poissonSample (law f) n) := c1.add (integrable_const _)
  have hint : Integrable (fun w => 1 + 8 * (OracleCount.CLT.cen (law f) n (Icc c d) w ^ 4 + v ^ 4))
      (poissonSample (law f) n) := (integrable_const _).add (i1.const_mul 8)
  refine (integral_mono_of_nonneg (ae_of_all _ fun w => by positivity) hint
    (ae_of_all _ hle)).trans ?_
  rw [integral_add (integrable_const _) (i1.const_mul 8),
    integral_const_mul, integral_add c1 (integrable_const _), c4]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  unfold bound
  gcongr

/-- **The size of the cell**, for a mass of at most `R`. -/
theorem size [IsProbabilityMeasure (law f)] (hf : Density f) (hn : 0 < n) (hcd : c < d)
    (hcont : ContinuousOn f (Icc c d)) (hsub : Icc c d ⊆ I) (hR : mass f n d - mass f n c ≤ R)
    {S : Set Batch} (hS : ∀ᵐ w ∂poissonSample (law f) n,
      Site (mass f n) I w.2 c d (w ∈ S) (num c d w)) :
    CellSize f n I c d (bound R) S (num c d) := by
  obtain ⟨h4, hb⟩ := num_moments (n := n) hf hcd.le hR
  have h0 (w) : 0 ≤ num c d w := Nat.cast_nonneg _
  have hv : 0 ≤ mass f n d - mass f n c := sub_nonneg.2 (mass_mono hf n hcd.le)
  have hR0 : 0 ≤ R := hv.trans hR
  have hb0 : 0 ≤ bound R := by unfold bound; positivity
  have i4 : Integrable (fun w => 1 + num c d w ^ 4) (poissonSample (law f) n) := by
    refine (integrable_const _).add ?_
    have := h4.integrable_norm_pow (by norm_num)
    refine this.congr (ae_of_all _ fun w => ?_)
    simp only [Real.norm_of_nonneg (h0 w)]
  refine ⟨?_, h0, h4.mono_exponent (by norm_num), ?_, fun win hw => ?_, hS⟩
  · let _ : MeasurableSpace Batch := countField I
    exact (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (countIn_field measurableSet_Icc hsub)
  · calc ∫ w, num c d w ^ 3 ∂poissonSample (law f) n
        ≤ ∫ w, (1 + num c d w ^ 4) ∂poissonSample (law f) n := by
          refine integral_mono_of_nonneg (ae_of_all _ fun w => pow_nonneg (h0 w) 3) i4
            (ae_of_all _ fun w => ?_)
          have := h0 w
          simp only
          nlinarith [sq_nonneg (num c d w ^ 2 - num c d w), sq_nonneg (num c d w - 1),
            sq_nonneg (num c d w), sq_nonneg (num c d w ^ 2 - 1)]
      _ ≤ bound R * 1 := by rwa [mul_one]
      _ ≤ _ := by gcongr; exact Real.one_le_rpow (by linarith) (by norm_num)
  · -- the count of the window is at most the number of observations
    set g := IccExtend hcd.le (domRestrict (Icc c d) f)
    have hg : Continuous g := (continuousOn_iff_continuous_domRestrict.mp hcont).Icc_extend'
    have hfg : ∀ᵐ x, x ∈ Ioo c d → f x = g x := ae_of_all _ fun x hx => by
      simp only [g]; rw [IccExtend_of_mem hcd.le _ (Ioo_subset_Icc_self hx)]; rfl
    rw [win_congr hw hfg]
    have hwm := hw.meas hg hn hcd
    have hle (w) : win g n c d w ^ 2 ≤ 1 + num c d w ^ 4 := by
      obtain ⟨k1, k2⟩ := hw.range hg hn hcd w
      have k3 : win g n c d w ≤ num c d w := k2.trans (by
        rw [cnt, num]; exact_mod_cast countIn_mono Ico_subset_Icc_self w)
      have k4 := pow_le_pow_left₀ k1 k3 2
      nlinarith [sq_nonneg (num c d w ^ 2 - 1), sq_nonneg (num c d w ^ 2)]
    calc Var[win g n c d; poissonSample (law f) n]
        ≤ ∫ w, win g n c d w ^ 2 ∂poissonSample (law f) n :=
          variance_le_expectation_sq hwm.aestronglyMeasurable
      _ ≤ ∫ w, (1 + num c d w ^ 4) ∂poissonSample (law f) n :=
          integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) i4 (ae_of_all _ hle)
      _ ≤ bound R * 1 := by rwa [mul_one]
      _ ≤ _ := by gcongr; linarith

/-! ## The good event -/

/-- One observation in `[a,b)`, none else in the cell, and the guards on both sides. -/
def Good (f : ℝ → ℝ) (n : ℕ) (J : Set ℝ) (a b c d ρ ρ' B : ℝ) : Set Batch :=
  {w | GuardL f n J c ρ B w} ∩ ({w | One a b c d w} ∩ {w | GuardR f n J d ρ' B w})

theorem good_meas (hf : Density f) (hJ : J.OrdConnected) (hc : c ∈ J) (hd : d ∈ J) (h1 : c ≤ a)
    (h2 : a ≤ b) (h3 : b ≤ d) : MeasurableSet[countField J] (Good f n J a b c d ρ ρ' B) :=
  @MeasurableSet.inter _ (countField J) _ _
    (countField_mono inter_subset_left _ (guardL_meas hf hJ hc))
    (@MeasurableSet.inter _ (countField J) _ _
      (countField_mono (hJ.out hc hd) _ (one_meas h1 h2 h3))
      (countField_mono inter_subset_left _ (guardR_meas hf hJ hd)))

theorem half_le [IsProbabilityMeasure (law f)] {E : Set Batch} (hE : MeasurableSet E)
    (h : poissonSample (law f) n Eᶜ ≤ ENNReal.ofReal (2 * Real.exp (-2))) :
    1 / 2 ≤ (poissonSample (law f) n).real E := by
  have h1 : (poissonSample (law f) n).real Eᶜ ≤ 2 * Real.exp (-2) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) h
  rw [probReal_compl_eq_one_sub hE] at h1
  have h2 : Real.exp (-2) ≤ 1 / 4 := by
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    rw [h4]; nlinarith
  linarith

theorem good_prob [IsProbabilityMeasure (law f)] (hB : LineBound) (hf : Density f)
    (hJ : J.OrdConnected) (hc : c ∈ J) (hd : d ∈ J) (h1 : c ≤ a) (h2 : a ≤ b) (h3 : b ≤ d)
    (h : mass f n b - mass f n a = 1) : Real.exp (-(mass f n d - mass f n c)) / 4 ≤
      (poissonSample (law f) n).real (Good f n J a b c d (5 / 4) (3 / 2) 8) := by
  have m1 := guardL_meas (n := n) (ρ := 5 / 4) (B := 8) hf hJ hc
  have m2 := one_meas h1 h2 h3
  have m3 := guardR_meas (n := n) (ρ := 3 / 2) (B := 8) hf hJ hd
  have hcd : c ≤ d := h1.trans (h2.trans h3)
  have d1 : Disjoint (J ∩ Iio c) (Icc c d ∪ J ∩ Ioi d) := disjoint_left.2 fun x hx hy => by
    have k : x < c := hx.2
    rcases hy with hy | hy
    · exact hy.1.not_gt k
    · have : d < x := hy.2
      linarith
  have d2 : Disjoint (Icc c d) (J ∩ Ioi d) := disjoint_left.2 fun x hx hy => hx.2.not_gt hy.2
  rw [Good, inter_prob d1 m1 (@MeasurableSet.inter _ (countField (Icc c d ∪ J ∩ Ioi d)) _ _
    (countField_mono subset_union_left _ m2) (countField_mono subset_union_right _ m3)),
    inter_prob d2 m2 m3, one_prob hf h1 h2 h3 h]
  have p1 := half_le (n := n) (countField_le _ _ m1)
    ((guardL_le hB hf (by norm_num) (by norm_num) (by norm_num)).trans
      (ENNReal.ofReal_le_ofReal (by norm_num)))
  have p3 := half_le (n := n) (countField_le _ _ m3)
    ((guardR_le hB hf (by norm_num) (by norm_num) (by norm_num)).trans
      (ENNReal.ofReal_le_ofReal (by gcongr; norm_num)))
  have he := Real.exp_pos (-(mass f n d - mass f n c))
  calc _ = 1 / 2 * (Real.exp (-(mass f n d - mass f n c)) * (1 / 2)) := by ring
    _ ≤ _ := by gcongr

/-! ## The knot -/

theorem below_eq (X : Fin m → ℝ) (x : ℝ) : countIn (Iio x) ⟨m, X⟩ = below X x := by
  classical
  rw [countIn_eq, below]; simp only [mem_Iio]

theorem upto_eq (X : Fin m → ℝ) (x : ℝ) : countIn (Iic x) ⟨m, X⟩ = upto X x := by
  classical
  rw [countIn_eq, upto]; simp only [mem_Iic]

theorem obs_eq (X : Fin m → ℝ) (S : Set ℝ) : Zone.Parts.obs X S = countIn S ⟨m, X⟩ := by
  classical
  rw [countIn_eq, Zone.Parts.obs]

theorem inside_le (hX : Function.Injective X) {p : Knot} {e : Option Knot}
    {s : List Knot} (hs : IsPart I X p e s) {S : Set ℝ} (hS : S.OrdConnected) (h : S ⊆ Icc c d) :
    (inside S s : ℝ) ≤ num c d ⟨m, X⟩ := by
  have h1 := Zone.Parts.inside_le_obs hX hs.chain (fun z hz => (hs.mem z hz).2) hS
  rw [obs_eq] at h1
  exact Nat.cast_le.2 (h1.trans (countIn_mono h _))

theorem exists_one (h : One a b c d ⟨m, X⟩) :
    ∃ i, X i ∈ Ico a b ∧ ∀ j, X j ∈ Icc c d → j = i := by
  classical
  obtain ⟨n1, n2, n3⟩ := h
  rw [countIn_eq] at n1 n2 n3
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 n2
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at n1 n3
  have hi' : i ∈ Finset.univ.filter fun i => X i ∈ Ico a b := by rw [hi]; simp
  refine ⟨i, (Finset.mem_filter.1 hi').2, fun j hj => ?_⟩
  have h4 : X j ∈ Ico a b := by
    refine ⟨?_, ?_⟩
    · by_contra! k; exact n1 (Finset.mem_univ j) ⟨hj.1, k⟩
    · by_contra! k; exact n3 (Finset.mem_univ j) ⟨k, hj.2⟩
  have h5 : j ∈ Finset.univ.filter fun i => X i ∈ Ico a b := by simpa using h4
  rw [hi] at h5
  simpa using h5

/-- **Sparse cells.** -/
theorem sparseCell (hB : LineBound) : SparseCell := by
  intro L hL
  obtain ⟨G, A, hG, hA, hK⟩ := sparseKnot L 8 (by linarith) (by norm_num)
  set M₀ := G + 1 + L * A
  have hM : L ≤ M₀ := by simp only [M₀]; nlinarith
  have hM0 : 0 < M₀ := by linarith
  have hbd : 0 < bound (2 * M₀) := by unfold bound; positivity
  refine ⟨M₀, bound (2 * M₀) + 2, 1 / 8, Real.exp (-(2 * M₀)) / 4, hM, by positivity, by norm_num,
    by positivity, fun f I n c d hf hI _ hn hc hd h0 ⟨hlam, hm1, hm2⟩ => ?_⟩
  have := hf.prob
  have hmono := mass_mono hf n
  have hcd : c < d := by
    by_contra! k; linarith [hmono k]
  have hsub : Icc c d ⊆ I := hI.interval.out hc hd
  have hLA : 0 < L * A := by positivity
  -- the place of the observation
  obtain ⟨a, ⟨ha1, ha2⟩, ha⟩ : ∃ a ∈ Icc c d, mass f n a = mass f n c + G :=
    intermediate_value_Icc hcd.le (cont hf n).continuousOn
      ⟨by linarith, by simp only [M₀] at hm1; linarith⟩
  obtain ⟨b, ⟨hb1, hb2⟩, hb⟩ : ∃ b ∈ Icc a d, mass f n b = mass f n c + G + 1 :=
    intermediate_value_Icc ha2 (cont hf n).continuousOn
      ⟨by linarith, by simp only [M₀] at hm1; linarith⟩
  have hca : c < a := by
    refine lt_of_le_of_ne ha1 fun k => ?_
    rw [← k] at ha; linarith
  have h1 : mass f n b - mass f n a = 1 := by linarith
  refine ⟨Good f n I a b c d (3 / 2) 2 8, num c d, (size hf hn hcd (slow_cont hI hf hc hd h0) hsub hm2
    ?_).mono (hmono hcd.le) (by linarith), good_meas hf hI.interval hc hd ha1 hb1 hb2,
      fun l hl r hr hlc hdr => ?_⟩
  · have : NullSingletonClass (law f) := by unfold law; infer_instance
    have := OracleCount.poissonSample_injective (μ := law f) n
    filter_upwards [this] with ⟨m, X⟩ hX
    refine ⟨?_, fun _ p e s hs => inside_le hX hs.1 ordConnected_Icc subset_rfl⟩
    rintro ⟨g1, g2, g3⟩
    obtain ⟨i, hi, hone⟩ := exists_one g2
    have hiv : X i ∈ Ioo c d := ⟨hca.trans_le hi.1, hi.2.trans_le hb2⟩
    have hiI : X i ∈ I := hsub (Ioo_subset_Icc_self hiv)
    have hi0 : 0 < X i := h0.trans hiv.1
    have hz : (X i, upto X (X i)) ∈ Gap.knots I X :=
      ⟨hiI, FreeCuts.below_le_upto X _, le_rfl⟩
    have hAX : A * X i ≤ d := by
      by_contra! k
      have k1 := hI.slope hf hiI hd hi0 hiv.2.le (hlam _ (Ioo_subset_Icc_self hiv))
      have k2 := hmono hi.2.le
      have k3 : L / X i * (d - X i) < L / X i * (A * X i) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
      have k4 : L / X i * (A * X i) = L * A := by field_simp
      simp only [M₀] at hm1
      linarith
    have knot (p : Knot) (e : Option Knot) (hp : p.1 ≤ c) (he : ∀ q ∈ e, d ≤ q.1)
        (hn' : e = none → ¬BddAbove I) :
        Passes (mass f n) I X p e (X i, upto X (X i)) (num c d ⟨m, X⟩) := fun s hs => by
      refine ⟨s, hs, hK f I n m X c d i hf hI hX hc hd h0 hlam hiv hone ?_ hAX ?_ ?_ p e s hs hp he
        hn', ?_⟩
      · linarith [hmono hi.1]
      · intro x hx hxc
        have k := g1 x hx hxc
        rwa [OracleCount.CLT.count_ico _ hxc, below_eq, below_eq] at k
      · intro x hx hdx
        have k := g3 x hx hdx
        have k2 : countIn (Iic x) ⟨m, X⟩ = countIn (Iic d) ⟨m, X⟩ + countIn (Ioc d x) ⟨m, X⟩ := by
          have k3 : Disjoint (Iic d) (Ioc d x) := disjoint_left.2 fun y h h' => h'.1.not_ge h
          rw [← Iic_union_Ioc_eq_Iic hdx, countIn_union k3]
        rw [upto_eq, upto_eq] at k2
        rw [k2]; push_cast; linarith
      · rw [sub_self, abs_zero]; exact Nat.cast_nonneg _
    refine ⟨_, hz, _, hz, hiv, hiv, fun p e hp he hn' => ⟨knot p e hp he hn', knot p e hp he hn'⟩,
      fun p e s hs => ⟨?_, ?_⟩⟩
    · exact inside_le hX hs.1 ordConnected_Icc (Icc_subset_Icc_right hiv.2.le)
    · exact inside_le hX hs.1 ordConnected_Icc (Icc_subset_Icc_left hiv.1.le)
  · have hl0 := hI.nonneg l hl
    have hlc' : l ≤ c := by linarith
    have hdr' : d ≤ r := by linarith
    have hcJ : c ∈ Icc l r := ⟨hlc', hcd.le.trans hdr'⟩
    have hdJ : d ∈ Icc l r := ⟨hlc'.trans hcd.le, hdr'⟩
    refine ⟨Good f n (Icc l r) a b c d (5 / 4) (3 / 2) 8,
      good_meas hf ordConnected_Icc hcJ hdJ ha1 hb1 hb2, ?_, ?_⟩
    · refine le_trans ?_ (good_prob hB hf ordConnected_Icc hcJ hdJ ha1 hb1 hb2 h1)
      gcongr
    · have e1 := farL_le (n := n) (B := 8) (I := I) (J := Icc l r) hB hf
        (fun x _ h h' => ⟨h, h'.trans hcJ.2⟩) ⟨le_rfl, hlc'.trans hcJ.2⟩ hlc'
      have e2 := farR_le (n := n) (B := 8) (I := I) (J := Icc l r) hB hf
        (fun x _ h h' => ⟨hdJ.1.trans h', h⟩) ⟨hlc'.trans hcJ.2, le_rfl⟩ hdr'
      have e1' := ENNReal.toReal_le_of_le_ofReal (by positivity) e1
      have e2' := ENNReal.toReal_le_of_le_ofReal (by positivity) e2
      have hle : (poissonSample (law f) n).real (Good f n (Icc l r) a b c d (5 / 4) (3 / 2) 8 \
          Good f n I a b c d (3 / 2) 2 8) ≤ 2 * Real.exp (-(1 / 8 * (mass f n c - mass f n l))) +
            2 * Real.exp (-(1 / 8 * (mass f n r - mass f n d))) := by
        refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
          (add_le_add e1' e2'))
        rintro w ⟨⟨g1, g2, g3⟩, hno⟩
        by_cases k : GuardL f n I c (3 / 2) 8 w
        · exact .inr ⟨g3, fun k' => hno ⟨k, g2, k'⟩⟩
        · exact .inl ⟨g1, k⟩
      refine hle.trans ?_
      have p1 := Real.exp_pos (-(1 / 8 * (mass f n c - mass f n l)))
      have p2 := Real.exp_pos (-(1 / 8 * (mass f n r - mass f n d)))
      nlinarith

end TameBins.Edge.Sparse
