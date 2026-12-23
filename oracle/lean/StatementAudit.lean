import SharpCount
import AlmostSure
import GridGeneral
import GridH1
import GridFine
import BorelCounts.Renewal
import ScoreWeight.Base

/-! # Sanity checks for the statements of the main theorems

These checks do not prove anything new. They show that the definitions mean what the words say, that
the hypotheses hold for concrete densities, and that the integrals are integrals of integrable
functions. See oracle/reviews/statement-audit.md. All project names are written in full where two
definitions share a short name. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.StatementAudit
open GeneralPilot SharpRisk SharpCount

variable {f : ℝ → ℝ} {n G : ℕ}

/-! ### Concrete densities -/

/-- 2x, with a simple zero at 0. -/
theorem h1_two : H1Density fun x => 2*x :=
  h1_of_contDiff (by fun_prop) (fun x hx => by linarith [hx.1]) (by
    rw [intervalIntegral.integral_const_mul, integral_id]; norm_num)

/-- 4x³, with a zero of order three at 0. -/
theorem h1_cubic : H1Density fun x => 4*x^3 :=
  h1_of_contDiff (by fun_prop) (fun x hx => by have := hx.1; positivity) (by
    rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num)

/-- The uniform density is allowed. -/
theorem h1_uniform : H1Density fun _ => 1 :=
  h1_of_contDiff contDiff_const (fun _ _ => zero_le_one) (by simp)

theorem linear_nonuniform : ∃ x ∈ Icc (0:ℝ) 1, density x ≠ 1 :=
  ⟨0, by simp, by norm_num [density]⟩

theorem two_nonuniform : ∃ x ∈ Icc (0:ℝ) 1, (fun x : ℝ => 2*x) x ≠ 1 := ⟨0, by simp, by norm_num⟩

/-- 2x satisfies the condition on the zeros in `grid_upper_zero`, with exponent one. -/
theorem two_powerZero : ∀ z ∈ Icc (0:ℝ) 1, (fun x : ℝ => 2*x) z = 0 →
    GridH1.PowerZero (fun x => 2*x) (deriv fun x : ℝ => 2*x) z := by
  intro z _ hz
  have hz0 : z = 0 := by simpa using hz
  subst hz0
  refine ⟨1, 2, 8, 1, one_pos, by norm_num, two_pos, one_pos, fun x hx _ => ?_, fun r hr _ => ?_⟩
  · rw [sub_zero, abs_of_nonneg hx.1, Real.rpow_one]
    exact ⟨le_rfl, by linarith [hx.1]⟩
  · have hd : (deriv fun x : ℝ => 2*x) = fun _ => 2 := by
      funext x; simp
    rw [hd, setIntegral_const, smul_eq_mul]
    have h1 : volume.real (Icc (0:ℝ) 1 ∩ Icc (0-r) (0+r)) ≤ 2*r := by
      refine (measureReal_mono inter_subset_right (by simp)).trans ?_
      rw [Real.volume_real_Icc_of_le (by linarith)]; linarith
    have h2 : r^(2*(1:ℝ)-1) = r := by norm_num
    rw [h2]
    linarith

/-- 4x³ does not satisfy it. The upper bound for grids says nothing about this density. -/
theorem cubic_not_powerZero :
    ¬ GridH1.PowerZero (fun x => 4*x^3) (deriv fun x : ℝ => 4*x^3) 0 := by
  rintro ⟨α, c, C, r₀, hα, hα2, hc, hr, h, -⟩
  -- c x^α ≤ 4x³ fails for small x
  have h1 : ∀ x : ℝ, 0 < x → x ≤ min r₀ 1 → c ≤ 4*x := by
    intro x hx hx1
    have hxr := hx1.trans (min_le_left _ _)
    have hx' := hx1.trans (min_le_right _ _)
    have h2 := (h x ⟨hx.le, hx'⟩ (by rwa [sub_zero, abs_of_pos hx])).1
    rw [sub_zero, abs_of_pos hx] at h2
    have h3 : x^(2:ℝ) ≤ x^α := Real.rpow_le_rpow_of_exponent_ge hx hx' hα2.le
    rw [Real.rpow_two] at h3
    have h4 : c*x^2 ≤ 4*x*x^2 := by nlinarith
    exact le_of_mul_le_mul_right h4 (by positivity)
  have h2 := h1 (min (c/8) (min r₀ 1)) (by positivity) (min_le_right _ _)
  linarith [min_le_left (c/8) (min r₀ 1)]

/-! ### The laws -/

/-- One infinite sequence, and its first n terms have the law of the sample. -/
theorem sequence_law (h : H1Density f) (n : ℕ) : IsProbabilityMeasure (AlmostSure.seqLaw f) ∧
    (AlmostSure.seqLaw f).map (AlmostSure.first n) = GeneralPilot.sampleLaw f n := by
  have := h.prob
  exact ⟨by unfold AlmostSure.seqLaw; infer_instance, AlmostSure.first_law _ n⟩

/-- `WHP` bounds the outer measure of the exceptional samples, the strong direction. -/
theorem whp_outer (h : H1Density f) {P : ∀ n : ℕ, (Fin n → ℝ) → Prop} (hP : WHP f P) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, (GeneralPilot.sampleLaw f n).real {X | ¬ P n X} ≤ δ := by
  filter_upwards [hP δ hδ] with n ⟨E, _, h1, h2⟩
  have := sampleLaw_prob h n
  have h3 : {X | ¬ P n X} ⊆ Eᶜ := fun X hX hE => hX (h2 X hE)
  exact (measureReal_mono h3).trans h1

/-! ### One histogram by hand

The sample is 1/4, 1/2, 3/4 and the only inner knot is 1/2. The observation at the knot belongs to the
right bin. -/

def threeSample : Fin 3 → ℝ := ![1/4, 1/2, 3/4]
def twoBins : Bins := {(0,1/2), (1/2,1)}

theorem twoBins_partition : FreePartition twoBins where
  proper e he := by
    simp only [twoBins, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> norm_num
  knots _ _ := ⟨trivial, trivial⟩
  sep e he d hd := by
    simp only [twoBins, Finset.mem_insert, Finset.mem_singleton] at he hd
    rcases he with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num
  covers t ht := by
    rcases lt_or_ge t (1/2) with h | h
    · exact ⟨(0,1/2), by simp [twoBins], ht.1, h⟩
    · exact ⟨(1/2,1), by simp [twoBins], h, ht.2⟩

theorem three_mass : sampleMass threeSample 0 (1/2) = 1/3 ∧
    sampleMass threeSample (1/2) 1 = 2/3 := by
  constructor <;> rw [sampleMass, Fin.sum_univ_three] <;> simp only [threeSample, Matrix.cons_val] <;>
    norm_num

/-- Heights 2/3 and 4/3. -/
theorem three_height : sampleHeight threeSample 0 (1/2) = 2/3 ∧
    sampleHeight threeSample (1/2) 1 = 4/3 := by
  rw [sampleHeight, sampleHeight, three_mass.1, three_mass.2]; norm_num

/-- ∫(H - f)² = 1/72 + 1/72 for f = 1/2 + x. -/
theorem three_loss : histLoss density threeSample twoBins = 1/36 := by
  rw [histLoss, ← twoBins_partition.totalLoss_eq, totalLoss, twoBins,
    Finset.sum_insert (by norm_num), Finset.sum_singleton]
  simp only [sampleLoss, three_mass.1, three_mass.2]
  rw [binLoss_eq (by norm_num), binLoss_eq (by norm_num)]
  norm_num [cdf]

/-! ### Masses, counts and sizes -/

/-- The bin masses sum to one. -/
theorem mass_sum (hn : 0 < n) (X : Fin n → ℝ) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) {B : Bins}
    (hB : FreePartition B) : ∑ e ∈ B, sampleMass X e.1 e.2 = 1 := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp only [sampleMass]
  rw [← Finset.sum_div, Finset.sum_comm, div_eq_one_iff_eq hn']
  have h1 (i : Fin n) : ∑ e ∈ B, (if e.1 ≤ X i ∧ X i < e.2 then (1:ℝ) else 0) = 1 := by
    obtain ⟨e, he, h2⟩ := hB.covers (X i) ⟨(hX i).1.le, (hX i).2⟩
    rw [Finset.sum_eq_single_of_mem e he, show (if e.1 ≤ X i ∧ X i < e.2 then (1:ℝ) else 0) = 1 from
      ite_eq_left (c := e.1 ≤ X i ∧ X i < e.2) h2]
    intro d hd hde
    refine ite_eq_right fun h3 => ?_
    rcases hB.sep d hd e he with h4 | h4 | h4
    · exact hde h4
    · linarith [h3.2, h2.1]
    · linarith [h3.1, h2.2]
  simp [h1]

/-- e^{-1} and e^{-2} for one and two observations, and total mass one. -/
theorem borel_values : borelMass 1 = Real.exp (-1) ∧ borelMass 2 = Real.exp (-2) ∧
    HasSum borelMass 1 := by
  refine ⟨by norm_num [borelMass], ?_, hasSum_borelMass⟩
  norm_num [borelMass, Nat.factorial]

/-- The sums in the almost sure theorems converge, so they are not junk values. -/
theorem shares_ok (X : Fin n → ℝ) (B : Bins) : Summable fun k : ℕ =>
    |(sizeCount X B (k+1) : ℝ) / occupied X B - borelMass (k+1)| := AlmostSure.shares_summable X B

/-- An exact minimizer, if there is one, has a count between `loCount` and `hiCount`. -/
theorem exact_between {X : Fin n → ℝ} {B : Bins} (h : PilotNear f X B 0) :
    loCount f X ≤ occupied X B ∧ (occupied X B : ℝ) ≤ hiCount f X := by
  have h1 : occupied X B ∈ oracleCounts f X := fun τ hτ =>
    ⟨B, h.1, fun C hC => (h.2 C hC).trans (by linarith), rfl⟩
  obtain ⟨i, hi, hi'⟩ := loCount_least f X
  obtain ⟨j, hj, hj'⟩ := hiCount_greatest f X
  rw [hi', hj']
  exact ⟨by exact_mod_cast hi.2 h1, by exact_mod_cast hj.2 h1⟩

/-- For τ > 0 there is always a histogram to which the count theorems apply. -/
theorem near_fit_exists (g : ℝ → ℝ) (X : Fin n → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ B, PilotNear g X B τ := AlmostSure.exists_near g X hτ

/-! ### Expectations of integrable functions -/

/-- The means in the count theorems on grids are means of bounded measurable functions. -/
theorem grid_means_ok (h : H1Density f) (n G : ℕ) :
    Integrable (GridGeneral.gridMinOf f G) (iidLaw (densLaw f) n) ∧
    Integrable (GridGeneral.gridMaxOf f G) (iidLaw (densLaw f) n) := by
  have h1 := GridH1.counts_integrable h.dens n G
  have h2 := GridH1.counts_congr (n := n) (G := G) (f := ext f) (f' := f) fun x hx => ext_eq hx
  rwa [h.law_ext, h2.1, h2.2] at h1

/-- The two extreme counts on a grid belong to minimizers and bound all minimizers. -/
theorem grid_extremes (f : ℝ → ℝ) (X : Fin n → ℝ) (hG : 0 < G) :
    (∃ B C, GridFit f X G B ∧ GridFit f X G C ∧ GridGeneral.gridMinOf f G X = occupied X B ∧
      GridGeneral.gridMaxOf f G X = occupied X C) ∧
    ∀ B, GridFit f X G B → GridGeneral.gridMinOf f G X ≤ occupied X B ∧
      (occupied X B : ℝ) ≤ GridGeneral.gridMaxOf f G X :=
  ⟨GridH1.counts_attained f X hG, fun _ h => GridH1.gridFit_between h⟩

/-- `fine_grid_order` uses other names for the same count and the same law. -/
theorem fine_same (hG : 0 < G) (X : Fin n → ℝ) :
    gridMinCount G X = GridGeneral.gridMinOf density G X ∧ densLaw density = linearLaw := by
  refine ⟨?_, rfl⟩
  have h1 (B : ↥(gridPartitions G)) : GridMinimizer X G B.1 ↔ GridFit density X G B.1 := by
    constructor
    · intro h
      refine ⟨h.valid, fun C hC => ?_⟩
      have := h.bound C hC
      rwa [h.valid.totalLoss_eq X, hC.totalLoss_eq X, add_zero] at this
    · intro h
      refine ⟨h.1, fun C hC => ?_⟩
      rw [h.1.totalLoss_eq X, hC.totalLoss_eq X, add_zero]
      exact h.2 C hC
  rw [gridMinCount, ite_eq_left hG, GridGeneral.gridMinOf]
  refine iInf_congr fun B => ?_
  by_cases h : GridFit density X G B.1
  · rw [ite_eq_left h, ite_eq_left ((h1 B).2 h)]
  · rw [ite_eq_right h, ite_eq_right (mt (h1 B).1 h)]

/-- The limit constants are positive for every density that is not uniform. -/
theorem limit_pos (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) : 0 < ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^p := by
  have hm := ScoreWeight.h1_aemeas h
  have hc : Integrable (fun x => f x ^ 2) unitVol :=
    Integrable.congr ((h.dens.cont.pow 2).intervalIntegrable 0 1).1
      ((GridGeneral.ext_ae f).mono fun x hx => by simp only [Pi.pow_apply, hx.1])
  have h0 : ∀ᵐ x ∂unitVol, 0 ≤ (f x * |deriv f x|)^p := (ScoreWeight.h1_ae h).mono fun x hx =>
    Real.rpow_nonneg (mul_nonneg hx.1 (abs_nonneg _)) _
  have hi : Integrable (fun x => (f x * |deriv f x|)^p) unitVol := by
    refine (((integrable_const (1:ℝ)).add hc).add (ScoreWeight.sq_int h)).mono'
      ((hm.snd.mul hm.fst).pow_const _).aestronglyMeasurable ?_
    filter_upwards [ScoreWeight.h1_ae h] with x hx
    have h1 : 0 ≤ f x * |deriv f x| := mul_nonneg hx.1 (abs_nonneg _)
    have h2 : (f x * |deriv f x|)^p ≤ 1 + f x * |deriv f x| := by
      rcases le_total (f x * |deriv f x|) 1 with h | h
      · linarith [Real.rpow_le_one h1 h hp.le]
      · have := Real.rpow_le_rpow_of_exponent_le h hp1
        rw [Real.rpow_one] at this; linarith
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (f x - |deriv f x|)]
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (integral_nonneg_of_ae h0).lt_of_ne fun h1 => ?_
  have h2 := (integral_eq_zero_iff_of_nonneg_ae h0 hi).1 h1.symm
  refine GridGeneral.not_flat h.dens (fun h3 => ?_) ?_
  · obtain ⟨x, hx, hx1⟩ := hne
    exact hx1 ((ext_eq hx).symm.trans (h3 x hx))
  filter_upwards [h2, ScoreWeight.h1_ae h, GridGeneral.ext_ae f] with x h3 h4 h5
  rw [h5.2]
  by_contra hd
  have h6 := abs_pos.2 hd
  have hf : 0 < f x := h4.1.lt_of_ne fun h7 => h6.ne' (h4.2 h7.symm)
  have : 0 < (f x * |deriv f x|)^p := by positivity
  exact this.ne' h3

/-- A mean with a nonzero limit is a mean of integrable functions for large n. So the limits of the
risks and counts say something, also where the statement does not mention integrability. -/
theorem integrable_of_limit {F : ∀ n : ℕ, (Fin n → ℝ) → ℝ} {c : ℕ → ℝ} {L : ℝ} (hL : L ≠ 0)
    (h : Tendsto (fun n => c n * ∫ X, F n X ∂GeneralPilot.sampleLaw f n) atTop (𝓝 L)) :
    ∀ᶠ n in atTop, Integrable (F n) (GeneralPilot.sampleLaw f n) := by
  filter_upwards [h.eventually_ne hL] with n hn
  by_contra h1
  exact hn (by rw [integral_undef h1, mul_zero])

/-- `binsNeeded_small` with a measurable event. The library states it with the outer measure, where a
limit of one says less. -/
theorem binsNeeded_whp (h : H1Density f) {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) {δ : ℝ}
    (hδ : 0 < δ) : WHP f fun n X =>
      (binsNeeded f X (δ * (n:ℝ)^(-(2/3):ℝ)) : ℝ) ≤ ω n * (n:ℝ)^(1/3:ℝ) := by
  have hp := sampleLaw_prob h
  obtain ⟨G, B, hP, -, hcard, H⟩ := few_bins_sharp hω
  obtain ⟨hm, hi, hl⟩ := H f h
  obtain ⟨C, -, hC⟩ := oracle_risk h
  have h0 := (hl.sub (oracle_tendsto h)).div_const δ
  rw [sub_self, zero_div] at h0
  intro η hη
  filter_upwards [hi, hcard, eventually_gt_atTop 0, h0.eventually_le_const hη] with n h2 h3 hn h4
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ho := (hC n hn).1
  set v := δ * (n:ℝ)^(-(2/3):ℝ) with hv
  have hv0 : 0 < v := by positivity
  let e (X : Fin n → ℝ) : ℝ := histLoss f X (B n X) - oracleLoss f X
  have he (X) : 0 ≤ e X := sub_nonneg.mpr (oracleLoss_le f X (hP n X).free)
  have hem : Measurable e := (hm n).sub (measurable_oracleLoss h n)
  have hM := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall he) (h2.sub ho) v
  refine ⟨{X | v ≤ e X}ᶜ, (measurableSet_le measurable_const hem).compl, ?_, fun X hX => ?_⟩
  · rw [compl_compl]
    have h6 : (GeneralPilot.sampleLaw f n).real {X | v ≤ e X} ≤
        (∫ X, e X ∂GeneralPilot.sampleLaw f n) / v := by
      rw [le_div_iff₀ hv0, mul_comm]; exact hM
    have h7 : ∫ X, e X ∂GeneralPilot.sampleLaw f n =
        ∫ X, histLoss f X (B n X) ∂GeneralPilot.sampleLaw f n -
          ∫ X, oracleLoss f X ∂GeneralPilot.sampleLaw f n := integral_sub h2 ho
    refine h6.trans (le_of_eq_of_le ?_ h4)
    rw [h7, hv, Real.rpow_neg hn'.le]
    field_simp
  · have hX' : e X < v := not_le.mp hX
    have h5 : histLoss f X (B n X) ≤ oracleLoss f X + v := by
      have : histLoss f X (B n X) - oracleLoss f X < v := hX'
      linarith
    have hk : binsNeeded f X v ≤ (B n X).card := Nat.sInf_le ⟨B n X, (hP n X).free, rfl, h5⟩
    exact le_trans (by exact_mod_cast hk) (h3 X)

/-! ### The constants -/

/-- `modelCost` is a²L³/12 + b(ΔW)²/L for a bin of length L = (j-i)δ, with ΔW = √δ Σ g. -/
theorem modelCost_words {a b δ : ℝ} (hδ : 0 < δ) (g : ℕ → ℝ) {i j : ℕ} (hij : i < j) :
    modelCost a b δ g i j = a^2 * (((j:ℝ)-i)*δ)^3/12 +
      b * (√δ * ∑ l ∈ Finset.Ico i j, g l)^2 / (((j:ℝ)-i)*δ) := by
  have h : (0:ℝ) < (j:ℝ)-i := sub_pos.2 (by exact_mod_cast hij)
  rw [modelCost, mul_pow √δ, Real.sq_sqrt hδ.le]
  field_simp

/-- 0 < C < φ(1/2) ≤ 5/6. -/
theorem sharpC_range : 0 < sharpC ∧ sharpC < 5/6 := by
  refine ⟨sharpC_pos, (GridGeneral.sharpC_lt_phi (r := 1/2) (by norm_num)).trans_le ?_⟩
  exact (GridGeneral.phi_le (by norm_num)).trans (by norm_num)

/-- φ(r) → C as r → ∞. -/
theorem phi_tendsto : Tendsto GridGeneral.phi atTop (𝓝 sharpC) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact ha.trans_le (GridGeneral.sharpC_le_phi hr)
  obtain ⟨r, hr, h1⟩ := GridGeneral.phi_near (half_pos (sub_pos.2 ha))
  have hφ : GridGeneral.phi r < a := by linarith
  have h0 : Tendsto (fun k : ℕ => (1 + 1/(k:ℝ)) * GridGeneral.phi r) atTop
      (𝓝 ((1+0) * GridGeneral.phi r)) :=
    (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).mul_const _
  rw [add_zero, one_mul] at h0
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h0.eventually (gt_mem_nhds hφ))
  filter_upwards [eventually_ge_atTop (((max K 1 : ℕ):ℝ)*r)] with s hs
  set k := ⌊s/r⌋₊
  have hk : max K 1 ≤ k := Nat.le_floor ((le_div_iff₀ hr).2 hs)
  have hk0 : 0 < k := lt_of_lt_of_le (by omega) hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have h2 : (k:ℝ)*r ≤ s := (le_div_iff₀ hr).1 (Nat.floor_le (div_nonneg hs0 hr.le))
  have h3 : s < ((k:ℝ)+1)*r := (div_lt_iff₀ hr).1 (Nat.lt_floor_add_one _)
  refine lt_of_le_of_lt ?_ (hK k ((le_max_left _ _).trans hk))
  have h4 : s/(k*r) ≤ 1 + 1/(k:ℝ) := by
    rw [div_le_iff₀ (by positivity)]; field_simp; linarith
  calc GridGeneral.phi s ≤ s/(k*r) * GridGeneral.phi (k*r) :=
        GridGeneral.phi_finer (by positivity) h2
    _ ≤ (1 + 1/(k:ℝ)) * GridGeneral.phi r :=
        mul_le_mul h4 (GridGeneral.phi_refine hr hk0) (GridGeneral.phi_nonneg (by positivity))
          (by positivity)

/-- The limit in `placed_critical_risk` in the form of the documentation: ∫ (f|f'|)^{2/3} φ(λρ/θ)
with θ = (f'²/f)^{1/3}. With ρ = 1 this is the limit in `grid_critical_risk`. -/
theorem placed_limit_words (h : H1Density f) {r : ℝ → ℝ} {c l : ℝ} (hc : 0 < c) (hl : 0 < l)
    (hr : GridGeneral.Placement r c) :
    ∫ x in (0:ℝ)..1, GridGeneral.gridC |deriv f x| (f x) (1/(l * r x)) =
      ∫ x in (0:ℝ)..1, (f x * |deriv f x|)^(2/3:ℝ) *
        GridGeneral.phi (l * r x / (|deriv f x|^2/f x)^(1/3:ℝ)) := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), c ≤ r x := hr.low
  have h2 : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 1), 0 ≤ f x ∧ (f x = 0 → |deriv f x| = 0) :=
    ScoreWeight.h1_ae h
  filter_upwards [h1, h2] with x h3 h4
  have h5 : 0 < l * r x := mul_pos hl (hc.trans_le h3)
  rcases (abs_nonneg (deriv f x)).eq_or_lt with h6 | h6
  · rw [← h6, GridGeneral.gridC_flat h4.1 (by positivity), mul_zero,
      Real.zero_rpow (by norm_num), zero_mul]
  have h7 : 0 < f x := h4.1.lt_of_ne fun h8 => h6.ne' (h4.2 h8.symm)
  have hu := GridGeneral.unitOf_pos h6 h7
  have h8 := GridGeneral.gridC_phi h6 h7 (div_pos h5 hu)
  rw [mul_div_cancel₀ _ hu.ne'] at h8
  rw [h8, mul_comm (f x) |deriv f x|, ← GridGeneral.unitOf_mul h6 h7, mul_assoc]
  rfl

/-! ### Allowed knots -/

/-- The placement with density one is the uniform grid. -/
theorem placed_one (hG : 0 < G) (x : ℝ) : x ∈ GridGeneral.placed (fun _ => 1) G ↔ OnGrid G x := by
  have h1 : prim (fun _ : ℝ => (1:ℝ)) x = x := by simp [prim]
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  simp only [GridGeneral.placed, mem_ofPred_eq, h1, OnGrid]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨j, hj, rfl⟩ := h
  exact ⟨by positivity, (div_le_one hG').2 (by exact_mod_cast hj)⟩

/-- The uniform grid leaves no gap longer than 1/G. -/
theorem grid_fine (hG : 0 < G) : FineKnots {x | OnGrid G x} (1/G) where
  zero := ⟨0, Nat.zero_le _, by simp⟩
  one := ⟨G, le_rfl, by rw [div_self]; exact_mod_cast hG.ne'⟩
  meets z hz hz1 := by
    have h0 : 0 ≤ z := le_trans (by positivity) hz
    exact ⟨down G z, down_grid hG hz1, by linarith [down_gt hG z], down_le hG h0⟩

/-! ### The theorems apply to concrete densities -/

/-- `best_placement` is not vacuous: minimizers R(t) exist for every t > 0. -/
theorem best_placement_two : ∃ ρ : ℝ → ℝ, GridGeneral.Alloc ρ ∧
    ∀ r, GridGeneral.Alloc r → GridGeneral.placeRisk (fun x => 2*x) (deriv fun x => 2*x) ρ 1 ≤
      GridGeneral.placeRisk (fun x => 2*x) (deriv fun x => 2*x) r 1 := by
  obtain ⟨μ, -, ρ, -, h1, -, h2, -⟩ := GridGeneral.best_placement h1_two
    (fun h => by have := h 0 (by simp); norm_num at this) one_pos
    (fun t ht => GridGeneral.bestR_spec ht)
  exact ⟨ρ, h1, h2⟩

/-- Both bounds for grids at a density with a zero. -/
example := GridH1.grid_count_order_zero h1_two two_nonuniform two_powerZero
/-- The lower bound also at 4x³. -/
example := GridH1.grid_lower_mean h1_cubic ⟨0, by simp, by norm_num⟩
/-- Almost surely there are near minimizers for 4x³, within n^{-3}, and their contents follow the
Borel law. So the statement does not speak about an empty family. -/
theorem contents_cubic : ∀ᵐ ω ∂AlmostSure.seqLaw fun x => 4*x^3, ∃ B : ℕ → Bins,
    (∀ n : ℕ, 1 ≤ n → PilotNear (fun x => 4*x^3) (AlmostSure.first n ω) (B n) ((n:ℝ)^(-3:ℝ))) ∧
    Tendsto (fun n => ∑' k : ℕ, |(sizeCount (AlmostSure.first n ω) (B n) (k+1) : ℝ) /
      occupied (AlmostSure.first n ω) (B n) - borelMass (k+1)|) atTop (𝓝 0) := by
  have hτ : Tendsto (fun n : ℕ => (n:ℝ)^(7/3:ℝ) * (n:ℝ)^(-3:ℝ)) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (show (0:ℝ) < 2/3 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply]
    rw [← Real.rpow_add (by exact_mod_cast hn)]
    norm_num
  filter_upwards [AlmostSure.oracle_contents_ae h1_cubic ⟨0, by simp, by norm_num⟩ hτ] with ω h
  have h1 (n : ℕ) : ∃ B, 1 ≤ n → PilotNear (fun x => 4*x^3) (AlmostSure.first n ω) B
      ((n:ℝ)^(-3:ℝ)) := by
    by_cases hn : 1 ≤ n
    · have hn' : (0:ℝ) < n := by exact_mod_cast hn
      obtain ⟨B, hB⟩ := near_fit_exists (fun x => 4*x^3) (AlmostSure.first n ω)
        (Real.rpow_pos_of_pos hn' (-3))
      exact ⟨B, fun _ => hB⟩
    · exact ⟨∅, fun h => absurd h hn⟩
  choose B hB using h1
  exact ⟨B, hB, h B ((eventually_ge_atTop 1).mono hB)⟩

/-- The pilot g = f satisfies the hypotheses of the theorems on pilots. -/
example (h : H1Density f) : CloseP f (fun _ _ => f) ∧ SlopeClose f (fun _ _ => f) ∧
    AlmostSure.PathClose f (fun _ _ => 0) fun _ => f :=
  ⟨closeP_self h, slopeClose_self h, AlmostSure.pathClose_self h⟩

end OracleCount.StatementAudit
