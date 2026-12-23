module

public import H1Counts.Charge
public import GridH1.VisitGood
public import Tolerance.RareAll
import Mathlib.Tactic

/-! # Small sets for a sample, with the exponent 11/50

As in `GridH1/RareSample.lean` and `node_factor` of `GridH1/VisitGood.lean`. -/

open MeasureTheory ProbabilityTheory Set Real OracleCount.Dyadic OracleCount.GridH1
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance

variable {ε μ : ℝ} {S : Set ℝ}

/-- `wide_rare` with R measurable in the local record, so independent of the
complement. -/
theorem local_wide {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → Finset ℝ} {R : Ω → α} {K L : Ω → ℕ}
    (h : MeshLaws P ε τ) (ht : ∀ w, ∀ t ∈ τ w, t ∈ Ioc (0:ℝ) 1) (hm : Measurable R)
    (hk : Measurable[MeasurableSpace.comap R inferInstance] K)
    (hc : ∀ n k, k < n →
      Measurable[MeasurableSpace.comap R inferInstance] (cellData τ n k))
    (hi : IndepFun R L P) (hεμ : ε^2 ≤ μ) (hμ1 : μ ≤ 1)
    (hS : volume.real (S ∩ Icc 0 1) ≤ μ) :
    ∃ Q : Ω → ℝ, Measurable Q ∧ (∀ w, 1 ≤ Q w) ∧
      (∀ k : ℕ, Integrable (fun w => Q w ^ k) P ∧
        (∫ w, Q w ^ k ∂P) ≤ secondMoment k ∧
        IndepFun (fun w => (Q w ^ k, K w)) L P) ∧
      ∀ᵐ w ∂P, ∀ u, HasEnergyOn u 0 1 1 → ∀ a ∈ Icc ε 1,
        volume.real (S ∩ timeTubeSet (preState ε (τ w)) u a) ≤ Q w * a * μ^(11/50:ℝ) := by
  have hprob : IsProbabilityMeasure (P.trim hm.comap_le) := ⟨by
    rw [trim_measurableSet_eq hm.comap_le (@MeasurableSet.univ _ (MeasurableSpace.comap R _)),
      measure_univ]⟩
  obtain ⟨Q, hQ, h1, hmom, hs⟩ := @wide_rare Ω (MeasurableSpace.comap R inferInstance)
    (P.trim hm.comap_le) hprob ε μ τ S (h.trim hm.comap_le ht hc) hεμ hμ1 hS
  refine ⟨Q, hQ.mono hm.comap_le le_rfl, h1, fun k => ?_, ae_of_ae_trim hm.comap_le hs⟩
  obtain ⟨hint, hk'⟩ := hmom k
  have hpow := hQ.pow_const k
  exact ⟨integrable_of_integrable_trim hm.comap_le hint,
    (integral_trim hm.comap_le hpow.stronglyMeasurable).trans_le hk',
    indep_of_indep_of_le_left hi (hpow.prodMk hk).comap_le⟩

/-- A window of a sample from any density, in the time given by the distribution function. -/
theorem wide_window :
    ∃ M : ℕ → ℝ, ∀ (f g : ℝ → ℝ), Dens f g → ∀ n : ℕ, 0 < n → ∀ a b ε μ : ℝ,
      0 ≤ a → 0 < b → a+b ≤ 1 → b ≤ 1/2 → 0 < ε → ε ≤ 1 → (n:ℝ)*b = 1/ε^2 →
      ε^2 ≤ μ → μ ≤ 1 → ∀ S : Set ℝ, volume.real (S ∩ Icc 0 1) ≤ μ →
    ∃ R : (Fin n → ℝ) → ℝ, Measurable R ∧ (∀ X, 1 ≤ R X) ∧
      (∀ k : ℕ, Integrable (fun X => R X ^ k) (iidLaw (densLaw f) n) ∧
        (∫ X, R X ^ k ∂iidLaw (densLaw f) n) ≤ M k) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ u, HasEnergyOn u 0 1 1 → ∀ d ∈ Icc ε 1,
        volume.real (S ∩ timeTubeSet (preState ε (windowJumps a b (times f X))) u d) ≤
          R X * d * μ^(11/50:ℝ) := by
  obtain ⟨C, hC, h⟩ := iid_transfer uniformTime
  refine ⟨fun k => C * secondMoment k, ?_⟩
  intro f g hD n hn a b ε μ ha hb hab hhalf he he' hr hεμ hμ1 S hS
  have := hD.prob
  have hmesh := window_mesh_laws (n:ℝ≥0) ha hb hab he he' (by simpa using hr)
  obtain ⟨Q, hQ, hQ1, hmom, hall⟩ := local_wide hmesh
    (fun _ _ ht => windowJumps_mem hb ht) (windowRecord_measurable hmesh)
    (windowField_count a b) (windowField_cells a b) (windowRecord_indep n a hb) hεμ hμ1 hS
  let A := Ioc a (a+b)
  have hA : MeasurableSet A := measurableSet_Ioc
  -- first the sample from the linear density, for which the transfer is available
  let Q' : (Fin n → ℝ) → ℝ := fun x => Q (sampleTimes n x)
  have hQ' : Measurable Q' := hQ.comp (measurable_sampleTimes _)
  have hmom' (k : ℕ) : Integrable (fun x => Q' x ^ k) (iidLaw linearLaw n) ∧
      (∫ x, Q' x ^ k ∂iidLaw linearLaw n) ≤ C * secondMoment k := by
    obtain ⟨hi, hb', hiL⟩ := hmom k
    have h0 (w) : 0 ≤ Q w ^ k := pow_nonneg (zero_le_one.trans (hQ1 w)) k
    obtain ⟨hi', hk'⟩ := (h n hn).2 (fun w => Q w ^ k) (countIn A) (countIn Aᶜ) _
      (hQ.pow_const k) hi h0 (measurable_countIn hA)
      (measurable_countIn hA.compl) (ae_of_all _ (size_partition A))
      (countIn_law uniformTime n hA.compl) (outside_rate n ha hb hab hhalf) hiL
    have hm := (hQ.pow_const k).aestronglyMeasurable (μ := (iidLaw linearLaw n).map (sampleTimes n))
    have hm' := (hQ.pow_const k).aestronglyMeasurable (μ := (iidLaw uniformTime n).map (draw n))
    constructor
    · have hi'' : Integrable (fun w => Q w ^ k) ((iidLaw linearLaw n).map (sampleTimes n)) := by
        rw [sampleTimes_law, integrable_map_measure hm' (measurable_draw _).aemeasurable]
        exact hi'
      exact hi''.comp_measurable (measurable_sampleTimes n)
    · change (∫ x, Q (sampleTimes n x) ^ k ∂iidLaw linearLaw n) ≤ _
      rw [← integral_map (measurable_sampleTimes n).aemeasurable hm,
        sampleTimes_law, integral_map (measurable_draw _).aemeasurable hm']
      exact hk'.trans (mul_le_mul_of_nonneg_left hb' (zero_le_one.trans hC))
  have hall' := ae_sampleTimes hn hall
  -- then a general density, by recoding the observations
  have hp := hD.recode_law n
  refine ⟨Q' ∘ recode f, hQ'.comp hp.measurable, fun X => hQ1 _, fun k => ⟨?_, ?_⟩, ?_⟩
  · exact hp.integrable_comp_of_integrable (hmom' k).1
  · refine le_of_eq_of_le ?_ (hmom' k).2
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable
      (hQ'.pow_const k).aestronglyMeasurable]
    rfl
  · filter_upwards [hp.quasiMeasurePreserving.ae hall', hD.reg n] with X hX hr u hu d hd
    rw [recode_times hr] at hX
    refine (hX u hu d hd).trans_eq ?_
    change _ = Q (sampleTimes n (recode f X)) * d * μ^(11/50:ℝ)
    rw [recode_times hr]

open scoped Classical in
/-- The factor of one window: the time in the tube over the cells of S₀. -/
theorem wide_node : ∃ M : ℝ, 0 ≤ M ∧ ∀ {f g : ℝ → ℝ}, Dens f g →
    ∀ (n d m j : ℕ) (i : Fin (2^(d+j))) (S₀ : Finset ℕ), 0 < n → j ≤ m → width (d+j) ≤ 1/2 →
      1 ≤ (n:ℝ)*width (d+m) →
    ∃ K : (Fin n → ℝ) → ℝ, (∀ X, nodeShare d m j i S₀ ≤ K X) ∧
      Integrable (fun X => K X^4) (iidLaw (densLaw f) n) ∧
      (∫ X, K X^4 ∂iidLaw (densLaw f) n) ≤ M*nodeShare d m j i S₀^(22/25:ℝ) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ u, HasEnergyOn u 0 1 1 →
        ∀ r ∈ Icc (1/√((n:ℝ)*width (d+j))) 1,
        volume.real ((⋃ k ∈ inNode d m j i S₀, cellIn (left (d+j) i) (width (d+j)) (d+m) k) ∩
          timeTubeSet (preState (1/√((n:ℝ)*width (d+j)))
            (windowJumps (left (d+j) i) (width (d+j)) (times f X))) u r) ≤ K X*r := by
  obtain ⟨M, hM⟩ := wide_window
  refine ⟨|M 4|+1, by positivity, fun {f g} hf n d m j i S₀ hn hj hhalf hcount => ?_⟩
  have := hf.prob
  set x := nodeShare d m j i S₀
  have hx : 0 ≤ x := nodeShare_nonneg _ _ _ _ _
  have hwj := width_pos (d+j)
  have hwm := width_pos (d+m)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hp : (x^(11/50:ℝ))^4 = x^(22/25:ℝ) := by rw [← rpow_natCast, ← rpow_mul hx]; norm_num
  have hvol := volume_cells (a := left (d+j) i) hwj (d+m) (inNode d m j i S₀)
  change _ = x at hvol
  rcases (inNode d m j i S₀).eq_empty_or_nonempty with he | hne
  · refine ⟨fun _ => x^(11/50:ℝ), fun _ => by
      rw [show x = 0 by simp [x, nodeShare, he]]; positivity, integrable_const _, ?_, ?_⟩
    · rw [integral_const, probReal_univ, one_smul, hp]
      exact le_mul_of_one_le_left (by positivity) (by linarith [abs_nonneg (M 4)])
    · refine ae_of_all _ fun X u _ r hr => ?_
      have : 0 ≤ r := (by positivity : (0:ℝ) ≤ 1/√((n:ℝ)*width (d+j))).trans hr.1
      simp only [he, Finset.notMem_empty, iUnion_of_empty, iUnion_empty, empty_inter,
        measureReal_empty]
      positivity
  have hwmj : width (d+m) ≤ width (d+j) := width_anti.antitone (by omega)
  have hnb : 1 ≤ (n:ℝ)*width (d+j) := hcount.trans (by gcongr)
  have hx1 : x ≤ 1 := by
    rw [← hvol]
    refine (measureReal_mono (iUnion₂_subset (t := Ioc (0:ℝ) 1) fun k hk => ?_) (by simp)).trans
      (by simp)
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hk
    refine Ioc_subset_Ioc (div_nonneg (by linarith) hwj.le) ?_
    rw [div_le_one hwj]; linarith
  have hxl : 1/((n:ℝ)*width (d+j)) ≤ x := by
    have h1 : (1:ℝ) ≤ (inNode d m j i S₀).card := by exact_mod_cast hne.card_pos
    calc 1/((n:ℝ)*width (d+j)) ≤ width (d+m)/width (d+j) := by
          rw [div_le_div_iff₀ (by positivity) hwj]; nlinarith
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h1
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hxl
  have hab : left (d+j) i + width (d+j) ≤ 1 := by
    have := right_le (d := d+j) i.isLt
    linarith [right_sub_left (d+j) i]
  obtain ⟨R, -, hR1, hR, hRa⟩ := hM f g hf n hn (left (d+j) i) (width (d+j))
    (1/√((n:ℝ)*width (d+j))) x (left_nonneg _ _) hwj hab hhalf (by positivity)
    ((div_le_one (by positivity)).mpr (one_le_sqrt.mpr hnb))
    (by rw [div_pow, sq_sqrt (by positivity)]; field_simp)
    (by rw [div_pow, sq_sqrt (by positivity), one_pow]; exact hxl) hx1
    (⋃ k ∈ inNode d m j i S₀, cellIn (left (d+j) i) (width (d+j)) (d+m) k)
    (by
      rw [← hvol]
      exact measureReal_mono inter_subset_left
        (measure_biUnion_lt_top (Finset.finite_toSet _) fun _ _ => measure_Ioc_lt_top).ne)
  refine ⟨fun X => R X*x^(11/50:ℝ), fun X => ?_, ?_, ?_, ?_⟩
  · have h1 := rpow_le_rpow_of_exponent_ge hxpos hx1 (show (11/50:ℝ) ≤ 1 by norm_num)
    rw [rpow_one] at h1
    exact h1.trans (le_mul_of_one_le_left (by positivity) (hR1 X))
  · simp only [mul_pow]; exact (hR 4).1.mul_const _
  · simp only [mul_pow]
    rw [integral_mul_const, hp]
    exact mul_le_mul_of_nonneg_right
      ((hR 4).2.trans ((le_abs_self _).trans (by linarith))) (by positivity)
  · filter_upwards [hRa] with X hX u hu r hr
    exact (hX u hu r hr).trans_eq (by ring)

end OracleCount.Tolerance
