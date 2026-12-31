import Greedy.NoiseRough

/-!
# Growth of a Brownian path at both sides of a window

`far_prob`: outside a window of length T² the path moves by less than θT(5/3)^k at the distances up to
2^k T², for all large k together, with probability close to one. `cell_step`: the increment over one
cell is independent of all events that do not change when a multiple of `share` is added.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace GreedyFew
open GrownNoise

/-- The path x grows faster than allowed on some scale in Ks. -/
def Far (V0 : ℕ) (Ks : Set ℕ) (I0 I1 : ℕ) (T θ : ℝ) (x : ℕ → ℝ) : Prop :=
  (∃ k ∈ Ks, ∃ v ≤ 2^k*V0, θ*T*(5/3)^k < |x (I1+v) - x I1|) ∨
    ∃ k ∈ Ks, ∃ v ≤ 2^k*V0, v ≤ I0 ∧ θ*T*(5/3)^k < |x (I0-v) - x I0|

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

theorem side_large (h : IsPreBrownianReal X P) (k : ℕ) {N : ℕ} (hN : 0 < N) {b : ℝ} (hb : 0 ≤ b) :
    P.real {ω | ∃ v ≤ N, v ≤ k ∧ b * √N < |walk X ω (k-v) - walk X ω k|} ≤ 4 * Real.exp (-b^2/8) := by
  have hp := h.isGaussianProcess.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : {ω | ∃ v ≤ N, v ≤ 0 ∧ b * √N < |walk X ω (0-v) - walk X ω 0|} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨v, _, h2, h3⟩
      simp at h3
      exact absurd h3 (not_lt.mpr (by positivity))
    rw [this, measureReal_empty]; positivity
  set N' := min N k
  have hN' : 0 < N' := lt_min hN hk
  have hle : √(N':ℝ) ≤ √N := Real.sqrt_le_sqrt (by exact_mod_cast min_le_left N k)
  have key := path_large (h.shift ((k-N':ℕ):ℝ≥0)) hN' (b := b/2) (by positivity)
  rw [show -(b/2)^2/2 = -b^2/8 by ring] at key
  refine (measureReal_mono ?_).trans key
  rintro ω ⟨v, h1, h2, h3⟩
  by_contra hno
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hno
  have a1 := abs_le.mp (hno (N'-v) (by omega))
  have a2 := abs_le.mp (hno N' le_rfl)
  have hv : v ≤ N' := le_min h1 h2
  have e1 : ((k-N':ℕ):ℝ≥0) + ((N'-v:ℕ):ℝ≥0) = ((k-v:ℕ):ℝ≥0) := by
    rw [← Nat.cast_add]; congr 1; omega
  have e2 : ((k-N':ℕ):ℝ≥0) + ((N':ℕ):ℝ≥0) = ((k:ℕ):ℝ≥0) := by
    rw [← Nat.cast_add]; congr 1; omega
  rw [e1] at a1
  rw [e2] at a2
  have hb2 := mul_le_mul_of_nonneg_left hle hb
  refine absurd h3 (not_lt.mpr ?_)
  unfold walk
  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

theorem iUnion_real {ι : Type} [Countable ι] [IsFiniteMeasure P] {B : ι → Set Ω} {p : ι → ℝ} (hs : Summable p)
    (h : ∀ i, P.real (B i) ≤ p i) : P.real (⋃ i, B i) ≤ ∑' i, p i := by
  have hp (i : ι) : 0 ≤ p i := measureReal_nonneg.trans (h i)
  refine ENNReal.toReal_le_of_le_ofReal (tsum_nonneg hp) ((measure_iUnion_le _).trans ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg hp hs]
  exact tsum_le_tsum fun i => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hp i)).mpr (h i)

/-- **The growth outside**, uniformly in the scale T. -/
theorem far_prob {θ V ε : ℝ} (hθ : 0 < θ) (hV : 0 < V) (hε : 0 < ε) : ∃ K0 : ℕ, ∀ k0 ≥ K0,
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}, IsPreBrownianReal X P →
      ∀ (V0 I0 I1 : ℕ) (T : ℝ), 0 < V0 → 0 < T → V0 ≤ V*T^2 →
        P.real {ω | Far V0 (Ici k0) I0 I1 T θ (walk X ω)} ≤ ε := by
  set c := θ^2/(8*V)
  have hc : 0 < c := by positivity
  set q := Real.exp (-(c/3))
  have q0 : 0 < q := Real.exp_pos _
  have q1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlim : Tendsto (fun k : ℕ => 8*(q^k*(1-q)⁻¹)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one q0.le q1).mul_const (1-q)⁻¹).const_mul 8
    simpa using this
  obtain ⟨K0, hK⟩ := (hlim.eventually_lt_const hε).exists_forall_of_atTop
  refine ⟨K0, fun k0 hk0 Ω _ P X h V0 I0 I1 T hV0 hT hVT => ?_⟩
  have hp := h.isGaussianProcess.isProbabilityMeasure
  -- one scale
  have one (k : ℕ) : ∃ b : ℝ, 0 ≤ b ∧ b*√((2^k*V0:ℕ):ℝ) ≤ θ*T*(5/3)^k ∧ Real.exp (-b^2/8) ≤ q^k := by
    refine ⟨θ*(5/3)^k/√(2^k*V), by positivity, ?_, ?_⟩
    · have h1 : √((2^k*V0:ℕ):ℝ) ≤ √(2^k*V)*T := by
        rw [← Real.sqrt_sq hT.le, ← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        push_cast
        have := mul_le_mul_of_nonneg_left hVT (by positivity : (0:ℝ) ≤ 2^k)
        linarith
      have h2 : 0 < √(2^k*V) := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ h2]
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ θ*(5/3)^k)
      linarith
    · rw [← Real.exp_natCast_mul, Real.exp_le_exp, div_pow, Real.sq_sqrt (by positivity)]
      have h1 : (1:ℝ) + k*(7/18) ≤ (25/18)^k := by
        have := one_add_mul_le_pow (show (-2:ℝ) ≤ 7/18 by norm_num) k
        norm_num at this; linarith
      have h2 : (θ*(5/3)^k)^2/(2^k*V)/8 = c*(25/18)^k := by
        have : ((25:ℝ)/18)^k = ((5/3)^k)^2/2^k := by rw [← pow_mul, mul_comm k, pow_mul, ← div_pow]; norm_num
        rw [this]; simp only [c]; field_simp
      have h3 : c*(k*(1/3)) ≤ c*(25/18)^k := mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) hc.le
      rw [neg_div, h2]; linarith
  let B : ℕ → Set Ω := fun i => {ω | ∃ v ≤ 2^(k0+i)*V0, θ*T*(5/3)^(k0+i) < |walk X ω (I1+v) - walk X ω I1|} ∪
    {ω | ∃ v ≤ 2^(k0+i)*V0, v ≤ I0 ∧ θ*T*(5/3)^(k0+i) < |walk X ω (I0-v) - walk X ω I0|}
  have hB (i : ℕ) : P.real (B i) ≤ 8*q^k0*q^i := by
    obtain ⟨b, b0, b1, b2⟩ := one (k0+i)
    have hN : 0 < 2^(k0+i)*V0 := by positivity
    have r1 := after_large h I1 hN b0
    have r2 := side_large h I0 hN b0
    have r3 : Real.exp (-b^2/2) ≤ Real.exp (-b^2/8) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg b])
    have m1 : P.real {ω | ∃ v ≤ 2^(k0+i)*V0, θ*T*(5/3)^(k0+i) < |walk X ω (I1+v) - walk X ω I1|} ≤ 4*q^(k0+i) := by
      refine (measureReal_mono ?_).trans (r1.trans (by linarith))
      rintro ω ⟨v, h1, h2⟩; exact ⟨v, h1, b1.trans_lt h2⟩
    have m2 : P.real {ω | ∃ v ≤ 2^(k0+i)*V0, v ≤ I0 ∧ θ*T*(5/3)^(k0+i) < |walk X ω (I0-v) - walk X ω I0|} ≤ 4*q^(k0+i) := by
      refine (measureReal_mono ?_).trans (r2.trans (by linarith))
      rintro ω ⟨v, h1, h3, h2⟩; exact ⟨v, h1, h3, b1.trans_lt h2⟩
    refine (measureReal_union_le _ _).trans ((add_le_add m1 m2).trans_eq ?_)
    rw [pow_add]; ring
  have hs : Summable fun i : ℕ => 8*q^k0*q^i := (summable_geometric_of_lt_one q0.le q1).mul_left _
  refine (measureReal_mono ?_).trans ((iUnion_real hs hB).trans ?_)
  · rintro ω (⟨k, hk, h1⟩ | ⟨k, hk, h1⟩)
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (mem_Ici.mp hk)
      exact mem_iUnion.mpr ⟨i, Or.inl h1⟩
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (mem_Ici.mp hk)
      exact mem_iUnion.mpr ⟨i, Or.inr h1⟩
  · rw [tsum_mul_left, tsum_geometric_of_lt_one q0.le q1, mul_assoc]
    exact (hK k0 hk0).le

theorem far_measurable (V0 : ℕ) (Ks : Set ℕ) (I0 I1 : ℕ) (T θ : ℝ) :
    MeasurableSet {x : ℕ → ℝ | Far V0 Ks I0 I1 T θ x} := by
  have h (i j : ℕ) (r : ℝ) : MeasurableSet {x : ℕ → ℝ | r < |x i - x j|} :=
    measurableSet_lt measurable_const (by fun_prop)
  have e : {x : ℕ → ℝ | Far V0 Ks I0 I1 T θ x} =
      (⋃ k ∈ Ks, ⋃ v ∈ {v | v ≤ 2^k*V0}, {x | θ*T*(5/3)^k < |x (I1+v) - x I1|}) ∪
        ⋃ k ∈ Ks, ⋃ v ∈ {v | v ≤ 2^k*V0 ∧ v ≤ I0}, {x | θ*T*(5/3)^k < |x (I0-v) - x I0|} := by
    ext x; simp only [Far, mem_union, mem_iUnion, mem_ofPred_eq, exists_prop, and_assoc]
  rw [e]
  exact (MeasurableSet.biUnion (to_countable _) fun k _ => .biUnion (to_countable _) fun v _ => h _ _ _).union
    (.biUnion (to_countable _) fun k _ => .biUnion (to_countable _) fun v _ => h _ _ _)

/-- The increment over one block is independent of an event that does not look at it. -/
theorem cell_step (h : IsPreBrownianReal X P) {s t : ℕ} (hst : s < t) {Q : Set (ℕ → ℝ)} (hQ : MeasurableSet Q)
    (hinv : ∀ x ∈ Q, ∀ r : ℝ, (fun j => x j + share s t j * r) ∈ Q) (d δ : ℝ) :
    P.real {ω | walk X ω ∈ Q ∧ |walk X ω t - walk X ω s - d| ≤ δ} =
      P.real {ω | walk X ω ∈ Q} * γ.real {z | |√((t:ℝ)-s)*z - d| ≤ δ} := by
  have hprob := h.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Z, R, hZ, hR, hl, hi, hD, hX⟩ := block h hst
  have hI : MeasurableSet {z : ℝ | |√((t:ℝ)-s)*z - d| ≤ δ} := measurableSet_le (by fun_prop) measurable_const
  have hR' (ω : Ω) : walk X ω ∈ Q ↔ R ω ∈ Q := by
    constructor <;> intro hq
    · have := hinv _ hq (-(√((t:ℝ)-s) * Z ω))
      convert this using 1
      ext j; rw [hX]; ring
    · have := hinv _ hq (√((t:ℝ)-s) * Z ω)
      rwa [← funext (hX ω)] at this
  have e1 : {ω | walk X ω ∈ Q ∧ |walk X ω t - walk X ω s - d| ≤ δ} =
      Z ⁻¹' {z | |√((t:ℝ)-s)*z - d| ≤ δ} ∩ R ⁻¹' Q := by
    ext ω
    change walk X ω ∈ Q ∧ |X t ω - X s ω - d| ≤ δ ↔ |√((t:ℝ)-s)*Z ω - d| ≤ δ ∧ R ω ∈ Q
    rw [hD, hR', and_comm]
  have e2 : {ω | walk X ω ∈ Q} = R ⁻¹' Q := by ext ω; exact hR' ω
  rw [e1, e2, measureReal_def, hi.measure_inter_preimage_eq_mul _ _ hI hQ, ENNReal.toReal_mul, mul_comm]
  congr 1
  rw [measureReal_def, ← hl, Measure.map_apply_of_aemeasurable hZ hI]

/-- The normal law of an interval. -/
theorem normal_low {R w : ℝ} (hw : 0 < w) : ∃ ρ > 0, ∀ m : ℝ, |m| ≤ R → ρ ≤ γ.real (Icc (m-w) (m+w)) := by
  refine ⟨2*w*gaussianPDFReal 0 1 (R+w), mul_pos (by linarith) (gaussianPDFReal_pos _ _ _ one_ne_zero), fun m hm => ?_⟩
  have h1 : γ.real (Icc (m-w) (m+w)) = ∫ x in Icc (m-w) (m+w), gaussianPDFReal 0 1 x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal
      (integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _)]
  rw [h1]
  have h2 : ∫ _ in Icc (m-w) (m+w), gaussianPDFReal 0 1 (R+w) = 2*w*gaussianPDFReal 0 1 (R+w) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]; ring
  rw [← h2]
  refine setIntegral_mono_on (integrableOn_const (by simp)) (integrable_gaussianPDFReal _ _).integrableOn
    measurableSet_Icc fun x hx => ?_
  simp only [gaussianPDFReal, sub_zero]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h3 := abs_le.mp hm
  have h4 : x^2 ≤ (R+w)^2 := sq_le_sq' (by linarith [hx.1]) (by linarith [hx.2])
  simp only [NNReal.coe_one]; linarith

end GreedyFew
