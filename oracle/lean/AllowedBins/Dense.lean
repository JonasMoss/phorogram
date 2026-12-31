module
public import AllowedBins.Noise
public import Count.Blocks
import Mathlib.Tactic

/-! Short cells that hold too many observations. Divide [0,1] into K blocks and look at J cells of
width v in the left half of each block. If one cell is dense with probability at least q, then with
probability near one every block has a dense cell. -/
open Set MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.AllowedBins
open SharpRisk

variable {f g : ℝ → ℝ} {n : ℕ}

theorem poisson_lower {r : ℝ≥0} {k : ℕ} {ρ₀ ρ₁ : ℝ} (hk : 0 < k) (h0 : 0 ≤ ρ₀) (h1 : ρ₀ ≤ r)
    (h2 : r ≤ ρ₁) : exp (-ρ₁)*(ρ₀/k)^k ≤ (poissonMeasure r).real {j | k ≤ j} := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  calc exp (-ρ₁)*(ρ₀/k)^k ≤ exp (-r)*r^k/k.factorial := by
        rw [mul_div_assoc, div_pow]
        have h3 : (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast k.factorial_le_pow
        gcongr
    _ = (poissonMeasure r).real {k} := (poissonMeasure_real_singleton r k).symm
    _ ≤ _ := measureReal_mono (by simp)

/-- Many disjoint cells: it is unlikely that none of them is dense. -/
theorem no_dense (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℝ≥0) {J k : ℕ} (hk : 0 < k)
    {S : Fin J → Set ℝ} (hS : ∀ j, MeasurableSet (S j))
    (hd : Pairwise fun i j => Disjoint (S i) (S j)) {ρ₀ ρ₁ : ℝ} (h0 : 0 ≤ ρ₀)
    (hρ : ∀ j, ρ₀ ≤ r*μ.real (S j) ∧ r*μ.real (S j) ≤ ρ₁) :
    (poissonSample μ r).real {w | ∀ j, countIn (S j) w < k} ≤
      exp (-(J*(exp (-ρ₁)*(ρ₀/k)^k))) := by
  set q := exp (-ρ₁)*(ρ₀/k)^k
  have hi := independent_regions μ r (κ := Unit) (S := fun j _ => S j) hd
    (fun j _ => hS j) (fun _ _ => subset_rfl)
  have h1 := hi.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ => {c | c () < k})
    fun j _ => measurableSet_lt (measurable_pi_apply _) measurable_const
  have e1 : (⋂ j ∈ (Finset.univ : Finset (Fin J)),
      (fun w (_ : Unit) => countIn (S j) w) ⁻¹' {c | c () < k}) =
      {w | ∀ j, countIn (S j) w < k} := by ext w; simp
  rw [e1] at h1
  have h2 (j : Fin J) : (poissonSample μ r).real
      ((fun w (_ : Unit) => countIn (S j) w) ⁻¹' {c | c () < k}) ≤ exp (-q) := by
    have h3 := countIn_law μ r (hS j)
    have h4 : (poissonSample μ r).real {w | k ≤ countIn (S j) w} ≥ q := by
      have h5 := poisson_lower (r := r*(μ (S j)).toNNReal) hk h0 (hρ j).1 (hρ j).2
      rw [← h3, map_measureReal_apply (measurable_countIn (hS j)) (by measurability)] at h5
      exact h5
    have h6 : (fun w (_ : Unit) => countIn (S j) w) ⁻¹' {c | c () < k} =
        {w | k ≤ countIn (S j) w}ᶜ := by ext w; simp
    rw [h6, probReal_compl_eq_one_sub (measurableSet_le measurable_const (measurable_countIn (hS j)))]
    linarith [add_one_le_exp (-q)]
  rw [measureReal_def, h1, ENNReal.toReal_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun j _ => h2 j).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_natCast_mul]
  congr 1; ring

theorem mass_ge (hf : Dens f g) {m : ℝ} (hm : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) {l r : ℝ} (hl : 0 ≤ l)
    (hlr : l ≤ r) (hr : r ≤ 1) : m*(r-l) ≤ (densLaw f).real (Ico l r) := by
  have h1 := Penalised.Extreme.centered_eq hf one_pos (fun _ : Fin 1 => (0:ℝ)) hl hlr hr
  have h2 : (densLaw f).real (Ico l r) = prim f r - prim f l := by
    have hc : Penalised.Extreme.count (Ico l r) (fun _ : Fin 1 => (0:ℝ)) =
        sampleMass (fun _ : Fin 1 => (0:ℝ)) l r := by
      simp [Penalised.Extreme.count, sampleMass, indicator_apply]
    rw [Penalised.Extreme.centered, Penalised.Extreme.mean, hc, massErr] at h1
    push_cast at h1
    linarith
  rw [h2, prim_sub hf.cont]
  refine Eq.trans_le ?_ (intervalIntegral.integral_mono_on hlr intervalIntegrable_const
    (hf.cont.intervalIntegrable _ _) fun x hx => hm x ⟨hl.trans hx.1, hx.2.trans hr⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- The left end of cell j in block i. -/
def cellAt (K : ℕ) (v : ℝ) (i j : ℕ) : ℝ := (i:ℝ)/K + j*v

/-- Every block has a cell with at least k observations. -/
def Dense (K J : ℕ) (v : ℝ) (k : ℕ) (X : Fin n → ℝ) : Prop :=
  ∀ i < K, ∃ j < J, (k:ℝ) ≤ n*sampleMass X (cellAt K v i j) (cellAt K v i j + v)

theorem count_mass (hn : 0 < n) (X : Fin n → ℝ) (a b : ℝ) :
    (countIn (Ico a b) (draw n X) : ℝ) = n*sampleMass X a b := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sampleMass, mul_div_cancel₀ _ hn', countIn, draw]
  push_cast
  exact Finset.sum_congr rfl fun i _ => by simp only [mem_Ico]

theorem cell_place {K J : ℕ} {v : ℝ} (hK : 0 < K) (hv : 0 < v) (hJ : 2*(K*(J*v)) ≤ 1)
    {i j : ℕ} (hi : i < K) (hj : j < J) : (i:ℝ)/K ≤ cellAt K v i j ∧
      cellAt K v i j + v ≤ (i:ℝ)/K + 1/(2*K) ∧ (i:ℝ)/K + 1/K ≤ 1 := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have h1 : (i:ℝ)+1 ≤ K := by exact_mod_cast hi
  have h2 : (j:ℝ)+1 ≤ J := by exact_mod_cast hj
  refine ⟨le_add_of_nonneg_right (by positivity), ?_, ?_⟩
  · unfold cellAt
    have h3 : ((j:ℝ)+1)*v ≤ J*v := mul_le_mul_of_nonneg_right h2 hv.le
    have h4 : J*v ≤ 1/(2*K) := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  · rw [← add_div, div_le_one hK']; exact h1

/-- **Every block has a dense cell**, except with small probability. -/
theorem dense_prob (hf : Dens f g) {m M : ℝ} (hm : 0 ≤ m) (hfm : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x)
    (hfM : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (n K J k : ℕ) (v : ℝ), 0 < n → 0 < K →
      0 < k → 0 < v → 2*(K*(J*v)) ≤ 1 → ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
        (iidLaw (densLaw f) n).real E ≤
          C*√n*(K*exp (-(J*(exp (-(M*(n*v)))*(m*(n*v)/k)^k)))) ∧
        ∀ X, X ∉ E → Dense K J v k X := by
  have := hf.prob
  obtain ⟨C, hC, htr⟩ := iid_transfer (densLaw f)
  refine ⟨C, hC, fun n K J k v hn hK hk hv hJ => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let S : ℕ → ℕ → Set ℝ := fun i j => Ico (cellAt K v i j) (cellAt K v i j + v)
  let F : ℕ → Set Batch := fun i => {w | ∀ j : Fin J, countIn (S i j) w < k}
  have hF (i) : MeasurableSet (F i) := by
    have : F i = ⋂ j : Fin J, {w | countIn (S i j) w < k} := by ext w; simp [F]
    rw [this]
    exact MeasurableSet.iInter fun j =>
      measurableSet_lt (measurable_countIn measurableSet_Ico) measurable_const
  have hp (i) (hi : i < K) : (poissonSample (densLaw f) n).real (F i) ≤
      exp (-(J*(exp (-(M*(n*v)))*(m*(n*v)/k)^k))) := by
    refine no_dense (densLaw f) n hk (fun j => measurableSet_Ico) (fun a b hab => ?_)
      (by positivity) fun j => ?_
    · have h1 (a b : Fin J) (h : a < b) : Disjoint (S i a) (S i b) := by
        refine disjoint_left.2 fun x hx hy => ?_
        have h2 : ((a:ℕ):ℝ)+1 ≤ ((b:ℕ):ℝ) := by exact_mod_cast h
        have h3 := mul_le_mul_of_nonneg_right h2 hv.le
        have h4 := hx.2
        have h5 := hy.1
        unfold cellAt at h4 h5
        linarith
      rcases lt_or_gt_of_ne hab with h | h
      · exact h1 a b h
      · exact (h1 b a h).symm
    · obtain ⟨h1, h2, h3⟩ := cell_place hK hv hJ hi j.2
      have hK' : (0:ℝ) < K := by exact_mod_cast hK
      have h4 : (0:ℝ) ≤ (i:ℝ)/K := by positivity
      have h5 : (1:ℝ)/(2*K) ≤ 1/K := by
        rw [div_le_div_iff₀ (by positivity) hK']; linarith
      have a0 : 0 ≤ cellAt K v i j := h4.trans h1
      have a1 : cellAt K v i j + v ≤ 1 := by linarith
      have h6 := massBound hf hfM (cellAt K v i j) (cellAt K v i j + v) a0 (by linarith) a1
      have h7 := mass_ge hf hfm a0 (by linarith) a1
      rw [add_sub_cancel_left] at h6 h7
      constructor
      · calc m*(n*v) = n*(m*v) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h7 hn'.le
      · calc _ ≤ n*(M*v) := mul_le_mul_of_nonneg_left h6 hn'.le
          _ = _ := by ring
  refine ⟨draw n ⁻¹' ⋃ i ∈ Finset.range K, F i, measurable_draw n
    (Finset.measurableSet_biUnion _ fun i _ => hF i), ?_, fun X hX i hi => ?_⟩
  · refine ((htr n hn).1 _ (Finset.measurableSet_biUnion _ fun i _ => hF i)).trans ?_
    refine mul_le_mul_of_nonneg_left ((measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum fun i hi => hp i (Finset.mem_range.1 hi)).trans_eq ?_)) (by positivity)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · simp only [mem_preimage, mem_iUnion, not_exists, Finset.mem_range] at hX
    have h := hX i hi
    simp only [F, mem_ofPred_eq, not_forall, not_lt] at h
    obtain ⟨j, hj⟩ := h
    refine ⟨j, j.2, ?_⟩
    rw [← count_mass hn]
    exact_mod_cast hj

end OracleCount.AllowedBins
