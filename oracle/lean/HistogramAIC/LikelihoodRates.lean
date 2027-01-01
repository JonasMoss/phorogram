module
public import HistogramAIC.LikelihoodScan
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-! Exponential spacings and a geometric mesh in log rate.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set MeasureTheory ProbabilityTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate

def score (θ k y : ℝ) := k*θ + (1-exp θ)*y
def step (θ y : ℝ) := exp (score θ 1 y)

theorem step_mean (θ : ℝ) : ∫ y, step θ y ∂expMeasure 1 = 1 := by
  have hm : Measurable (step θ) := by unfold step score; fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (f:=step θ)
    (Filter.Eventually.of_forall fun y => (exp_pos _).le) hm.aestronglyMeasurable]
  change (∫⁻ y, ENNReal.ofReal (step θ y) ∂volume.withDensity (exponentialPDF 1)).toReal = _
  rw [lintegral_withDensity_eq_lintegral_mul (f:=exponentialPDF 1) volume
    (measurable_exponentialPDFReal 1).ennreal_ofReal hm.ennreal_ofReal]
  have he : exponentialPDF 1 * (fun y => ENNReal.ofReal (step θ y)) =
      exponentialPDF (exp θ) := by
    funext y
    simp only [Pi.mul_apply,exponentialPDF_eq]
    split
    · rw [one_mul,one_mul,← ENNReal.ofReal_mul (exp_pos _).le]
      unfold step score
      rw [← exp_add,← exp_add]
      congr 2
      ring
    simp
  rw [he,lintegral_exponentialPDF_eq_one (exp_pos _),ENNReal.toReal_one]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {G : ℕ → Ω → ℝ}

def past (G : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (i : Fin n) := G i ω

def history (h : ∀ i, Measurable (G i)) : Filtration ℕ mΩ where
  seq n := MeasurableSpace.comap (past G n) inferInstance
  mono' := by
    intro i j hij
    let r := fun (x : Fin j → ℝ) (k : Fin i) => x (Fin.castLE hij k)
    have hr : Measurable r := Measurable.of_eval fun _ => measurable_pi_apply _
    have := MeasurableSpace.comap_mono (g:=past G j) hr.comap_le
    rw [MeasurableSpace.comap_comp] at this
    exact this
  le' n := (show Measurable (past G n) from Measurable.of_eval fun i => h i).comap_le

def length (G : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := ∑ i ∈ Finset.range n, G i ω
def wealth (G : ℕ → Ω → ℝ) (θ : ℝ) (n : ℕ) (ω : Ω) :=
  exp (score θ n (length G n ω))

omit mΩ in
theorem succ (θ : ℝ) (n : ℕ) :
    wealth G θ (n+1) = wealth G θ n * (step θ ∘ G n) := by
  ext ω
  simp only [wealth,score,length,Finset.sum_range_succ,Pi.mul_apply,Function.comp_apply,step]
  rw [← exp_add]
  push_cast
  congr 1
  ring

def value (θ : ℝ) (n : ℕ) (x : Fin n → ℝ) := exp (score θ n (∑ i, x i))

omit mΩ in
theorem repr_eq (θ : ℝ) (n : ℕ) : wealth G θ n = value θ n ∘ past G n := by
  ext ω
  simp [wealth,value,past,length,Fin.sum_univ_eq_sum_range (fun i => G i ω)]

omit [IsProbabilityMeasure μ] in
theorem independent (h : ∀ i, Measurable (G i)) (ind : iIndepFun G μ)
    (θ : ℝ) (n : ℕ) {f : (Fin n → ℝ) → ℝ} (hf : Measurable f) :
    IndepFun (f ∘ past G n) (step θ ∘ G n) μ := by
  have hd : Disjoint (Finset.range n) ({n} : Finset ℕ) := by simp
  let r := fun (x : ↥(Finset.range n) → ℝ) (i : Fin n) =>
    x ⟨i,Finset.mem_range.mpr i.isLt⟩
  have hr : Measurable r := Measurable.of_eval fun _ => measurable_pi_apply _
  have ht : Measurable (step θ) := by unfold step score; fun_prop
  exact (iIndepFun.indepFun_finset _ _ hd ind h).comp (hf.comp hr)
    (ht.comp (measurable_pi_apply (⟨n,by simp⟩ : ↥({n} : Finset ℕ))))

theorem expectation (h : ∀ i, Measurable (G i)) (ind : iIndepFun G μ)
    (law : ∀ i, HasLaw (G i) (expMeasure 1) μ) (θ : ℝ) (n : ℕ) :
    ∫ ω, wealth G θ n ω ∂μ = 1 := by
  induction n with
  | zero => simp [wealth,length,score]
  | succ n ih =>
    have hf : Measurable (value θ n) := by unfold value score; fun_prop
    have ht : Measurable (step θ) := by unfold step score; fun_prop
    rw [succ,repr_eq]
    rw [repr_eq] at ih
    have hp : Measurable (past G n) := Measurable.of_eval fun i => h i
    rw [(independent h ind θ n hf).integral_mul_eq_mul_integral
      (hf.comp hp).aestronglyMeasurable (ht.comp (h n)).aestronglyMeasurable,
      ih,(law n).integral_comp ht.aestronglyMeasurable,step_mean,one_mul]

theorem martingale (h : ∀ i, Measurable (G i)) (ind : iIndepFun G μ)
    (law : ∀ i, HasLaw (G i) (expMeasure 1) μ) (θ : ℝ) :
    Martingale (wealth G θ) (history h) μ := by
  apply martingale_of_setIntegral_eq_succ
  · intro n
    rw [repr_eq]
    have hv : Measurable (value θ n) := by unfold value score; fun_prop
    exact (hv.comp (Measurable.of_comap_le (le_refl _))).stronglyMeasurable
  · intro n
    by_contra hn
    have hh := expectation h ind law θ n
    rw [integral_undef hn] at hh
    norm_num at hh
  intro n s hs
  obtain ⟨B,hB,rfl⟩ := hs
  have hp : Measurable (past G n) := Measurable.of_eval fun i => h i
  have hv : Measurable (value θ n) := by unfold value score; fun_prop
  have ht : Measurable (step θ) := by unfold step score; fun_prop
  have hf := hv.indicator hB
  have he := (independent h ind θ n hf).integral_mul_eq_mul_integral
    (hf.comp hp).aestronglyMeasurable (ht.comp (h n)).aestronglyMeasurable
  rw [(law n).integral_comp ht.aestronglyMeasurable,step_mean,mul_one] at he
  rw [← integral_indicator (hB.preimage hp),← integral_indicator (hB.preimage hp),
    succ,repr_eq]
  have eq : (past G n ⁻¹' B).indicator (value θ n ∘ past G n) =
      B.indicator (value θ n) ∘ past G n := by
        ext x
        by_cases hx : past G n x ∈ B
        · rw [Set.indicator_of_mem (show x ∈ past G n ⁻¹' B from hx),Function.comp_apply,Function.comp_apply,
            Set.indicator_of_mem hx]
        rw [Set.indicator_of_notMem (show x ∉ past G n ⁻¹' B from hx),Function.comp_apply,
          Set.indicator_of_notMem hx]
  have mul (f g : Ω → ℝ) (D : Set Ω) : D.indicator (f*g) = D.indicator f * g := by
    ext x
    simp only [Pi.mul_apply,Set.indicator]
    split <;> simp
  rw [mul,eq]
  exact he.symm

def dev (k y : ℝ) := k*log (k/y) + y-k

theorem optimum {k y : ℝ} (hk : 0 < k) (hy : 0 < y) :
    score (log (k/y)) k y = dev k y := by
  rw [score,exp_log (by positivity),dev]
  field_simp
  ring

theorem shrink {k y θ u : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    u * score θ k y ≤ score (u*θ) k y := by
  have h := convexOn_exp.2 (Set.mem_univ θ) (Set.mem_univ 0) hu
    (sub_nonneg.mpr hu') (show u+(1-u)=1 by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one] at h
  unfold score
  linarith [mul_le_mul_of_nonneg_right h hy]

/-- Above unit deviance the optimal log rate cannot be too close to zero. -/
theorem window {k y n : ℝ} (hk : 1 ≤ k) (hy : 1/2 ≤ y) (kn : k ≤ n) (yn : y ≤ n)
    (hd : 1 ≤ dev k y) :
    1/n ≤ |log (k/y)| ∧ |log (k/y)| ≤ 2*n := by
  have hk' : 0 < k := by linarith
  have hy' : 0 < y := by linarith
  have hn : 0 < n := by linarith
  have ha := log_le_sub_one_of_pos (show 0 < k/y by positivity)
  have hb := log_le_sub_one_of_pos (show 0 < y/k by positivity)
  rw [log_div hy'.ne' hk'.ne',← neg_sub,← log_div hk'.ne' hy'.ne'] at hb
  have hc := mul_le_mul_of_nonneg_right ha hy'.le
  rw [sub_mul,div_mul_cancel₀ _ hy'.ne'] at hc
  have he := mul_le_mul_of_nonneg_right hb hk'.le
  rw [sub_mul,div_mul_cancel₀ _ hk'.ne'] at he
  constructor
  · apply (div_le_iff₀ hn).mpr
    unfold dev at hd
    rcases le_total y k with h|h
    · nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (log (k/y))) hk'.le,
        mul_le_mul_of_nonneg_left kn (abs_nonneg (log (k/y)))]
    · have hl := log_nonpos (show 0 ≤ k/y by positivity) ((div_le_one hy').mpr h)
      nlinarith [mul_le_mul_of_nonneg_right (neg_le_abs (log (k/y))) hy'.le,
        mul_le_mul_of_nonneg_left yn (abs_nonneg (log (k/y))),
        mul_nonpos_of_nonneg_of_nonpos hk'.le hl]
  · apply abs_le.mpr
    constructor
    · apply le_of_mul_le_mul_right _ hk'
      nlinarith
    · apply le_of_mul_le_mul_right _ hy'
      nlinarith

def grid (n δ : ℝ) {M : ℕ} (i : Bool × Fin (M+1)) :=
  (if i.1 then (1:ℝ) else -1) * (exp (i.2.val*δ)/n)

theorem round {θ n δ : ℝ} {M : ℕ} (hn : 0 < n) (hd : 0 < δ)
    (size : log (2*n*n) ≤ M*δ) (lo : 1/n ≤ |θ|) (hi : |θ| ≤ 2*n) :
    ∃ (i : Bool × Fin (M+1)) (u : ℝ), 0 ≤ u ∧ u ≤ 1 ∧ 1-δ ≤ u ∧ grid n δ i = u*θ := by
  let z := log (|θ| *n)
  have h1 := (div_le_iff₀ hn).mp lo
  have hp : 0 < |θ| *n := by linarith
  have hz : 0 ≤ z := log_nonneg h1
  let j := ⌊z/δ⌋₊
  have hj : (j:ℝ)*δ ≤ z := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hz hd.le))
  have hj' := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (z/δ))
  have hm : (j:ℝ) ≤ M := le_of_mul_le_mul_right
    (hj.trans ((log_le_log hp (mul_le_mul_of_nonneg_right hi hn.le)).trans size)) hd
  let i : Fin (M+1) := ⟨j,Nat.lt_succ_of_le (by exact_mod_cast hm)⟩
  let u := exp (j*δ-z)
  have hu : u ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hl : 1-δ ≤ u := by
    change z < ((j:ℝ)+1)*δ at hj'
    unfold u
    linarith [Real.add_one_le_exp ((j:ℝ)*δ-z)]
  have he : exp (j*δ)/n = u*|θ| := by
    unfold u z
    rw [exp_sub,exp_log hp]
    have hθ : 0 < |θ| := pos_of_mul_pos_left hp hn.le
    field_simp
  rcases le_total 0 θ with h|h
  · refine ⟨(true,i),u,(exp_pos _).le,hu,hl,?_⟩
    simpa [grid,i,abs_of_nonneg h] using he
  · refine ⟨(false,i),u,(exp_pos _).le,hu,hl,?_⟩
    rw [abs_of_nonpos h,mul_neg] at he
    simp [grid,i,he]

theorem detect {k y n δ s : ℝ} {M : ℕ} (hk : 1 ≤ k) (hy : 1/2 ≤ y)
    (kn : k ≤ n) (yn : y ≤ n) (hs : 1 ≤ s) (hit : s ≤ dev k y)
    (hd : 0 < δ) (hu : δ ≤ 1) (size : log (2*n*n) ≤ M*δ) :
    ∃ i : Bool × Fin (M+1), (1-δ)*s ≤ score (grid n δ i) k y := by
  obtain ⟨lo,hi⟩ := window hk hy kn yn (hs.trans hit)
  obtain ⟨i,u,h1,h2,h3,he⟩ := round (by linarith) hd size lo hi
  refine ⟨i,?_⟩
  rw [he]
  apply le_trans _ (shrink (by linarith) h1 h2)
  rw [optimum (by linarith) (by linarith)]
  exact (mul_le_mul_of_nonneg_left hit (sub_nonneg.mpr hu)).trans
    (mul_le_mul_of_nonneg_right h3 (by linarith))

def crossing (G : ℕ → Ω → ℝ) (n s : ℝ) (H : ℕ) : Set Ω :=
  {ω | ∃ k : ℕ, k ≤ H ∧ 1 ≤ (k:ℝ) ∧ (k:ℝ) ≤ n ∧
    1/2 ≤ length G k ω ∧ length G k ω ≤ n ∧ s ≤ dev k (length G k ω)}

def side (h : ∀ i, Measurable (G i)) (ind : iIndepFun G μ)
    (law : ∀ i, HasLaw (G i) (expMeasure 1) μ)
    {n δ s : ℝ} {M : ℕ} (hs : 1 ≤ s) (hd : 0 < δ) (hu : δ ≤ 1)
    (size : log (2*n*n) ≤ M*δ) (H : ℕ) {E : Set Ω} (he : E ⊆ crossing G n s H) :
    Side μ E (Fintype.card (Bool × Fin (M+1))) ((1-δ)*s) where
  filtration := history h
  f i := wealth G (grid n δ ((Fintype.equivFin (Bool × Fin (M+1))).symm i))
  horizon := H
  sub _ := (martingale h ind law _).submartingale
  pos _ _ _ := (exp_pos _).le
  mean _ := (expectation h ind law _ _).le
  cross ω hw := by
    obtain ⟨k,hk,h1,h2,h3,h4,h5⟩ := he hw
    obtain ⟨i,hi⟩ := detect h1 h3 h2 h4 hs h5 hd hu size
    refine ⟨Fintype.equivFin _ i,k,hk,?_⟩
    simpa only [Equiv.symm_apply_apply,wealth] using exp_le_exp.mpr hi

theorem scan (h : ∀ i, Measurable (G i)) (ind : iIndepFun G μ)
    (law : ∀ i, HasLaw (G i) (expMeasure 1) μ)
    {n δ s : ℝ} {M : ℕ} (hs : 1 ≤ s) (hd : 0 < δ) (hu : δ ≤ 1)
    (size : log (2*n*n) ≤ M*δ) (H : ℕ) :
    μ.real (crossing G n s H) ≤ 2*((M:ℝ)+1)*exp (-((1-δ)*s)) := by
  simpa using (side h ind law hs hd hu size H (Set.Subset.refl _)).tail

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate
