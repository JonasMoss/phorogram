module

public import GridGeneral.Model

/-! # Forced sites in the Gaussian lattice model

Lemma B1 of the note. If the partial sums on both sides of a site stay below a parabola, the site
is forced. This has a probability bounded below, and among many separated sites one of them is
forced with probability close to one. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {θ κ : ℝ} {ξ : ℕ → ℝ} {e K M b : ℕ}

/-! ### Independence of events on disjoint sets of cells -/

/-- The event A depends only on the cells in S. -/
def OnCells (A : Set (ℕ → ℝ)) (S : Finset ℕ) : Prop :=
  ∀ ξ ξ' : ℕ → ℝ, (∀ l ∈ S, ξ l = ξ' l) → ξ ∈ A → ξ' ∈ A

theorem OnCells.mono {A : Set (ℕ → ℝ)} {S T : Finset ℕ} (h : OnCells A S) (hS : S ⊆ T) :
    OnCells A T := fun ξ ξ' h' => h ξ ξ' fun l hl => h' l (hS hl)

theorem OnCells.compl {A : Set (ℕ → ℝ)} {S : Finset ℕ} (h : OnCells A S) : OnCells Aᶜ S :=
  fun ξ ξ' h' h1 h2 => h1 (h ξ' ξ (fun l hl => (h' l hl).symm) h2)

theorem gauss_indep {A B : Set (ℕ → ℝ)} {S T : Finset ℕ} (hA : OnCells A S) (hB : OnCells B T)
    (hST : Disjoint S T) (mA : MeasurableSet A) (mB : MeasurableSet B) :
    gaussLaw.real (A ∩ B) = gaussLaw.real A * gaussLaw.real B := by
  classical
  let ex (S : Finset ℕ) (y : S → ℝ) (l : ℕ) : ℝ := if h : l ∈ S then y ⟨l, h⟩ else 0
  have hex (S : Finset ℕ) : Measurable (ex S) := measurable_pi_iff.2 fun l => by
    by_cases h : l ∈ S
    · simpa only [ex, dite_eq_left h] using measurable_pi_apply _
    · simpa only [ex, dite_eq_right h] using measurable_const
  have key {A : Set (ℕ → ℝ)} {S : Finset ℕ} (hA : OnCells A S) :
      A = (fun (ξ : ℕ → ℝ) (i : S) => ξ i) ⁻¹' (ex S ⁻¹' A) := by
    ext ξ
    have h (l) (hl : l ∈ S) : ξ l = ex S (fun i : S => ξ i) l := by simp [ex, hl]
    exact ⟨hA _ _ h, hA _ _ fun l hl => (h l hl).symm⟩
  have hI : iIndepFun (fun (l : ℕ) (g : ℕ → ℝ) => g l) gaussLaw :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h := (hI.indepFun_finset S T hST
    fun l => measurable_pi_apply l).measure_inter_preimage_eq_mul
    _ _ (hex S mA) (hex T mB)
  rw [← key hA, ← key hB] at h
  rw [measureReal_def, h, ENNReal.toReal_mul]; rfl

/-! ### Small partial sums -/

theorem latCost_eq (hθ : 0 ≤ θ) (ξ : ℕ → ℝ) (i j : ℕ) : latCost θ ξ i j =
    θ * ((j:ℝ) - i)^3 / 12 + (∑ l ∈ Finset.Ico i j, ξ l)^2 / ((j:ℝ) - i) := by
  rw [latCost, modelCost, Real.sq_sqrt hθ, mul_one, one_mul]

theorem latCost_measurable (θ : ℝ) : Measurable (latCost θ) :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => modelCost_measurable _ _ _ i j

/-- The sums of the j cells on both sides of e are below κ j(j+1), for all j ≤ K. -/
def Small (κ : ℝ) (K e : ℕ) : Set (ℕ → ℝ) := {ξ | ∀ j, 1 ≤ j → j ≤ K →
  |∑ l ∈ Finset.Ico e (e+j), ξ l| < κ * (j * (j+1)) ∧
    |∑ l ∈ Finset.Ico (e-j) e, ξ l| < κ * (j * (j+1))}

theorem small_measurable (κ : ℝ) (K e : ℕ) : MeasurableSet (Small κ K e) := by
  simp only [Small, ofPred_forall, ofPred_and]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (measurableSet_lt (by fun_prop) measurable_const).inter
      (measurableSet_lt (by fun_prop) measurable_const)

theorem small_onCells (κ : ℝ) (K e : ℕ) : OnCells (Small κ K e) (Finset.Ico (e-K) (e+K)) := by
  intro ξ ξ' h h1 j hj hjK
  have h2 := h1 j hj hjK
  rwa [Finset.sum_congr rfl fun l hl => h l (by simp only [Finset.mem_Ico] at hl ⊢; omega),
    Finset.sum_congr (s₁ := Finset.Ico (e-j) e) rfl fun l hl =>
      h l (by simp only [Finset.mem_Ico] at hl ⊢; omega)] at h2

/-- Lemma B1(a). -/
theorem forced_of_small (hθ : 0 < θ) (h : ξ ∈ Small (√θ/4) M e) : Forced (latCost θ ξ) M e := by
  intro i j h1 h2 h3 h4
  have hs := Real.sqrt_pos.2 hθ
  have a1 := (h (e-i) (by omega) (by omega)).2
  have a2 := (h (j-e) (by omega) (by omega)).1
  rw [show e - (e-i) = i by omega, Nat.cast_sub h1.le] at a1
  rw [show e + (j-e) = j by omega, Nat.cast_sub h2.le] at a2
  simp only [latCost_eq hθ.le, ← Finset.sum_Ico_consecutive ξ h1.le h2.le]
  set S := ∑ l ∈ Finset.Ico i e, ξ l
  set T := ∑ l ∈ Finset.Ico e j, ξ l
  have e1 : (j:ℝ) - i = ((e:ℝ) - i) + (j - e) := by ring
  have k1 : (1:ℝ) ≤ (e:ℝ) - i := by
    have : (i:ℝ) + 1 ≤ e := by exact_mod_cast h1
    linarith
  have k2 : (1:ℝ) ≤ (j:ℝ) - e := by
    have : (e:ℝ) + 1 ≤ j := by exact_mod_cast h2
    linarith
  rw [e1]
  set u := (e:ℝ) - i
  set v := (j:ℝ) - e
  have hu : 0 < u := by linarith
  have hv : 0 < v := by linarith
  have b1 : |S/u - T/v| < √θ/2 * (u+v) := by
    have c1 : |S/u| < √θ/4 * (u+1) := by
      rw [abs_div, abs_of_pos hu, div_lt_iff₀ hu]; linarith
    have c2 : |T/v| < √θ/4 * (v+1) := by
      rw [abs_div, abs_of_pos hv, div_lt_iff₀ hv]; linarith
    have c3 : |S/u - T/v| ≤ |S/u| + |T/v| := abs_sub _ _
    nlinarith
  have b2 : (S/u - T/v)^2 < θ/4 * (u+v)^2 := by
    have := pow_lt_pow_left₀ b1 (abs_nonneg _) two_ne_zero
    rw [sq_abs, mul_pow, div_pow, Real.sq_sqrt hθ.le] at this
    linarith
  have b3 : θ * (u+v)^3/12 + (S+T)^2/(u+v) - (θ * u^3/12 + S^2/u + (θ * v^3/12 + T^2/v)) =
      u*v/(u+v) * (θ/4 * (u+v)^2 - (S/u - T/v)^2) := by
    field_simp; ring
  have b4 : 0 < u*v/(u+v) * (θ/4 * (u+v)^2 - (S/u - T/v)^2) :=
    mul_pos (by positivity) (sub_pos.2 b2)
  linarith

/-! ### Chebyshev's inequality for all long sums -/

theorem cube_tail (hK : 1 ≤ K) (M : ℕ) : ∑ j ∈ Finset.Ioc K M, 1/(j:ℝ)^3 ≤ 1/(K:ℝ)^2 := by
  rcases le_total M K with h | h
  · rw [Finset.Ioc_eq_empty_of_le h, Finset.sum_empty]; positivity
  have : ∑ j ∈ Finset.Ioc K M, 1/(j:ℝ)^3 ≤ 1/(K:ℝ)^2 - 1/(M:ℝ)^2 := by
    induction M, h using Nat.le_induction with
    | base => simp
    | succ M h ih =>
      rw [Finset.sum_Ioc_succ_top (by omega)]
      have hM : (1:ℝ) ≤ M := by exact_mod_cast hK.trans h
      have : 1/((M+1:ℕ):ℝ)^3 ≤ 1/(M:ℝ)^2 - 1/((M+1:ℕ):ℝ)^2 := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        have : 0 ≤ (M:ℝ) := by linarith
        nlinarith [pow_nonneg this 2, pow_nonneg this 3, pow_nonneg this 4]
      linarith
  have h0 : 0 ≤ 1/(M:ℝ)^2 := by positivity
  linarith

/-- One of the long sums is large. -/
theorem long_sums (hκ : 0 < κ) (hK : 1 ≤ K) (M : ℕ) (s : ℕ → Finset ℕ)
    (hs : ∀ j, (s j).card ≤ j) :
    gaussLaw.real {ξ | ∃ j ∈ Finset.Ioc K M, κ * (j:ℝ)^2 ≤ |∑ l ∈ s j, ξ l|} ≤
      1/κ^2 * (1/(K:ℝ)^2) := by
  have h1 : {ξ : ℕ → ℝ | ∃ j ∈ Finset.Ioc K M, κ * (j:ℝ)^2 ≤ |∑ l ∈ s j, ξ l|} =
      ⋃ j ∈ Finset.Ioc K M, {ξ | κ * (j:ℝ)^2 ≤ |∑ l ∈ s j, ξ l|} := by
    ext; simp
  rw [h1]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cube_tail hK M) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj0 : (0:ℝ) < j := by
    have := (Finset.mem_Ioc.1 hj).1
    exact_mod_cast (by omega : 0 < j)
  have h2 := mul_meas_ge_le_integral_of_nonneg (μ := gaussLaw)
    (f := fun ξ => (∑ l ∈ s j, ξ l)^2) (ae_of_all _ fun _ => sq_nonneg _)
    (gaussLaw_sum_sq_integrable _) ((κ * (j:ℝ)^2)^2)
  rw [gaussLaw_sum_sq] at h2
  have h3 : {ξ : ℕ → ℝ | (κ * (j:ℝ)^2)^2 ≤ (∑ l ∈ s j, ξ l)^2} =
      {ξ | κ * (j:ℝ)^2 ≤ |∑ l ∈ s j, ξ l|} := by
    ext ξ
    rw [mem_ofPred_eq, mem_ofPred_eq, sq_le_sq, abs_of_pos (by positivity : 0 < κ * (j:ℝ)^2)]
  rw [h3] at h2
  have h4 : ((s j).card:ℝ) ≤ j := by exact_mod_cast hs j
  have h5 : (κ * (j:ℝ)^2)^2 * gaussLaw.real {ξ | κ * (j:ℝ)^2 ≤ |∑ l ∈ s j, ξ l|} ≤ j :=
    h2.trans h4
  rw [← le_div_iff₀' (by positivity)] at h5
  refine h5.trans_eq ?_
  field_simp

/-! ### The probability of small sums -/

/-- Lemma B1(b): the bound does not depend on the number K of cells. -/
theorem small_prob (hκ : 0 < κ) : ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ ∀ K e : ℕ,
    p ≤ gaussLaw.real (Small κ K e) := by
  -- j₀ first cells on both sides
  obtain ⟨r, hr, hr1⟩ : ∃ r : ℕ, 1/κ^2 * (1/(r:ℝ)^2) < 1/4 ∧ 1 ≤ r := by
    have h : Tendsto (fun r : ℕ => 1/κ^2 * (1/(r:ℝ)^2)) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
        ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      simpa only [mul_zero, Function.comp] using this.const_mul (1/κ^2)
    exact ((h.eventually_lt_const (by norm_num)).and (eventually_ge_atTop 1)).exists
  set q := (gaussianReal 0 1).real (Ioo (-κ) κ)
  have hq : 0 < q := by
    refine ENNReal.toReal_pos (fun h0 => ?_) (measure_ne_top _ _)
    have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith
  have hq1 : q ≤ 1 := measureReal_le_one
  refine ⟨q^(2*r) * (1/2), by positivity, ?_, fun K e => ?_⟩
  · have := pow_le_one₀ (n := 2*r) hq.le hq1; linarith
  let S := Finset.Ico (e-r) (e+r)
  let T := Finset.Ico (e+r) (e+K) ∪ Finset.Ico (e-K) (e-r)
  let A : Set (ℕ → ℝ) := Set.pi S fun _ => Ioo (-κ) κ
  let E₁ : Set (ℕ → ℝ) :=
    {ξ | ∃ j ∈ Finset.Ioc r K, κ * (j:ℝ)^2 ≤ |∑ l ∈ Finset.Ico (e+r) (e+j), ξ l|}
  let E₂ : Set (ℕ → ℝ) :=
    {ξ | ∃ j ∈ Finset.Ioc r K, κ * (j:ℝ)^2 ≤ |∑ l ∈ Finset.Ico (e-j) (e-r), ξ l|}
  have m1 : MeasurableSet A := MeasurableSet.pi S.countable_toSet fun _ _ => measurableSet_Ioo
  have m2 (s : ℕ → Finset ℕ) : MeasurableSet
      {ξ : ℕ → ℝ | ∃ j ∈ Finset.Ioc r K, κ * (j:ℝ)^2 ≤ |∑ l ∈ s j, ξ l|} := by
    simp only [ofPred_exists, ofPred_and]
    exact MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter
      (measurableSet_le measurable_const (by fun_prop))
  have hA : q^(2*r) ≤ gaussLaw.real A := by
    have h1 : gaussLaw.real A = q^S.card := by
      rw [measureReal_def, gaussLaw, show A = Set.pi S fun _ => Ioo (-κ) κ from rfl,
        Measure.infinitePi_pi (fun _ : ℕ => gaussianReal 0 1) fun _ _ => measurableSet_Ioo,
        Finset.prod_const, ENNReal.toReal_pow]; rfl
    rw [h1]
    exact pow_le_pow_of_le_one hq.le hq1 (by simp only [S, Nat.card_Ico]; omega)
  have hE : 1/2 ≤ gaussLaw.real (E₁ ∪ E₂)ᶜ := by
    rw [probReal_compl_eq_one_sub ((m2 _).union (m2 _))]
    have h1 := long_sums hκ hr1 K (fun j => Finset.Ico (e+r) (e+j)) fun j => by
      rw [Nat.card_Ico]; omega
    have h2 := long_sums hκ hr1 K (fun j => Finset.Ico (e-j) (e-r)) fun j => by
      rw [Nat.card_Ico]; omega
    have h3 := measureReal_union_le (μ := gaussLaw) E₁ E₂
    simp only [E₁, E₂] at h3 ⊢
    linarith
  have hind := gauss_indep (A := A) (B := (E₁ ∪ E₂)ᶜ) (S := S) (T := T)
    (fun ξ ξ' h h1 l hl => by rw [← h l hl]; exact h1 l hl) (by
      refine OnCells.compl fun ξ ξ' h h1 => ?_
      refine h1.imp ?_ ?_ <;> rintro ⟨j, hj, h2⟩ <;> refine ⟨j, hj, ?_⟩ <;>
        rwa [← Finset.sum_congr rfl fun l hl => h l ?_] <;>
        simp only [T, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc] at hl hj ⊢ <;> omega)
    (by
      rw [Finset.disjoint_left]
      intro l; simp only [S, T, Finset.mem_union, Finset.mem_Ico]; omega) m1
    ((m2 _).union (m2 _)).compl
  have hsub : A ∩ (E₁ ∪ E₂)ᶜ ⊆ Small κ K e := by
    rintro ξ ⟨h1, h2⟩ j hj hjK
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    -- sums over at most i of the first cells
    have h3 (s : Finset ℕ) (hs : s ⊆ S) (i : ℕ) (hi : s.card ≤ i) : |∑ l ∈ s, ξ l| ≤ κ * i := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_card_nsmul s _ κ fun l hl => (abs_lt.2 (h1 l (hs hl))).le).trans ?_
      rw [nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hκ.le
    rcases le_or_gt j r with hjr | hjr
    · have h4 : κ * j < κ * (j * (j+1)) := mul_lt_mul_of_pos_left (by nlinarith) hκ
      refine ⟨(h3 _ (fun l => ?_) j ?_).trans_lt h4, (h3 _ (fun l => ?_) j ?_).trans_lt h4⟩ <;>
        simp only [S, Finset.mem_Ico, Nat.card_Ico] <;> omega
    · have h5 : κ * r < κ * j := mul_lt_mul_of_pos_left (by exact_mod_cast hjr) hκ
      simp only [E₁, E₂, compl_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, not_exists,
        not_and, not_le] at h2
      have h6 := h2.1 j (Finset.mem_Ioc.2 ⟨hjr, hjK⟩)
      have h7 := h2.2 j (Finset.mem_Ioc.2 ⟨hjr, hjK⟩)
      constructor
      · rw [← Finset.sum_Ico_consecutive ξ (show e ≤ e+r by omega) (show e+r ≤ e+j by omega)]
        refine (abs_add_le _ _).trans_lt ?_
        have h8 := h3 (Finset.Ico e (e+r)) (fun l => by
          simp only [S, Finset.mem_Ico]; omega) r (by simp)
        nlinarith
      · rw [← Finset.sum_Ico_consecutive ξ (show e-j ≤ e-r by omega) (show e-r ≤ e by omega)]
        refine (abs_add_le _ _).trans_lt ?_
        have h8 := h3 (Finset.Ico (e-r) e) (fun l => by
          simp only [S, Finset.mem_Ico]; omega) r (by simp only [Nat.card_Ico]; omega)
        nlinarith
  calc q^(2*r) * (1/2) ≤ gaussLaw.real A * gaussLaw.real (E₁ ∪ E₂)ᶜ := by gcongr
    _ = gaussLaw.real (A ∩ (E₁ ∪ E₂)ᶜ) := hind.symm
    _ ≤ _ := measureReal_mono hsub

/-! ### Forced sites exist -/

/-- The sites b + 2Kk, k < N, are far enough apart for independence. -/
theorem all_fail {p : ℝ} (hp : ∀ K e : ℕ, p ≤ gaussLaw.real (Small κ K e)) (hbK : K ≤ b)
    (N : ℕ) : gaussLaw.real (⋂ k ∈ Finset.range N, (Small κ K (b + 2*K*k))ᶜ) ≤ (1-p)^N := by
  have hp1 : p ≤ 1 := (hp 0 0).trans measureReal_le_one
  have hm (k : ℕ) := (small_measurable κ K (b + 2*K*k)).compl
  have hc (N : ℕ) : OnCells (⋂ k ∈ Finset.range N, (Small κ K (b + 2*K*k))ᶜ)
      (Finset.Ico (b-K) (b-K+2*K*N)) := by
    intro ξ ξ' h h1
    simp only [mem_iInter] at h1 ⊢
    intro k hk
    refine ((small_onCells κ K (b+2*K*k)).compl.mono fun l hl => ?_) ξ ξ' h (h1 k hk)
    have h2 : 2*K*(k+1) ≤ 2*K*N := Nat.mul_le_mul_left _ (Finset.mem_range.1 hk)
    rw [mul_add] at h2
    rw [Finset.mem_Ico] at hl ⊢
    omega
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.set_biInter_insert, inter_comm,
      gauss_indep (hc N) (small_onCells κ K (b+2*K*N)).compl ?_
        (MeasurableSet.biInter (Set.to_countable _) fun k _ => hm k) (hm N), pow_succ,
      probReal_compl_eq_one_sub (small_measurable _ _ _)]
    · exact mul_le_mul ih (by linarith [hp K (b+2*K*N)])
        (sub_nonneg.2 measureReal_le_one) (pow_nonneg (sub_nonneg.2 hp1) _)
    · rw [Finset.disjoint_left]
      intro l; simp only [Finset.mem_Ico]; omega

/-- Lemma B1(c): among K separated sites one is M-forced, up to a small probability. -/
theorem no_forced (hθ : 0 < θ) : ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧
    (∀ M e : ℕ, p ≤ gaussLaw.real {ξ | Forced (latCost θ ξ) M e}) ∧
    ∀ K M b : ℕ, 1 ≤ K → K ≤ b →
    gaussLaw.real {ξ | ∀ k < K, ¬ Forced (latCost θ ξ) M (b + 2*K*k)} ≤
      (1-p)^K + 32/θ * (1/K) := by
  have hκ : 0 < √θ/4 := by have := Real.sqrt_pos.2 hθ; positivity
  obtain ⟨p, hp, hp1, h⟩ := small_prob hκ
  refine ⟨p, hp, hp1, fun M e => (h M e).trans (measureReal_mono fun ξ => forced_of_small hθ),
    fun K M b hK hbK => ?_⟩
  set κ := √θ/4 with hκe
  have hκ2 : 1/κ^2 = 16/θ := by rw [hκe, div_pow, Real.sq_sqrt hθ.le]; field_simp; norm_num
  let E (k : ℕ) : Set (ℕ → ℝ) :=
    {ξ | ∃ j ∈ Finset.Ioc K M, κ * (j:ℝ)^2 ≤ |∑ l ∈ Finset.Ico (b+2*K*k) (b+2*K*k+j), ξ l|} ∪
    {ξ | ∃ j ∈ Finset.Ioc K M, κ * (j:ℝ)^2 ≤ |∑ l ∈ Finset.Ico (b+2*K*k-j) (b+2*K*k), ξ l|}
  have hE (k : ℕ) : gaussLaw.real (E k) ≤ 32/θ * (1/(K:ℝ)^2) := by
    have h1 := long_sums hκ hK M (fun j => Finset.Ico (b+2*K*k) (b+2*K*k+j)) fun j => by simp
    have h2 := long_sums hκ hK M (fun j => Finset.Ico (b+2*K*k-j) (b+2*K*k)) fun j => by
      rw [Nat.card_Ico]; omega
    refine (measureReal_union_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
    rw [hκ2]; ring
  have hsub : {ξ | ∀ k < K, ¬ Forced (latCost θ ξ) M (b + 2*K*k)} ⊆
      (⋂ k ∈ Finset.range K, (Small κ K (b + 2*K*k))ᶜ) ∪ ⋃ k ∈ Finset.range K, E k := by
    intro ξ hξ
    by_contra hne
    simp only [mem_union, mem_iInter, mem_iUnion, mem_compl_iff, not_or, not_forall, not_not,
      not_exists, Finset.mem_range] at hne
    obtain ⟨⟨k, hk, hs⟩, hl⟩ := hne
    refine hξ k hk (forced_of_small hθ fun j hj hjM => ?_)
    rcases le_or_gt j K with h1 | h1
    · exact hs j hj h1
    have h2 := hl k hk
    simp only [E, mem_ofPred_eq, not_exists, not_and, not_or, mem_union, not_le] at h2
    have h3 : κ * (j:ℝ)^2 ≤ κ * (j * (j+1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]) hκ.le
    exact ⟨(h2.1 j (Finset.mem_Ioc.2 ⟨h1, hjM⟩)).trans_le h3,
      (h2.2 j (Finset.mem_Ioc.2 ⟨h1, hjM⟩)).trans_le h3⟩
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add (all_fail h hbK K) ((measureReal_biUnion_finset_le _ _).trans ?_)))
  refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => hE k).trans_eq ?_
  have : (K:ℝ) ≠ 0 := by positivity
  rw [Finset.card_range, nsmul_eq_mul]; field_simp

end OracleCount.GridGeneral
