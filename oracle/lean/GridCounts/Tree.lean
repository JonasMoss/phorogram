module

public import GridCounts.Transfer

/-! Rare events at the leaves of a binary tree. A set of leaves together
with all its ancestors pays for its rare leaves, up to one random variable of
logarithmic mean that does not depend on the set. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount

/-- Exponential moments give an envelope for all exponents at once. -/
theorem log_envelope : ∃ D : ℝ, 1 ≤ D ∧ ∀ n : ℕ, 0 < n → ∀ (f : Batch → ℝ≥0∞) (M : ℝ),
    Measurable f → 1 ≤ M → ∫⁻ w, f w ∂poissonSample uniformTime n ≤ ENNReal.ofReal M →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw linearLaw n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw linearLaw n ≤ 1 + log (D*√n*M) ∧
      ∀ᵐ X ∂iidLaw linearLaw n, ∀ t : ℝ, ENNReal.ofReal (exp t) ≤ f (sampleTimes n X) → t ≤ Z X := by
  obtain ⟨D,hD,hiid⟩ := iid_lintegral_le
  refine ⟨D,hD,fun n hn f M hf hM hI => ?_⟩
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  let a : ℝ := D*√n*M
  have ha : 0 < a := by unfold a; positivity
  have hJ : ∫⁻ X, f (sampleTimes n X) ∂iidLaw linearLaw n ≤ ENNReal.ofReal a := by
    refine (hiid n hn f hf).trans ?_
    unfold a
    rw [ENNReal.ofReal_mul (p := D*√n) (by positivity)]
    exact mul_le_mul_right hI _
  have hfin : ∫⁻ X, f (sampleTimes n X) ∂iidLaw linearLaw n ≠ ⊤ := (hJ.trans_lt ENNReal.ofReal_lt_top).ne
  have hmX : Measurable fun X => f (sampleTimes n X) := hf.comp (measurable_sampleTimes n)
  have hae := ae_lt_top hmX hfin
  let W (X : Fin n → ℝ) : ℝ := (f (sampleTimes n X)).toReal
  have hW : Integrable W (iidLaw linearLaw n) := integrable_toReal_of_lintegral_ne_top hmX.aemeasurable hfin
  have hWI : ∫ X, W X ∂iidLaw linearLaw n ≤ a := by
    unfold W
    rw [integral_toReal hmX.aemeasurable hae]
    exact ENNReal.toReal_le_of_le_ofReal ha.le hJ
  have hloga : 0 ≤ log a := by
    apply log_nonneg
    unfold a
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hD (one_le_sqrt.mpr hn')) hM
  refine ⟨fun X => W X/a+log a,(hW.div_const a).add (integrable_const _),fun X => by
    have : 0 ≤ W X := ENNReal.toReal_nonneg
    positivity,?_,?_⟩
  · rw [integral_add (hW.div_const a) (integrable_const _),integral_div]
    have h1 : (∫ X, W X ∂iidLaw linearLaw n)/a ≤ 1 := (div_le_one ha).mpr hWI
    have h9 : ∫ _, log a ∂iidLaw linearLaw n = log a := by simp
    rw [h9]
    linarith
  · filter_upwards [hae] with X hlt t ht
    have h1 : exp t ≤ W X := (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp ht
    have hWp := (exp_pos t).trans_le h1
    have h2 := (le_log_iff_exp_le hWp).mpr h1
    have h3 := log_le_sub_one_of_pos (div_pos hWp ha)
    rw [log_div hWp.ne' ha.ne'] at h3
    linarith

/-- The partition function of the tree above a leaf set. -/
def treeSum (q : ℝ≥0∞) (F : ℕ → Batch → ℝ≥0∞) : ℕ → ℕ → Batch → ℝ≥0∞
  | 0, k, w => q * F k w
  | h+1, k, w => q * (treeSum q F h (2*k) w + treeSum q F h (2*k+1) w +
      treeSum q F h (2*k) w * treeSum q F h (2*k+1) w)

/-- All ancestors of a set of leaves, the leaves included. -/
def nodes (h : ℕ) (A : Finset ℕ) : ℕ := ∑ j ∈ Finset.range (h+1), (A.image fun l => l/2^j).card

theorem nodes_split {h : ℕ} (k : ℕ) {A : Finset ℕ} (hA : A.Nonempty) :
    1 + nodes h (A.filter fun l => l/2^h = 2*k) + nodes h (A.filter fun l => l/2^h = 2*k+1) ≤
      nodes (h+1) A := by
  have h1 : 1 ≤ (A.image fun l => l/2^(h+1)).card := Finset.card_pos.mpr (hA.image _)
  have h2 (j : ℕ) (hj : j ∈ Finset.range (h+1)) :
      ((A.filter fun l => l/2^h = 2*k).image fun l => l/2^j).card +
      ((A.filter fun l => l/2^h = 2*k+1).image fun l => l/2^j).card ≤ (A.image fun l => l/2^j).card := by
    have hj' : j ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e (l : ℕ) : l/2^h = l/2^j/2^(h-j) := by
      rw [Nat.div_div_eq_div_mul,← pow_add,Nat.add_sub_cancel' hj']
    rw [← Finset.card_union_of_disjoint]
    · refine Finset.card_le_card (Finset.union_subset ?_ ?_) <;>
        exact Finset.image_subset_image (Finset.filter_subset _ _)
    · refine Finset.disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨l',hl',he⟩ := Finset.mem_image.mp hx'
      have h3 := (Finset.mem_filter.mp hl).2
      have h4 := (Finset.mem_filter.mp hl').2
      rw [e] at h3 h4
      rw [he] at h4
      omega
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_add_distrib] at h3
  have h4 : nodes (h+1) A = nodes h A + (A.image fun l => l/2^(h+1)).card := Finset.sum_range_succ _ _
  have h5 : nodes h A = ∑ j ∈ Finset.range (h+1), (A.image fun l => l/2^j).card := rfl
  unfold nodes at *
  omega

theorem tree_path {q : ℝ≥0∞} (hq : q ≤ 1) (F : ℕ → Batch → ℝ≥0∞) (w : Batch) (h k : ℕ) (A : Finset ℕ)
    (hA : A.Nonempty) (hk : ∀ l ∈ A, l/2^h = k) :
    q^(nodes h A) * ∏ l ∈ A, F l w ≤ treeSum q F h k w := by
  induction h generalizing k A with
  | zero =>
    have hA' : A = {k} := by
      refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hA,fun l hl => ?_⟩
      have := hk l hl
      simpa using this
    subst hA'
    simp [nodes,treeSum]
  | succ h ih =>
    let L := A.filter fun l => l/2^h = 2*k
    let R := A.filter fun l => l/2^h = 2*k+1
    have hLR : A = L ∪ R := by
      ext l
      simp only [L,R,Finset.mem_union,Finset.mem_filter,← and_or_left]
      refine ⟨fun hl => ⟨hl,?_⟩,fun hl => hl.1⟩
      have := hk l hl
      rw [pow_succ,← Nat.div_div_eq_div_mul] at this
      omega
    have hd : Disjoint L R := Finset.disjoint_filter.mpr fun l _ h1 h2 => by omega
    have hn := nodes_split (h := h) k hA
    have hp : ∏ l ∈ A, F l w = (∏ l ∈ L, F l w) * ∏ l ∈ R, F l w := by
      conv_lhs => rw [hLR]
      exact Finset.prod_union hd
    have hl (hL : L.Nonempty) := ih (2*k) L hL fun l hl => (Finset.mem_filter.mp hl).2
    have hr (hR : R.Nonempty) := ih (2*k+1) R hR fun l hl => (Finset.mem_filter.mp hl).2
    have h1 : q^(nodes (h+1) A) ≤ q * (q^(nodes h L) * q^(nodes h R)) := by
      refine (pow_le_pow_right_of_le_one hq hn).trans (le_of_eq ?_)
      rw [pow_add,pow_add,pow_one,mul_assoc]
    refine (mul_le_mul_left h1 _).trans ?_
    rw [hp]
    change _ ≤ q * _
    rw [show q * (q^(nodes h L) * q^(nodes h R)) * ((∏ l ∈ L, F l w) * ∏ l ∈ R, F l w) =
      q * ((q^(nodes h L) * ∏ l ∈ L, F l w) * (q^(nodes h R) * ∏ l ∈ R, F l w)) by ring]
    refine mul_le_mul_right ?_ q
    rcases L.eq_empty_or_nonempty with hL|hL
    · rcases R.eq_empty_or_nonempty with hR|hR
      · rw [hL,hR] at hLR
        exact (hA.ne_empty hLR).elim
      · have e : q^(nodes h L) * ∏ l ∈ L, F l w = 1 := by rw [hL]; simp [nodes]
        rw [e,one_mul]
        exact (hr hR).trans (le_trans (le_add_left le_rfl) (le_add_right le_rfl))
    · rcases R.eq_empty_or_nonempty with hR|hR
      · have e : q^(nodes h R) * ∏ l ∈ R, F l w = 1 := by rw [hR]; simp [nodes]
        rw [e,mul_one]
        exact (hl hL).trans (le_trans (le_add_right le_rfl) (le_add_right le_rfl))
      · exact (mul_le_mul' (hl hL) (hr hR)).trans (le_add_left le_rfl)

/-- The dyadic cell above leaves of depth N at height h. -/
def treeCell (N h k : ℕ) : Set ℝ :=
  Ioc ((k:ℝ)*2^h*(1/2)^N) (((k:ℝ)+1)*2^h*(1/2)^N)

theorem treeCell_left (N h k : ℕ) : treeCell N h (2*k) ⊆ treeCell N (h+1) k := by
  have h0 : (0:ℝ) ≤ 2^h*(1/2)^N := by positivity
  apply Ioc_subset_Ioc <;> push_cast <;> rw [pow_succ] <;> nlinarith

theorem treeCell_right (N h k : ℕ) : treeCell N h (2*k+1) ⊆ treeCell N (h+1) k := by
  have h0 : (0:ℝ) ≤ 2^h*(1/2)^N := by positivity
  apply Ioc_subset_Ioc <;> push_cast <;> rw [pow_succ] <;> nlinarith

theorem treeCell_disjoint (N h k : ℕ) : Disjoint (treeCell N h (2*k)) (treeCell N h (2*k+1)) := by
  refine disjoint_left.mpr fun x hx hx' => ?_
  have h1 := hx.2
  have h2 := hx'.1
  push_cast at h1 h2
  linarith

theorem treeSum_measurable {q : ℝ≥0∞} {F : ℕ → Batch → ℝ≥0∞} {N : ℕ}
    (hF : ∀ k, Measurable[regionField (treeCell N 0 k)] (F k)) (h k : ℕ) :
    Measurable[regionField (treeCell N h k)] (treeSum q F h k) := by
  induction h generalizing k with
  | zero => exact measurable_const.mul (hF k)
  | succ h ih =>
    have h1 := (ih (2*k)).mono (region_mono measurableSet_Ioc measurableSet_Ioc (treeCell_left N h k)) le_rfl
    have h2 := (ih (2*k+1)).mono (region_mono measurableSet_Ioc measurableSet_Ioc (treeCell_right N h k)) le_rfl
    exact measurable_const.mul ((h1.add h2).add (h1.mul h2))

theorem treeSum_mean {q : ℝ≥0∞} {F : ℕ → Batch → ℝ≥0∞} {N n : ℕ}
    (hF : ∀ k, Measurable[regionField (treeCell N 0 k)] (F k)) (hq : q*3 ≤ 1)
    (hE : ∀ k, ∫⁻ w, F k w ∂poissonSample uniformTime n ≤ 3) (h k : ℕ) :
    ∫⁻ w, treeSum q F h k w ∂poissonSample uniformTime n ≤ 1 := by
  have hm (h k) : Measurable (treeSum q F h k) :=
    (treeSum_measurable hF h k).mono (region_le measurableSet_Ioc) le_rfl
  induction h generalizing k with
  | zero =>
    change ∫⁻ w, q * F k w ∂poissonSample uniformTime n ≤ 1
    rw [lintegral_const_mul _ ((hF k).mono (region_le measurableSet_Ioc) le_rfl)]
    exact (mul_le_mul_right (hE k) q).trans hq
  | succ h ih =>
    change ∫⁻ w, q * (treeSum q F h (2*k) w + treeSum q F h (2*k+1) w +
      treeSum q F h (2*k) w * treeSum q F h (2*k+1) w) ∂poissonSample uniformTime n ≤ 1
    have h1 := hm h (2*k)
    have h2 := hm h (2*k+1)
    rw [lintegral_const_mul (f := fun w => treeSum q F h (2*k) w + treeSum q F h (2*k+1) w +
        treeSum q F h (2*k) w * treeSum q F h (2*k+1) w) _ ((h1.add h2).add (h1.mul h2)),
      lintegral_add_left (f := fun w => treeSum q F h (2*k) w + treeSum q F h (2*k+1) w) (h1.add h2),
      lintegral_add_left h1,
      region_lintegral_mul n measurableSet_Ioc measurableSet_Ioc (treeCell_disjoint N h k)
        (treeSum_measurable hF h _) (treeSum_measurable hF h _)]
    refine (mul_le_mul_right ?_ q).trans hq
    calc _ ≤ (1:ℝ≥0∞)+1+1*1 := add_le_add (add_le_add (ih _) (ih _)) (mul_le_mul' (ih _) (ih _))
      _ = 3 := by norm_num

/-- For all leaf sets at once: few rare leaves relative to the number of ancestors. -/
theorem rare_leaves : ∃ D : ℝ, 0 < D ∧ ∀ n N : ℕ, 0 < n → ∀ E : ℕ → Set Batch,
    (∀ k, MeasurableSet[regionField (treeCell N 0 k)] (E k)) →
    (∀ k, (poissonSample uniformTime n).real (E k)ᶜ ≤ 2*exp (-21)) →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw linearLaw n) ∧ (∀ X, 0 ≤ Z X) ∧
      ∫ X, Z X ∂iidLaw linearLaw n ≤ D*(1+log n) ∧
      ∀ᵐ X ∂iidLaw linearLaw n, ∀ A : Finset ℕ, (∀ l ∈ A, l < 2^N) →
        ((A.filter fun l => sampleTimes n X ∉ E l).card:ℝ) ≤ Z X + (nodes N A:ℝ)/10 := by
  obtain ⟨D,hD,henv⟩ := log_envelope
  refine ⟨2+log D,by have := log_nonneg hD; linarith,fun n N hn E hE hp => ?_⟩
  let q : ℝ≥0∞ := ENNReal.ofReal (exp (-2))
  let F (k : ℕ) (w : Batch) : ℝ≥0∞ := if w ∈ E k then 1 else ENNReal.ofReal (exp 20)
  have hq : q*3 ≤ 1 := by
    have h1 : exp (-2)*3 ≤ 1 := by
      rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
      linarith [add_one_le_exp (2:ℝ)]
    rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by simp,← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h1
  have hF (k) : Measurable[regionField (treeCell N 0 k)] (F k) :=
    Measurable.ite (hE k) measurable_const measurable_const
  have hEm (k) : MeasurableSet (E k) := region_le measurableSet_Ioc _ (hE k)
  have hFE (k) : ∫⁻ w, F k w ∂poissonSample uniformTime n ≤ 3 := by
    have hle (w) : F k w ≤ 1 + (E k)ᶜ.indicator (fun _ => ENNReal.ofReal (exp 20)) w := by
      by_cases h : w ∈ E k
      · simp [F,h]
      · simp [F,h]
    refine (lintegral_mono hle).trans ?_
    rw [lintegral_add_left measurable_const,lintegral_indicator_const (hEm k).compl,lintegral_one,
      measure_univ,← ofReal_measureReal,← ENNReal.ofReal_mul (exp_pos _).le]
    have h1 : exp 20*(poissonSample uniformTime n).real (E k)ᶜ ≤ 2 := by
      calc _ ≤ exp 20*(2*exp (-21)) := mul_le_mul_of_nonneg_left (hp k) (exp_pos _).le
        _ = 2*exp (-1) := by rw [mul_left_comm,← exp_add]; norm_num
        _ ≤ 2 := by linarith [exp_le_one_iff.mpr (show (-1:ℝ) ≤ 0 by norm_num)]
    calc _ ≤ (1:ℝ≥0∞) + ENNReal.ofReal 2 := add_le_add le_rfl (ENNReal.ofReal_le_ofReal h1)
      _ = 3 := by norm_num
  have hm : Measurable (treeSum q F N 0) :=
    (treeSum_measurable hF N 0).mono (region_le measurableSet_Ioc) le_rfl
  obtain ⟨Z,hZ,hZ0,hZI,hae⟩ := henv n hn (treeSum q F N 0) 1 hm le_rfl
    (by rw [ENNReal.ofReal_one]; exact treeSum_mean hF hq hFE N 0)
  refine ⟨Z,hZ,hZ0,hZI.trans ?_,?_⟩
  · have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h1 := log_nonneg hn'
    have h2 := log_nonneg hD
    rw [mul_one,log_mul (by positivity) (by positivity),log_sqrt (by positivity)]
    nlinarith [mul_nonneg h1 h2]
  · filter_upwards [hae] with X hX A hA
    rcases A.eq_empty_or_nonempty with rfl|hne
    · simp [nodes,hZ0 X]
    have h1 := tree_path (q := q) (le_trans (le_mul_of_one_le_right zero_le (by norm_num)) hq) F
      (sampleTimes n X) N 0 A hne fun l hl => Nat.div_eq_of_lt (hA l hl)
    set b := (A.filter fun l => sampleTimes n X ∉ E l).card
    have h2 : ∏ l ∈ A, F l (sampleTimes n X) = ENNReal.ofReal (exp 20)^b := by
      rw [← Finset.prod_filter_mul_prod_filter_not A (fun l => sampleTimes n X ∉ E l)]
      rw [Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal (exp 20)),
        Finset.prod_eq_one (s := A.filter fun l => ¬ sampleTimes n X ∉ E l),mul_one,Finset.prod_const]
      · intro l hl
        have := (Finset.mem_filter.mp hl).2
        exact ite_eq_left (not_not.mp this)
      · intro l hl
        exact ite_eq_right (Finset.mem_filter.mp hl).2
    rw [h2,← ENNReal.ofReal_pow (exp_pos _).le,← ENNReal.ofReal_pow (exp_pos _).le,
      ← ENNReal.ofReal_mul (by positivity),← exp_natCast_mul,← exp_natCast_mul,← exp_add] at h1
    have h3 := hX _ h1
    have h4 := hZ0 X
    linarith

end OracleCount
