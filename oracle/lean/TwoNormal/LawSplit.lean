module

public import TwoNormal.Interface
import Mathlib.Tactic

/-!
# Averages over the data in the flat intervals

`FlatPiece.split_mean` for a factor `F` that is not bounded (`split_real`), and for a product of
statistics of several intervals together with a statistic of the data outside (`split_prod`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TwoNormal.Law
open TameBins
open TameBins.FlatPiece (num smp Outside Restricts split_mean)
open OracleCount (inside iidLaw)

variable {n K : ℕ} {μ κ : Measure ℝ} {a b : ℝ}

/-- A statistic of the sample in an interval is measurable. -/
theorem meas_smp {β : Type*} [MeasurableSpace β] {G : ∀ m : ℕ, (Fin m → ℝ) → β}
    (hG : ∀ m, Measurable (G m)) : Measurable fun X : Fin n → ℝ => G _ (smp a b X) :=
  FlatPiece.meas_inside (F := fun A X => G _ (OracleCount.sub a (b - a) A X))
    measurableSet_Ico fun _ => (hG _).comp (OracleCount.sub_meas _ _ _)

theorem meas_num {β : Type*} [MeasurableSpace β] (c : ℕ → β) :
    Measurable fun X : Fin n → ℝ => c (num a b X) :=
  (measurable_of_countable c).comp (FlatPiece.measurable_num a b)

/-- A statistic of the sample in one interval does not change if the observations in another one
are moved. -/
theorem outside_smp {S : Set ℝ} (h : Disjoint (Ico a b) S) (G : ∀ m : ℕ, (Fin m → ℝ) → ℂ) :
    Outside S fun X : Fin n → ℝ => G _ (smp a b X) :=
  FlatPiece.outside_inside (F := fun A X => G _ (OracleCount.sub a (b - a) A X)) h
    fun A X Y hXY => by
      have : OracleCount.sub a (b - a) A X = OracleCount.sub a (b - a) A Y := funext fun j => by
        simp only [OracleCount.sub, hXY _ (A.orderEmbOfFin_mem rfl j)]
      simp only [this]

/-- **One may average over the places of the observations in the interval**, for real statistics.
The factor `F` need not be bounded. -/
theorem split_real [IsProbabilityMeasure μ] [IsProbabilityMeasure κ] (hab : a < b)
    (hR : Restricts n μ κ (Ico a b) a (b - a)) {F : (Fin n → ℝ) → ℝ} (hF : Measurable F)
    (hFo : Outside (Ico a b) fun X => (F X : ℂ)) (hFi : Integrable F (iidLaw μ n))
    {G : ∀ m : ℕ, (Fin m → ℝ) → ℝ} (hG : ∀ m, Measurable (G m)) {B : ℝ}
    (hGb : ∀ m, m ≤ n → ∀ y, |G m y| ≤ B) :
    ∫ X, F X * G _ (smp a b X) ∂iidLaw μ n =
      ∫ X, F X * (∫ y, G (num a b X) y ∂iidLaw κ (num a b X)) ∂iidLaw μ n := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hGb 0 (Nat.zero_le n) 0)
  let c (m : ℕ) : ℝ := ∫ y, G m y ∂iidLaw κ m
  have hc (m : ℕ) (hm : m ≤ n) : |c m| ≤ B := by
    have := norm_integral_le_of_norm_le_const (μ := iidLaw κ m) (f := G m) (C := B)
      (ae_of_all _ (hGb m hm))
    simpa using this
  let Fc (N : ℕ) (X : Fin n → ℝ) : ℝ := if |F X| ≤ N then F X else 0
  have mc (N) : Measurable (Fc N) :=
    Measurable.ite (measurableSet_le hF.abs measurable_const) hF measurable_const
  have b1 (N X) : |Fc N X| ≤ N := by
    simp only [Fc]; split_ifs with h
    · exact h
    · simp
  have b2 (N X) : |Fc N X| ≤ |F X| := by
    simp only [Fc]; split_ifs <;> simp
  have key (N : ℕ) : ∫ X, Fc N X * G _ (smp a b X) ∂iidLaw μ n =
      ∫ X, Fc N X * c (num a b X) ∂iidLaw μ n := by
    have h1 := split_mean (F := fun X => (Fc N X : ℂ)) (B := N) (B' := B)
      (G := fun m y => (G m y : ℂ)) measurableSet_Ico ⟨a, le_rfl, hab⟩ hR
      (Complex.measurable_ofReal.comp (mc N)) (fun X Y h h' => by
        have : F X = F Y := Complex.ofReal_injective (hFo X Y h h')
        simp only [Fc, this]) (fun X => by simpa using b1 N X)
      (fun m => Complex.measurable_ofReal.comp (hG m)) fun m hm y => by simpa using hGb m hm y
    simp only [integral_complex_ofReal, ← Complex.ofReal_mul] at h1
    exact_mod_cast h1
  have lim (H : (Fin n → ℝ) → ℝ) (hH : Measurable H) (hb : ∀ X, |H X| ≤ B) :
      Tendsto (fun N => ∫ X, Fc N X * H X ∂iidLaw μ n) atTop (𝓝 (∫ X, F X * H X ∂iidLaw μ n)) := by
    refine tendsto_integral_of_dominated_convergence (fun X => |F X| * B)
      (fun N => ((mc N).mul hH).aestronglyMeasurable) (hFi.abs.mul_const B)
      (fun N => ae_of_all _ fun X => ?_) (ae_of_all _ fun X => ?_)
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (b2 N X) (hb X) (abs_nonneg _) (abs_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨M, hM⟩ := exists_nat_ge |F X|
      filter_upwards [eventually_ge_atTop M] with N hN
      have : |F X| ≤ N := hM.trans (by exact_mod_cast hN)
      simp only [Fc, this, ite_true]
  have l1 := lim (fun X => G _ (smp a b X)) (meas_smp hG) fun X =>
    hGb _ (FlatPiece.num_le a b X) _
  have l2 := lim (fun X => c (num a b X)) (meas_num c) fun X => hc _ (FlatPiece.num_le a b X)
  simp only [key] at l1
  exact tendsto_nhds_unique l1 l2

/-- **Averages over several intervals.** The factor `F` depends on the data outside. -/
theorem split_prod {κ : Fin K → Measure ℝ} {a b : Fin K → ℝ} [IsProbabilityMeasure μ]
    [∀ k, IsProbabilityMeasure (κ k)] (hab : ∀ k, a k < b k)
    (hd : Pairwise fun i j => Disjoint (Ico (a i) (b i)) (Ico (a j) (b j)))
    (hR : ∀ k, Restricts n μ (κ k) (Ico (a k) (b k)) (a k) (b k - a k)) {F : (Fin n → ℝ) → ℂ}
    (hF : Measurable F) (hFo : ∀ k, Outside (Ico (a k) (b k)) F) (hFb : ∀ X, ‖F X‖ ≤ 1)
    {G : Fin K → ∀ m : ℕ, (Fin m → ℝ) → ℂ} (hG : ∀ k m, Measurable (G k m))
    (hGb : ∀ k m y, ‖G k m y‖ ≤ 1) :
    ∫ X, F X * ∏ k, G k _ (smp (a k) (b k) X) ∂iidLaw μ n =
      ∫ X, F X * ∏ k, (∫ y, G k (num (a k) (b k) X) y ∂iidLaw (κ k) (num (a k) (b k) X))
        ∂iidLaw μ n := by
  classical
  let c (k : Fin K) (m : ℕ) : ℂ := ∫ y, G k m y ∂iidLaw (κ k) m
  have hc (k m) : ‖c k m‖ ≤ 1 := by
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ (hGb k m))).trans ?_
    simp
  let term (s : Finset (Fin K)) (k : Fin K) (X : Fin n → ℝ) : ℂ :=
    if k ∈ s then c k (num (a k) (b k) X) else G k _ (smp (a k) (b k) X)
  have hterm (s k) : Measurable (term s k) := by
    by_cases h : k ∈ s <;> simp only [term, h, ite_true, ite_false]
    · exact meas_num (c k)
    · exact meas_smp (hG k)
  have hbd (s k X) : ‖term s k X‖ ≤ 1 := by
    by_cases h : k ∈ s <;> simp only [term, h, ite_true, ite_false]
    · exact hc _ _
    · exact hGb _ _ _
  have key (s : Finset (Fin K)) : ∫ X, F X * ∏ k, term s k X ∂iidLaw μ n =
      ∫ X, F X * ∏ k, term ∅ k X ∂iidLaw μ n := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert j s hj ih =>
      rw [← ih]
      let F' (X : Fin n → ℝ) : ℂ := F X * ∏ k ∈ Finset.univ.erase j, term s k X
      have e1 (X) : F X * ∏ k, term (insert j s) k X = F' X * c j (num (a j) (b j) X) := by
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), ← mul_assoc]
        congr 1
        · simp only [F']
          congr 1
          refine Finset.prod_congr rfl fun k hk => ?_
          have : k ≠ j := Finset.ne_of_mem_erase hk
          simp only [term, Finset.mem_insert, this, false_or]
        · simp only [term, Finset.mem_insert_self, ite_true]
      have e2 (X) : F X * ∏ k, term s k X = F' X * G j _ (smp (a j) (b j) X) := by
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), ← mul_assoc]
        congr 1
        simp only [term, hj, ite_false]
      simp only [e1, e2]
      refine (split_mean (G := G j) (B := 1) (B' := 1) measurableSet_Ico ⟨a j, le_rfl, hab j⟩ (hR j)
        (hF.mul (Finset.measurable_prod _ fun k _ => hterm s k))
        ((hFo j).mul (Outside.prod fun k hk => ?_)) (fun X => ?_) (hG j)
        fun k _ y => hGb j k y).symm
      · have h := hd (Finset.ne_of_mem_erase hk)
        by_cases h' : k ∈ s
        · simpa only [term, h', ite_true] using FlatPiece.outside_num h (c k)
        · simpa only [term, h', ite_false] using outside_smp h (G k)
      · change ‖F X * ∏ k ∈ Finset.univ.erase j, term s k X‖ ≤ 1
        rw [norm_mul, norm_prod]
        exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hFb X)).trans
          (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => hbd s k X)
  have h1 := key Finset.univ
  simpa [term] using h1.symm

end TwoNormal.Law
