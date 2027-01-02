module
public import GridCounts.StableVisitSkeletonList
public import GridCounts.StableVisitSkeletonBudget
public import GridCounts.StableVisitSkeletonSigned
public import GridCounts.StableVisitApartError
import Mathlib.Tactic

/-! # A small exterior list covering selected anchor paths

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Fix the permitted growth of the list. Choose the fraction of retained
knots before bounding the number of skipped bins, and shrink the price
interval only afterwards. The list itself uses no prices or optima.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {u t K ε q R : ℝ}

theorem stable_visit_skeletons (hK : 0 < K) (hq : 0 < q) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      let t := (1/u)^((1:ℝ)/5)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ K*t → ∀ S : Set (Fin k),
          ((visitAnchorList u t K S m (lineSteps k 0 u p)).card:ℝ) ≤ exp (21*K*t) := by
  have hn := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
    (stable_large_scale.const_mul_atTop hK)).const_mul (K/K^4)
  rw [mul_zero] at hn
  filter_upwards [self_mem_nhdsWithin,hn.eventually (ge_mem_nhds hq)] with u hu hq' k t
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  let I := Finset.Icc 1 ⌊K*t⌋₊
  let F := fun m => {p | exp (21*K*t) ≤ ((visitSkeletons t u K k m (linePath p)).card:ℝ)}
  refine ⟨⋃ i ∈ I, F i,?_,?_⟩
  · refine (measureReal_biUnion_finset_le I F).trans ?_
    have h (i : ℕ) (hi : i ∈ I) : lineLaw.real (F i) ≤ t^3 * exp (-(K*t)) := by
      obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hi
      exact visit_skeleton_tail ht hu (jump_units hu rfl).1 hK hl
        ((Nat.le_floor_iff (by positivity)).mp hr) k
    refine (sum_le_sum h).trans ?_
    rw [sum_const,nsmul_eq_mul,show I.card = ⌊K*t⌋₊ by simp [I,Nat.card_Icc]]
    refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans ?_
    calc
      _ = K/K^4*((K*t)^4*exp (-(K*t))) := by field_simp
      _ ≤ q := hq'
  intro p hp m hm hm' S
  have hi : m ∈ I := Finset.mem_Icc.mpr ⟨hm,(Nat.le_floor_iff (by positivity)).mpr hm'⟩
  refine (Nat.cast_le.mpr (card_le_card (visitAnchorList_sample hu t K S m p))).trans ?_
  exact le_of_not_ge fun h => hp (Set.mem_biUnion hi h)

theorem stable_visit_anchor_lists (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∀ P : ℕ, 0 < P → ∃ a > (0:ℝ),
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ δ*t → ∀ S : Set (Fin k),
            let L := visitAnchorList u t (ε/21) S m (lineSteps k 0 u p)
            (L.card:ℝ) ≤ exp (ε*t) ∧
            ∀ ⦃β : ℝ⦄, |β| ≤ a → ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, BridgeOpt k u β p x j →
              ∀ σ : ℕ → ℕ, σ 0 = 0 → σ m = j →
              (∀ i < m, σ i < σ (i+1) ∧ σ (i+1) ≤ σ i + P) →
              visitOutside u S (x ∘ σ) m →
              ∃ f ∈ L, ∀ i ≤ m, x (σ i) = decodeWidth u f i := by
  let K := ε/21
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨d,hd,hb⟩ := stable_visit_skeleton_budget hR (half_pos hq) hK
  refine ⟨min d K,lt_min hd hK,?_⟩
  intro P hP
  have hP' : 0 < 2*(P:ℝ) := by positivity
  obtain ⟨a,ha,ha'⟩ := (hb.and (Ioo_mem_nhdsGT
    (show 0 < (1:ℝ)^3/(2*P) by positivity))).exists
  refine ⟨a,ha'.1,?_⟩
  filter_upwards [ha,stable_visit_skeletons hK (half_pos hq),self_mem_nhdsWithin]
    with u ha hs hu k hk hl hr t
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨E,hE,he⟩ := ha k hk hl hr
  obtain ⟨F,hF,hf⟩ := hs k
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp m hm hm' S L
  have hbound := hf p (fun h => hp (.inr h)) m hm
    (hm'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le)) S
  refine ⟨hbound.trans_eq (by unfold K; congr 1; ring),?_⟩
  intro β hβ x j hopt σ h₀ h₁ hstep ho
  have ox := bestPath_bridgeField.mp hopt.2.2
  have hx := ox.route hopt.1 hopt.2.1
  have hle (i) (hi : i ≤ m) : σ i ≤ j := by
    rw [← h₁]
    induction hi using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih => exact (hstep i hi).1.le.trans ih
  have hy : Route (latticeSites 0 u) 0 (u*k) (x ∘ σ) m :=
    ⟨by simp [h₀,hx.left],by simp [h₁,hx.right],fun i hi => hx.mem _ (hle i hi),
      fun i hi => ox.mono (hstep _ hi).1 (hle _ hi)⟩
  have hbudget := he p (fun h => hp (.inl h)) hβ hx ox hy
    (fun i hi => ⟨_,hle i hi,rfl⟩) (hm'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le))
  have hv := visit_tube_price hu ht rfl hP' (hβ.trans ha'.2.le)
  have htest : visitSkeletonTest t K m (x ∘ σ) (linePath p) := by
    refine ⟨hbudget,?_⟩
    intro i hi
    have h₂ := hstep i (by omega)
    have h₃ := hstep (i+1) (by omega)
    have h₄ : |linePrice u β| * (↑(σ (i+2)-σ i):ℝ) ≤ 1/t^6 := by
      rw [mul_comm]
      have hspan : σ (i+2) ≤ σ (i+1)+P := h₃.2
      have hdiff : (↑(σ (i+2)-σ i):ℝ) ≤ 2*P := by
        exact_mod_cast (show σ (i+2)-σ i ≤ 2*P by omega)
      exact (mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)).trans (hv.trans_eq (by ring))
    simpa only [visitTurnCap,markBound,notMem_empty,ite_false,markWidth,Function.comp_apply]
      using ox.visit_skeleton_signed h₂.1 h₃.1 (hle _ (by omega)) ht h₄
  exact htest.listed hu hy ho

end OracleCount.GridCone
