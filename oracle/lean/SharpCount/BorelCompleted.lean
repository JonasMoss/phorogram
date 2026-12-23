module

public import SharpCount.BorelScale
public import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

/-! # Contents of the completed partition

On an interval where f is positive the bins of the completed partition have nearly the Borel
contents, uniformly over all fits of excess at most one. If few up-crossings lie outside finitely
many such intervals, this holds on [0,1]. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk
variable {n k : ℕ} {f : ℝ → ℝ} {X : Fin n → ℝ} {B C : Bins} {l r : ℝ}

/-- The loss depends only on the histogram. -/
theorem histLoss_congr (h : ∀ x ∈ Ico (0:ℝ) 1, histogram X C x = histogram X B x) :
    histLoss f X C = histLoss f X B := by
  unfold histLoss
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Ico fun z hz => by simp only [h z hz]

/-- Almost every sample is regular, without ties, and lies where f is positive. -/
theorem sample_regular (h : H1Density f) (n : ℕ) :
    ∀ᵐ X ∂sampleLaw f n, Reg (ext f) X ∧ ∀ i, 0 < ext f (X i) := by
  have h1 := h.dens.reg n
  have h2 := h.dens.positive n
  rw [h.law_ext] at h1 h2
  exact h1.and h2

theorem reg_injective {f : ℝ → ℝ} (h : Reg f X) : Function.Injective X := fun i j hij =>
  h.inj (show prim f (X i) = prim f (X j) by rw [hij])

/-- On a closed interval where f is positive it has positive bounds. -/
theorem exists_spot (h : H1Density f) (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1)
    (hf : ∀ x ∈ Icc l r, 0 < f x) : ∃ lo hi, Spot (ext f) lo hi l r := by
  have hc := h.dens.cont
  have h1 (x) (hx : x ∈ Icc l r) : ext f x = f x := ext_eq ⟨hl.trans hx.1, hx.2.trans hr⟩
  obtain ⟨x, hx, hlo⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hlr.le) hc.continuousOn
  obtain ⟨y, hy, hhi⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlr.le) hc.continuousOn
  exact ⟨ext f x, ext f y, hl, hlr, hr, by rw [h1 x hx]; exact hf x hx, hlo, hhi⟩

theorem inside_empty (hC : FreePartition C) (h : r ≤ l) : inside C l r = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun e he hle => by
    have := (hC.proper e he).2.1
    linarith [hle.1, hle.2]

/-- **Borel law on one interval.** Here [l,r] is any closed interval on which f is positive. -/
theorem borel_on_interval (h : H1Density f) (hl : 0 ≤ l) (hr : r ≤ 1)
    (hf : ∀ x ∈ Icc l r, 0 < f x) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    WHP f fun n X => ∀ B C, Excess f X B 1 → FreePartition C →
      (∀ x ∈ Ico (0:ℝ) 1, histogram X C x = histogram X B x) → occupied X C = ups X B univ →
      |(sizeCount X (inside C l r) k : ℝ) - borelMass k * occupied X (inside C l r)| ≤
        ε * (n:ℝ)^(2/3:ℝ) := by
  rcases le_or_gt r l with hlr | hlr
  · refine WHP.of_ae fun n => Eventually.of_forall fun X B C _ hC _ _ => ?_
    rw [inside_empty hC hlr]
    simp only [sizeCount, occupied, Finset.filter_empty, Finset.card_empty, Nat.cast_zero,
      mul_zero, sub_self, abs_zero]
    positivity
  obtain ⟨lo, hi, sp⟩ := exists_spot h hl hlr hr hf
  refine WHP.of_tight (Q := fun M n X => Budget f M n X) (fun δ hδ => budget_tight h hδ)
    (fun M hM => ?_) h
  have hlo := sp.pos
  -- bounds for the energy and for the number of occupied bins
  let E := (M+1)/lo
  let K := M + 24*(M+1)
  have hE : 0 ≤ E := by positivity
  have hK : 0 ≤ K := by positivity
  let η := min (ε/(2*(K+1))) 1
  have hη : 0 < η := lt_min (by positivity) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηK : η*K ≤ ε/2 := by
    have h1 : η*(K+1) ≤ ε/2 := by
      calc η*(K+1) ≤ ε/(2*(K+1))*(K+1) := by
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = ε/2 := by field_simp
    linarith
  refine (((good_sample h hk hη hη1).and (near_budget h hE)).and
    (WHP.of_ae (sample_regular h))).transfer ?_
  filter_upwards [eventually_gt_atTop 0, slow_atTop.eventually_ge_atTop 2,
    slow_real_atTop.eventually_ge_atTop (2*(73+5*E)/ε), cube_atTop.eventually_ge_atTop 1]
    with n hn hq hqc hT X ⟨⟨hgood, hnear⟩, hreg, hpos⟩ hM' B C hB hC hh hocc
  obtain ⟨hloss, hcount⟩ := hM'
  have hT0 : 0 < cube n := by linarith
  have hX (i) : X i ∈ Ioo (0:ℝ) 1 := hreg.mem i
  have h0 := noContact_of_card hC hX (reg_injective hreg) hh hocc
  have hL : (n:ℝ)*histLoss f X C ≤ (M+1)*cube n := by
    rw [histLoss_congr hh]
    have := hB.2
    rw [one_mul] at this
    change _ ≤ _ + cube n at this
    linarith
  have hd := inside_deviation (k := k) (q := slow n) (E := E*cube n) (U := slow n*cube n^2)
    h.dens hreg hpos hn hT0 (cube_pow n).symm sp hC h0 hk hη.le hη1 hq hgood (by
      rw [histLoss_ext, div_le_iff₀ hlo]
      refine hL.trans_eq ?_
      simp only [E]; field_simp) hnear
  have ho : (occupied X (inside C l r) : ℝ) ≤ K*cube n^2 := by
    have h1 : (occupied X (inside C l r) : ℝ) ≤ occupied X C := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have h2 := hcount C hC
    have h3 := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 24*cube n)
    simp only [K]; linarith
  rw [cube_sq]
  have hq' : (2:ℝ) ≤ slow n := by exact_mod_cast hq
  have hq64 := slow_pow_le n
  set q := (slow n : ℝ)
  set T := cube n
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hT2 : T ≤ T^2 := le_self_pow₀ hT (by norm_num)
  have e₁ : 18*q^8 ≤ 18*(T^2/q) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [le_div_iff₀ hq0, ← pow_succ]
    exact ((pow_le_pow_right₀ hq1 (by norm_num)).trans hq64).trans hT2
  have e₂ : 5*q^32*(E*T) ≤ 5*E*(T^2/q) := by
    have : q^32*T ≤ T^2/q := by
      rw [le_div_iff₀ hq0]
      calc q^32*T*q = q^33*T := by ring
        _ ≤ T*T := mul_le_mul_of_nonneg_right
            ((pow_le_pow_right₀ hq1 (by norm_num)).trans hq64) hT0.le
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 5*E)
    linarith
  have e₃ : 55*(q*T^2)/q^2 = 55*(T^2/q) := by field_simp
  have e₄ : (73+5*E)*(T^2/q) ≤ ε/2*T^2 := by
    rw [div_le_iff₀ hε] at hqc
    rw [← mul_div_assoc, div_le_iff₀ hq0]
    have := mul_le_mul_of_nonneg_right hqc (sq_nonneg T)
    linarith
  have e₅ := mul_le_mul_of_nonneg_left ho hη.le
  have e₆ := mul_le_mul_of_nonneg_right hηK (sq_nonneg T)
  rw [e₃] at hd
  linarith

/-! ### Bins outside the good intervals -/

/-- The bins that lie in no interval of s. -/
def outside (C : Bins) (s : Finset (ℝ × ℝ)) : Bins :=
  C.filter fun e => ∀ p ∈ s, ¬ (p.1 ≤ e.1 ∧ e.2 ≤ p.2)

/-- A sum over the bins splits into the intervals and the rest. -/
theorem sum_inside {s : Finset (ℝ × ℝ)} (hC : FreePartition C)
    (hs : (s : Set (ℝ × ℝ)).PairwiseDisjoint fun p => Icc p.1 p.2) (φ : ℝ × ℝ → ℕ) :
    ∑ e ∈ C, φ e = ∑ p ∈ s, ∑ e ∈ inside C p.1 p.2, φ e + ∑ e ∈ outside C s, φ e := by
  classical
  have hd : (s : Set (ℝ × ℝ)).PairwiseDisjoint fun p => inside C p.1 p.2 := by
    intro p hp p' hp' hne
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp he
    obtain ⟨-, h4, h5⟩ := Finset.mem_filter.mp he'
    have h6 := (hC.proper e h1).2.1.le
    exact Set.disjoint_left.mp (hs hp hp' hne) ⟨h2, h6.trans h3⟩ ⟨h4, h6.trans h5⟩
  rw [← Finset.sum_biUnion hd, ← Finset.sum_filter_add_sum_filter_not C
    fun e => ∃ p ∈ s, p.1 ≤ e.1 ∧ e.2 ≤ p.2]
  congr 1
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [inside, Finset.mem_filter, Finset.mem_biUnion]
    tauto
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e
    simp only [outside, Finset.mem_filter]
    push Not
    rfl

/-- **Few bins lie outside.** Such a bin has its up-crossing outside the intervals, or it contains
an end point of one of them. -/
theorem occupied_outside (hC : FreePartition C) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hi : Function.Injective X) (h0 : contacts X C = ∅) (s : Finset (ℝ × ℝ)) :
    occupied X (outside C s) ≤ ups X C (⋃ p ∈ s, Icc p.1 p.2)ᶜ + 2*s.card := by
  classical
  obtain ⟨b, h1, h2, h3⟩ := exists_index hC hX hi h0
  have he : occupied X (outside C s) = {e | e ∈ C ∧ 0 < sampleMass X e.1 e.2 ∧
      ∀ p ∈ s, ¬ (p.1 ≤ e.1 ∧ e.2 ≤ p.2)}.ncard := by
    rw [occupied, ← ncard_coe_finset]
    congr 1; ext e
    simp only [outside, Finset.coe_filter, Finset.mem_filter, mem_ofPred_eq]
    tauto
  rw [he, index_card h1 h2 h3 fun e => ∀ p ∈ s, ¬ (p.1 ≤ e.1 ∧ e.2 ≤ p.2)]
  -- up-crossings whose bin contains the point x
  let A (x : ℝ) : Set (Fin n) := {i | gap X C (X i) ∈ Ioc (-1:ℝ) 0 ∧ x ∈ Ico (b i).1 (b i).2}
  have hA (x : ℝ) : (A x).ncard ≤ 1 := by
    refine ncard_le_one_iff_subsingleton.mpr fun i hi j hj => ?_
    refine h2 hi.1 hj.1 ?_
    by_contra hne
    exact Set.disjoint_left.mp (hC.disjoint (h1 i).1 (h1 j).1 hne) hi.2 hj.2
  have hsub : {i | gap X C (X i) ∈ Ioc (-1:ℝ) 0 ∧ ∀ p ∈ s, ¬ (p.1 ≤ (b i).1 ∧ (b i).2 ≤ p.2)} ⊆
      {i | X i ∈ (⋃ p ∈ s, Icc p.1 p.2)ᶜ ∧ gap X C (X i) ∈ Ioc (-1:ℝ) 0} ∪
        ⋃ p ∈ s, (A p.1 ∪ A p.2) := by
    rintro i ⟨hg, hp⟩
    by_cases hK : X i ∈ ⋃ p ∈ s, Icc p.1 p.2
    · right
      simp only [mem_iUnion, exists_prop] at hK ⊢
      obtain ⟨p, hps, hxp⟩ := hK
      refine ⟨p, hps, ?_⟩
      have hb := (h1 i).2
      by_cases hl : p.1 ≤ (b i).1
      · have hr : p.2 < (b i).2 := lt_of_not_ge fun h => hp p hps ⟨hl, h⟩
        exact Or.inr ⟨hg, hb.1.trans hxp.2, hr⟩
      · exact Or.inl ⟨hg, (not_le.mp hl).le, hxp.1.trans_lt hb.2⟩
    · exact Or.inl ⟨hK, hg⟩
  refine (ncard_le_ncard hsub (toFinite _)).trans ((ncard_union_le _ _).trans ?_)
  refine Nat.add_le_add le_rfl ?_
  refine (Finset.set_ncard_biUnion_le s _).trans ?_
  rw [mul_comm, ← smul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun p _ =>
    (ncard_union_le _ _).trans (Nat.add_le_add (hA _) (hA _))

/-- **Lemma 9 from few up-crossings in the thin region.** The hypothesis says that for every ε
there are finitely many disjoint closed intervals where f is positive, with at most ε n^{2/3}
up-crossings outside for every fit of excess at most one. -/
theorem completed_borel_of_thin (h : H1Density f)
    (hthin : ∀ ε : ℝ, 0 < ε → ∃ s : Finset (ℝ × ℝ),
      (∀ p ∈ s, 0 ≤ p.1 ∧ p.2 ≤ 1 ∧ ∀ x ∈ Icc p.1 p.2, 0 < f x) ∧
      ((s : Set (ℝ × ℝ)).PairwiseDisjoint fun p => Icc p.1 p.2) ∧
      WHP f fun n X => ∀ B, Excess f X B 1 →
        (ups X B (⋃ p ∈ s, Icc p.1 p.2)ᶜ : ℝ) ≤ ε * (n:ℝ)^(2/3:ℝ))
    (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    WHP f fun n X => ∀ B C, Excess f X B 1 → FreePartition C →
      (∀ x ∈ Ico (0:ℝ) 1, histogram X C x = histogram X B x) → occupied X C = ups X B univ →
      |(sizeCount X C k : ℝ) - borelMass k * occupied X C| ≤ ε * (n:ℝ)^(2/3:ℝ) := by
  classical
  obtain ⟨s, hs, hd, hups⟩ := hthin (ε/4) (by linarith)
  let ε' := ε/(4*(s.card+1))
  have hε' : 0 < ε' := by positivity
  have hin := WHP.ball s fun p hp => borel_on_interval (k := k) h (hs p hp).1 (hs p hp).2.1
    (hs p hp).2.2 hk hε'
  refine ((hin.and hups).and (WHP.of_ae (sample_regular h))).transfer ?_
  filter_upwards [cube_atTop.eventually_ge_atTop 1,
    cube_atTop.eventually_ge_atTop (8*s.card/ε)] with n hT1 hT X ⟨⟨h1, h2⟩, hreg, _⟩
    B C hB hC hh hocc
  have hX (i) : X i ∈ Ioo (0:ℝ) 1 := hreg.mem i
  have h0 := noContact_of_card hC hX (reg_injective hreg) hh hocc
  have h3 : (occupied X (outside C s) : ℝ) ≤ ups X B (⋃ p ∈ s, Icc p.1 p.2)ᶜ + 2*s.card := by
    rw [← ups_eq_of_histogram hX hh]
    exact_mod_cast occupied_outside hC hX (reg_injective hreg) h0 s
  have h4 := h2 B hB
  have hsplit := sum_inside hC hd fun e => if (n:ℝ)*sampleMass X e.1 e.2 = k then 1 else 0
  have hsplit' := sum_inside hC hd fun e => if 0 < sampleMass X e.1 e.2 then 1 else 0
  simp only [← Finset.card_filter] at hsplit hsplit'
  change sizeCount X C k = ∑ p ∈ s, sizeCount X (inside C p.1 p.2) k +
    sizeCount X (outside C s) k at hsplit
  change occupied X C = ∑ p ∈ s, occupied X (inside C p.1 p.2) + occupied X (outside C s) at hsplit'
  have h5 : (sizeCount X (outside C s) k : ℝ) ≤ occupied X (outside C s) := by
    have : sizeCount X (outside C s) k ≤ occupied X (outside C s) := by
      refine Finset.card_le_card (Finset.monotone_filter_right _ fun e _ he => ?_)
      have hk0 : (0:ℝ) < k := by exact_mod_cast hk
      rw [← he] at hk0
      exact pos_of_mul_pos_right hk0 (Nat.cast_nonneg n)
    exact_mod_cast this
  have hp0 := borelMass_nonneg k
  have hp1 : borelMass k ≤ 1 :=
    (Finset.single_le_sum (f := borelMass) (fun j _ => borelMass_nonneg j)
      (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)).trans (borel_partial_le k)
  -- the bins inside the intervals
  have h6 : |∑ p ∈ s, ((sizeCount X (inside C p.1 p.2) k : ℝ) -
      borelMass k * occupied X (inside C p.1 p.2))| ≤ ε/4*(n:ℝ)^(2/3:ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p hp =>
      h1 p hp B C hB hC hh hocc).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simp only [ε']
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h7 : (2*s.card : ℝ) ≤ ε/4*(n:ℝ)^(2/3:ℝ) := by
    rw [cube_sq]
    have h8 : cube n ≤ cube n^2 := le_self_pow₀ hT1 (by norm_num)
    rw [div_le_iff₀ hε] at hT
    have := mul_le_mul_of_nonneg_right h8 hε.le
    linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h6
  rw [hsplit, hsplit']
  push_cast
  have ho0 : (0:ℝ) ≤ occupied X (outside C s) := by positivity
  have hz0 : (0:ℝ) ≤ sizeCount X (outside C s) k := by positivity
  have h9 := mul_le_mul_of_nonneg_right hp1 ho0
  have h10 := mul_nonneg hp0 ho0
  have h11 := abs_le.mp h6
  rw [abs_le]
  constructor <;> linarith [h11.1, h11.2]

end OracleCount.SharpCount
