module
public import WidthPower.Fits
public import Penalised.EdgeNoise
import Mathlib.Tactic

/-! Empirical fluctuations on all subintervals of the cells of a fine partition, for the
cells that meet a set where the density is small. -/
noncomputable section
@[expose] public section
namespace OracleCount.WidthPower
open Real Set Filter Topology MeasureTheory Penalised

variable {f : ℝ → ℝ} {w H : ℝ} {n : ℕ}

/-- Window i has length 3w, cut off at one. -/
def lo (w : ℝ) (i : ℕ) := min (i*w) 1
def hi (w : ℝ) (i : ℕ) := min (i*w+3*w) 1

theorem lo_hi (hw : 0 < w) (i : ℕ) : 0 ≤ lo w i ∧ lo w i ≤ hi w i ∧ hi w i ≤ 1 ∧
    hi w i - lo w i ≤ 3*w := by
  unfold lo hi
  refine ⟨le_min (by positivity) zero_le_one,min_le_min (by linarith) le_rfl,min_le_right _ _,?_⟩
  rcases le_total (i*w) 1 with h|h
  · rw [min_eq_left h]; linarith [min_le_left (i*w+3*w) 1]
  · rw [min_eq_right h]; linarith [min_le_right (i*w+3*w) 1]

/-- The window that contains a cell. -/
def slot (w : ℝ) (e : ℝ × ℝ) : ℕ := ⌊e.1/w⌋₊

theorem slot_window (hw : 0 < w) {C : Bins} (hC : Valid w C) (hs : ∀ e ∈ C, e.2-e.1 ≤ 2*w)
    {e : ℝ × ℝ} (he : e ∈ C) : lo w (slot w e) ≤ e.1 ∧ e.2 ≤ hi w (slot w e) := by
  obtain ⟨h0,h1,h2⟩ := hC.1.proper e he
  have h3 : (slot w e : ℝ)*w ≤ e.1 := (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg h0 hw.le))
  have h4 : e.1 < ((slot w e : ℝ)+1)*w := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)
  exact ⟨(min_le_left _ _).trans h3,le_min (by linarith [hs e he]) h2⟩

theorem slot_injOn (hw : 0 < w) {C : Bins} (hC : Valid w C) : Set.InjOn (slot w) C := by
  intro e he d hd h
  have key (e) (he : e ∈ C) : (slot w e : ℝ)*w ≤ e.1 ∧ e.1 < ((slot w e : ℝ)+1)*w :=
    ⟨(le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg (hC.1.proper e he).1 hw.le)),
      (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)⟩
  obtain ⟨h1,h2⟩ := key e he
  obtain ⟨h3,h4⟩ := key d hd
  rw [h] at h1 h2
  rcases hC.1.sep e he d hd with h'|h'|h'
  · exact h'
  · linarith [hC.2 e he]
  · linarith [hC.2 d hd]

/-- Y bounds the squared mass errors of one subinterval in each cell of any subfamily D
whose windows lie in T. -/
def NoiseBound (f : ℝ → ℝ) (w : ℝ) (T : Set ℕ) (X : Fin n → ℝ) (y : ℝ) : Prop :=
  ∀ C : Bins, Valid w C → (∀ e ∈ C, e.2-e.1 ≤ 2*w) → ∀ D ⊆ C, (∀ e ∈ D, slot w e ∈ T) →
    ∀ s t : ℝ × ℝ → ℝ, (∀ e ∈ D, e.1 ≤ s e ∧ s e ≤ t e ∧ t e ≤ e.2) →
      ∑ e ∈ D, massErr (ext f) X (s e) (t e)^2/w ≤ y

/-- The windows of a set T that start in [0,1] have total length at most k/3. -/
def Few (w : ℝ) (T : Set ℕ) (k : ℝ) : Prop :=
  ∀ N : Finset ℕ, (∀ i ∈ N, i ∈ T ∧ i*w ≤ 1) → N.card*w ≤ k

theorem few_before (hw : 0 < w) {z : ℝ} (hz : 0 ≤ z) {T : Set ℕ} (h : ∀ i ∈ T, i*w ≤ z) :
    Few w T (z+w) := by
  intro N hN
  have h1 : N ⊆ Finset.range (⌊z/w⌋₊+1) := fun i hi => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hw).mpr (h i (hN i hi).1))))
  have h2 : (N.card:ℝ) ≤ ⌊z/w⌋₊+1 := by exact_mod_cast (Finset.card_le_card h1).trans_eq (by simp)
  have h3 := (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg hz hw.le))
  nlinarith

theorem few_after (hw : 0 < w) {z : ℝ} (hz : z ≤ 1) {T : Set ℕ} (h : ∀ i ∈ T, z ≤ i*w) :
    Few w T (1-z+w) := by
  intro N hN
  rcases N.eq_empty_or_nonempty with rfl|hne
  · simp; linarith
  have hsub : N ⊆ Finset.Icc (N.min' hne) (N.max' hne) := fun i hi =>
    Finset.mem_Icc.mpr ⟨N.min'_le i hi,N.le_max' i hi⟩
  have h1 := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h1
  have h2 : N.min' hne ≤ N.max' hne := N.min'_le _ (N.max'_mem hne)
  have h3 : (N.card:ℝ) + N.min' hne ≤ N.max' hne + 1 := by exact_mod_cast (by omega)
  have h4 := h _ (hN _ (N.min'_mem hne)).1
  have h5 := (hN _ (N.max'_mem hne)).2
  nlinarith

theorem few_all (hw : 0 < w) (T : Set ℕ) : Few w T (1+w) := fun N hN =>
  few_before (T := {i | i*w ≤ 1}) hw zero_le_one (fun _ h => h) N fun i hi => ⟨(hN i hi).2,(hN i hi).2⟩

theorem noise_env : ∃ K : ℝ, 0 < K ∧ ∀ {f : ℝ → ℝ} {w H k : ℝ} {n : ℕ},
    H1Density f → 0 < w → 0 < n → 0 ≤ H → 0 ≤ k → ∀ T : Set ℕ,
    (∀ i ∈ T, ∀ x ∈ Icc (lo w i) (hi w i), ext f x ≤ H) → Few w T k →
    ∃ Y : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ Y X) ∧ Integrable Y (iidLaw (densLaw f) n) ∧
      (∫ X, Y X ∂iidLaw (densLaw f) n) ≤ K*(H*k)/(n*w) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, NoiseBound f w T X (Y X) := by
  classical
  obtain ⟨K,hK,h⟩ := edge_window
  refine ⟨3*K,by positivity,?_⟩
  intro f w H k n hf hw hn hH hk T hT hk'
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  choose Y hy hY hm hv using fun i => h (n := n) hf (lo_hi hw i).1 (lo_hi hw i).2.1
    (lo_hi hw i).2.2.1 hn
  let N := (Finset.range (⌊1/w⌋₊+1)).filter (· ∈ T)
  have hN : (N.card:ℝ) ≤ k/w := by
    refine (le_div_iff₀ hw).mpr (hk' N fun i hi => ?_)
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
    exact ⟨h2,(le_div_iff₀ hw).mp ((Nat.le_floor_iff (by positivity)).mp
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)))⟩
  refine ⟨fun X => (∑ i ∈ N, Y i X)/w,
    fun X => div_nonneg (Finset.sum_nonneg fun i _ => hy i X) hw.le,
    (integrable_finsetSum N fun i _ => hY i).div_const _,?_,?_⟩
  · rw [integral_div,integral_finsetSum N fun i _ => hY i]
    have hi' (i) (hi' : i ∈ N) : (∫ X, Y i X ∂iidLaw (densLaw f) n) ≤ K*(H*(3*w))/n := by
      refine (hm i).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK.le) hn'.le)
      rw [prim_sub hf.dens.cont]
      obtain ⟨-,h1,-,h2⟩ := lo_hi hw i
      have := intervalIntegral.integral_mono_on h1 (hf.dens.cont.intervalIntegrable _ _)
        (intervalIntegrable_const (μ := volume) (c := H)) (hT i (Finset.mem_filter.mp hi').2)
      refine this.trans ?_
      rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left h2 hH
    calc
      _ ≤ (∑ _i ∈ N, K*(H*(3*w))/n)/w := by gcongr with i hi; exact hi' i hi
      _ = N.card*(K*(H*(3*w))/n)/w := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ k/w*(K*(H*(3*w))/n)/w := by gcongr
      _ = _ := by field_simp
  filter_upwards [ae_all_iff.mpr hv] with X hX C hC hs D hD hDT s t hst
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hw.le
  have hsub : D.image (slot w) ⊆ N := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨-,h1,h2⟩ := hC.1.proper e (hD he)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right (h1.le.trans h2) hw.le))),hDT e he⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hy i X)
  rw [Finset.sum_image fun _ he _ hd => slot_injOn hw hC (hD he) (hD hd)]
  refine Finset.sum_le_sum fun e he => ?_
  obtain ⟨h1,h2,h3⟩ := hst e he
  obtain ⟨h4,h5⟩ := slot_window hw hC hs (hD he)
  exact hX _ _ _ (h4.trans h1) h2 (h3.trans h5)

/-- Loss of a fine partition on a union of parents. -/
theorem fine_zone {B C : Bins} {X : Fin n → ℝ} {q : ℝ × ℝ → Prop} {T : Set ℕ} {y : ℝ}
    (hf : H1Density f) (hw : 0 < w) (hB : FreePartition B) (hC : Valid w C) (hr : Refines C B)
    (hs : ∀ e ∈ C, e.2-e.1 ≤ 2*w) (hy : NoiseBound f w T X y)
    (hT : ∀ b ∈ B, q b → ∀ e ∈ children C b, slot w e ∈ T) :
    ∫ x in zone B q, (histogram X C x-ext f x)^2 ≤
      (2*w)^2*(∫ x in zone B q, ((Ioc (0:ℝ) 1).indicator (deriv f) x)^2) + y := by
  classical
  let D := (B.filter q).biUnion (children C)
  have hpd : (↑(B.filter q) : Set (ℝ × ℝ)).PairwiseDisjoint (children C) := by
    intro b hb d hd hne
    refine Finset.disjoint_left.mpr fun e he hf => ?_
    obtain ⟨hec,h1,h2⟩ := Finset.mem_filter.mp he
    obtain ⟨-,h3,h4⟩ := Finset.mem_filter.mp hf
    have hlt := (hC.1.proper e hec).2.1
    exact Set.disjoint_left.mp (hB.disjoint (Finset.mem_filter.mp hb).1
      (Finset.mem_filter.mp hd).1 hne)
      (show e.1 ∈ Ico b.1 b.2 from ⟨h1,hlt.trans_le h2⟩) ⟨h3,hlt.trans_le h4⟩
  have hD {e} (he : e ∈ D) : e ∈ C ∧ slot w e ∈ T := by
    obtain ⟨b,hb,h⟩ := Finset.mem_biUnion.mp he
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hb
    exact ⟨(Finset.mem_filter.mp h).1,hT b h1 h2 e h⟩
  have hu : zone B q = ⋃ e ∈ D, Ico e.1 e.2 := by
    rw [zone_eq]
    unfold D
    rw [Finset.set_biUnion_biUnion]
    exact iUnion₂_congr fun b hb => (hr.children_union hB hC.1 (Finset.mem_filter.mp hb).1).symm
  have hdis : (↑D : Set (ℝ × ℝ)).PairwiseDisjoint fun e => Ico e.1 e.2 :=
    hC.1.disjoint.subset fun e he => (hD he).1
  have hico {F : ℝ → ℝ} (hF : IntegrableOn F (Ico 0 1)) :
      ∫ x in zone B q, F x = ∑ e ∈ D, ∫ x in Ico e.1 e.2, F x := by
    rw [hu,integral_biUnion_finset _ (fun _ _ => measurableSet_Ico) hdis]
    intro e he
    obtain ⟨h1,-,h2⟩ := hC.1.proper e (hD he).1
    exact hF.mono_set (Ico_subset_Ico h1 h2)
  have i1 : IntegrableOn (fun x => (histogram X C x-ext f x)^2) (Ico 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mp
      (hC.1.integrate X (fun c x => (c-ext f x)^2)
        (fun c => (continuous_const.sub hf.dens.cont).pow 2)).1
  have i2 := (intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one).mp (hf.dens.sq 0 1)
  rw [hico i1,hico i2,Finset.mul_sum]
  have hn := hy C hC hs D (fun e he => (hD he).1) (fun e he => (hD he).2)
    (fun e => e.1) (fun e => e.2) (fun e he =>
      ⟨le_rfl,(hC.1.proper e (hD he).1).2.1.le,le_rfl⟩)
  refine le_trans ?_ (add_le_add_right hn _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  have hec := (hD he).1
  have hl := (hC.1.proper e hec).2.1
  have h1 := hf.dens.loss_le (X := X) hl
  have h2 : ∫ x in Ico e.1 e.2, (histogram X C x-ext f x)^2 = binLossOf (ext f) X e.1 e.2 := by
    rw [binLossOf,intervalIntegral.integral_of_le hl.le,← integral_Ico_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ico fun x hx => by
      rw [hC.1.histogram_eq X hec hx]; ring
  rw [h2]
  rw [intervalIntegral.integral_of_le hl.le,← integral_Ico_eq_integral_Ioc] at h1
  refine h1.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hw.le.trans (hC.2 _ hec)) (hs _ hec) 2)
      (setIntegral_nonneg measurableSet_Ico fun _ _ => sq_nonneg _)
  · exact div_le_div_of_nonneg_left (sq_nonneg _) hw (hC.2 _ hec)

end OracleCount.WidthPower
