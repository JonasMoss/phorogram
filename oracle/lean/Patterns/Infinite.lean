module
public import Patterns.WindowAverage
public import Patterns.Arithmetic
import HaarRisk.PriceContinuity
import Information.Positive
import Mathlib.Tactic

/-! # Menus with infinitely many patterns

The only condition is a common lower bound η on all pieces. A menu with infinitely many patterns
has one constant instead of a periodic profile (`one_constant`). For every such menu finitely many
of its patterns do almost as well at all large scales (`finite_submenu`), also for samples
(`finite_submenu_risk`). So the scaled risk for an infinite menu has the upper bound of
oracle/notes/split-patterns.md, Theorem 1. The matching lower bound for samples is not here. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open Grouping HaarRisk SharpRisk GeneralPilot Information
open OracleCount.Penalised.Local

variable {ι : Type} {S : ι → Pattern} {η : ℝ}

/-- An infinite menu has one constant. -/
theorem one_constant (h : Fine S η) (hi : (range S).Infinite) :
    ∃ L : ℝ, 0 ≤ L ∧ Tendsto (average S) atTop (𝓝 L) := by
  have : Nonempty ι := range_nonempty_iff_nonempty.mp hi.nonempty
  obtain ⟨P,_,_,ht,hd⟩ := (h.renewal (g := average S) fun x i => average_cut i x).profile
    (fun x => integral_nonneg fun W => best_nonneg S x (canonical W)) (average_scale S)
  obtain ⟨L,hL,rfl⟩ := hd (dense_of_infinite h hi)
  exact ⟨L,hL,by simpa using ht.add_const L⟩

/-- The patterns of S with index in G. -/
abbrev sub (S : ι → Pattern) (G : Set ι) : G → Pattern := fun i => S i

theorem sub_range (S : ι → Pattern) {G H : Set ι} (h : G ⊆ H) :
    range (sub S G) ⊆ range (sub S H) := by
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i,h i.2⟩,rfl⟩

private theorem uses (T : PTree S) : ∃ F : Set ι, F.Finite ∧ ∀ G, F ⊆ G →
    ∃ U : PTree (sub S G), ∀ x w, rel U x w = rel T x w := by
  induction T with
  | leaf => exact ⟨∅,finite_empty,fun G _ => ⟨.leaf,fun _ _ => rfl⟩⟩
  | node i c ih =>
    choose F hF h using ih
    refine ⟨insert i (⋃ j, F j),(finite_iUnion hF).insert i,fun G hG => ?_⟩
    choose U hU using fun j => h j G ((subset_iUnion F j).trans ((subset_insert _ _).trans hG))
    refine ⟨.node (⟨i,hG (mem_insert _ _)⟩ : G) U,fun x w => ?_⟩
    simp only [rel]
    exact Finset.sum_congr rfl fun j _ => by rw [hU]

private theorem best_sub {κ : Type} {T : κ → Pattern} (h : range S ⊆ range T) (x : ℝ) (W : Path) :
    best T x (canonical W) ≤ best S x (canonical W) := by
  simpa only [optimum_eq _ _ (exp_pos x),log_exp,canonical] using
    (nested (w := path motion W) h (exp_pos x))

/-- At one scale finitely many patterns suffice. -/
theorem submenu_at (S : ι → Pattern) (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Set ι, F.Finite ∧ average (sub S F) x < average S x + δ := by
  obtain ⟨A,hc,hA⟩ := countable_trees S x
  obtain ⟨t,ht⟩ := (hc.insert PTree.leaf).exists_eq_range (insert_nonempty _ _)
  choose F hF hU using fun k => uses (t k)
  let G := fun K : ℕ => ⋃ k ∈ Finset.range K, F k
  have fin (K) : (G K).Finite := Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => hF k
  have lim : Tendsto (fun K => average (sub S (G K)) x) atTop (𝓝 (average S x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun W => rel (.leaf : PTree S) x (canonical W))
      (fun K => (average_int _ x).aestronglyMeasurable) ?_ (fun K => ae_of_all _ fun W => ?_)
      (ae_of_all _ fun W => ?_)
    · have e := average_int (fun i : Empty => (i.elim : Pattern)) x
      refine e.congr (ae_of_all _ fun W => ?_)
      exact le_antisymm (best_le .leaf _ _) (le_ciInf fun T => by
        cases T with
        | leaf => exact le_rfl
        | node i => exact i.elim)
    · rw [Real.norm_of_nonneg (best_nonneg _ _ _)]
      exact best_le .leaf _ _
    · refine tendsto_order.mpr ⟨fun c hc => Eventually.of_forall fun K => hc.trans_le
        (best_sub (range_subset_iff.mpr fun i : G K => ⟨i.1,rfl⟩) x W),fun c hc => ?_⟩
      obtain ⟨T,hT,hlt⟩ := hA _ (canonical_cont W) c hc
      obtain ⟨k,rfl⟩ : T ∈ range t := ht ▸ mem_insert_of_mem _ hT
      filter_upwards [eventually_gt_atTop k] with K hK
      obtain ⟨U,hU⟩ := hU k (G K) (subset_biUnion_of_mem (u := F) (Finset.mem_range.mpr hK))
      exact (best_le U _ _).trans_lt ((hU _ _).trans_lt hlt)
  obtain ⟨K,hK⟩ := (lim.eventually_lt_const (lt_add_of_pos_right _ hδ)).exists
  exact ⟨G K,fin K,hK⟩

/-- A bound on a window of length log (1/η) holds at all later scales. -/
theorem keep [Nonempty ι] (h : Fine S η) {x c : ℝ}
    (h0 : ∀ y ∈ Icc x (x-log η), average S y ≤ c) : ∀ y ≥ x, average S y ≤ c := by
  have i := Classical.arbitrary ι
  have hη := h.pos
  have top (j : Fin (S i).k) : (S i).p j ≤ 1-η := by
    obtain ⟨j',_,hj⟩ := (S i).other j
    linarith [h.le i j']
  have h1 : 0 < 1-η := ((S i).pos ⟨0,(S i).kpos⟩).trans_le (top _)
  have hu : 0 < -log (1-η) := neg_pos.mpr (log_neg h1 (by linarith))
  intro y hy
  obtain ⟨n,hn⟩ := exists_nat_gt ((y-(x-log η))/(-log (1-η)))
  have aux (k : ℕ) : ∀ z ≥ x, z ≤ x-log η+k*(-log (1-η)) → average S z ≤ c := by
    induction k with
    | zero => intro z hz hz'; exact h0 z ⟨hz,by simpa using hz'⟩
    | succ k ih =>
      intro z hz hz'
      rw [Nat.cast_succ] at hz'
      rcases le_or_gt z (x-log η) with hl|hl
      · exact h0 z ⟨hz,hl⟩
      refine (average_cut i z).trans ?_
      calc _ ≤ ∑ j, (S i).p j * c := Finset.sum_le_sum fun j _ => by
            have a := log_le_log hη (h.le i j)
            have b := log_le_log ((S i).pos j) (top j)
            exact mul_le_mul_of_nonneg_left (ih _ (by linarith) (by linarith)) ((S i).pos j).le
        _ = c := by rw [← Finset.sum_mul,(S i).sum,one_mul]
  exact aux n y hy (by linarith [(div_lt_iff₀ hu).mp hn])

/-- **Finitely many patterns nearly suffice.** All large scales are covered at once. -/
theorem finite_submenu [Nonempty ι] (h : Fine S η) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Set ι, F.Finite ∧ F.Nonempty ∧
      ∀ᶠ x in atTop, average (sub S F) x ≤ average S x + δ := by
  have i₀ := Classical.arbitrary ι
  rcases (range S).finite_or_infinite with hf|hi
  · have : Finite (range S) := hf
    choose q hq using fun Q : range S => Q.2
    refine ⟨range q,finite_range q,⟨_,⟨S i₀,mem_range_self _⟩,rfl⟩,Eventually.of_forall fun x => ?_⟩
    refine (average_nested ?_ x).trans (le_add_of_nonneg_right hδ.le)
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨q ⟨S i,mem_range_self i⟩,mem_range_self _⟩,hq _⟩
  obtain ⟨L,_,hL⟩ := one_constant h hi
  obtain ⟨X,hX⟩ := eventually_atTop.mp ((hL.eventually_lt_const
    (show L < L+δ/4 by linarith)).and (hL.eventually_const_lt (show L-δ/4 < L by linarith)))
  choose F hF hav using fun x => submenu_at S x (show 0 < δ/4 by linarith)
  have near (x : ℝ) (hx : x ∈ Icc X (X-log η)) :
      {y | exp (2*|y-x|)*average (sub S (F x)) x < L+3*δ/4} ∈ 𝓝 x := by
    have hc : Continuous fun y => exp (2*|y-x|)*average (sub S (F x)) x := by fun_prop
    refine hc.continuousAt (gt_mem_nhds ?_)
    simp only [sub_self,abs_zero,mul_zero,exp_zero,one_mul]
    linarith [hav x,(hX x hx.1).1]
  obtain ⟨t,ht,hcov⟩ := isCompact_Icc.elim_nhds_subcover _ near
  let G := insert i₀ (⋃ x ∈ t, F x)
  have ne : Nonempty G := ⟨⟨i₀,mem_insert _ _⟩⟩
  refine ⟨G,(Set.Finite.biUnion t.finite_toSet fun x _ => hF x).insert _,⟨i₀,mem_insert _ _⟩,?_⟩
  have fine : Fine (sub S G) η := ⟨h.pos,fun i j => h.le i j⟩
  have hk := keep fine (x := X) (c := L+3*δ/4) fun y hy => by
    obtain ⟨x,hx,hy'⟩ := mem_iUnion₂.mp (hcov hy)
    refine (average_nested (sub_range S ?_) y).trans ((average_scale (sub S (F x)) x y).trans hy'.le)
    exact (subset_biUnion_of_mem (u := F) hx).trans (subset_insert _ _)
  filter_upwards [eventually_ge_atTop X] with x hx
  linarith [hk x hx,(hX x hx).2]

variable {f : ℝ → ℝ} {P Q : ℝ → ℝ}

private theorem phase_le (hf : H1Density f) {s c : ℝ} (hs : 0 < s) (hP : Continuous P)
    (hPs : Function.Periodic P s) (hQ : Continuous Q) (hQs : Function.Periodic Q s)
    (h : ∀ x, Q x ≤ P x + c) (m : ℝ) : phaseIntegral Q f m ≤ phaseIntegral P f m + c * J f := by
  have hv := densityAmp_cont hf
  have int {R : ℝ → ℝ} (hR : Continuous R) (hRs : Function.Periodic R s) :
      IntervalIntegrable (fun x => NodalGrid.price R m (deriv f x) (densityAmp f x ^ 2)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (phasePrice_integrable hR hs hRs hf.ac.intervalIntegrable_deriv.1 hf.sq.1
        (hv.intervalIntegrable 0 1).1 ((hv.pow 2).intervalIntegrable 0 1).1 (Real.log m))
  have h2 := int (R := fun _ => c) continuous_const fun _ => rfl
  rw [← constant_price_integral hf c m,phaseIntegral,phaseIntegral]
  change _ ≤ _ + ∫ x in (0:ℝ)..1, NodalGrid.price (fun _ => c) m (deriv f x) (densityAmp f x ^ 2)
  rw [← intervalIntegral.integral_add (int hP hPs) h2]
  refine intervalIntegral.integral_mono_on zero_le_one (int hQ hQs) ((int hP hPs).add h2) fun x _ => ?_
  rw [NodalGrid.price,NodalGrid.price,NodalGrid.price,← mul_add]
  exact mul_le_mul_of_nonneg_left (h _) (Real.rpow_nonneg (by positivity) _)

/-- The loss of the oracle falls when the menu grows, for every sample. -/
theorem loss_sub (S : ι → Pattern) (G : Set ι) {n : ℕ} (f : ℝ → ℝ) (X : Fin n → ℝ) :
    patternLoss S f X ≤ patternLoss (sub S G) f X := by
  refine le_ciInf fun T => ?_
  obtain ⟨U,hU⟩ := copy_tree (range_subset_iff.mpr fun i : G => ⟨i.1,rfl⟩) T
  have e := hU (binLossOf f X) 0 1
  rw [U.fold_bins zero_lt_one,T.fold_bins zero_lt_one] at e
  refine (ciInf_le ⟨0,forall_mem_range.mpr fun V => mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ he => intervalIntegral.integral_nonneg_of_forall
      (V.proper he).2.1.le fun _ => sq_nonneg _)⟩ U).trans_eq ?_
  exact congrArg _ e

/-- **Upper bound for samples, for every menu with a common lower bound on the pieces.** Some
finite part of the menu has scaled mean risk at most δ above the phase integral of the whole menu,
for all large n. The finite part does not depend on the density. -/
theorem finite_submenu_risk [Nonempty ι] (h : Fine S η) (hP : MeanProfile S P) {δ : ℝ}
    (hδ : 0 < δ) : ∃ F : Set ι, F.Finite ∧ F.Nonempty ∧ ∀ f, H1Density f → ∀ᶠ n in atTop,
      patternRisk (sub S F) f n ≤ phaseIntegral P f (widthScale n) + δ*(J f+1) := by
  obtain ⟨F,hF,⟨i,hi⟩,hle⟩ := finite_submenu h hδ
  refine ⟨F,hF,⟨i,hi⟩,fun f hf => ?_⟩
  have : Finite F := hF
  have : Nonempty F := ⟨⟨i,hi⟩⟩
  obtain ⟨Q,hQ,-⟩ := exists_profile (sub S F)
  let j : Fin (S i).k := ⟨0,(S i).kpos⟩
  have hd : 0 < -log ((S i).p j) := neg_pos.mpr (log_neg ((S i).pos j) ((S i).p_lt j))
  have p1 := hP.periods _ (AddSubgroup.subset_closure (⟨i,j,rfl⟩ : -log ((S i).p j) ∈ logSteps S))
  have p2 := hQ.periods _ (AddSubgroup.subset_closure
    (⟨⟨i,hi⟩,j,rfl⟩ : -log ((S i).p j) ∈ logSteps (sub S F)))
  have hc := hP.compare (mean_of_profile hQ) hd p1 p2 (c := -δ)
    (hle.mono fun x hx => by linarith)
  have hm := phase_le hf hd hP.cont p1 hQ.cont p2 (c := δ) fun x => by linarith [hc x]
  filter_upwards [(hQ.empirical hf).eventually_lt_const hδ] with n hn
  linarith [hm (widthScale n)]

/-- **Infinitely many patterns.** One constant L gives the Brownian mean cost at large scales. It
is at least the constant of the free oracle. Finitely many patterns of the menu already bring the
scaled mean risk at every density f down to L J(f), up to an arbitrarily small error. -/
theorem infinite_upper (h : Fine S η) (hi : (range S).Infinite) :
    ∃ L : ℝ, sharpC ≤ L ∧ Tendsto (average S) atTop (𝓝 L) ∧ ∀ δ > 0,
      ∃ F : Set ι, F.Finite ∧ F.Nonempty ∧ ∀ f, H1Density f → ∀ᶠ n in atTop,
        patternRisk (sub S F) f n ≤ L * J f + δ*(J f+1) := by
  have : Nonempty ι := range_nonempty_iff_nonempty.mp hi.nonempty
  obtain ⟨L,_,hL⟩ := one_constant h hi
  have hP : MeanProfile S fun _ => L :=
    ⟨continuous_const,fun _ _ _ => rfl,by simpa using hL.sub_const L⟩
  have up (δ : ℝ) (hδ : 0 < δ) : ∃ F : Set ι, F.Finite ∧ F.Nonempty ∧ ∀ f, H1Density f →
      ∀ᶠ n in atTop, patternRisk (sub S F) f n ≤ L * J f + δ*(J f+1) := by
    obtain ⟨F,h1,h2,h3⟩ := finite_submenu_risk h hP hδ
    refine ⟨F,h1,h2,fun f hf => (h3 f hf).mono fun n hn => ?_⟩
    rwa [show phaseIntegral (fun _ => L) f (widthScale n) = L * J f from
      constant_price_integral hf L _] at hn
  refine ⟨L,?_,hL,up⟩
  have hne : ∃ x ∈ Icc (0:ℝ) 1, density x ≠ 1 := ⟨0,⟨le_rfl,zero_le_one⟩,by norm_num [density]⟩
  have hJ : 0 < J density := J_pos density_h1 hne
  have hJ' : 0 < J density + 1 := by linarith
  refine le_of_mul_le_mul_right (a := J density) (le_of_forall_pos_le_add fun ε hε => ?_) hJ
  obtain ⟨F,hF,hF',hr⟩ := up (ε/(J density+1)) (div_pos hε hJ')
  have : Finite F := hF
  obtain ⟨d,hd,hg⟩ := pattern_gap (sub S F) density_h1 hne
  obtain ⟨n,h1,h2⟩ := (hg.and (hr _ density_h1)).exists
  rw [div_mul_cancel₀ _ hJ'.ne'] at h2
  linarith

/-- Example: all cuts in the middle half of an interval. -/
def middle (a : Icc (1/4:ℝ) (3/4)) : Pattern where
  k := 2
  p := ![a,1-a]
  two := le_rfl
  pos j := by
    have h := a.2
    fin_cases j
    · exact lt_of_lt_of_le (by norm_num) h.1
    · exact sub_pos.mpr (h.2.trans_lt (by norm_num))
  sum := by simp [Fin.sum_univ_two]

theorem middle_fine : Fine middle (1/4) := by
  refine ⟨by norm_num,fun a j => ?_⟩
  have h := a.2
  change Fin 2 at j
  fin_cases j
  · exact h.1
  · change (1/4:ℝ) ≤ 1-a
    linarith [h.2]

/-- The example has one constant, and finitely many cut positions nearly attain it. -/
theorem middle_upper : ∃ L : ℝ, sharpC ≤ L ∧ Tendsto (average middle) atTop (𝓝 L) ∧ ∀ δ > 0,
    ∃ F : Set (Icc (1/4:ℝ) (3/4)), F.Finite ∧ F.Nonempty ∧ ∀ f, H1Density f → ∀ᶠ n in atTop,
      patternRisk (sub middle F) f n ≤ L * J f + δ*(J f+1) := by
  have : Infinite (Icc (1/4:ℝ) (3/4)) := (Icc_infinite (by norm_num)).to_subtype
  refine infinite_upper middle_fine (infinite_range_of_injective fun a b h => ?_)
  have h1 := congrArg (fun Q : Pattern => Q.cut 1) h
  have e (a : Icc (1/4:ℝ) (3/4)) : (middle a).cut 1 = a := by
    have h := (middle a).cut_succ ⟨0,(middle a).kpos⟩
    rw [Pattern.cut_zero,zero_add,zero_add] at h
    exact h
  exact Subtype.ext (by simpa only [e] using h1)

end OracleCount.Patterns.Window
