module

public import TameBins.TotalSparseArm
public import TameBins.TotalAssembly
import Mathlib.Tactic

/-!
# The formula for index one

`sparse_scaled`: the formula gives `near k * n * farMass f n` bins in first order, and `sparse_law`
gives the same numbers for the best histograms.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Total
open TameBins.Profile TameBins.Profile.Tails TameBins.Sparse.Ends

variable {ρ : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {D : Set ℝ} {e : End} {k n : ℕ} {a : ℝ} {v : End → ℕ → ℝ}
  {H : Finset End}

/-- A live end that does not lead has a greater limit. -/
theorem light_of_not (hf : Shape f) (hl : LogShape f) (h : Live f e) (h' : ¬Leads f 1 e) :
    ∀ᶠ a in atTop, Light (e.psi f) a := by
  obtain ⟨L, hL⟩ := exists_drop_lim hl e
  obtain ⟨-, a, -, hn, hs⟩ := id h
  have h1 : ((1 : ℝ) : EReal) ≤ L := one_le_lim hf.density.integrable hn hs hL
  have h2 : ((1 : ℝ) : EReal) < L := h1.lt_of_ne fun h3 => h' ⟨h, by rw [h3]; exact hL⟩
  obtain ⟨r, h3, h4⟩ := EReal.lt_iff_exists_real_btwn.1 h2
  obtain ⟨C, hC, h5⟩ := exists_bound h hL h4
  exact h5.mono fun a ha => ⟨r, C, EReal.coe_lt_coe_iff.1 h3, hC, ha⟩

/-- For index one there is an end with limit one. -/
theorem exists_lead (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D) (hi : index f = 1) :
    ∃ e, Leads f 1 e := by
  by_contra! hno
  obtain ⟨G, hG, hcov⟩ := Tails.exists_cover hf hl hD
  obtain ⟨a, ⟨harm, -, ⟨C, -, hC, -⟩, R, hR⟩, hlight⟩ := (hcov.and ((Finset.eventually_all G).2
    fun e he => light_of_not hf hl (hG e he) (hno e))).exists
  have hQ : MeasurableSet (⋃ e ∈ G, e.arm a)ᶜ := (Finset.measurableSet_biUnion _ fun e _ =>
    (e.isOpen_arm a).measurableSet).compl
  refine index_ne_one hf G (fun e he => ⟨harm e he, hlight e he⟩) hQ hC hR (fun x => ?_) hi
  by_cases hx : x ∈ ⋃ e ∈ G, e.arm a
  · exact .inr (by simpa only [mem_iUnion₂, exists_prop] using hx)
  · exact .inl hx

/-- The number of observations beyond the places `v e n`. -/
abbrev allBeyond (f : ℝ → ℝ) (H : Finset End) (v : End → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ e ∈ H, beyond (e.psi f) (v e) n

theorem beyond_nonneg (hf : Density f) (e : End) (v : ℕ → ℝ) (n : ℕ) :
    0 ≤ beyond (e.psi f) v n := mul_nonneg (Nat.cast_nonneg n)
  (setIntegral_nonneg measurableSet_Ioi fun u _ => psi_nonneg hf _ u)

theorem allBeyond_big (hf : Density f) (hH : ∀ e ∈ H, Leads f 1 e) (hne : H.Nonempty)
    (hv : ∀ e ∈ H, Level f e (v e)) : Big (allBeyond f H v) := fun β hβ => by
  obtain ⟨e, he⟩ := hne
  obtain ⟨a, hs⟩ := (slow_of_lim hf (hH e he).1 (hH e he).2).exists
  filter_upwards [hs.beyond_pow ((hv e he).isLevel a) one_pos hβ] with n hn
  exact hn.trans (Finset.single_le_sum (f := fun e => beyond (e.psi f) (v e) n)
    (fun e _ => beyond_nonneg hf e _ n) he)

/-- **The scale.** The places beyond `v e n` have almost all of `farMass`. -/
theorem far_ratio (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D)
    (hH : ∀ e, e ∈ H ↔ Leads f 1 e) (hne : H.Nonempty) (hv : ∀ e ∈ H, Level f e (v e)) :
    Tendsto (fun n => n * farMass f n / allBeyond f H v n) atTop (𝓝 1) := by
  classical
  have hd := hf.density
  have := isProb hd
  have hBig := allBeyond_big hd (fun e he => (hH e).1 he) hne hv
  obtain ⟨G, hG, hcov⟩ := Tails.exists_cover hf hl hD
  have hdis : ∀ᶠ a in atTop, ∀ e ∈ H, ∀ e' ∈ H, e ≠ e' → Disjoint (e.arm a) (e'.arm a) :=
    (Finset.eventually_all H).2 fun e _ => (Finset.eventually_all H).2 fun e' _ => by
      by_cases h : e = e'
      · exact .of_forall fun b h' => (h' h).elim
      · exact (arms_disjoint h).mono fun b hb _ => hb
  obtain ⟨a, ⟨harm, -, hmild, R, hR⟩, hdis, hlead, hlight⟩ := (hcov.and (hdis.and
    (((Finset.eventually_all H).2 fun e he => (((hH e).1 he).1.arm hf hl).and
      (slow_of_lim hd ((hH e).1 he).1 ((hH e).1 he).2)).and
    ((Finset.eventually_all (G \ H)).2 fun e he => light_of_not hf hl
      (hG e (Finset.mem_sdiff.1 he).1) fun h => (Finset.mem_sdiff.1 he).2 ((hH e).2 h))))).exists
  have hQ : MeasurableSet (⋃ e ∈ G, e.arm a)ᶜ := (Finset.measurableSet_biUnion _ fun e _ =>
    (e.isOpen_arm a).measurableSet).compl
  have hlev : ∀ᶠ n : ℕ in atTop, ∀ e ∈ H, a ≤ v e n ∧ n * e.psi f (v e n) = 1 :=
    (Finset.eventually_all H).2 fun e he => (hv e he).isLevel a
  have hle : ∀ e ∈ H, ∀ n, beyond (e.psi f) (v e) n ≤ allBeyond f H v n := fun e he n =>
    Finset.single_le_sum (f := fun e => beyond (e.psi f) (v e) n)
      (fun e _ => beyond_nonneg hd e _ n) he
  set A : ℕ → Set ℝ := fun n => ⋃ e ∈ H, e.arm (v e n)
  have hthin : Thin D f (allBeyond f H v) fun n => (A n)ᶜ := by
    have h1 := rest_thin hf hQ hmild hR hBig
    have h2 := Thin.biUnion hd (G \ H) (S := fun e _ => e.arm a) fun e he =>
      light_thin hd hD (harm e (Finset.mem_sdiff.1 he).1) (hlight e he) hBig
    have h3 := Thin.biUnion hd H (S := fun e n => e.pt '' Ioc a (v e n)) fun e he =>
      middle_thin hd hD (hlead e he).1 (hlead e he).2 one_pos ((hv e he).isLevel a)
        (.of_forall fun n => hle e he n)
    refine ((h1.union hd h2).union hd h3).mono hd (.of_forall fun n x hx => ?_)
    by_cases h4 : x ∈ ⋃ e ∈ G, e.arm a
    · obtain ⟨e, he, u, hu, rfl⟩ := mem_iUnion₂.1 h4
      by_cases h5 : e ∈ H
      · refine .inr (mem_iUnion₂.2 ⟨e, h5, mem_image_of_mem _ ⟨hu, not_lt.1 fun h6 => hx ?_⟩⟩)
        exact mem_iUnion₂.2 ⟨e, h5, mem_image_of_mem _ h6⟩
      · exact .inl (.inr (mem_iUnion₂.2 ⟨e, Finset.mem_sdiff.2 ⟨he, h5⟩, mem_image_of_mem _ hu⟩))
    · exact .inl (.inl h4)
  obtain ⟨κ, hκ, hκ0⟩ := hthin
  have hratio : ∀ᶠ n : ℕ in atTop, 0 < allBeyond f H v n ∧
      allBeyond f H v n ≤ n * farMass f n ∧ n * farMass f n ≤ allBeyond f H v n + κ n := by
    filter_upwards [hlev, hκ, hBig 0 one_pos] with n h1 h3 h4
    rw [Real.rpow_zero] at h4
    have hm : MeasurableSet (A n) := Finset.measurableSet_biUnion _ fun e _ =>
      (e.isOpen_arm _).measurableSet
    have hsub : A n ⊆ Far f n := iUnion₂_subset fun e he =>
      Sparse.Ends.arm_far hd (hlead e he).1 (h1 e he).1 (h1 e he).2.le le_rfl
    have h5 : n * (law f).real (A n) = allBeyond f H v n := by
      rw [measureReal_biUnion_finset (fun e he e' he' hne => (hdis e he e' he' hne).mono
        (e.arm_mono (h1 e he).1) (e'.arm_mono (h1 e' he').1))
        fun e _ => (e.isOpen_arm _).measurableSet, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [End.arm, law_slice hd _ measurableSet_Ioi]; rfl
    have h6 : (law f).real (Far f n ∩ A n) + (law f).real (Far f n \ A n) = farMass f n :=
      measureReal_inter_add_sdiff hm
    rw [inter_eq_self_of_subset_right hsub] at h6
    have h7 : Far f n \ A n = (A n)ᶜ ∩ Far f n := by rw [sdiff_eq, inter_comm]
    have h8 := h3.2
    rw [← h7] at h8
    rw [← h6, mul_add, h5]
    have h9 : 0 ≤ n * (law f).real (Far f n \ A n) :=
      mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg
    exact ⟨one_pos.trans_le h4, by linarith, by linarith⟩
  have hlim : Tendsto (fun n => 1 + κ n / allBeyond f H v n) atTop (𝓝 1) := by
    simpa using hκ0.const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hratio] with n hn
    rw [le_div_iff₀ hn.1, one_mul]; exact hn.2.1
  · filter_upwards [hratio] with n hn
    rw [div_le_iff₀ hn.1, add_mul, one_mul, div_mul_cancel₀ _ hn.1.ne']; exact hn.2.2

/-- **The formula for index one.** -/
theorem sparse_mean (hρ : IsProfile ρ) (hf : Shape f) (hl : LogShape f)
    (hH : ∀ e, e ∈ H ↔ Leads f 1 e) (hne : H.Nonempty) (hv : ∀ e ∈ H, Level f e (v e)) :
    (∀ n k, Integrable (dens ρ f n k)) ∧
      ∀ k, Tendsto (fun n => mean ρ f n k / allBeyond f H v n) atTop (𝓝 (near k)) := by
  classical
  have hd := hf.density
  have hBig := allBeyond_big hd (fun e he => (hH e).1 he) hne hv
  obtain ⟨G, hG, hsplit⟩ := exists_split hf hl
  obtain ⟨C, -, hb⟩ := arm_bounds hρ hf
  have hHG : H ⊆ G := fun e he =>
    (hG e).2 ⟨((hH e).1 he).1, 1, le_rfl, by norm_num, ((hH e).1 he).2⟩
  have hother : ∀ e ∈ G \ H, ∃ r : ℝ, 1 < r ∧ ∀ᶠ a in atTop, ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ n : ℕ in atTop, ∀ k, ∫ u in Ioi a, e.psi (dens ρ f n k) u ≤ K * (n : ℝ) ^ (1 / r) := by
    intro e he
    obtain ⟨he1, he2⟩ := Finset.mem_sdiff.1 he
    obtain ⟨hv, q, hq1, hq, hL⟩ := (hG e).1 he1
    have h3 : 1 < q := hq1.lt_of_ne fun h => he2 ((hH e).2 ⟨hv, by rw [h]; exact hL⟩)
    obtain ⟨r, h4, h5⟩ := exists_between h3
    exact ⟨r, h4, arm_power hρ hf ((hG e).1 he1) hL h4 (h5.trans_le hq)
      (EReal.coe_lt_coe_iff.2 h5)⟩
  choose! r hr hr' using hother
  have core : ∀ k, (∀ n k, Integrable (dens ρ f n k)) ∧
      Tendsto (fun n => mean ρ f n k / allBeyond f H v n) atTop (𝓝 (near k)) := by
    intro k
    obtain ⟨a, ⟨-, h4, h5⟩, h6, h7, h8⟩ := (hsplit.and (((Finset.eventually_all G).2 fun e he =>
      hb e ((hG e).1 he)).and (((Finset.eventually_all H).2 fun e he => arm_sparse hρ hf
        ((hH e).1 he).1 ((hH e).1 he).2 (hv e he) k).and
          ((Finset.eventually_all (G \ H)).2 fun e he => hr' e he)))).exists
    obtain ⟨h9, C', -, h10⟩ := mean_split hρ hd h4 h5 fun e he n k =>
      arm_integrable hρ hd (fun u hu n k => ((h6 e he u hu).2 n k).1) n k
    refine ⟨h9, sum_lim hHG hne (I := fun e n => ∫ u in Ioi a, e.psi (dens ρ f n k) u)
      (S := fun e n => beyond (e.psi f) (v e) n)
      (r := fun n => C' * (n : ℝ) ^ (2 / 3 : ℝ)) (fun e he => ?_) h7 (fun e he => ?_)
      (hBig.pow_div (by norm_num) C') (.of_forall fun n => h10 n k)⟩
    · obtain ⟨b, hs⟩ := (slow_of_lim hd ((hH e).1 he).1 ((hH e).1 he).2).exists
      filter_upwards [hs.beyond_pow ((hv e he).isLevel b) one_pos one_pos] with n hn
      rw [Real.rpow_zero] at hn; linarith
    · obtain ⟨K, -, hK⟩ := h8 e he
      have hre := hr e he
      refine squeeze_zero' ?_ ?_ (hBig.pow_div (β := 1 / r e)
        (by rw [div_lt_one (by linarith)]; exact hre) K)
      all_goals
        filter_upwards [hK] with n h12
        have h13 : 0 ≤ ∑ e ∈ H, beyond (e.psi f) (v e) n :=
          Finset.sum_nonneg fun e _ => beyond_nonneg hd e _ n
      · exact div_nonneg (integral_nonneg fun u => psi_dens_nonneg hρ hd e n k u) h13
      · exact div_le_div_of_nonneg_right (h12 k) h13
  exact ⟨(core 0).1, fun k => (core k).2⟩

theorem near_succ (k : ℕ) : near (k + 1) / near 0 = sparse (k + 1) := by
  have : (0 : ℝ) < √(Real.exp 1) := Real.sqrt_pos.2 (Real.exp_pos _)
  simp only [near, k.succ_ne_zero, ite_false, ite_true, mul_one]
  field_simp

/-- The ends that lead, as a finite set. -/
theorem exists_leads (hf : Shape f) (p : ℝ) : ∃ H : Finset End, ∀ e, e ∈ H ↔ Leads f p e := by
  classical
  refine ⟨(finite_ends hf).toFinset.filter fun e => Leads f p e, fun e => ?_⟩
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h => (finite_ends hf).mem_toFinset.2 h.1.1

theorem sparse_scaled (hρ : IsProfile ρ) (hf : Shape f) (hl : LogShape f) (hD : IsDomain f D)
    (hi : index f = 1) : Scaled ρ f D (fun n => n * farMass f n) near := by
  have hd := hf.density
  obtain ⟨H, hH⟩ := exists_leads hf 1
  obtain ⟨e₀, he₀⟩ := exists_lead hf hl hD hi
  have hne : H.Nonempty := ⟨e₀, (hH e₀).2 he₀⟩
  have hlev : ∀ e ∈ H, ∃ v, Level f e v := fun e he => by
    obtain ⟨a, hs⟩ := (slow_of_lim hd ((hH e).1 he).1 ((hH e).1 he).2).exists
    obtain ⟨v, hv⟩ := hs.exists_level one_pos
    exact ⟨v, hs.level_top hv, hv.mono fun n h => h.2⟩
  choose! v hv using hlev
  have h1 := far_ratio hf hl hD hH hne hv
  obtain ⟨h2, h3⟩ := sparse_mean hρ hf hl hH hne hv
  have hBig := allBeyond_big hd (fun e he => (hH e).1 he) hne hv
  have hpos : ∀ᶠ n in atTop, 0 < allBeyond f H v n := by
    filter_upwards [hBig 0 one_pos] with n hn
    rw [Real.rpow_zero] at hn; linarith
  have hsum : HasSum (fun k => near (k + 1) / near 0) 1 := by
    simpa only [near_succ, lawOf, ite_true] using ((laws_goal ρ hρ).2.1 1 ⟨le_rfl, by norm_num⟩).2
  have h0 : near 0 = √(Real.exp 1) / 2 := by simp [near]
  refine ⟨?_, by rw [h0]; positivity, near_nonneg hρ, hsum, .of_forall fun n => h2 n 0, fun k => ?_,
    fun ε hε => ?_, fun ε hε => ?_⟩
  · filter_upwards [hpos, h1.eventually_const_lt one_pos] with n h4 h5
    exact (div_pos_iff_of_pos_right h4).1 h5
  · have h4 := (h3 k).div h1 one_ne_zero
    rw [div_one] at h4
    refine h4.congr' ?_
    filter_upwards [hpos] with n h5
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ h5.ne']
  · exact Contents.likely_mono hd (TameBins.sparse_law f D hf hl hD hi ε hε)
      fun n c h => by rw [h0]; exact h.1
  · exact Contents.likely_mono hd (TameBins.sparse_law f D hf hl hD hi ε hε)
      fun n c h => by simpa only [near_succ] using h.2

end TameBins.Total
