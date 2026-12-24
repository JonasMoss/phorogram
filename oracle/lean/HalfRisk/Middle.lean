module

public import HalfRisk.Window
public import HalfRisk.LowerLimit
public import LineRisk.Upper

/-! # Parts of the upper bound

`half_middle`: the middle chain of the line, for f on [a,L] with a > 0. `half_loss_le`: a chain from
the knot 0 up to infinity bounds the best loss with knots in S. `windows_le`: the integrals over the
windows of the bins near 0 and in the tail. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HalfRisk
open GeneralPilot LineRisk SharpRisk
variable {f u : ℝ → ℝ} {a L : ℝ}

/-- A choice of an allowed knot just below each point. -/
theorem exists_floor {S : Set ℝ} {d K w : ℝ} (hS : HalfFine S d K w) (hdw : d ≤ w) : ∃ ρ : ℝ → ℝ,
    ∀ z, w ≤ z → ρ z ∈ S ∧ ρ z ≤ z ∧ z - ρ z ≤ w ∧ (z ≤ K → z - ρ z ≤ d) := by
  classical
  have hex (z : ℝ) : ∃ s, w ≤ z → s ∈ S ∧ s ≤ z ∧ z - s ≤ w ∧ (z ≤ K → z - s ≤ d) := by
    by_cases hz : w ≤ z
    · by_cases h : z ≤ K
      · obtain ⟨s, hs, h1, h2⟩ := hS.middle z (hdw.trans hz) h
        exact ⟨s, fun _ => ⟨hs, h2, by linarith, fun _ => by linarith⟩⟩
      · obtain ⟨s, hs, h1, h2⟩ := hS.line z hz
        exact ⟨s, fun _ => ⟨hs, h2, by linarith, fun h3 => absurd h3 h⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose ρ hρ using hex
  exact ⟨ρ, hρ⟩

/-! ### The middle -/

/-- **The middle chain** on [a,L]. The conclusion is a bound for all c below the losses of all
chains, since the chain of the coupled sample depends on the replacements. -/
theorem half_middle (h : HalfH1 f) (ha : 0 < a) (haL : a < L) {d : ℕ → ℝ} (h0 : ∀ n, 0 ≤ d n)
    (hd : Tendsto (fun n : ℕ => d n * (n:ℝ)^(1/3:ℝ)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℕ, 0 < q ∧ ∀ᶠ n : ℕ in atTop, ∃ U : (Fin n → ℝ) → ℝ,
      Integrable U (sampleLaw n (tailLaw (cut f))) ∧
      (n:ℝ)^(2/3:ℝ) * ∫ X, U X ∂sampleLaw n (tailLaw (cut f)) ≤
        sharpC * (∫ x in a..L, risk f x) + δ ∧
      ∀ᵐ X ∂sampleLaw n (tailLaw (cut f)), ∀ (S : Set ℝ) (ρ : ℝ → ℝ),
        Down S ρ (d n) (a-(L-a)/2) (2*(L-a)) → ∀ l r,
        l = ρ (a-(L-a)/2+2*(L-a)*((midL (blocks q n):ℝ)/blocks q n)) →
        r = ρ (a-(L-a)/2+2*(L-a)*((midR (blocks q n):ℝ)/blocks q n)) →
        l ≤ r ∧ ∀ c, (∀ C, Patch (· ∈ S) l r C → c ≤ lossOf (cut f) X C) → c ≤ U X := by
  obtain ⟨F, hFH, hF⟩ := exists_line h (show a/2 ≤ L by linarith) (half_pos ha)
    (ext_mass h (by linarith) (by linarith))
  have hW : 0 < 2*(L-a) := by linarith
  obtain ⟨φ, γ, hD, hφ, hγ⟩ := exists_embed hFH (a-(L-a)/2) hW
  have hconst := mid_const hFH hW hφ hγ
  rw [show a-(L-a)/2+2*(L-a)*(1/4) = a by ring, show a-(L-a)/2+2*(L-a)*(3/4) = L by ring] at hconst
  have hr : ∫ x in a..L, (F x * |deriv F x|)^(2/3:ℝ) = ∫ x in a..L, risk f x := by
    rw [intervalIntegral.integral_of_le haL.le, intervalIntegral.integral_of_le haL.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hx1 : x ∈ Ioo (a/2) L := ⟨by linarith [hx.1], hx.2⟩
    have hx0 : 0 < x := ha.trans hx.1
    simp only [risk_eq hx0, deriv_agree (half_pos ha).le hF hx1, hF x (Ioo_subset_Icc_self hx1),
      ext_eq hx0.le]
  obtain ⟨q, hq, hmid⟩ := middle_limit hFH hD hW hφ h0 hd (show 0 < 2*(L-a)*δ by positivity)
  refine ⟨q, hq, ?_⟩
  have := half_prob h
  have := hFH.density.prob
  filter_upwards [hmid, hd.eventually_lt_const (half_pos ha), eventually_ge_atTop 1,
    (blocks_atTop hq).eventually_ge_atTop 4] with n ⟨U, hUi, hUe, hU⟩ hda hn hN4
  have hN : 0 < blocks q n := by omega
  have hLR : (midL (blocks q n):ℝ)/blocks q n ≤ (midR (blocks q n):ℝ)/blocks q n := by
    gcongr; exact midL_le hN4
  have hyL : (midL (blocks q n):ℝ)/blocks q n ∈ Icc (1/4:ℝ) (3/4) :=
    ⟨(midL_mem hN).1, hLR.trans (midR_mem hN).2⟩
  have hyR : (midR (blocks q n):ℝ)/blocks q n ∈ Icc (1/4:ℝ) (3/4) :=
    ⟨(midL_mem hN).1.trans hLR, (midR_mem hN).2⟩
  have hda : d n ≤ a/2 := (le_mul_of_one_le_right (h0 n)
    (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))).trans hda.le
  have : IsProbabilityMeasure (sampleLaw n (tailLaw (cut f))) := by unfold sampleLaw; infer_instance
  obtain ⟨Q, _, Φ, hΦ, hc⟩ := exists_move one_pos (agree_line (half_pos ha).le hF) n
  obtain ⟨H, hHi, hHe, hH⟩ := couple_avg hΦ hUi
  refine ⟨H, hHi, ?_, ?_⟩
  · rw [hHe]
    rw [hconst, hr] at hUe
    refine le_of_mul_le_mul_left (hUe.trans_eq ?_) hW
    ring
  · filter_upwards [hH, couple_ae hΦ hU] with X h1 h2 S ρ hρ l r hl hr
    have h3 : ∀ᵐ V ∂Q, _ := h2.mono fun V hV => hV S ρ hρ
    refine ⟨?_, fun c hcC => h1 c ?_⟩
    · obtain ⟨V, hV, -⟩ := h3.exists
      rw [hl, hr]; exact hV
    · filter_upwards [h3, hc] with V ⟨_, C, hC, hle⟩ h4
      rw [← hl, ← hr] at hC
      refine le_trans (hcC C hC) (le_of_eq_of_le ?_ hle)
      have hla : a/2 ≤ l := by
        have h5 := (hρ _ hyL).2.2
        have h6 := mul_le_mul_of_nonneg_left hyL.1 hW.le
        rw [← hl] at h5; linarith
      have hrL : r ≤ L := by
        have h5 := (hρ _ hyR).2.1
        have h6 := mul_le_mul_of_nonneg_left hyR.2 hW.le
        rw [← hr] at h5; linarith
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨e1, e2, e3⟩ := hC.proper e he
      have h5 := h4 X e.1 e.2 (hla.trans e1) (e3.trans hrL)
      rw [zero_add, zero_add, one_mul, one_mul] at h5
      exact binLoss_agree (half_pos ha).le hF (hla.trans e1) e2.le (e3.trans hrL) h5

/-! ### Chains from the knot 0 -/

/-- **Chains from 0.** The bound T holds for all partial sums, so the number of tail bins can grow
until the part of f² outside vanishes. -/
theorem half_loss_le (h : HalfH1 f) {n : ℕ} {X : Fin n → ℝ} (hX : ∀ i, 0 ≤ X i) {S : Set ℝ}
    {v s : ℕ → ℝ} {M : ℕ} {C : Bins} (hv0 : v 0 = 0) (hv : ∀ i, v i < v (i+1)) (hvS : ∀ i, v i ∈ S)
    (hs : ∀ i, s i < s (i+1)) (hsS : ∀ i, s i ∈ S) (hs' : Tendsto s atTop atTop)
    (h0 : v M ≤ s 0) (hC : Patch (· ∈ S) (v M) (s 0) C) {T : ℝ}
    (hT : ∀ m, ∑ i ∈ Finset.range M, binLossOf (cut f) X (v i) (v (i+1)) +
      ∑ j ∈ Finset.range m, binLossOf (cut f) X (s j) (s (j+1)) ≤ T) :
    lineKnotLoss (cut f) X S ≤ T + lossOf (cut f) X C := by
  have hf2 := h.density.sq
  have h1 : Tendsto (fun m => T + lossOf (cut f) X C +
      ((∫ x, cut f x ^ 2) - ∫ x in (0:ℝ)..s m, cut f x ^ 2)) atTop
        (𝓝 (T + lossOf (cut f) X C + 0)) := by
    have h2 := intervalIntegral_tendsto_integral_Ioi 0 hf2.integrableOn hs'
    have h3 : ∫ x in Ioi 0, cut f x ^ 2 = ∫ x, cut f x ^ 2 := by
      rw [← integral_Ici_eq_integral_Ioi]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [cut_neg (notMem_Ici.mp hx)]; norm_num
    rw [h3] at h2
    have := h2.const_sub (∫ x, cut f x ^ 2)
    rw [sub_self] at this
    exact this.const_add _
  rw [add_zero] at h1
  refine ge_of_tendsto h1 ?_
  have hXs : ∀ᶠ m in atTop, ∀ i, X i ∈ Ico 0 (s m) := eventually_all.mpr fun i => by
    filter_upwards [hs'.eventually_gt_atTop (X i)] with m b using ⟨hX i, b⟩
  filter_upwards [hXs] with m hm
  obtain ⟨a1, CL, hCL, l1⟩ := up_patch (cut f) X hv hvS M
  obtain ⟨a2, CR, hCR, l2⟩ := up_patch (cut f) X hs hsS m
  rw [hv0] at a1 hCL
  have h2 := hCL.append hC a1 h0
  have h3 := h2.append hCR (a1.trans h0) a2
  obtain ⟨f1, f2, f3⟩ := patch_fit h.density.integrable hf2 h3 ((a1.trans h0).trans a2) hm
  refine (lineKnotLoss_le _ f1 f2).trans ?_
  rw [f3, h2.lossOf_append hCR, hCL.lossOf_append hC, l1, l2]
  linarith [hT m]

/-! ### The windows -/

/-- M windows from 0 and then windows from c on. -/
def starts (M : ℕ) (c w : ℝ) (i : ℕ) : ℝ := if i < M then 2*i*w else c+2*((i-M:ℕ):ℝ)*w

/-- Sums over a sequence made of two parts. -/
theorem sum_two (M m : ℕ) (g g' : ℕ → ℝ) : ∑ i ∈ Finset.range (M+m),
    (if i < M then g i else g' (i-M)) =
      ∑ i ∈ Finset.range M, g i + ∑ j ∈ Finset.range m, g' j := by
  rw [Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The integrals over the windows add up to at most twice the integrals near 0 and in the tail. -/
theorem windows_le (hu : Integrable u) (hu0 : ∀ x, 0 ≤ u x) {M : ℕ} {b c e w : ℝ} (hb : 0 ≤ b)
    (hw : 0 ≤ w) (hc : b ≤ c) (he : (2*M+1)*w ≤ e) (m : ℕ) :
    ∑ i ∈ Finset.range m, ∫ x in starts M c w i..starts M c w i+3*w, u x ≤
      2*(∫ x in (0:ℝ)..e, u x) + 2*outside u b := by
  have h3w : 0 ≤ 3*w := by positivity
  have he0 : 0 ≤ e := le_trans (by positivity) he
  have hn (x : ℝ) : 0 ≤ ∫ y in x..x+3*w, u y :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) hu0
  have h1 : ∑ i ∈ Finset.range m, ∫ x in starts M c w i..starts M c w i+3*w, u x ≤
      ∑ i ∈ Finset.range (M+m), ∫ x in starts M c w i..starts M c w i+3*w, u x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_left _ _))
      fun i _ _ => hn _
  have h2 := sum_two M m (fun i => ∫ x in 2*i*w..2*i*w+3*w, u x)
    (fun j => ∫ x in c+2*j*w..c+2*j*w+3*w, u x)
  have h3 : ∑ i ∈ Finset.range (M+m), ∫ x in starts M c w i..starts M c w i+3*w, u x =
      ∑ i ∈ Finset.range (M+m), if i < M then ∫ x in 2*i*w..2*i*w+3*w, u x else
        ∫ x in c+2*((i-M:ℕ):ℝ)*w..c+2*((i-M:ℕ):ℝ)*w+3*w, u x :=
    Finset.sum_congr rfl fun i _ => by unfold starts; split_ifs <;> rfl
  rw [h3, h2] at h1
  refine h1.trans (add_le_add ?_ (right_windows hu hu0 hb hw hc m))
  have hv : Integrable ((Ioc 0 e).indicator u) := hu.indicator measurableSet_Ioc
  have h4 := right_windows hv (fun x => indicator_nonneg (fun x _ => hu0 x) x) (b := 0) (c := 0)
    le_rfl hw le_rfl M
  have h5 : outside ((Ioc 0 e).indicator u) 0 = ∫ x in (0:ℝ)..e, u x := by
    rw [outside, neg_zero, intervalIntegral.integral_same, sub_zero,
      integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le he0]
  rw [h5] at h4
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i hi => ?_) h4
  have hi' : (i:ℝ)+1 ≤ M := by exact_mod_cast Finset.mem_range.mp hi
  have h6 : 2*(i:ℝ)*w + 3*w ≤ e := by
    refine le_trans ?_ he
    nlinarith
  rw [zero_add, intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_of_le (by linarith)]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  have h7 : 0 ≤ 2*(i:ℝ)*w := by positivity
  exact (indicator_of_mem (show x ∈ Ioc 0 e from ⟨h7.trans_lt hx.1, hx.2.trans h6⟩) _).symm

end OracleCount.HalfRisk
