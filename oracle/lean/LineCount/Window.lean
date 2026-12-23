module

public import LineCount.Image
import Mathlib.Tactic

/-! # The law in a window

`H1On.window_law`: for a window [u,u+w] of positive mass the number of occupied bins and the numbers
of bins with k observations agree with the limits for the window, up to ε n^{2/3} and the number of
bins that meet the complement of the window. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.LineCount
open GeneralPilot SharpRisk SharpCount
variable {f : ℝ → ℝ} {J : Set ℝ} {u w q v τ : ℝ} {n N : ℕ} {X : Fin n → ℝ} {B : Bins}

/-- A left end: the least point of J, or a point where f is not constant to the right. -/
def LeftEnd (J : Set ℝ) (f : ℝ → ℝ) (u : ℝ) : Prop :=
  (∀ x ∈ J, u ≤ x) ∨
    (∃ ρ : ℝ, 0 < ρ ∧ u-ρ ∈ J) ∧ ∀ d > 0, ∃ x ∈ Icc u (u+d), f x ≠ f u

/-- A right end: f is not constant to the left. -/
def RightEnd (f : ℝ → ℝ) (v : ℝ) : Prop := ∀ d > 0, ∃ x ∈ Icc (v-d) v, f x ≠ f v

/-- The law up to the bins that meet the complement of the window. -/
def WindowLaw (f : ℝ → ℝ) (u w ε : ℝ) (K : ℕ) (X : Fin n → ℝ) (B : Bins) : Prop :=
  |(occupied X B : ℝ) - countC*(∫ x in u..u+w, rate f x)*(n:ℝ)^(2/3:ℝ)| ≤
      ε*(n:ℝ)^(2/3:ℝ) + meets X B (Ico u (u+w))ᶜ ∧
    ∀ k < K, |(sizeCount X B (k+1) : ℝ) - borelMass (k+1)*occupied X B| ≤
      ε*(n:ℝ)^(2/3:ℝ) + 2*meets X B (Ico u (u+w))ᶜ

/-- Cutting at both ends, and the image of the bins of the window. -/
theorem NearIn.image {κ : ℝ} (hB : NearIn J f X τ B) (h1 : H1On J f) (h : Win f u w q)
    (huJ : u ∈ J) (hκ : 0 ≤ κ) (hu : (∀ x ∈ J, u ≤ x) ∨ CutOK J f X u κ)
    (hv : CutOK J f X (u+w) κ) :
    ∃ P, FreePartition P ∧
      (∀ D, Patch (fun _ => True) u (u+w) D →
        lossOf f X (onLine u w P) ≤ lossOf f X D + (τ+2*κ)) ∧
      (∀ a, 0 < a → a < 1 → OracleCount.IsKnot P a → OracleCount.IsKnot B (u+w*a)) ∧
      insideBins B u (u+w) ⊆ onLine u w P ∧
      ∀ p : ℝ × ℝ → Prop, (∀ e, p e → 0 < sampleMass X e.1 e.2) →
        |(number p B : ℝ) - number p (onLine u w P)| ≤ 8 + meets X B (Ico u (u+w))ᶜ := by
  have hJ := h1.upper
  have hf := h1.density.integrable
  have hf2 := h1.density.sq
  have hw := h.hw
  obtain ⟨B₁, b1, b2, b3, b4, b5, b6, b7⟩ := cut_fit hB.1 hJ hf hf2 hκ hv
  -- the left end
  obtain ⟨B₂, c1, c2, c3, c4, c5, c6, c7⟩ : ∃ B', FitIn J X B' ∧ OracleCount.IsKnot B' u ∧
      (∀ x, OracleCount.IsKnot B₁ x → OracleCount.IsKnot B' x) ∧
      (∀ x, x ≠ u → OracleCount.IsKnot B' x → OracleCount.IsKnot B₁ x) ∧
      lineLoss f X B' ≤ lineLoss f X B₁ + κ ∧ (∀ e ∈ B₁, e.2 ≤ u ∨ u ≤ e.1 → e ∈ B') ∧
      ∀ p : ℝ × ℝ → Prop, number p B' ≤ number p B₁ + 2 ∧ number p B₁ ≤ number p B' + 2 := by
    rcases hu with hu | hu
    · exact ⟨B₁, b1, fun e he hlt => ((hu _ (b1.2 e he)).not_gt hlt).elim, fun _ h => h,
        fun _ _ h => h, by linarith, fun _ h _ => h, fun p => ⟨by omega, by omega⟩⟩
    · exact cut_fit b1 hJ hf hf2 hκ hu
  have hv2 : OracleCount.IsKnot B₂ (u+w) := c3 _ b2
  have hnear : NearIn J f X (τ+2*κ) B₂ := ⟨c1, fun D hD => by linarith [hB.2 D hD]⟩
  obtain ⟨C, hC, hBC⟩ := exists_patch c1.1 (show u ≤ u+w by linarith)
  obtain ⟨P, hP, rfl⟩ := exists_unit hw hC
  have hsub : insideBins B u (u+w) ⊆ insideBins B₂ u (u+w) := fun e he => by
    obtain ⟨g1, g2, g3⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨c6 e (b6 e g1 (.inl g3)) (.inr g2), g2, g3⟩
  refine ⟨P, hP, fun D hD => hnear.replace hJ hf hf2 (by linarith) huJ c2 hv2 hC hBC hD,
    fun a ha0 ha1 ha => ?_, hsub.trans hBC, fun p hp => ?_⟩
  · have e1 : u < u+w*a := by have := mul_pos hw ha0; linarith
    have e2 : u+w*a < u+w := by nlinarith
    exact b4 _ e2.ne (c4 _ e1.ne' (knot_of_patch c2 hv2 hBC e1 e2 (knot_onLine hw ha)))
  · have g1 : number p (onLine u w P) = number p (insideBins B₂ u (u+w)) := by
      unfold number
      congr 1
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨x, y⟩ => ⟨(occupied_patch c1.1 c2 hv2 hC hBC (hp e y)).mp x, y⟩,
        fun ⟨x, y⟩ => ⟨hBC x, y⟩⟩
    obtain ⟨g2, g3⟩ := number_outside c2 hv2 hp
    have g4 := b7 p
    have g5 := c7 p
    have g6 : meets X B₂ (Ico u (u+w))ᶜ ≤ meets X B (Ico u (u+w))ᶜ + 4 := by
      rw [meets_eq_number, meets_eq_number]
      have := (b7 fun e => ∃ i, X i ∈ Ico e.1 e.2 ∧ X i ∈ (Ico u (u+w))ᶜ).1
      have := (c7 fun e => ∃ i, X i ∈ Ico e.1 e.2 ∧ X i ∈ (Ico u (u+w))ᶜ).1
      omega
    rw [g1]
    have g7 : number p B ≤ number p (insideBins B₂ u (u+w)) + (8 + meets X B (Ico u (u+w))ᶜ) := by
      omega
    have g8 : number p (insideBins B₂ u (u+w)) ≤ number p B + (8 + meets X B (Ico u (u+w))ᶜ) := by
      omega
    have g7' : (number p B : ℝ) ≤ number p (insideBins B₂ u (u+w)) +
      (8 + meets X B (Ico u (u+w))ᶜ) := by exact_mod_cast g7
    have g8' : (number p (insideBins B₂ u (u+w)) : ℝ) ≤ number p B +
      (8 + meets X B (Ico u (u+w))ᶜ) := by exact_mod_cast g8
    rw [abs_le]; constructor <;> linarith

theorem rpow_near_one {x : ℝ} (hx : 0 ≤ x) : |x^(2/3:ℝ) - 1| ≤ |x - 1| := by
  rcases le_total x 1 with h | h
  · have h1 : x ≤ x^(2/3:ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_ge' hx h (by norm_num) (show (2/3:ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have h2 : x^(2/3:ℝ) ≤ 1 := Real.rpow_le_one hx h (by norm_num)
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have h1 : x^(2/3:ℝ) ≤ x := by
      have := Real.rpow_le_rpow_of_exponent_le h (show (2/3:ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    have h2 : 1 ≤ x^(2/3:ℝ) := Real.one_le_rpow h (by norm_num)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

theorem sqDist_mul (c : ℝ) (φ : ℝ → ℝ) :
    sqDist (fun x => c*φ x) φ = (c-1)^2*∫ x in (0:ℝ)..1, φ x ^ 2 := by
  rw [sqDist, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ => by ring

/-- From the unit scale to the line. -/
theorem unit_to_line (h : Win f u w q) (hS : SubSample X (sub u w (inside X (Ico u (u+w))) X) u w)
    {P : Bins} {ε₁ ε η : ℝ} {K : ℕ} (hn : 0 < n)
    (hN : 0 < tally X (Ico u (u+w))) (hP : FreePartition P)
    (hη : |(tally X (Ico u (u+w)) : ℝ)/(n*q) - 1| ≤ η)
    (hηε : countC*(∫ x in u..u+w, rate f x)*η ≤ ε₁) (hI : 0 ≤ countC*∫ x in u..u+w, rate f x)
    (hε : 2*ε₁ + 16/(n:ℝ)^(2/3:ℝ) ≤ ε)
    (hnum : ∀ p : ℝ × ℝ → Prop, (∀ e, p e → 0 < sampleMass X e.1 e.2) →
        |(number p B : ℝ) - number p (onLine u w P)| ≤ 8 + meets X B (Ico u (u+w))ᶜ)
    (hε₁ : 0 ≤ ε₁)
    (hU : UnitLaw (unitFun f u w q) ε₁ K (sub u w (inside X (Ico u (u+w))) X) P) :
    WindowLaw f u w ε K X B := by
  have hq := h.hq
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hNle : tally X (Ico u (u+w)) ≤ n := by
    unfold tally; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  set N := tally X (Ico u (u+w)) with hNdef
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨o1, o2⟩ := counts_onLine h.hw hS hn hN hP
  have o3 := o2
  set R := (n:ℝ)^(2/3:ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos hn' _
  have hRN : (N:ℝ)^(2/3:ℝ) ≤ R := Real.rpow_le_rpow hN'.le (by exact_mod_cast hNle) (by norm_num)
  obtain ⟨u1, u2⟩ := hU
  have hεR : 2*ε₁*R + 16 ≤ ε*R := by
    have := mul_le_mul_of_nonneg_right hε hR.le
    rw [add_mul, div_mul_cancel₀ _ hR.ne'] at this
    exact this
  have hb1 := mul_le_mul_of_nonneg_left hRN hε₁
  have hb0 := mul_nonneg hε₁ hR.le
  have n1 := hnum (fun e => 0 < sampleMass X e.1 e.2) fun _ h => h
  rw [← occupied_number, ← occupied_number, o1] at n1
  change |(occupied (sub u w (inside X (Ico u (u+w))) X) P : ℝ) - _*(N:ℝ)^(2/3:ℝ)| ≤
    _*(N:ℝ)^(2/3:ℝ) at u1
  change ∀ k < K, _ ≤ _*(N:ℝ)^(2/3:ℝ) at u2
  constructor
  · have e1 : countC*(∫ x in (0:ℝ)..1, rate (unitFun f u w q) x)*(N:ℝ)^(2/3:ℝ) =
        countC*(∫ x in u..u+w, rate f x)*((N:ℝ)/(n*q))^(2/3:ℝ)*R := by
      rw [h.rate, Real.div_rpow hN'.le (by positivity), Real.mul_rpow hn'.le hq.le,
        Real.rpow_neg hq.le]
      have : 0 < q^(2/3:ℝ) := Real.rpow_pos_of_pos hq _
      change _ = _*(_/(R*_))*R
      field_simp
    rw [e1] at u1
    have e2 : |countC*(∫ x in u..u+w, rate f x)*((N:ℝ)/(n*q))^(2/3:ℝ)*R -
        countC*(∫ x in u..u+w, rate f x)*R| ≤ ε₁*R := by
      rw [show ∀ c x : ℝ, c*x*R - c*R = c*(x-1)*R from fun _ _ => by ring, abs_mul, abs_mul,
        abs_of_nonneg hI, abs_of_pos hR]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hηε) hR.le
      exact mul_le_mul_of_nonneg_left ((rpow_near_one (by positivity)).trans hη) hI
    rw [abs_le] at *
    constructor <;> linarith [n1.1, n1.2, u1.1, u1.2, e2.1, e2.2]
  · intro k hk
    have n2 := hnum (fun e => (n:ℝ)*sampleMass X e.1 e.2 = (k+1:ℕ)) fun e he => by
      have h1 : (0:ℝ) < n*sampleMass X e.1 e.2 := by rw [he]; positivity
      exact pos_of_mul_pos_right h1 hn'.le
    rw [← size_number, ← size_number, o2] at n2
    have n3 := u2 k hk
    have b1 := borelMass_le_one (k := k+1) (by omega)
    have b0 := borelMass_nonneg (k+1)
    have n4 : |borelMass (k+1)*(occupied X B : ℝ) - borelMass (k+1)*
        occupied (sub u w (inside X (Ico u (u+w))) X) P| ≤ 8 + meets X B (Ico u (u+w))ᶜ := by
      rw [← mul_sub, abs_mul, abs_of_nonneg b0]
      exact (mul_le_of_le_one_left (abs_nonneg _) b1).trans n1
    rw [abs_le] at *
    constructor <;> linarith [n2.1, n2.2, n3.1, n3.2, n4.1, n4.2]

set_option maxHeartbeats 400000 in
/-- **The law in a window.** -/
theorem H1On.window_law (h : H1On J f) (huJ : u ∈ J) (hu : LeftEnd J f u) (hw : 0 < w)
    (hv : RightEnd f (u+w)) (hq : 0 < ∫ x in u..u+w, f x) {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    LWHP f fun _ X => ∃ τ : ℝ, 0 < τ ∧ ∀ B, NearIn J f X τ B → WindowLaw f u w ε K X B := by
  have hW := h.win huJ hw hq
  set q := ∫ x in u..u+w, f x
  have hf := h.density
  set φ := unitFun f u w q with hφdef
  have hφ := hW.h1
  have hJ := h.upper
  refine LWHP.of_mostly fun δ hδ => ?_
  have hI : 0 ≤ countC*∫ x in u..u+w, rate f x := mul_nonneg countC_pos.le
    (intervalIntegral.integral_nonneg_of_forall (by linarith) fun x =>
      Real.rpow_nonneg (mul_nonneg (hf.nonneg x) (abs_nonneg _)) _)
  let ε₁ := ε/4
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨d, e, hd, hd1, he, hlaw⟩ := unit_law hφ hε₁ (show 0 < δ/16 by positivity) K
  obtain ⟨M, hM, hbud⟩ := budget_tight hφ (show 0 < δ/16 by positivity)
  obtain ⟨ε₀, hε₀, hexc⟩ := excess_of_near hφ hM he
  let F := ∫ x in (0:ℝ)..1, φ x ^ 2
  have hF : 0 ≤ F := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  -- the ends
  have hval (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ext φ x = w/q*f (u+w*x) := ext_eq hx
  have hwq : w/q ≠ 0 := by positivity
  obtain ⟨ρ₂, hρ₂, hend₂⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ c : ℝ, ρ ≤ ∫ x in (1-d)..1, (c - ext φ x)^2 := by
    refine nonconst_pos hφ.dens.cont (by linarith) ?_
    obtain ⟨x, hx, hne⟩ := hv (w*d) (by positivity)
    refine ⟨(x-u)/w, ⟨?_, ?_⟩, 1, ⟨by linarith, le_rfl⟩, ?_⟩
    · rw [le_div_iff₀ hw]; linarith [hx.1]
    · rw [div_le_iff₀ hw]; linarith [hx.2]
    · have h1 : 0 ≤ (x-u)/w := by
        rw [le_div_iff₀ hw]
        have : w*d ≤ w*1 := by gcongr; linarith
        linarith [hx.1]
      have h2 : (x-u)/w ≤ 1 := by rw [div_le_iff₀ hw]; linarith [hx.2]
      rw [hval _ ⟨h1, h2⟩, hval _ ⟨zero_le_one, le_rfl⟩, mul_one,
        show u+w*((x-u)/w) = x by field_simp; ring]
      exact fun h3 => hne (mul_left_cancel₀ hwq h3)
  obtain ⟨ρ₁, hρ₁, hend₁⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ((∀ x ∈ J, u ≤ x) ∨
      ∀ c : ℝ, ρ ≤ ∫ x in (0:ℝ)..d, (c - ext φ x)^2) := by
    rcases hu with hu | ⟨-, hu⟩
    · exact ⟨1, one_pos, .inl hu⟩
    obtain ⟨ρ, hρ, h1⟩ := nonconst_pos hφ.dens.cont hd (by
      obtain ⟨x, hx, hne⟩ := hu (w*d) (by positivity)
      have h1 : 0 ≤ (x-u)/w := by rw [le_div_iff₀ hw]; linarith [hx.1]
      have h2 : (x-u)/w ≤ d := by rw [div_le_iff₀ hw]; linarith [hx.2]
      refine ⟨(x-u)/w, ⟨h1, h2⟩, 0, ⟨le_rfl, hd.le⟩, ?_⟩
      rw [hval _ ⟨h1, h2.trans (by linarith)⟩, hval _ ⟨le_rfl, zero_le_one⟩, mul_zero, add_zero,
        show u+w*((x-u)/w) = x by field_simp; ring]
      exact fun h3 => hne (mul_left_cancel₀ hwq h3))
    exact ⟨ρ, hρ, .inr h1⟩
  -- the cuts
  let κ := ε₀*q^2/(16*w)
  have hκ : 0 < κ := by positivity
  have c1 : LWHP f fun n X => CutOK J f X (u+w) (κ/cube n^2) :=
    h.cut_cheap hw (by simpa using huJ) hκ
  have c2 : LWHP f fun n X => (∀ x ∈ J, u ≤ x) ∨ CutOK J f X u (κ/cube n^2) := by
    rcases hu with hu | ⟨⟨ρ, hρ, hu⟩, -⟩
    · exact LWHP.of_ae fun n => ae_of_all _ fun X => .inl hu
    · exact (h.cut_cheap hρ hu hκ).transfer (Eventually.of_forall fun n X hX => .inr hX)
  -- the numbers of observations
  let η := min (1/2) (ε₁/(countC*(∫ x in u..u+w, rate f x)+1))
  have hη : 0 < η := by positivity
  have hηε : countC*(∫ x in u..u+w, rate f x)*η ≤ ε₁ := by
    have h1 : η ≤ ε₁/(countC*(∫ x in u..u+w, rate f x)+1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    ((cube_atTop.eventually_ge_atTop 1).and ((cube_atTop.eventually_ge_atTop (32*F/(δ*ε₀))).and
      ((cube_atTop.eventually_gt_atTop ((M+e)/ρ₁)).and
        (cube_atTop.eventually_gt_atTop ((M+e)/ρ₂))))))
  have hδ8 : 0 < δ/8 := by positivity
  have hunit := hW.transfer hf hδ8 (hlaw.and (Mostly.of_bad (P := Budget φ M) hbud))
    (by positivity)
  refine (hunit.and ((hW.count hf hδ8).and ((hW.count_large hf hδ8 N₀).and ((c1.mostly hδ8).and
    (c2.mostly hδ8) hδ8.le hδ8.le) hδ8.le (by positivity)) hδ8.le (by positivity))
      (by positivity) (by positivity)).transfer (by linarith) ?_
  have hnq : Tendsto (fun n : ℕ => (n:ℝ)*q) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hq
  filter_upwards [eventually_gt_atTop 0, hnq.eventually_ge_atTop (16/(δ*η^2)),
    cube_atTop.eventually_ge_atTop 1, (((tendsto_pow_atTop two_ne_zero).comp
      cube_atTop).eventually_ge_atTop (32/ε))] with n hn hnη hT1 hTε X
    ⟨⟨g1, g2⟩, g3, g4, g5, g6⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 0 < cube n := by linarith
  have hnq0 : 0 < n*q := by positivity
  have hS := sub_subSample X u hw
  set N := (inside X (Ico u (u+w))).card with hNdef
  have hNt : tally X (Ico u (u+w)) = N := rfl
  rw [hNt] at g3 g4
  set Y := sub u w (inside X (Ico u (u+w))) X
  obtain ⟨t0, t1, t2, t3, t4⟩ := hN₀ N g4
  have hN' : (0:ℝ) < N := by exact_mod_cast t0
  have hNn : (N:ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hTN : 0 < cube N := by linarith
  -- N is close to nq
  have r1 : ((N:ℝ) - n*q)^2 ≤ 16*(n*q)/δ := g3.trans_eq (by field_simp; ring)
  have r2 : |(N:ℝ)/(n*q) - 1| ≤ η := by
    rw [show (N:ℝ)/(n*q) - 1 = (N - n*q)/(n*q) by field_simp]
    refine abs_le_of_sq_le_sq ?_ hη.le
    rw [div_pow, div_le_iff₀ (by positivity)]
    refine r1.trans ?_
    rw [div_le_iff₀ (by positivity)] at hnη
    rw [div_le_iff₀ hδ]
    nlinarith [mul_le_mul_of_nonneg_left hnη hnq0.le]
  have r3 : |(N:ℝ)/(n*q) - 1| ≤ 1/2 := r2.trans (min_le_left _ _)
  rw [abs_le, div_sub_one hnq0.ne', div_le_div_iff₀ hnq0 two_pos,
    neg_le_iff_add_nonneg, div_add_div _ _ hnq0.ne' two_ne_zero, le_div_iff₀ (by positivity)] at r3
  have hlo : n*q/2 ≤ N := by linarith [r3.1]
  have hhi : (N:ℝ) ≤ 2*(n*q) := by linarith [r3.2]
  -- the tolerance
  let W := (n/N:ℝ)^2*w
  have hWp : 0 < W := by positivity
  let τ := min (κ/cube n^2) (1/((N:ℝ)^3*W+1))
  have hτ : 0 < τ := by positivity
  refine ⟨τ, hτ, fun B hB => ?_⟩
  obtain ⟨P, p1, p2, p3, p4, p5⟩ := hB.image h hW huJ (by positivity) g6 g5
  have hpilot := hW.pilot_near hS hn t0 p1 p2
  change PilotNear (fun x => q*n/N*φ x) Y P (W*(τ+2*(κ/cube n^2))) at hpilot
  -- the excess
  have hcubeN : cube N^2 ≤ cube n^2 := by
    refine pow_le_pow_left₀ hTN.le ?_ 2
    exact Real.rpow_le_rpow hN'.le hNn (by norm_num)
  have hexcess : Excess φ Y P e := by
    refine hexc N Y t1 g2 _ P _ ((h1_memLp hφ).const_mul _) (by positivity) hpilot ?_ ?_
    · rw [sqDist_mul]
      have s1 : (q*n/N-1)^2 ≤ 32/(δ*N) := by
        rw [show q*n/N-1 = -((N:ℝ) - n*q)/N by field_simp; ring, div_pow, neg_sq,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have s2 : 16*(n*q)/δ ≤ 32*N/δ := by gcongr ?_/_; linarith
        calc _ ≤ 32*N/δ*(δ*N) := by gcongr; exact r1.trans s2
          _ = _ := by field_simp
      calc cube N^2*((q*n/N-1)^2*F) ≤ cube N^2*(32/(δ*N)*F) := by gcongr
        _ = 32*F/δ/cube N := by rw [← cube_pow N]; field_simp
        _ ≤ ε₀ := by
          rw [div_le_iff₀ (by positivity)] at t2
          rw [div_div, div_le_iff₀ (by positivity)]; linarith
    · have s1 : (n/N:ℝ)^2 ≤ 4/q^2 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_self_le_mul_self (by positivity) hlo]
      have s2 : τ ≤ κ/cube n^2 := min_le_left _ _
      calc cube N^2*(W*(τ+2*(κ/cube n^2))) ≤ cube n^2*(4/q^2*w*(κ/cube n^2+2*(κ/cube n^2))) := by
            simp only [W]; gcongr
        _ = 12*w*κ/q^2 := by field_simp; ring
        _ = 3/4*ε₀ := by simp only [κ]; field_simp; ring
        _ ≤ ε₀ := by linarith
  -- the loss is small
  have hloss : cube N^2*histLoss φ Y P ≤ M+e := by
    have s1 : (N:ℝ)*histLoss φ Y P ≤ N*oracleLoss φ Y + e*cube N := hexcess.2
    have s2 := g2.1
    have s3 : cube N*(cube N^2*histLoss φ Y P) ≤ cube N*(M+e) := by
      calc _ = cube N^3*histLoss φ Y P := by ring
        _ = (N:ℝ)*histLoss φ Y P := by rw [cube_pow]
        _ ≤ _ := by linarith
    exact le_of_mul_le_mul_left s3 hTN
  have hsmall {ρ : ℝ} (hρ : 0 < ρ) (ht : (M+e)/ρ < cube N) : histLoss φ Y P < ρ := by
    rw [div_lt_iff₀ hρ] at ht
    have s1 : cube N ≤ cube N^2 := le_self_pow₀ t1 two_ne_zero
    have s2 : cube N*ρ ≤ cube N^2*ρ := by gcongr
    exact lt_of_mul_lt_mul_left (by linarith : cube N^2*histLoss φ Y P < cube N^2*ρ)
      (by positivity)
  obtain ⟨b, hb1, hb2, hPb⟩ := last_knot hφ p1 hd (by linarith) hend₂ (hsmall hρ₂ t4)
  have hBb := p3 b (by linarith) hb2 hPb
  obtain ⟨a, ha0, ha1, hPa, hBa⟩ : ∃ a, 0 ≤ a ∧ a ≤ d ∧ OracleCount.IsKnot P a ∧
      OracleCount.IsKnot B (u+w*a) := by
    rcases hend₁ with h1 | h1
    · refine ⟨0, le_rfl, hd.le, fun e he hlt => ((p1.proper e he).1.not_gt hlt).elim, ?_⟩
      rw [mul_zero, add_zero]
      exact fun e he hlt => ((h1 _ (hB.1.2 e he)).not_gt hlt).elim
    · obtain ⟨a, a1, a2, a3⟩ := first_knot hφ p1 hd (by linarith) h1 (hsmall hρ₁ t3)
      exact ⟨a, a1.le, a2, a3, p3 a a1 (by linarith) a3⟩
  have hbet := hB.between hJ hf hW huJ hS hn t0 p1 ha0 (by linarith) hb2.le hPa hPb hBa hBb
    (fun e he => p4 (by
      obtain ⟨x1, x2, x3⟩ := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨x1, le_trans ?_ x2, x3.trans ?_⟩
      · have := mul_nonneg hw.le ha0; linarith
      · nlinarith))
  have hlawP := g1 P ⟨hexcess, q*n/N, a, b, W*τ, ?_, ?_, ha0, ha1, hb1, hb2.le, ?_, hbet⟩
  · refine unit_to_line hW hS hn t0 p1 r2 hηε hI ?_ p5 hε₁.le hlawP
    rw [cube_sq]
    have s1 : 16/cube n^2 ≤ ε/2 := by
      have s2 : 32/ε ≤ cube n^2 := hTε
      rw [div_le_iff₀ hε] at s2
      rw [div_le_iff₀ (by positivity)]; linarith
    simp only [ε₁]; linarith
  · rw [div_le_div_iff₀ two_pos hN']; linarith
  · rw [div_le_iff₀ hN']; linarith
  · have s1 : τ ≤ 1/((N:ℝ)^3*W+1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at s1
    linarith

end OracleCount.LineCount
