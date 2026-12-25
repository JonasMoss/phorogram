module

public import TameBins.NearCut
import Mathlib.Tactic

/-!
# The bins of a window as a partition of [0,1], for every density

`NearD.image`: with cuts at both ends of the window [u,u+w] the bins inside it are, up to four bins,
the image of a partition of [0,1] that is near best for the loss on the window. `NearD.between`:
between two knots the tolerance is that of the fit itself. `unit_to_inside`: the law on [0,1] gives
the law of the bins inside the window.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins
open OracleCount OracleCount.LineCount
open SharpCount (countC countC_pos borelMass_le_one)
variable {f : ℝ → ℝ} {D : Set ℝ} {u w q a b τ κ : ℝ} {n N : ℕ} {X : Fin n → ℝ} {Y : Fin N → ℝ}
  {B P : Bins}

theorem win_sq (h : Win f u w q) : IntervalIntegrable (fun x => f x ^ 2) volume u (u+w) :=
  (h.ac.continuousOn.pow 2).intervalIntegrable

open scoped Classical in
/-- **Cutting at both ends**, and the image of the bins of the window. -/
theorem NearD.image (hB : NearD D f X τ B) (hD : D.OrdConnected) (hf : Density f)
    (h : Win f u w q) (huD : u ∈ D) (hvD : u+w ∈ D) (hκ : 0 ≤ κ) (hu : CutOK univ f X u κ)
    (hv : CutOK univ f X (u+w) κ) :
    ∃ P, FreePartition P ∧
      (∀ C, Patch (fun _ => True) u (u+w) C →
        lossOf f X (onLine u w P) ≤ lossOf f X C + (τ+2*κ)) ∧
      (∀ a, 0 < a → a < 1 → OracleCount.IsKnot P a → OracleCount.IsKnot B (u+w*a)) ∧
      insideBins B u (u+w) ⊆ onLine u w P ∧
      ∀ p : ℝ × ℝ → Prop, (∀ e, p e → 0 < sampleMass X e.1 e.2) →
        |(number p (insideBins B u (u+w)) : ℝ) - number p (onLine u w P)| ≤ 4 := by
  have hw := h.hw
  obtain ⟨B₁, b1, b2, b3, b4, b5, b6, b7⟩ := hB.1.cut hf.integrable hvD hκ hv
  obtain ⟨B₂, c1, c2, c3, c4, c5, c6, c7⟩ := b1.cut hf.integrable huD hκ hu
  have hv2 : OracleCount.IsKnot B₂ (u+w) := c3 _ b2
  have hnear : NearD D f X (τ+2*κ) B₂ := ⟨c1, fun C hC => by linarith [hB.2 C hC]⟩
  obtain ⟨C, hC, hBC⟩ := exists_patch c1.1 (show u ≤ u+w by linarith)
  obtain ⟨P, hP, rfl⟩ := exists_unit hw hC
  have hsub : insideBins B u (u+w) ⊆ insideBins B₂ u (u+w) := fun e he => by
    obtain ⟨g1, g2, g3⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨c6 e (.inr g2) (b6 e (.inl g3) g1), g2, g3⟩
  refine ⟨P, hP, fun E hE => hnear.replace_loss hD hf.integrable (by linarith) (win_sq h) huD hvD
    c2 hv2 hC hBC hE, fun a ha0 ha1 ha => ?_, hsub.trans hBC, fun p hp => ?_⟩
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
    have g2 : number p (insideBins B u (u+w)) ≤ number p (insideBins B₂ u (u+w)) :=
      Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    have g3 : number p (insideBins B₂ u (u+w)) ≤ number p (insideBins B u (u+w)) + 4 := by
      have k1 := (b7 fun e => e ∉ B).1
      have k2 := (c7 fun e => e ∉ B₁).1
      have z (A : Bins) : number (fun e => e ∉ A) A = 0 := by simp [number]
      rw [z] at k1 k2
      have k3 : number p (insideBins B₂ u (u+w)) ≤ (((insideBins B u (u+w)).filter p) ∪
          (B₁.filter (fun e => e ∉ B) ∪ B₂.filter fun e => e ∉ B₁)).card := by
        unfold number
        refine le_trans (le_of_eq (by congr!)) (Finset.card_le_card
          (s := {e ∈ insideBins B₂ u (u+w) | p e}) fun e he => ?_)
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
        obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
        simp only [Finset.mem_union, Finset.mem_filter, insideBins]
        by_cases h5 : e ∈ B₁ <;> by_cases h6 : e ∈ B <;> simp [h2, h3, h4, h5, h6]
      have k4 := Finset.card_union_le ((insideBins B u (u+w)).filter p)
        (B₁.filter (fun e => e ∉ B) ∪ B₂.filter fun e => e ∉ B₁)
      have k5 := Finset.card_union_le (B₁.filter (fun e => e ∉ B)) (B₂.filter fun e => e ∉ B₁)
      have e1 : (B₁.filter (fun e => e ∉ B)).card = number (fun e => e ∉ B) B₁ := by
        unfold number; congr!
      have e2 : (B₂.filter (fun e => e ∉ B₁)).card = number (fun e => e ∉ B₁) B₂ := by
        unfold number; congr!
      have e3 : ((insideBins B u (u+w)).filter p).card = number p (insideBins B u (u+w)) := by
        unfold number; congr!
      omega
    rw [g1]
    have g2' : (number p (insideBins B u (u+w)) : ℝ) ≤ number p (insideBins B₂ u (u+w)) := by
      exact_mod_cast g2
    have g3' : (number p (insideBins B₂ u (u+w)) : ℝ) ≤ number p (insideBins B u (u+w)) + 4 := by
      exact_mod_cast g3
    rw [abs_le]; constructor <;> linarith

/-- **Near optimality between two knots** in the unit scale. B is near best, and the patch contains
the bins of B between the knots. -/
theorem NearD.between (hB : NearD D f X τ B) (hD : D.OrdConnected) (hf : Density f)
    (h : Win f u w q) (huD : u ∈ D) (hvD : u+w ∈ D) (hS : SubSample X Y u w) (hn : 0 < n)
    (hN : 0 < N) (hP : FreePartition P) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hPa : OracleCount.IsKnot P a) (hPb : OracleCount.IsKnot P b)
    (hBa : OracleCount.IsKnot B (u+w*a)) (hBb : OracleCount.IsKnot B (u+w*b))
    (hBP : insideBins B (u+w*a) (u+w*b) ⊆ onLine u w P) :
    NearBetween (fun x => q*n/N*unitFun f u w q x) Y P a b ((n/N:ℝ)^2*w*τ) := by
  have hw := h.hw
  have hP' := hP.inside_patch ha hb hPa hPb
  have i1 : u ≤ u+w*a := by have := mul_nonneg hw.le ha; linarith
  have i2 : u+w*a ≤ u+w*b := by gcongr
  have i3 : u+w*b ≤ u+w := by nlinarith
  refine ⟨hPa, hPb, fun E hE => h.near_patch hS hn hN ha hb hP' (fun E' hE' => ?_) hE⟩
  refine hB.replace_loss hD hf.integrable i2 ((win_sq h).mono_set ?_)
    (hD.out huD hvD ⟨i1, i2.trans i3⟩) (hD.out huD hvD ⟨i1.trans i2, i3⟩) hBa hBb
    (hP'.affine u hw) (fun e he => ?_) hE'
  · rw [uIcc_of_le i2, uIcc_of_le (by linarith)]; exact Icc_subset_Icc i1 i3
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (hBP he)
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp he
  dsimp only at h1 h2
  exact (mem_onLine hw).mpr (Finset.mem_filter.mpr ⟨hd,
    le_of_mul_le_mul_left (by linarith : w*a ≤ w*d.1) hw,
    le_of_mul_le_mul_left (by linarith : w*d.2 ≤ w*b) hw⟩)

/-- From the unit scale to the bins inside the window. -/
theorem unit_to_inside (h : Win f u w q)
    (hS : SubSample X (sub u w (inside X (Ico u (u+w))) X) u w) {ε₁ ε η : ℝ} {K : ℕ} (hn : 0 < n)
    (hN : 0 < tally X (Ico u (u+w))) (hP : FreePartition P)
    (hη : |(tally X (Ico u (u+w)) : ℝ)/(n*q) - 1| ≤ η)
    (hηε : countC*(∫ x in u..u+w, rate f x)*η ≤ ε₁) (hI : 0 ≤ countC*∫ x in u..u+w, rate f x)
    (hε : 3*ε₁ + 4/(n:ℝ)^(2/3:ℝ) ≤ ε)
    (hnum : ∀ p : ℝ × ℝ → Prop, (∀ e, p e → 0 < sampleMass X e.1 e.2) →
        |(number p (insideBins B u (u+w)) : ℝ) - number p (onLine u w P)| ≤ 4)
    (hε₁ : 0 ≤ ε₁)
    (hU : UnitLaw (unitFun f u w q) ε₁ K (sub u w (inside X (Ico u (u+w))) X) P) :
    InsideLaw f u w ε K X B := by
  have hq := h.hq
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hNle : tally X (Ico u (u+w)) ≤ n := by
    unfold tally; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  set N := tally X (Ico u (u+w)) with hNdef
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨o1, o2⟩ := counts_onLine h.hw hS hn hN hP
  unfold InsideLaw
  set R := (n:ℝ)^(2/3:ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos hn' _
  have hRN : (N:ℝ)^(2/3:ℝ) ≤ R := Real.rpow_le_rpow hN'.le (by exact_mod_cast hNle) (by norm_num)
  obtain ⟨u1, u2⟩ := hU
  have hεR : 3*ε₁*R + 4 ≤ ε*R := by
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
  have e1 : countC*(∫ x in (0:ℝ)..1, LineCount.rate (unitFun f u w q) x)*(N:ℝ)^(2/3:ℝ) =
      countC*(∫ x in u..u+w, rate f x)*((N:ℝ)/(n*q))^(2/3:ℝ)*R := by
    rw [h.rate, Real.div_rpow hN'.le (by positivity), Real.mul_rpow hn'.le hq.le,
      Real.rpow_neg hq.le]
    have : 0 < q^(2/3:ℝ) := Real.rpow_pos_of_pos hq _
    change _ = _*(_/(R*_))*R
    change countC*(_*∫ x in u..u+w, rate f x)*_ = _
    field_simp
  rw [e1] at u1
  have e2 : |countC*(∫ x in u..u+w, rate f x)*((N:ℝ)/(n*q))^(2/3:ℝ)*R -
      countC*(∫ x in u..u+w, rate f x)*R| ≤ ε₁*R := by
    rw [show ∀ c x : ℝ, c*x*R - c*R = c*(x-1)*R from fun _ _ => by ring, abs_mul, abs_mul,
      abs_of_nonneg hI, abs_of_pos hR]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ hηε) hR.le
    exact mul_le_mul_of_nonneg_left ((rpow_near_one (by positivity)).trans hη) hI
  set L := countC*(∫ x in u..u+w, rate f x)*R
  have e3 : |(occupied (sub u w (inside X (Ico u (u+w))) X) P : ℝ) - L| ≤ 2*ε₁*R := by
    rw [abs_le] at *
    constructor <;> linarith [u1.1, u1.2, e2.1, e2.2]
  constructor
  · rw [abs_le] at *
    constructor <;> linarith [n1.1, n1.2, e3.1, e3.2]
  · intro k hk
    have n2 := hnum (fun e => (n:ℝ)*sampleMass X e.1 e.2 = (k+1:ℕ)) fun e he => by
      have h1 : (0:ℝ) < n*sampleMass X e.1 e.2 := by rw [he]; positivity
      exact pos_of_mul_pos_right h1 hn'.le
    rw [← size_number, ← size_number, o2] at n2
    have n3 := u2 k hk
    have b1 := borelMass_le_one (k := k+1) (by omega)
    have b0 := borelMass_nonneg (k+1)
    have n4 : |borelMass (k+1)*(occupied (sub u w (inside X (Ico u (u+w))) X) P : ℝ) -
        borelMass (k+1)*L| ≤ 2*ε₁*R := by
      rw [← mul_sub, abs_mul, abs_of_nonneg b0]
      exact (mul_le_of_le_one_left (abs_nonneg _) b1).trans e3
    rw [abs_le] at *
    constructor <;> linarith [n2.1, n2.2, n3.1, n3.2, n4.1, n4.2]

end TameBins
