module

public import LineCount.Mesh
public import LineUpper.Uniform
public import LineUpper.Local
import Mathlib.Tactic

/-! # The number of bins in an interval where f is monotone

`NearIn.count`: a deterministic bound from the best comparison loss. `flat_piece`: if f is monotone
on an interval of mass q and changes by a factor of at most two there, then the mean number of bins
that meet the interval is at most C (nq)^{2/3}, with a universal constant C. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace OracleCount.LineCount
open GeneralPilot SharpRisk SharpCount
variable {f : ℝ → ℝ} {J : Set ℝ} {u w q τ a b : ℝ} {n N : ℕ} {X : Fin n → ℝ} {Y : Fin N → ℝ}
  {B P : Bins}

/-- The losses for two functions. -/
theorem loss_change {g₁ g₂ : ℝ → ℝ} (h₁ : Continuous g₁) (h₂ : Continuous g₂)
    (Y : Fin N → ℝ) (hab : a ≤ b) (hP : Patch (fun _ => True) a b P) :
    lossOf g₁ Y P ≤ 2*lossOf g₂ Y P + 2*∫ x in a..b, (g₁ x - g₂ x)^2 := by
  have hi : IntervalIntegrable (fun x => (g₁ x - g₂ x)^2) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← hP.sum_integral hab hi]
  unfold lossOf
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  rw [binLossOf, binLossOf, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
  · refine intervalIntegral.integral_mono_on (hP.proper e he).2.1.le ?_ ?_ fun x _ => ?_
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · nlinarith [sq_nonneg ((g₂ x - sampleHeight Y e.1 e.2) - (g₁ x - g₂ x))]
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Local optimality in the unit scale, for the density itself. -/
theorem NearIn.unit (hB : NearIn J f X τ B) (hJ : IsUpperSet J) (hf : SquareDensity f)
    (h : Win f u w q) (huJ : u ∈ J) (hS : SubSample X Y u w) (hn : 0 < n) (hN : 0 < N)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hBa : IsKnot B (u+w*a)) (hBb : IsKnot B (u+w*b)) :
    ∃ P, Patch (fun _ => True) a b P ∧ insideBins B (u+w*a) (u+w*b) ⊆ onLine u w P ∧
      ∀ D, Patch (fun _ => True) a b D →
        lossOf (ext (unitFun f u w q)) Y P ≤ 4*lossOf (ext (unitFun f u w q)) Y D +
          (6*(q*n/N-1)^2*(∫ x in (0:ℝ)..1, ext (unitFun f u w q) x^2) + 2*((n/N:ℝ)^2*w*τ)) := by
  have hw := h.hw
  have hlt : u+w*a < u+w*b := by gcongr
  obtain ⟨C, hC, hBC⟩ := exists_patch hB.1.1 hlt.le
  have h1 := hC.affine (-u/w) (inv_pos.mpr hw)
  have e1 (x : ℝ) : -u/w + w⁻¹*x = (x-u)/w := by field_simp; ring
  have e2 (x : ℝ) : (u+w*x-u)/w = x := by field_simp; ring
  have e3 (x : ℝ) : u+w*((x-u)/w) = x := by field_simp; ring
  simp only [e1, e2] at h1
  have hPC : onLine u w (C.image fun e => ((e.1-u)/w, (e.2-u)/w)) = C := by
    unfold onLine
    rw [Finset.image_image]
    simp only [Function.comp_def, e3, Prod.mk.eta, Finset.image_id']
  refine ⟨_, h1, by rw [hPC]; exact hBC, fun D hD => ?_⟩
  set P := C.image fun e => ((e.1-u)/w, (e.2-u)/w)
  have hc := h.h1.dens.cont
  set φ := ext (unitFun f u w q)
  have h2 := h.near_patch hS hn hN ha hb h1 (τ := τ) (fun D' hD' => by
    rw [hPC]
    exact hB.replace hJ hf.integrable hf.sq hlt (hJ (by nlinarith) huJ) hBa hBb hC hBC hD') hD
  rw [ext_const_mul] at h2
  change lossOf (fun x => q*n/N*φ x) Y P ≤ lossOf (fun x => q*n/N*φ x) Y D + _ at h2
  have hc' : Continuous fun x => q*n/N*φ x := continuous_const.mul hc
  have h3 := loss_change hc hc' Y hab.le h1
  have h4 := loss_change hc' hc Y hab.le hD
  have hsq : (∫ x in a..b, φ x^2) ≤ ∫ x in (0:ℝ)..1, φ x^2 :=
    intervalIntegral.integral_mono_interval ha hab.le hb (Eventually.of_forall fun _ => sq_nonneg _)
      ((hc.pow 2).intervalIntegrable _ _)
  have h5 : (∫ x in a..b, (φ x - q*n/N*φ x)^2) = (q*n/N-1)^2*∫ x in a..b, φ x^2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have h6 : (∫ x in a..b, (q*n/N*φ x - φ x)^2) = (q*n/N-1)^2*∫ x in a..b, φ x^2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [h5] at h3
  rw [h6] at h4
  have h7 := mul_le_mul_of_nonneg_left hsq (sq_nonneg (q*n/N-1))
  linarith

/-- **A bound for the number of bins that meet the interval.** -/
theorem NearIn.count (h : NearIn J f X τ B) (hJ : IsUpperSet J) (hf : SquareDensity f)
    (hW : Win f u w q) (huJ : u ∈ J) (hS : SubSample X Y u w) (hn : 0 < n) (hN : 0 < N)
    (hτ : 0 ≤ τ) {δ W V A : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1/2) (hA : 0 ≤ A) (hV0 : 0 ≤ V)
    (hW1 : ∀ a b, 0 ≤ a → b ≤ 1 → δ ≤ b-a → ∃ D, Patch (fun _ => True) a b D ∧
      N*lossOf (ext (unitFun f u w q)) Y D ≤ W)
    (hW2 : ∀ l r, 0 ≤ l → l ≤ r → r ≤ 1 → r-l ≤ δ → N*sampleMass Y l r ≤ W)
    (hV : ∀ P, FreePartition P →
      (occupied Y P:ℝ) ≤ V + A*(N*histLoss (ext (unitFun f u w q)) Y P)) :
    (meets X B (Ico u (u+w)):ℝ) ≤ V + 3*W + 3 + A*(6*W +
      N*(6*(q*n/N-1)^2*(∫ x in (0:ℝ)..1, ext (unitFun f u w q) x^2) + 2*((n/N:ℝ)^2*w*τ))) := by
  have hw := hW.hw
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hW0 : 0 ≤ W := le_trans (by rw [sampleMass_card]; positivity)
    (hW2 0 0 le_rfl le_rfl zero_le_one (by rw [sub_self]; exact hδ.le))
  set φ := ext (unitFun f u w q)
  have hF : 0 ≤ ∫ x in (0:ℝ)..1, φ x^2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  set r := 6*(q*n/N-1)^2*(∫ x in (0:ℝ)..1, φ x^2) + 2*((n/N:ℝ)^2*w*τ)
  have hr : 0 ≤ r := by positivity
  have hAQ : 0 ≤ A*(6*W+N*r) := by positivity
  have hle {x y : ℝ} : u+w*x ≤ u+w*y ↔ x ≤ y := by
    rw [add_le_add_iff_left, mul_le_mul_iff_right₀ hw]
  have short {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) (hd : r-l ≤ δ) :
      (meets X B (Ico (u+w*l) (u+w*r)):ℝ) ≤ W := by
    refine le_trans (Nat.cast_le.mpr (meets_le_tally h.1.1 _)) ?_
    rw [← tally_Ico, ← hS l r hl hr]
    exact hW2 l r hl hlr hr hd
  have join {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : (meets X B (Ico a c):ℝ) ≤
      meets X B (Ico a b) + meets X B (Ico b c) := by
    rw [← Ico_union_Ico_eq_Ico hab hbc]
    exact_mod_cast meets_union X B _ _
  have e0 : Ico u (u+w) = Ico (u+w*0) (u+w*1) := by simp
  rw [e0]
  have j1 := join (hle.mpr hδ.le) (hle.mpr (show δ ≤ 1 by linarith))
  have j2 := join (hle.mpr (show δ ≤ 1-δ by linarith)) (hle.mpr (show 1-δ ≤ 1 by linarith))
  have s1 := short le_rfl hδ.le (by linarith : δ ≤ 1) (by linarith)
  have s2 := short (by linarith : 0 ≤ 1-δ) (by linarith : 1-δ ≤ 1) le_rfl (by linarith)
  suffices hmid : (meets X B (Ico (u+w*δ) (u+w*(1-δ))):ℝ) ≤ V + W + 2 + A*(6*W+N*r) by linarith
  let E := (B.image Prod.fst ∪ B.image Prod.snd).filter fun x => u+w*δ ≤ x ∧ x ≤ u+w*(1-δ)
  have hE {e : ℝ × ℝ} (he : e ∈ B) {x : ℝ} (hx : x = e.1 ∨ x = e.2)
      (h1 : u+w*δ ≤ x) (h2 : x ≤ u+w*(1-δ)) : x ∈ E := by
    refine Finset.mem_filter.mpr ⟨?_, h1, h2⟩
    rcases hx with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
  have hknot {x : ℝ} (hx : x ∈ E) : IsKnot B x ∧ u+w*δ ≤ x ∧ x ≤ u+w*(1-δ) := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    refine ⟨?_, h2⟩
    rcases Finset.mem_union.mp h1 with h1 | h1
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1; exact (h.1.1.isKnot he).1
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1; exact (h.1.1.isKnot he).2
  have gap {s t : ℝ} (hs : u+w*δ ≤ s) (ht : t ≤ u+w*(1-δ)) (hst : ∀ x ∈ E, x ∉ Ioo s t) :
      (meets X B (Ico s t):ℝ) ≤ 1 := by
    have : meets X B (Ico s t) ≤ 1 := meets_le_one h.1.1 fun e he =>
      ⟨fun h1 => hst _ (hE he (.inl rfl) (hs.trans h1.1.le) (h1.2.le.trans ht)) h1,
        fun h1 => hst _ (hE he (.inr rfl) (hs.trans h1.1.le) (h1.2.le.trans ht)) h1⟩
    exact_mod_cast this
  rcases E.eq_empty_or_nonempty with hE0 | hE0
  · have := gap le_rfl le_rfl fun x hx => by rw [hE0] at hx; simp at hx
    linarith
  obtain ⟨ka, a1, a2⟩ := hknot (E.min'_mem hE0)
  obtain ⟨kb, b1, b2⟩ := hknot (E.max'_mem hE0)
  have hmin : ∀ x ∈ E, E.min' hE0 ≤ x := fun x hx => E.min'_le x hx
  have hmax : ∀ x ∈ E, x ≤ E.max' hE0 := fun x hx => E.le_max' x hx
  have hmm : E.min' hE0 ≤ E.max' hE0 := E.min'_le _ (E.max'_mem hE0)
  obtain ⟨a, ha⟩ : ∃ a, E.min' hE0 = u+w*a := ⟨(E.min' hE0-u)/w, by field_simp; ring⟩
  obtain ⟨b, hb⟩ : ∃ b, E.max' hE0 = u+w*b := ⟨(E.max' hE0-u)/w, by field_simp; ring⟩
  rw [ha] at ka a1 a2 hmin
  rw [hb] at kb b1 b2 hmax
  rw [ha, hb] at hmm
  have g1 := gap le_rfl a2 fun x hx hx' => (hmin x hx).not_gt hx'.2
  have g2 := gap b1 le_rfl fun x hx hx' => (hmax x hx).not_gt hx'.1
  have j3 := join a1 (hmm.trans b2)
  have j4 := join hmm b2
  rw [hle] at a1 a2 b1 b2 hmm
  suffices hin : (meets X B (Ico (u+w*a) (u+w*b)):ℝ) ≤ V + W + A*(6*W+N*r) by linarith
  have ha0 : 0 ≤ a := by linarith
  have hb1' : b ≤ 1 := by linarith
  by_cases hd : b-a ≤ δ
  · have := short ha0 hmm hb1' hd
    linarith
  push Not at hd
  -- the comparison
  obtain ⟨P₁, p1, l1⟩ := hW1 0 a le_rfl (by linarith) (by linarith)
  obtain ⟨P₂, p2, l2⟩ := hW1 b 1 (by linarith) le_rfl (by linarith)
  obtain ⟨D, pD, lD⟩ := hW1 a b ha0 hb1' hd.le
  obtain ⟨C, pC, hsub, lC⟩ := h.unit hJ hf hW huJ hS hn hN ha0 (by linarith) hb1' ka kb
  have lC := lC D pD
  have p12 := (p1.append pC ha0 hmm).append p2 (ha0.trans hmm) hb1'
  have hpart : FreePartition (P₁ ∪ C ∪ P₂) := ⟨p12.proper, p12.knots, p12.sep, p12.covers⟩
  have hloss : N*histLoss φ Y (P₁ ∪ C ∪ P₂) ≤ 6*W+N*r := by
    rw [hpart.histLoss_cont Y hW.h1.dens.cont]
    have h1 := lossOf_union_le φ Y (B := P₁ ∪ C) (C := P₂) fun e he => (p2.proper e he).2.1
    have h2 := lossOf_union_le φ Y (B := P₁) (C := C) fun e he => (pC.proper e he).2.1
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add (h2.trans (add_le_add le_rfl lC))
      le_rfl)) hN'.le
    refine h3.trans ?_
    change N*(lossOf φ Y P₁ + (4*lossOf φ Y D + r) + lossOf φ Y P₂) ≤ _
    linarith
  have hcard : meets X B (Ico (u+w*a) (u+w*b)) ≤ occupied Y (P₁ ∪ C ∪ P₂) := by
    refine le_trans (b := occupied X (onLine u w C)) (Finset.card_le_card fun e he => ?_) ?_
    · have h1 := meetBins_inside ka kb he
      obtain ⟨-, i, h5, -⟩ := mem_meetBins.mp he
      exact Finset.mem_filter.mpr ⟨hsub h1, sampleMass_pos.mpr ⟨i, h5⟩⟩
    · rw [occupied_number, occupied_number, number_onLine hw]
      unfold number
      refine Finset.card_le_card fun e he => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
      have h3 := pC.proper e h1
      have h4 := hS e.1 e.2 (ha0.trans h3.1) (h3.2.2.trans hb1')
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ h1), ?_⟩
      exact pos_of_mul_pos_right (h4 ▸ mul_pos hn' h2) hN'.le
  have hfin := hV _ hpart
  have h7 := mul_le_mul_of_nonneg_left hloss hA
  have h8 : (meets X B (Ico (u+w*a) (u+w*b)):ℝ) ≤ occupied Y (P₁ ∪ C ∪ P₂) := by
    exact_mod_cast hcard
  linarith

end OracleCount.LineCount
