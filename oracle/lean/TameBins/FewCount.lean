module

public import TameBins.NearLaw
public import LineCount.PieceCount
import Mathlib.Tactic

/-!
# Comparison of a fit between two of its knots, for any density

The lemmas `NearIn.unit` and `NearIn.count` of `LineCount` for `NearD`. The density
is square integrable only on the interval in question. `count_split` gives a partition of [0,1] that
contains the bins inside the interval and has a small loss.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Classical
noncomputable section
@[expose] public section
namespace TameBins.Few
open OracleCount OracleCount.LineCount OracleCount.GeneralPilot OracleCount.SharpRisk
open OracleCount.SharpCount
variable {f : ℝ → ℝ} {K : Set ℝ} {u w q τ a b l r : ℝ} {n N : ℕ} {X : Fin n → ℝ} {Y : Fin N → ℝ}
  {B C D P : Bins}

/-- The number of bins that meet a set is at most the number of observations in it. -/
theorem meetD_tally (hf : Density f) {S : Set ℝ} (hS : MeasurableSet S) :
    MeetD K f n S (n*(tailLaw f).real S) := by
  rw [hf.real_eq hS]; exact MeetD.tally hf K n hS

/-- Local optimality in the unit scale, for the density itself. -/
theorem unit (hB : NearD K f X τ B) (hK : K.OrdConnected) (hf : Density f)
    (h : Win f u w q) (hS : SubSample X Y u w) (hn : 0 < n) (hN : 0 < N)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (haK : u+w*a ∈ K)
    (hbK : u+w*b ∈ K) (hBa : OracleCount.IsKnot B (u+w*a)) (hBb : OracleCount.IsKnot B (u+w*b)) :
    ∃ P, Patch (fun _ => True) a b P ∧ insideBins B (u+w*a) (u+w*b) ⊆ onLine u w P ∧
      ∀ D, Patch (fun _ => True) a b D →
        lossOf (ext (unitFun f u w q)) Y P ≤ 4*lossOf (ext (unitFun f u w q)) Y D +
          (6*(q*n/N-1)^2*(∫ x in (0:ℝ)..1, ext (unitFun f u w q) x^2) + 2*((n/N:ℝ)^2*w*τ)) := by
  have hw := h.hw
  have hlt : u+w*a < u+w*b := by gcongr
  have hf2 : IntervalIntegrable (fun x => f x ^ 2) volume (u+w*a) (u+w*b) := by
    refine ContinuousOn.intervalIntegrable ((h.ac.continuousOn.pow 2).mono ?_)
    rw [uIcc_of_le hlt.le, uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by nlinarith) (by nlinarith)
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
    exact hB.replace_loss hK hf.integrable hlt.le hf2 haK hbK hBa hBb hC hBC hD') hD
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

/-- **The bins inside the interval.** Either few bins meet the interval, or the bins between the first
and the last knot, completed by comparison bins at the ends, form a partition of [0,1] with a small
loss. W bounds the loss of the comparison bins, S the number of observations in short intervals. -/
theorem count_split (h : NearD K f X τ B) (hK : K.OrdConnected) (hf : Density f)
    (hW : Win f u w q) (hS : SubSample X Y u w) (hn : 0 < n) (hN : 0 < N)
    {δ W S : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1/2)
    (hW1 : ∀ a b, 0 ≤ a → b ≤ 1 → δ ≤ b-a → ∃ D, Patch (fun _ => True) a b D ∧
      N*lossOf (ext (unitFun f u w q)) Y D ≤ W)
    (hW2 : ∀ l r, 0 ≤ l → l ≤ r → r ≤ 1 → r-l ≤ δ → N*sampleMass Y l r ≤ S) :
    (meets X B (Ico u (u+w)):ℝ) ≤ 3*S + 3 ∨ ∃ P, FreePartition P ∧
      (meets X B (Ico u (u+w)):ℝ) ≤ occupied Y P + 2*S + 2 ∧
      N*histLoss (ext (unitFun f u w q)) Y P ≤ 6*W +
        N*(6*(q*n/N-1)^2*(∫ x in (0:ℝ)..1, ext (unitFun f u w q) x^2) + 2*((n/N:ℝ)^2*w*τ)) := by
  have hw := hW.hw
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hS0 : 0 ≤ S := le_trans (by rw [sampleMass_card]; positivity)
    (hW2 0 0 le_rfl le_rfl zero_le_one (by rw [sub_self]; exact hδ.le))
  set φ := ext (unitFun f u w q)
  set r := 6*(q*n/N-1)^2*(∫ x in (0:ℝ)..1, φ x^2) + 2*((n/N:ℝ)^2*w*τ)
  have hle {x y : ℝ} : u+w*x ≤ u+w*y ↔ x ≤ y := by
    rw [add_le_add_iff_left, mul_le_mul_iff_right₀ hw]
  have short {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) (hd : r-l ≤ δ) :
      (meets X B (Ico (u+w*l) (u+w*r)):ℝ) ≤ S := by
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
  let E := (B.image Prod.fst ∪ B.image Prod.snd).filter fun x => u+w*δ ≤ x ∧ x ≤ u+w*(1-δ)
  have hE {e : ℝ × ℝ} (he : e ∈ B) {x : ℝ} (hx : x = e.1 ∨ x = e.2)
      (h1 : u+w*δ ≤ x) (h2 : x ≤ u+w*(1-δ)) : x ∈ E := by
    refine Finset.mem_filter.mpr ⟨?_, h1, h2⟩
    rcases hx with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
  have hknot {x : ℝ} (hx : x ∈ E) :
      (OracleCount.IsKnot B x ∧ x ∈ K) ∧ u+w*δ ≤ x ∧ x ≤ u+w*(1-δ) := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
    refine ⟨?_, h2⟩
    rcases Finset.mem_union.mp h1 with h1 | h1
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1; exact ⟨(h.1.1.isKnot he).1, (h.1.2 e he).1⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1; exact ⟨(h.1.1.isKnot he).2, (h.1.2 e he).2⟩
  have gap {s t : ℝ} (hs : u+w*δ ≤ s) (ht : t ≤ u+w*(1-δ)) (hst : ∀ x ∈ E, x ∉ Ioo s t) :
      (meets X B (Ico s t):ℝ) ≤ 1 := by
    have : meets X B (Ico s t) ≤ 1 := meets_le_one h.1.1 fun e he =>
      ⟨fun h1 => hst _ (hE he (.inl rfl) (hs.trans h1.1.le) (h1.2.le.trans ht)) h1,
        fun h1 => hst _ (hE he (.inr rfl) (hs.trans h1.1.le) (h1.2.le.trans ht)) h1⟩
    exact_mod_cast this
  rcases E.eq_empty_or_nonempty with hE0 | hE0
  · have := gap le_rfl le_rfl fun x hx => by rw [hE0] at hx; simp at hx
    exact .inl (by linarith)
  obtain ⟨⟨ka, kaK⟩, a1, a2⟩ := hknot (E.min'_mem hE0)
  obtain ⟨⟨kb, kbK⟩, b1, b2⟩ := hknot (E.max'_mem hE0)
  have hmin : ∀ x ∈ E, E.min' hE0 ≤ x := fun x hx => E.min'_le x hx
  have hmax : ∀ x ∈ E, x ≤ E.max' hE0 := fun x hx => E.le_max' x hx
  have hmm : E.min' hE0 ≤ E.max' hE0 := E.min'_le _ (E.max'_mem hE0)
  obtain ⟨a, ha⟩ : ∃ a, E.min' hE0 = u+w*a := ⟨(E.min' hE0-u)/w, by field_simp; ring⟩
  obtain ⟨b, hb⟩ : ∃ b, E.max' hE0 = u+w*b := ⟨(E.max' hE0-u)/w, by field_simp; ring⟩
  rw [ha] at ka kaK a1 a2 hmin
  rw [hb] at kb kbK b1 b2 hmax
  rw [ha, hb] at hmm
  have g1 := gap le_rfl a2 fun x hx hx' => (hmin x hx).not_gt hx'.2
  have g2 := gap b1 le_rfl fun x hx hx' => (hmax x hx).not_gt hx'.1
  have j3 := join a1 (hmm.trans b2)
  have j4 := join hmm b2
  rw [hle] at a1 a2 b1 b2 hmm
  have ha0 : 0 ≤ a := by linarith
  have hb1' : b ≤ 1 := by linarith
  by_cases hd : b-a ≤ δ
  · have := short ha0 hmm hb1' hd
    exact .inl (by linarith)
  push Not at hd
  -- the comparison
  obtain ⟨P₁, p1, l1⟩ := hW1 0 a le_rfl (by linarith) (by linarith)
  obtain ⟨P₂, p2, l2⟩ := hW1 b 1 (by linarith) le_rfl (by linarith)
  obtain ⟨D, pD, lD⟩ := hW1 a b ha0 hb1' hd.le
  obtain ⟨C, pC, hsub, lC⟩ := unit h hK hf hW hS hn hN ha0 (by linarith) hb1' kaK kbK ka kb
  have lC := lC D pD
  have p12 := (p1.append pC ha0 hmm).append p2 (ha0.trans hmm) hb1'
  have hpart : FreePartition (P₁ ∪ C ∪ P₂) := ⟨p12.proper, p12.knots, p12.sep, p12.covers⟩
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
  have h8 : (meets X B (Ico (u+w*a) (u+w*b)):ℝ) ≤ occupied Y (P₁ ∪ C ∪ P₂) := by
    exact_mod_cast hcard
  refine .inr ⟨P₁ ∪ C ∪ P₂, hpart, ?_, ?_⟩
  · linarith
  · rw [hpart.histLoss_cont Y hW.h1.dens.cont]
    have h1 := lossOf_union_le φ Y (B := P₁ ∪ C) (C := P₂) fun e he => (p2.proper e he).2.1
    have h2 := lossOf_union_le φ Y (B := P₁) (C := C) fun e he => (pC.proper e he).2.1
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add (h2.trans (add_le_add le_rfl lC))
      le_rfl)) hN'.le
    refine h3.trans ?_
    change N*(lossOf φ Y P₁ + (4*lossOf φ Y D + r) + lossOf φ Y P₂) ≤ _
    linarith

/-- **A bound for the number of bins that meet the interval**, from a bound for all partitions. -/
theorem count_le (h : NearD K f X τ B) (hK : K.OrdConnected) (hf : Density f)
    (hW : Win f u w q) (hS : SubSample X Y u w) (hn : 0 < n) (hN : 0 < N)
    (hτ : 0 ≤ τ) {δ W V A : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1/2) (hA : 0 ≤ A) (hV0 : 0 ≤ V)
    (hW1 : ∀ a b, 0 ≤ a → b ≤ 1 → δ ≤ b-a → ∃ D, Patch (fun _ => True) a b D ∧
      N*lossOf (ext (unitFun f u w q)) Y D ≤ W)
    (hW2 : ∀ l r, 0 ≤ l → l ≤ r → r ≤ 1 → r-l ≤ δ → N*sampleMass Y l r ≤ W)
    (hV : ∀ P, FreePartition P →
      (occupied Y P:ℝ) ≤ V + A*(N*histLoss (ext (unitFun f u w q)) Y P)) :
    (meets X B (Ico u (u+w)):ℝ) ≤ V + 3*W + 3 + A*(6*W +
      N*(6*(q*n/N-1)^2*(∫ x in (0:ℝ)..1, ext (unitFun f u w q) x^2) + 2*((n/N:ℝ)^2*w*τ))) := by
  have hw := hW.hw
  have hW0 : 0 ≤ W := le_trans (by rw [sampleMass_card]; positivity)
    (hW2 0 0 le_rfl le_rfl zero_le_one (by rw [sub_self]; exact hδ.le))
  have hF : 0 ≤ ∫ x in (0:ℝ)..1, ext (unitFun f u w q) x^2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  rcases count_split h hK hf hW hS hn hN hδ hδ2 hW1 hW2 with h1 | ⟨P, h1, h2, h3⟩
  · have : 0 ≤ A*(6*W + N*(6*(q*n/N-1)^2*(∫ x in (0:ℝ)..1, ext (unitFun f u w q) x^2) +
      2*((n/N:ℝ)^2*w*τ))) := by positivity
    linarith
  · have h4 := hV P h1
    have h5 := mul_le_mul_of_nonneg_left h3 hA
    linarith

end TameBins.Few
