module

public import LineUpper.Replace
public import LineUpper.NearMain

/-! A near minimizer on the line, seen on [0,1]. On [s,t] the density φ is a rescaled copy of f and
the sample Y a rescaled copy of X. The bins of the line partition that lie over [A,B] ⊆ [s,t] are
completed to a partition of [0,1]. It is optimal up to a tolerance for changes inside [A,B], and
has at most two more occupied bins. -/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
variable {f φ : ℝ → ℝ} {n : ℕ} {X Y : Fin n → ℝ} {B P : Bins} {o W s t a b l r τ ε x : ℝ}

/-- Empty bins can be added so that a given interval is covered. -/
theorem LineNear.cover (h : LineNear f X τ B) (hf : Integrable f) (hf2 : Integrable fun x => f x ^ 2)
    (a b : ℝ) : ∃ C, LineNear f X τ C ∧ occupied X C = occupied X B ∧
      lineLoss f X C = lineLoss f X B ∧ ∀ x ∈ Icc a b, ∃ e ∈ C, x ∈ Ico e.1 e.2 := by
  let H := |a| + |b| + 1 + ∑ e ∈ B, (|e.1| + |e.2|)
  have hs : 0 ≤ ∑ e ∈ B, (|e.1| + |e.2|) := Finset.sum_nonneg fun e _ => by positivity
  have hB (e) (he : e ∈ B) : |e.1| + |e.2| ≤ ∑ e ∈ B, (|e.1| + |e.2|) :=
    Finset.single_le_sum (f := fun e : ℝ × ℝ => |e.1| + |e.2|) (fun _ _ => by positivity) he
  have hH : 0 < H := by positivity
  obtain ⟨C, hC, hsub, hdis⟩ := fill (B := B) (a := -H) (b := H) (by linarith) (fun e he => by
    have h1 := hB e he
    refine ⟨?_, h.1.proper e he, ?_⟩
    · unfold H; linarith [neg_abs_le e.1, abs_nonneg e.2, abs_nonneg a, abs_nonneg b]
    · unfold H; linarith [le_abs_self e.2, abs_nonneg e.1, abs_nonneg a, abs_nonneg b]) h.1.sep
  have hfit : LineFit X C := ⟨fun e he => (hC.proper e he).2.1, hC.sep, fun k => by
    obtain ⟨e, he, hk⟩ := h.1.covers k; exact ⟨e, hsub he, hk⟩⟩
  have hempty (e) (he : e ∈ C) (heB : e ∉ B) : ¬ 0 < sampleMass X e.1 e.2 := fun h0 => by
    obtain ⟨i, hi⟩ := sampleMass_pos.mp h0
    obtain ⟨d, hd, hk⟩ := h.1.covers i
    exact disjoint_left.mp (hdis e he heB d hd) hi hk
  have hloss : lineLoss f X C = lineLoss f X B := by
    rw [hfit.loss_eq hf hf2, h.1.loss_eq hf hf2]
    congr 1
    refine (Finset.sum_subset hsub fun e he heB => ?_).symm
    have h3 : sampleMass X e.1 e.2 = 0 :=
      le_antisymm (not_lt.mp (hempty e he heB)) (by rw [sampleMass_card]; positivity)
    rw [binValue, h3]; simp
  refine ⟨C, ⟨hfit, fun D hD => by rw [hloss]; exact h.2 D hD⟩, ?_, hloss, fun x hx => ?_⟩
  · unfold occupied
    congr 1
    ext e
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by_contra fun h3 => hempty e h1 h3 h2, h2⟩, fun ⟨h1, h2⟩ => ⟨hsub h1, h2⟩⟩
  · refine hC.covers x ⟨?_, ?_⟩
    · unfold H; linarith [neg_abs_le a, hx.1, abs_nonneg b]
    · unfold H; linarith [le_abs_self b, hx.2, abs_nonneg a]

/-- On [s,t] the pair (φ,Y) is a copy of (f,X) under y ↦ o + W y. -/
structure Copy (f φ : ℝ → ℝ) (X Y : Fin n → ℝ) (o W s t : ℝ) : Prop where
  hW : 0 < W
  hs : 0 < s
  ht : t < 1
  dens : ∀ y ∈ Icc s t, φ y = W*f (o+W*y)
  mass : ∀ l r, s ≤ l → l ≤ r → r ≤ t → sampleMass Y l r = sampleMass X (o+W*l) (o+W*r)

theorem Copy.bin (h : Copy f φ X Y o W s t) (hl : s ≤ l) (hlr : l < r) (hr : r ≤ t) :
    binLossOf φ Y l r = W*binLossOf f X (o+W*l) (o+W*r) := by
  have hW := h.hW
  have h1 := intervalIntegral.smul_integral_comp_add_mul (a := l) (b := r)
    (fun x => (f x - sampleHeight X (o+W*l) (o+W*r))^2) W o
  rw [smul_eq_mul] at h1
  rw [binLossOf, binLossOf, ← h1, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le hlr.le] at hy
  have h2 : sampleHeight Y l r = W*sampleHeight X (o+W*l) (o+W*r) := by
    have := (sub_pos.mpr hlr).ne'
    rw [sampleHeight, sampleHeight, h.mass l r hl hlr.le hr, show o+W*r-(o+W*l) = W*(r-l) by ring]
    field_simp
  rw [h.dens y ⟨hl.trans hy.1, hy.2.trans hr⟩, h2]; ring

/-- The partition of [0,1] made from the bins over [A,B]. -/
theorem Copy.exists_near (h : Copy f φ X Y o W s t) (hf : Integrable f)
    (hf2 : Integrable fun x => f x ^ 2) {A' B' : ℝ} (hA : s ≤ A') (hAB : A' < B') (hB : B' ≤ t)
    (hN : LineNear f X τ B) (hcov : ∀ x ∈ Icc (o+W*A') (o+W*B'), ∃ e ∈ B, x ∈ Ico e.1 e.2)
    (hin : ∀ e ∈ B, ∀ x ∈ Icc (A'+(B'-A')/4) (B'-(B'-A')/4), o+W*x ∈ Ico e.1 e.2 →
      o+W*A' ≤ e.1 ∧ e.2 ≤ o+W*B') :
    ∃ P, NearOn φ Y P A' B' (W*τ) ∧ InsideMid P A' B' ∧ occupied Y P ≤ occupied X B + 2 := by
  have hW := h.hW
  have hle {x y : ℝ} : o+W*x ≤ o+W*y ↔ x ≤ y := by rw [add_le_add_iff_left, mul_le_mul_iff_right₀ hW]
  have hlt {x y : ℝ} : o+W*x < o+W*y ↔ x < y := lt_iff_lt_of_le_iff_le hle
  let ψ : ℝ → ℝ := fun x => (x-o)/W
  have e1 (x : ℝ) : o+W*ψ x = x := by unfold ψ; field_simp; ring
  have e2 (x : ℝ) : ψ (o+W*x) = x := by unfold ψ; field_simp; ring
  let m : ℝ × ℝ → ℝ × ℝ := fun e => (ψ e.1, ψ e.2)
  have hm (e) : (o+W*(m e).1, o+W*(m e).2) = e := Prod.ext (e1 _) (e1 _)
  have hminj : Function.Injective m := fun e d hed => by rw [← hm e, ← hm d, hed]
  let I := insideBins B (o+W*A') (o+W*B')
  have hI {e : ℝ × ℝ} : e ∈ I ↔ e ∈ B ∧ o+W*A' ≤ e.1 ∧ e.2 ≤ o+W*B' := Finset.mem_filter
  let J := I.image m
  have hJ {e : ℝ × ℝ} (he : e ∈ J) : (o+W*e.1, o+W*e.2) ∈ B ∧ A' ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ B' := by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h1, h2, h3⟩ := hI.mp hd
    rw [hm]
    refine ⟨h1, hle.mp (by rw [e1]; exact h2), hlt.mp (by rw [e1, e1]; exact hN.1.proper d h1),
      hle.mp (by rw [e1]; exact h3)⟩
  have hJ' {e : ℝ × ℝ} (he : e ∈ B) (h1 : o+W*A' ≤ e.1) (h2 : e.2 ≤ o+W*B') : m e ∈ J :=
    Finset.mem_image_of_mem _ (hI.mpr ⟨he, h1, h2⟩)
  have hA0 : 0 < A' := h.hs.trans_le hA
  have hB1 : B' < 1 := hB.trans_lt h.ht
  let E := insert 0 (insert 1 (J.image Prod.fst ∪ J.image Prod.snd))
  have hE (x) : x ∈ E ↔ x = 0 ∨ x = 1 ∨ ∃ e ∈ J, e.1 = x ∨ e.2 = x := by
    simp only [E, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    grind
  have hP : Patch (fun _ => True) 0 1 (consec E) := by
    refine consec_patch ((hE 0).mpr (.inl rfl)) ((hE 1).mpr (.inr (.inl rfl))) fun x hx => ?_
    rcases (hE x).mp hx with rfl | rfl | ⟨e, he, rfl | rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · obtain ⟨-, h1, h2, h3⟩ := hJ he; constructor <;> linarith
    · obtain ⟨-, h1, h2, h3⟩ := hJ he; constructor <;> linarith
  have hsub : J ⊆ consec E := by
    intro e he
    obtain ⟨g0, g1, g2, g3⟩ := hJ he
    refine mem_consec.mpr ⟨(hE _).mpr (.inr (.inr ⟨e, he, .inl rfl⟩)),
      (hE _).mpr (.inr (.inr ⟨e, he, .inr rfl⟩)), g2, fun x hx => ?_⟩
    rcases (hE x).mp hx with rfl | rfl | ⟨d, hd, hx⟩
    · exact .inl (by linarith)
    · exact .inr (by linarith)
    · obtain ⟨k0, k1, k2, k3⟩ := hJ hd
      rcases hN.1.sep _ g0 _ k0 with h3 | h3 | h3
      · have h4 := Prod.mk.inj h3
        have h5 : e.1 = d.1 := le_antisymm (hle.mp h4.1.le) (hle.mp h4.1.ge)
        have h6 : e.2 = d.2 := le_antisymm (hle.mp h4.2.le) (hle.mp h4.2.ge)
        rcases hx with rfl | rfl
        · exact .inl h5.ge
        · exact .inr h6.le
      · have h4 : e.2 ≤ d.1 := hle.mp h3
        right; rcases hx with rfl | rfl <;> linarith
      · have h4 : d.2 ≤ e.1 := hle.mp h3
        left; rcases hx with rfl | rfl <;> linarith
  -- end points over [A',B'] are knots on the line
  have hknot {z : ℝ} (hz : z ∈ E) (h1 : A' ≤ z) (h2 : z ≤ B') : IsKnot B (o+W*z) := by
    rcases (hE z).mp hz with rfl | rfl | ⟨e, he, rfl | rfl⟩
    · linarith
    · linarith
    · exact (hN.1.isKnot (hJ he).1).1
    · exact (hN.1.isKnot (hJ he).1).2
  have hmemE {z : ℝ} (hk : IsKnot (consec E) z) (h1 : A' ≤ z) (h2 : z ≤ B') : z ∈ E := by
    obtain ⟨e, he, h3, h4⟩ := hP.covers z ⟨by linarith, by linarith⟩
    rcases h3.eq_or_lt with h5 | h5
    · rw [← h5]; exact (mem_consec.mp he).1
    · exact ((hk e he h5).not_gt h4).elim
  have hstar {e : ℝ × ℝ} (he : e ∈ consec E) (h1 : A' ≤ e.1) (h2 : e.2 ≤ B') : e ∈ J := by
    obtain ⟨g1, g2, g3, g4⟩ := mem_consec.mp he
    have k1 := hknot g1 h1 (g3.le.trans h2)
    have k2 := hknot g2 (h1.trans g3.le) h2
    obtain ⟨d, hd, h3, h4⟩ := hcov (o+W*e.1) ⟨hle.mpr h1, hle.mpr (g3.le.trans h2)⟩
    have h5 : d.1 = o+W*e.1 := le_antisymm h3 (not_lt.mp fun h => (k1 d hd h).not_gt h4)
    have h6 : d.2 ≤ o+W*e.2 := k2 d hd (by rw [h5]; exact hlt.mpr g3)
    have h7 := hJ' hd (by rw [h5]; exact hle.mpr h1) (h6.trans (hle.mpr h2))
    have h8 : (m d).1 = e.1 := by simp only [m]; rw [h5, e2]
    rcases hP.sep _ (hsub h7) _ he with h9 | h9 | h9
    · rw [← h9]; exact h7
    · have := (hJ h7).2.2.1; linarith
    · linarith
  have hfree : FreePartition (consec E) := ⟨hP.proper, hP.knots, hP.sep, hP.covers⟩
  refine ⟨consec E, ⟨hfree, ?_, ?_⟩, ?_, ?_⟩
  · intro l x r he hl hr hlx hxr
    have h1 := (hJ (hstar he hl hr)).1
    have h2 := hN.split_le hf hf2 h1 (hlt.mpr hlx) (hlt.mpr hxr)
    have hlr := hlx.trans hxr
    rw [h.bin (hA.trans hl) hlr (hr.trans hB), h.bin (hA.trans hl) hlx (hxr.le.trans (hr.trans hB)),
      h.bin (hA.trans (hl.trans hlx.le)) hxr (hr.trans hB),
      binLossOf_eq_value hf hf2 (hlt.mpr hlr), binLossOf_eq_value hf hf2 (hlt.mpr hlx),
      binLossOf_eq_value hf hf2 (hlt.mpr hxr)]
    have h3 := intervalIntegral.integral_add_adjacent_intervals (a := o+W*l) (b := o+W*x)
      (c := o+W*r) (μ := volume) hf2.intervalIntegrable hf2.intervalIntegrable
    rw [← mul_sub, ← mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ hW.le
    linarith
  · intro l r C hl hlr hr kl kr hC
    have k1 := hknot (hmemE kl hl (hlr.le.trans hr)) hl (hlr.le.trans hr)
    have k2 := hknot (hmemE kr (hl.trans hlr.le) hr) (hl.trans hlr.le) hr
    obtain ⟨C', hC', hs', hle'⟩ := hN.replace hf hf2 (hlt.mpr hlr) k1 k2 (hC.affine o hW)
    have h1 : lossOf f X (C.image fun e => (o+W*e.1, o+W*e.2)) = ∑ e ∈ C, binLossOf f X (o+W*e.1) (o+W*e.2) :=
      Finset.sum_image (affine_inj o hW).injOn
    have h2 : lossOf φ Y C = W*∑ e ∈ C, binLossOf f X (o+W*e.1) (o+W*e.2) := by
      rw [lossOf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨p1, p2, p3⟩ := hC.proper e he
      exact h.bin (hA.trans (hl.trans p1)) p2 (p3.trans (hr.trans hB))
    have h3 : lossOf φ Y (insideBins (consec E) l r) ≤ W*lossOf f X C' := by
      have h4 : ∀ e ∈ insideBins (consec E) l r, A' ≤ e.1 ∧ e.2 ≤ B' ∧ e ∈ consec E ∧ l ≤ e.1 ∧ e.2 ≤ r := by
        intro e he
        obtain ⟨p1, p2, p3⟩ := Finset.mem_filter.mp he
        exact ⟨hl.trans p2, p3.trans hr, p1, p2, p3⟩
      have h5 : lossOf φ Y (insideBins (consec E) l r) =
          W*lossOf f X ((insideBins (consec E) l r).image fun e => (o+W*e.1, o+W*e.2)) := by
        rw [lossOf, lossOf, Finset.sum_image (affine_inj o hW).injOn, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        obtain ⟨p1, p2, p3, -⟩ := h4 e he
        exact h.bin (hA.trans p1) (hP.proper e p3).2.1 (p2.trans hB)
      rw [h5]
      refine mul_le_mul_of_nonneg_left ?_ hW.le
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun e he _ =>
        binLossOf_nonneg (hC'.proper e he).2.1.le
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨p1, p2, p3, p4, p5⟩ := h4 e he
      exact hs' (Finset.mem_filter.mpr ⟨(hJ (hstar p3 p1 p2)).1, hle.mpr p4, hle.mpr p5⟩)
    rw [h2, ← h1]
    refine h3.trans ((mul_le_mul_of_nonneg_left hle' hW.le).trans_eq (by ring))
  · intro e he x hx hxe
    obtain ⟨d, hd, hxd⟩ := hcov (o+W*x) ⟨hle.mpr (by linarith [hx.1]), hle.mpr (by linarith [hx.2])⟩
    obtain ⟨h1, h2⟩ := hin d hd x hx hxd
    have h3 := hJ' hd h1 h2
    have h4 : x ∈ Ico (m d).1 (m d).2 :=
      ⟨hle.mp (by simp only [m]; rw [e1]; exact hxd.1), hlt.mp (by simp only [m]; rw [e1]; exact hxd.2)⟩
    rcases hP.sep _ (hsub h3) _ he with h5 | h5 | h5
    · rw [← h5]; exact ⟨(hJ h3).2.1, (hJ h3).2.2.2⟩
    · linarith [h4.2, hxe.1]
    · linarith [h4.1, hxe.2]
  · unfold occupied
    have h1 : (consec E).filter (fun e => 0 < sampleMass Y e.1 e.2) ⊆
        (B.filter fun e => 0 < sampleMass X e.1 e.2).image m ∪
          ((consec E).filter (·.1 = 0) ∪ (consec E).filter (·.2 = 1)) := by
      intro e he
      obtain ⟨g1, g2⟩ := Finset.mem_filter.mp he
      obtain ⟨k1, k2, k3, -⟩ := mem_consec.mp g1
      by_cases ha : A' ≤ e.1
      · by_cases hb : e.2 ≤ B'
        · have h2 := hJ (hstar g1 ha hb)
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨h2.1, ?_⟩, ?_⟩)
          · rw [← h.mass e.1 e.2 (hA.trans ha) k3.le (hb.trans hB)]; exact g2
          · simp only [m, e2]
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨g1, ?_⟩))
          rcases (hE _).mp k2 with h2 | h2 | ⟨d, hd, h2⟩
          · linarith
          · exact h2
          · obtain ⟨-, p1, p2, p3⟩ := hJ hd
            exact (hb (by rcases h2 with h2 | h2 <;> linarith)).elim
      · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨g1, ?_⟩))
        rcases (hE _).mp k1 with h2 | h2 | ⟨d, hd, h2⟩
        · exact h2
        · linarith
        · obtain ⟨-, p1, p2, p3⟩ := hJ hd
          exact (ha (by rcases h2 with h2 | h2 <;> linarith)).elim
    have h2 : ((consec E).filter (·.1 = 0)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun e he d hd => ?_
      obtain ⟨g1, g2⟩ := Finset.mem_filter.mp he
      obtain ⟨k1, k2⟩ := Finset.mem_filter.mp hd
      have := (hP.proper e g1).2.1
      have := (hP.proper d k1).2.1
      rcases hP.sep e g1 d k1 with h3 | h3 | h3
      · exact h3
      · linarith
      · linarith
    have h3 : ((consec E).filter (·.2 = 1)).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun e he d hd => ?_
      obtain ⟨g1, g2⟩ := Finset.mem_filter.mp he
      obtain ⟨k1, k2⟩ := Finset.mem_filter.mp hd
      have := (hP.proper e g1).2.1
      have := (hP.proper d k1).2.1
      rcases hP.sep e g1 d k1 with h3 | h3 | h3
      · exact h3
      · linarith
      · linarith
    have h4 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h5 := Finset.card_union_le ((consec E).filter (·.1 = 0)) ((consec E).filter (·.2 = 1))
    have h6 := Finset.card_image_le (s := B.filter fun e => 0 < sampleMass X e.1 e.2) (f := m)
    omega

end OracleCount
