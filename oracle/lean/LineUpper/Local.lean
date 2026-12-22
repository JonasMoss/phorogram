module

public import LineUpper.Piece

/-! The count on one interval for one sample. The bins between the first and the last knot inside
the interval are compared with cells of a fixed grid. Near the two ends of the interval the grid
itself is used, so a bin that crosses an end costs at most one. -/

open MeasureTheory Set
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
variable {f φ γ : ℝ → ℝ} {n N m : ℕ} {X : Fin n → ℝ} {Y : Fin N → ℝ} {B : Bins}
  {u w q τ : ℝ}

theorem lossOf_union_le (f : ℝ → ℝ) (X : Fin n → ℝ) {B C : Bins}
    (hC : ∀ e ∈ C, e.1 < e.2) : lossOf f X (B ∪ C) ≤ lossOf f X B + lossOf f X C := by
  unfold lossOf
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun e he =>
    binLossOf_nonneg (hC e (Finset.mem_inter.mp he).2).le)

theorem Piece.local_count (hP : Piece f u w q φ γ) (hS : SubSample X Y u w) (hn : 0 < n)
    (hN : 0 < N) (hf : Integrable f) (hf2 : Integrable fun x => f x ^ 2) (h : LineNear f X τ B)
    (hτ : 0 ≤ τ) (hm : 2 ≤ m) {K R V A : ℝ} (hA : 0 ≤ A)
    (hK : ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 1 → (N*massErr φ Y l r)^2 ≤ K)
    (hR : ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 1 → r-l ≤ 1/m → N*sampleMass Y l r ≤ R)
    (hV : ∀ P, PartitionOn (fun _ => True) P → (occupied Y P:ℝ) ≤ V + A*(N*histLoss φ Y P))
    (hV0 : 0 ≤ V) :
    (meets X B (Ico u (u+w)):ℝ) ≤ V + 3*R + 3 + A*(N*(36/m^2*(∫ x in (0:ℝ)..1, γ x ^ 2) +
      6*m/N^2*(cellErr φ Y m + 2*K) +
      (6*(q-N/n)^2*(∫ x in (0:ℝ)..1, φ x ^ 2) + 2*w*τ)/(N/n)^2)) := by
  have hD := hP.dens
  have hw := hP.hw
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hδ : 0 < 1/(m:ℝ) := by positivity
  have hδ2 : 1/(m:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hm'
  set δ := 1/(m:ℝ)
  let G := ∫ x in (0:ℝ)..1, γ x ^ 2
  let F := ∫ x in (0:ℝ)..1, φ x ^ 2
  have hG : 0 ≤ G := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have hF : 0 ≤ F := intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  have hK0 : 0 ≤ K := (sq_nonneg _).trans (hK 0 0 le_rfl le_rfl zero_le_one)
  have hR0 : 0 ≤ R := le_trans (by rw [sampleMass_card]; positivity)
    (hR 0 0 le_rfl le_rfl zero_le_one (by rw [sub_self]; exact hδ.le))
  have hW : 0 ≤ cellErr φ Y m := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set Q := N*(36/m^2*G + 6*m/N^2*(cellErr φ Y m + 2*K) + (6*(q-N/n)^2*F + 2*w*τ)/(N/n)^2)
  have hQ : 0 ≤ Q := by positivity
  have hAQ : 0 ≤ A*Q := mul_nonneg hA hQ
  have hle {x y : ℝ} : u+w*x ≤ u+w*y ↔ x ≤ y := by
    rw [add_le_add_iff_left, mul_le_mul_iff_right₀ hw]
  -- short intervals
  have short {l r : ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1) (hd : r-l ≤ δ) :
      (meets X B (Ico (u+w*l) (u+w*r)):ℝ) ≤ R := by
    refine le_trans (Nat.cast_le.mpr (meets_le_tally h.1 _)) ?_
    rw [← tally_Ico, ← hS l r hl hr]
    exact hR l r hl hlr hr hd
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
  suffices hmid : (meets X B (Ico (u+w*δ) (u+w*(1-δ))):ℝ) ≤ V + R + 2 + A*Q by linarith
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
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1; exact (h.1.isKnot he).1
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1; exact (h.1.isKnot he).2
  have gap {s t : ℝ} (hs : u+w*δ ≤ s) (ht : t ≤ u+w*(1-δ)) (hst : ∀ x ∈ E, x ∉ Ioo s t) :
      (meets X B (Ico s t):ℝ) ≤ 1 := by
    have : meets X B (Ico s t) ≤ 1 := meets_le_one h.1 fun e he =>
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
  suffices hin : (meets X B (Ico (u+w*a) (u+w*b)):ℝ) ≤ V + R + A*Q by linarith
  have ha0 : 0 ≤ a := by linarith
  have hb1' : b ≤ 1 := by linarith
  by_cases hd : b-a ≤ δ
  · have := short ha0 hmm hb1' hd
    linarith
  push Not at hd
  -- the comparison
  have hmpos : 0 < m := by omega
  obtain ⟨P₁, p1, l1⟩ := hD.grid_patch (X := Y) hN hmpos hK le_rfl (by linarith : a ≤ 1)
    (by linarith : 1/(m:ℝ) ≤ a - 0)
  obtain ⟨P₂, p2, l2⟩ := hD.grid_patch (X := Y) hN hmpos hK (by linarith : 0 ≤ b) le_rfl
    (by linarith : 1/(m:ℝ) ≤ 1 - b)
  obtain ⟨D, pD, lD⟩ := hD.grid_patch (X := Y) hN hmpos hK ha0 hb1' hd.le
  obtain ⟨C, pC, hsub, lC⟩ := hP.replace hS hn hN hf hf2 h ha0 (by linarith) hb1' ka kb pD
  have p12 := (p1.append pC ha0 hmm).append p2 (ha0.trans hmm) hb1'
  have hpart : PartitionOn (fun _ => True) (P₁ ∪ C ∪ P₂) := ⟨p12.proper, p12.knots, p12.sep, p12.covers⟩
  have hsq (φ : ℝ → ℝ) (hi : ∀ a b, IntervalIntegrable (fun x => φ x ^ 2) volume a b) :
      (∫ x in (0:ℝ)..a, φ x ^ 2) + (∫ x in a..b, φ x ^ 2) + (∫ x in b..1, φ x ^ 2) =
        ∫ x in (0:ℝ)..1, φ x ^ 2 := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  have hpos (φ : ℝ → ℝ) {s t : ℝ} (hst : s ≤ t) : 0 ≤ ∫ x in s..t, φ x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hst fun _ => sq_nonneg _
  have hγ := hsq γ hD.sq
  have hφ := hsq φ fun a b => (hD.cont.pow 2).intervalIntegrable _ _
  have hloss : N*histLoss φ Y (P₁ ∪ C ∪ P₂) ≤ Q := by
    rw [hpart.histLoss_cont Y hD.cont]
    refine mul_le_mul_of_nonneg_left ?_ hN'.le
    have h1 := lossOf_union_le φ Y (B := P₁ ∪ C) (C := P₂) fun e he => (p2.proper e he).2.1
    have h2 := lossOf_union_le φ Y (B := P₁) (C := C) fun e he => (pC.proper e he).2.1
    have hρ : (0:ℝ) < N/n := by positivity
    have h3 : lossOf φ Y C ≤ 4*lossOf φ Y D + (6*(q-N/n)^2*F + 2*w*τ)/(N/n)^2 := by
      have h4 : (N/n:ℝ)^2*lossOf φ Y C ≤ 4*(N/n:ℝ)^2*lossOf φ Y D + 6*(q-N/n)^2*F + 2*w*τ := by
        have h5 : (∫ x in a..b, φ x ^ 2) ≤ F := by
          have := hpos φ ha0; have := hpos φ hb1'; linarith
        have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 6*(q-N/n)^2)
        linarith
      have h5 : 4*lossOf φ Y D + (6*(q-N/n)^2*F + 2*w*τ)/(N/n)^2 =
          (4*(N/n:ℝ)^2*lossOf φ Y D + 6*(q-N/n)^2*F + 2*w*τ)/(N/n)^2 := by field_simp; ring
      rw [h5, le_div_iff₀ (by positivity)]
      linarith
    have h4 : 9/m^2*(∫ x in (0:ℝ)..a, γ x ^ 2) + 4*(9/m^2*(∫ x in a..b, γ x ^ 2)) +
        9/m^2*(∫ x in b..1, γ x ^ 2) ≤ 36/m^2*G := by
      have := hpos γ ha0
      have := hpos γ hb1'
      have h5 : 36/(m:ℝ)^2*G = 4*(9/m^2*((∫ x in (0:ℝ)..a, γ x ^ 2) + (∫ x in a..b, γ x ^ 2) +
        (∫ x in b..1, γ x ^ 2))) := by rw [hγ]; ring
      rw [h5]
      have h6 : 0 ≤ 9/(m:ℝ)^2 := by positivity
      nlinarith [mul_nonneg h6 (hpos γ ha0), mul_nonneg h6 (hpos γ hb1')]
    have h5 : 6*m/N^2*(cellErr φ Y m + 2*K) = 6*(m/N^2*(cellErr φ Y m + 2*K)) := by ring
    rw [h5]
    linarith
  have hcard : meets X B (Ico (u+w*a) (u+w*b)) ≤ occupied Y (P₁ ∪ C ∪ P₂) := by
    have e2 (x : ℝ) : u+w*((x-u)/w) = x := by field_simp; ring
    refine Finset.card_le_card_of_injOn (fun e => ((e.1-u)/w, (e.2-u)/w)) (fun e he => ?_)
      fun e _ d _ hed => ?_
    · have h1 := meetBins_inside ka kb he
      have h2 := hsub e h1
      have h3 := pC.proper _ h2
      refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ h2), ?_⟩
      have h4 := hS _ _ (ha0.trans h3.1) (h3.2.2.trans hb1')
      dsimp only at h4 ⊢
      rw [e2, e2] at h4
      obtain ⟨-, i, h5, -⟩ := mem_meetBins.mp he
      have h6 := mul_pos hn' (sampleMass_pos.mpr ⟨i, h5⟩)
      rw [← h4] at h6
      exact pos_of_mul_pos_right h6 hN'.le
    · have h1 := Prod.mk.inj hed
      refine Prod.ext ?_ ?_
      · rw [← e2 e.1, h1.1, e2]
      · rw [← e2 e.2, h1.2, e2]
  have hfin := hV _ hpart
  have h7 := mul_le_mul_of_nonneg_left hloss hA
  have h8 : (meets X B (Ico (u+w*a) (u+w*b)):ℝ) ≤ occupied Y (P₁ ∪ C ∪ P₂) := by exact_mod_cast hcard
  linarith

end OracleCount
