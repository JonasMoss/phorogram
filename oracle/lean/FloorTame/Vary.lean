import TameRisk.Interface

/-! # A density that is cut off at a height

If f ≥ 0 is monotone between finitely many points of [0,1], then min{f, H} has a variation of at most a multiple of H. -/

open MeasureTheory Set
noncomputable section
namespace OracleCount.PrunedTree.FloorTame
open TameRisk (Mono MonoPieces)

variable {f h m : ℝ → ℝ} {H a b : ℝ}

/-- A function between 0 and H whose steps in (a,b) are bounded by those of an increasing function between 0 and H. -/
theorem vary_mono (hab : a < b) (h0 : ∀ x, h x ∈ Icc 0 H) (hm : MonotoneOn m (Ioo a b)) (m0 : ∀ x, m x ∈ Icc 0 H)
    (hs : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≤ y → |h y - h x| ≤ m y - m x) :
    eVariationOn h (Icc a b) ≤ ENNReal.ofReal (3*H) := by
  have hH : 0 ≤ H := (h0 a).1.trans (h0 a).2
  set G : ℝ → ℝ := fun x => if x ≤ a then 0 else if x < b then H + m x else 3*H with hG
  have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → |h y - h x| ≤ G y - G x := by
    intro x hx y hy hxy
    have hd : |h y - h x| ≤ H := abs_le.mpr ⟨by linarith [(h0 x).2, (h0 y).1], by linarith [(h0 x).1, (h0 y).2]⟩
    rcases hx.1.eq_or_lt with h1 | h1
    · subst h1
      have e : G a = 0 := ite_eq_left le_rfl
      rcases hxy.eq_or_lt with h2 | h2
      · subst h2; simp
      · have : H ≤ G y := by
          simp only [hG, ite_eq_right (not_le.mpr h2)]
          split_ifs <;> linarith [(m0 y).1]
        linarith
    · have hya := h1.trans_le hxy
      rcases hy.2.eq_or_lt with h2 | h2
      · subst h2
        have e : G y = 3*H := by simp only [hG, ite_eq_right (not_le.mpr hya), lt_irrefl, ite_false]
        rcases hx.2.eq_or_lt with h3 | h3
        · subst h3; simp
        · have : G x ≤ 2*H := by
            simp only [hG, ite_eq_right (not_le.mpr h1), ite_eq_left h3]; linarith [(m0 x).2]
          linarith
      · have h3 := hxy.trans_lt h2
        have e : G y - G x = m y - m x := by
          simp only [hG, ite_eq_right (not_le.mpr h1), ite_eq_left h3, ite_eq_right (not_le.mpr hya), ite_eq_left h2]; ring
        rw [e]; exact hs x ⟨h1, h3⟩ y ⟨hya, h2⟩ hxy
  have hGm : MonotoneOn G (Icc a b) := fun x hx y hy hxy => by
    linarith [key x hx y hy hxy, abs_nonneg (h y - h x)]
  have h1 : eVariationOn h (Icc a b) ≤ eVariationOn G (Icc a b) := by
    refine iSup_mono fun p => Finset.sum_le_sum fun i _ => ?_
    have hu := p.2.2.1 (Nat.le_succ i)
    have h1 := key _ (p.2.2.2 i) _ (p.2.2.2 (i+1)) hu
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (h1.trans (le_abs_self _))
  refine h1.trans ?_
  have h2 := hGm.eVariationOn_eq (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
  rw [inter_self] at h2
  rw [h2]
  simp only [hG, ite_eq_right (not_le.mpr hab), lt_irrefl, le_refl, ite_true, ite_false, sub_zero]

theorem cap_mem (hf : ∀ x, 0 ≤ f x) (hH : 0 ≤ H) (x : ℝ) : min (f x) H ∈ Icc 0 H :=
  ⟨le_min (hf x) hH, min_le_right _ _⟩

/-- One piece. -/
theorem vary_one (hf : ∀ x, 0 ≤ f x) (hH : 0 ≤ H) (hab : a < b) (h : Mono f (Ioo a b)) :
    eVariationOn (fun x => min (f x) H) (Icc a b) ≤ ENNReal.ofReal (3*H) := by
  have h0 := cap_mem hf hH
  rcases h with h | h
  · have hm : MonotoneOn (fun x => min (f x) H) (Ioo a b) := fun x hx y hy hxy => min_le_min (h hx hy hxy) le_rfl
    refine vary_mono hab h0 hm h0 fun x hx y hy hxy => ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (hm hx hy hxy))]
  · have hm : AntitoneOn (fun x => min (f x) H) (Ioo a b) := fun x hx y hy hxy => min_le_min (h hx hy hxy) le_rfl
    refine vary_mono (m := fun x => H - min (f x) H) hab h0 (fun x hx y hy hxy => sub_le_sub_left (hm hx hy hxy) _)
      (fun x => ⟨by linarith [(h0 x).2], by linarith [(h0 x).1]⟩) fun x hx y hy hxy => ?_
    have := hm hx hy hxy
    simp only at this
    rw [abs_of_nonpos (by linarith)]; linarith

theorem vary_all (hf : ∀ x, 0 ≤ f x) (hH : 0 ≤ H) (E : Finset ℝ) : ∀ a b, a ≤ b →
    (∀ c d, a ≤ c → c < d → d ≤ b → Disjoint (Ioo c d) (E : Set ℝ) → Mono f (Ioo c d)) →
    eVariationOn (fun x => min (f x) H) (Icc a b) ≤ ENNReal.ofReal (2^E.card*(3*H)) := by
  induction E using Finset.induction_on with
  | empty =>
    intro a b hab h
    rcases hab.eq_or_lt with h1 | h1
    · subst h1; rw [Icc_self, eVariationOn.subsingleton _ subsingleton_singleton]; exact zero_le
    · simpa using vary_one hf hH h1 (h a b le_rfl h1 le_rfl (by simp))
  | insert p E hp ih =>
    intro a b hab h
    have hpow : (2:ℝ)^(insert p E).card*(3*H) = 2^E.card*(3*H) + 2^E.card*(3*H) := by
      rw [Finset.card_insert_of_notMem hp, pow_succ]; ring
    by_cases hpab : p ∈ Icc a b
    · have e := eVariationOn.Icc_add_Icc (fun x => min (f x) H) (s := univ) hpab.1 hpab.2 (mem_univ p)
      simp only [univ_inter] at e
      rw [← e, hpow, ENNReal.ofReal_add (by positivity) (by positivity)]
      refine add_le_add (ih a p hpab.1 fun c d h1 h2 h3 h4 => h c d h1 h2 (h3.trans hpab.2) ?_)
        (ih p b hpab.2 fun c d h1 h2 h3 h4 => h c d (hpab.1.trans h1) h2 h3 ?_)
      · rw [Finset.coe_insert, disjoint_insert_right]; exact ⟨fun hc => by linarith [hc.2], h4⟩
      · rw [Finset.coe_insert, disjoint_insert_right]; exact ⟨fun hc => by linarith [hc.1], h4⟩
    · refine (ih a b hab fun c d h1 h2 h3 h4 => h c d h1 h2 h3 ?_).trans (ENNReal.ofReal_le_ofReal ?_)
      · rw [Finset.coe_insert, disjoint_insert_right]
        exact ⟨fun hc => hpab ⟨h1.trans hc.1.le, hc.2.le.trans h3⟩, h4⟩
      · rw [hpow]; exact le_add_of_nonneg_right (by positivity)

/-- **The variation of min{f, H}** is at most C H. -/
theorem vary_cap (hf : ∀ x, 0 ≤ f x) (h : MonoPieces f) : ∃ C : ℝ, 0 < C ∧ ∀ H, 0 ≤ H →
    eVariationOn (fun x => min (f x) H) (Icc 0 1) ≤ ENNReal.ofReal (C*H) := by
  obtain ⟨E, hE⟩ := h
  refine ⟨2^E.card*3, by positivity, fun H hH => ?_⟩
  rw [mul_assoc]
  exact vary_all hf hH E 0 1 zero_le_one fun c d h1 h2 h3 h4 => hE c d h1 h2 h3 h4

end OracleCount.PrunedTree.FloorTame
