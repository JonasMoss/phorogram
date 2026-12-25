module

public import JumpRisk.Oracle.Average
public import SharpRisk.Joining

/-! # Partitions cut by variation

If a monotone function v bounds the increments of f and grows by at most (m+1)τ inside an
interval, then the interval has a partition into at most m+1 bins, with f varying by at most τ
inside each bin. The bias is then at most τ² times the length, and every bin has scaled variance
at most M. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.JumpRisk
open GeneralPilot hiding bias
open SharpRisk

variable {f v : ℝ → ℝ} {M τ : ℝ} {n N : ℕ} {z e : ℝ}

/-- The risk of a bin in which f varies by at most τ. -/
theorem bin_risk (h : BDens f M) (hn : 0 < n) (hz : 0 ≤ z) (hze : z < e) (he : e ≤ 1)
    (hτ : ∀ x ∈ Ioo z e, ∀ y ∈ Ioo z e, x ≤ y → |f y - f x| ≤ τ) :
    Integrable (fun X => binLossOf f X z e) (iidLaw (densLaw f) n) ∧
      n * ∫ X, binLossOf f X z e ∂iidLaw (densLaw f) n ≤ n*τ^2*(e-z) + M := by
  have := h.prob
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hw := sub_pos.mpr hze
  obtain ⟨h1, h2⟩ := h.mass_var hn hz hze.le he
  have h3 := (integrable_const (bias f z e) (μ := iidLaw (densLaw f) n)).add (h1.div_const (e-z))
  simp only [h.binLoss _ hze]
  refine ⟨h3, ?_⟩
  rw [integral_add (integrable_const _) (h1.div_const _), integral_const, probReal_univ, one_smul,
    integral_div]
  have h4 : bias f z e ≤ τ^2*(e-z) := by
    refine (h.bias_le hze (f ((z+e)/2))).trans ?_
    have h5 := intervalIntegral.integral_mono_on_of_le_Ioo hze.le (h.sq_int (f ((z+e)/2)) z e)
      (intervalIntegrable_const (c := τ^2)) fun x hx => by
        have hm : (z+e)/2 ∈ Ioo z e := ⟨by linarith, by linarith⟩
        have h6 : |f x - f ((z+e)/2)| ≤ τ := by
          rcases le_total x ((z+e)/2) with h7 | h7
          · rw [abs_sub_comm]; exact hτ _ hx _ hm h7
          · exact hτ _ hm _ hx h7
        exact sq_le_sq' (by linarith [(abs_le.mp h6).1]) (abs_le.mp h6).2
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (e-z)] at h5
  have h8 : (∫ X, massErr f X z e ^ 2 ∂iidLaw (densLaw f) n)/(e-z) ≤ M/n := by
    rw [div_le_iff₀ hw]
    refine h2.trans ((div_le_div_of_nonneg_right (h.mass_le hze.le) hn'.le).trans_eq ?_)
    ring
  calc _ ≤ (n:ℝ)*(τ^2*(e-z) + M/n) := by gcongr
    _ = _ := by field_simp

/-- **Cutting by variation.** -/
theorem cut (h : BDens f M) (hn : 0 < n) (he : e ≤ 1) (m : ℕ) : ∀ (z A : ℝ), 0 ≤ z → z ≤ e →
    MonotoneOn v (Ioo z e) → (∀ x ∈ Ioo z e, ∀ y ∈ Ioo z e, x ≤ y → |f y - f x| ≤ v y - v x) →
    (∀ x ∈ Ioo z e, A ≤ v x ∧ v x ≤ A + (m+1)*τ) →
    ∃ C, Patch (fun _ => True) z e C ∧ Integrable (fun X => lossOf f X C) (iidLaw (densLaw f) n) ∧
      n * ∫ X, lossOf f X C ∂iidLaw (densLaw f) n ≤ n*τ^2*(e-z) + M*(m+1) := by
  have hM := h.M_nonneg
  -- one bin, or none
  have one {z c A : ℝ} (hz : 0 ≤ z) (hzc : z ≤ c) (hc : c ≤ 1)
      (hf : ∀ x ∈ Ioo z c, ∀ y ∈ Ioo z c, x ≤ y → |f y - f x| ≤ v y - v x)
      (hA : ∀ x ∈ Ioo z c, A ≤ v x ∧ v x ≤ A + τ) :
      ∃ C, Patch (fun _ => True) z c C ∧
        Integrable (fun X => lossOf f X C) (iidLaw (densLaw f) n) ∧
        n * ∫ X, lossOf f X C ∂iidLaw (densLaw f) n ≤ n*τ^2*(c-z) + M := by
    rcases hzc.eq_or_lt with rfl | hzc
    · exact ⟨∅, patch_empty _, by simp [lossOf], by simpa [lossOf] using hM⟩
    · refine ⟨_, Patch.singleton (allowed := fun _ => True) hzc trivial trivial, ?_⟩
      simp only [lossOf, Finset.sum_singleton]
      exact bin_risk h hn hz hzc hc fun x hx y hy hxy =>
        (hf x hx y hy hxy).trans (by linarith [(hA x hx).1, (hA y hy).2])
  induction m with
  | zero =>
    intro z A hz hze _ hf hA
    simpa using one hz hze he hf fun x hx => by simpa using hA x hx
  | succ m ih =>
    intro z A hz hze hv hf hA
    let S := insert z {x ∈ Ioo z e | v x ≤ A + τ}
    have hSe : ∀ x ∈ S, x ≤ e := by
      rintro x (rfl | hx)
      exacts [hze, hx.1.2.le]
    have hSb : BddAbove S := ⟨e, hSe⟩
    have hzS : z ∈ S := mem_insert _ _
    set c := sSup S
    have hzc : z ≤ c := le_csSup hSb hzS
    have hce : c ≤ e := csSup_le ⟨z, hzS⟩ hSe
    have hleft : ∀ x ∈ Ioo z c, v x ≤ A + τ := fun x hx => by
      obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup ⟨z, hzS⟩ hx.2
      rcases hy with rfl | hy
      · exact absurd hx.1 hxy.not_gt
      · exact (hv ⟨hx.1, hx.2.trans_le hce⟩ hy.1 hxy.le).trans hy.2
    have hright : ∀ x ∈ Ioo c e, A + τ ≤ v x := fun x hx => by
      by_contra! hlt
      exact hx.1.not_ge (le_csSup hSb (Or.inr ⟨⟨hzc.trans_lt hx.1, hx.2⟩, hlt.le⟩))
    have s1 : Ioo z c ⊆ Ioo z e := Ioo_subset_Ioo_right hce
    have s2 : Ioo c e ⊆ Ioo z e := Ioo_subset_Ioo_left hzc
    obtain ⟨C, hC, iC, bC⟩ := one hz hzc (hce.trans he)
      (fun x hx y hy => hf x (s1 hx) y (s1 hy)) fun x hx => ⟨(hA x (s1 hx)).1, hleft x hx⟩
    obtain ⟨D, hD, iD, bD⟩ := ih c (A+τ) (hz.trans hzc) hce (hv.mono s2)
      (fun x hx y hy => hf x (s2 hx) y (s2 hy)) fun x hx => ⟨hright x hx, by
        have := (hA x (s2 hx)).2
        push_cast at this
        linarith⟩
    refine ⟨C ∪ D, hC.append hD hzc hce, ?_⟩
    simp only [hC.lossOf_append hD]
    refine ⟨iC.add iD, ?_⟩
    rw [integral_add iC iD]
    push_cast
    linarith

/-- Partitions of all blocks fit together to one partition of [0,1]. -/
theorem join_patch {W : ℕ → ℝ} {X : Fin n → ℝ} (J : ℕ) (hW : ∀ i < J, ∃ C,
      Patch (fun _ => True) ((i:ℝ)/N) (((i:ℝ)+1)/N) C ∧ n * lossOf f X C = W i) :
    ∃ C, Patch (fun _ => True) 0 ((J:ℝ)/N) C ∧ n * lossOf f X C = ∑ i ∈ Finset.range J, W i := by
  induction J with
  | zero => exact ⟨∅, by simpa using patch_empty 0, by simp [lossOf]⟩
  | succ J ih =>
    obtain ⟨C, hC, hl⟩ := ih fun i hi => hW i (hi.trans (Nat.lt_succ_self J))
    obtain ⟨C', hC', hl'⟩ := hW J (Nat.lt_succ_self J)
    have h1 : (J:ℝ)/N ≤ ((J:ℝ)+1)/N := by gcongr; linarith
    refine ⟨C ∪ C', by push_cast; exact hC.append hC' (by positivity) h1, ?_⟩
    rw [hC.lossOf_append hC', mul_add, hl, hl', Finset.sum_range_succ]

end OracleCount.JumpRisk
