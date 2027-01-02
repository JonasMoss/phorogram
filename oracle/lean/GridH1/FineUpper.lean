module

public import GridH1.Common
public import GridH1.FineLower
public import Count.Snap

/-! Uniform upper bound over all resolutions, and matching mean order
on the quadratic scale for every nonuniform H¹ density. -/
open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {n : ℕ}

/-- Largest occupied count over grid resolutions and tied exact minimizers. -/
def gridSupOf (f : ℝ → ℝ) (X : Fin n → ℝ) := ⨆ G : ℕ, gridMaxOf f G X

theorem gridMax_le_sup (f : ℝ → ℝ) (G : ℕ) (X : Fin n → ℝ) :
    gridMaxOf f G X ≤ gridSupOf f X :=
  le_ciSup (f := fun G => gridMaxOf f G X)
    ⟨n, by rintro _ ⟨j,rfl⟩; exact (counts_range f j X).2.2⟩ G

theorem sup_range (f : ℝ → ℝ) (X : Fin n → ℝ) :
    0 ≤ gridSupOf f X ∧ gridSupOf f X ≤ n := by
  obtain ⟨h1,h2,_⟩ := counts_range f 1 X
  exact ⟨h1.trans (h2.trans (gridMax_le_sup f 1 X)),ciSup_le fun G => (counts_range f G X).2.2⟩

private theorem sup_dens (hf : Dens f g) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Integrable (gridSupOf f) (iidLaw (densLaw f) n) ∧
      (∫ X, gridSupOf f X ∂iidLaw (densLaw f) n) ≤ C*(n:ℝ)^(2/3:ℝ) := by
  have := hf.prob
  obtain ⟨A,hA,hcomp⟩ := common_loss hf
  obtain ⟨B,hB,hmaj⟩ := hf.majorant
  refine ⟨B+24*A+4,by positivity,fun n => ?_⟩
  have hm : Measurable (gridSupOf (n := n) f) :=
    Measurable.iSup fun G => (counts_measurable hf.cont n G).2
  have hi : Integrable (gridSupOf f) (iidLaw (densLaw f) n) :=
    Integrable.of_bound hm.aestronglyMeasurable n (ae_of_all _ fun X => by
      rw [Real.norm_of_nonneg (sup_range f X).1]
      exact (sup_range f X).2)
  refine ⟨hi,?_⟩
  obtain ⟨_,hn,eq⟩ := cube_scale n
  let T := (n:ℝ)^(1/3:ℝ)
  rw [← eq]
  by_cases ht : 2 ≤ T
  · obtain ⟨D,di,de,dc⟩ := hcomp n T (by linarith) hn
    obtain ⟨V,vi,ve,vc⟩ := hmaj n T ht hn
    have ht0 : 0 < T := by linarith
    have bound : ∀ᵐ X ∂iidLaw (densLaw f) n, gridSupOf f X ≤ V X + 24*T*D X + 4*T^2 := by
      filter_upwards [vc] with X hx
      have fine (G : ℕ) (hg : 4*T^2 ≤ G) : gridMaxOf f G X ≤ V X + 24*T*D X := by
        have hg' : (0:ℝ) < G := lt_of_lt_of_le (by positivity) hg
        obtain ⟨_,P,_,hp,_,he⟩ := counts_attained f X (by exact_mod_cast hg' : 0 < G)
        obtain ⟨Q,hq,hl⟩ := dc X G hg
        rw [he]
        refine (hx _ P hp.1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
        have h := hp.2 Q hq
        rw [hq.histLoss_cont X hf.cont] at h
        exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)).trans hl
      refine ciSup_le fun G => ?_
      rcases le_total (4*T^2) (G:ℝ) with h|h
      · exact (fine G h).trans (le_add_of_nonneg_right (by positivity))
      have h0 : 0 ≤ V X + 24*T*D X := by
        have h1 := fine _ (Nat.le_ceil _)
        exact (counts_range f _ X).1.trans ((counts_range f _ X).2.1.trans h1)
      refine le_trans ?_ (le_add_of_nonneg_left h0)
      by_cases hg : 0 < G
      · obtain ⟨_,P,_,hp,_,he⟩ := counts_attained f X hg
        rw [he]
        exact (Nat.cast_le.mpr (hp.1.occupied_grid_le X)).trans h
      rw [(gridMinOf_zero f X hg).2]
      positivity
    have si : Integrable (fun X => V X + 24*T*D X) (iidLaw (densLaw f) n) :=
      vi.add (di.const_mul _)
    refine (integral_mono_ae hi (si.add (integrable_const _)) bound).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add si (integrable_const _),integral_add vi (di.const_mul _),
      integral_const_mul,integral_const,probReal_univ,one_smul]
    linarith [mul_le_mul_of_nonneg_left de (by positivity : 0 ≤ 24*T)]
  refine (integral_mono hi (integrable_const (n:ℝ)) fun X => (sup_range f X).2).trans ?_
  rw [integral_const,probReal_univ,one_smul]
  exact le_trans hn.le (le_trans (le_of_eq (pow_succ T 2)) (by rw [mul_comm]; gcongr; linarith))

/-- The supremum is inside the expectation. Arbitrary zeros are allowed. -/
theorem grid_sup_upper (h : H1Density f) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Integrable (gridSupOf f) (iidLaw (densLaw f) n) ∧
      (∫ X, gridSupOf f X ∂iidLaw (densLaw f) n) ≤ C*(n:ℝ)^(2/3:ℝ) := by
  have eq (n : ℕ) : gridSupOf (n := n) (ext f) = gridSupOf f := by
    funext X
    simp only [gridSupOf,(ext_counts f _ _).2]
  simpa only [eq,h.law_ext] using sup_dens h.dens

/-- Both extremal mean counts have order n^(2/3) above any fixed multiple of n². -/
theorem grid_quadratic_order (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {D : ℝ} (hd : 0 < D) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, D*(n:ℝ)^2 ≤ G →
      c*(n:ℝ)^(2/3:ℝ) ≤ ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n ∧
      (∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n) ≤ ∫ X, gridMaxOf f G X ∂iidLaw (densLaw f) n ∧
      (∫ X, gridMaxOf f G X ∂iidLaw (densLaw f) n) ≤ C*(n:ℝ)^(2/3:ℝ) := by
  have := h.prob
  obtain ⟨c,hc,lo⟩ := grid_quadratic_mean h hne hd
  obtain ⟨C,hC,up⟩ := grid_sup_upper h
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [lo] with n hn G hg
  have hi := counts_integrable h.dens n G
  rw [(ext_counts f n G).1,(ext_counts f n G).2,h.law_ext] at hi
  exact ⟨hn G hg,integral_mono hi.1 hi.2 fun X => (counts_range f G X).2.1,
    (integral_mono hi.2 (up n).1 (gridMax_le_sup f G)).trans (up n).2⟩

/-- One upper tail estimate covers every grid on the same sample. -/
theorem grid_sup_probability (h : H1Density f) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (iidLaw (densLaw f) n).real {X | ∃ G, C*(n:ℝ)^(2/3:ℝ) ≤ gridMaxOf f G X} ≤ δ := by
  have := h.prob
  obtain ⟨A,hA,hup⟩ := grid_sup_upper h
  refine ⟨A/δ,by positivity,fun n hn => ?_⟩
  let μ := iidLaw (densLaw f) n
  let b := A/δ*(n:ℝ)^(2/3:ℝ)
  have hb : 0 < b := by unfold b; positivity
  have tail : μ.real {X | b ≤ gridSupOf f X} ≤ δ := by
    refine le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun X => (sup_range f X).1) (hup n).1 b).trans ((hup n).2.trans ?_)) hb
    unfold b
    field_simp
    exact le_rfl
  refine (measureReal_mono fun X hx => ?_).trans tail
  obtain ⟨G,hG⟩ := hx
  exact hG.trans (gridMax_le_sup f G X)

end OracleCount.GridH1
