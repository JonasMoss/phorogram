module

public import TameBins.ProfileLlnTally
import Mathlib.Tactic

/-!
# The law of large numbers: sums over stretches

The integral `total ρ` is close to a sum over the stretches, and the bins between `α` and `β` are
the bins of the stretches and of two short ends.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
@[expose] public section
namespace TameBins.Profile.Lln
open OracleCount (Bins sampleMass)
open TameBins.Exhaust (seg)
open TameBins.Sparse (place marks Frame num)

variable {f : ℝ → ℝ} {D J : Set ℝ} {n : ℕ} {M z r₀ Y α β ε : ℝ} {r₁ : EReal} {X : Fin n → ℝ}
  {P : Bins} {L i₀ i₁ : ℕ} {ρ : ℝ → ℝ}

/-- The stretch number `i`. -/
def stretch (L i : ℕ) : Set ℝ := Ioc ((i * L : ℕ) : ℝ) (((i * L : ℕ) : ℝ) + L)

theorem stretch_succ (h : i₀ ≤ i₁) : Ioc ((i₀ * L : ℕ) : ℝ) (((i₁ + 1) * L : ℕ) : ℝ) =
    Ioc ((i₀ * L : ℕ) : ℝ) ((i₁ * L : ℕ) : ℝ) ∪ stretch L i₁ ∧
    Disjoint (Ioc ((i₀ * L : ℕ) : ℝ) ((i₁ * L : ℕ) : ℝ)) (stretch L i₁) := by
  constructor
  · rw [stretch, Ioc_union_Ioc_eq_Ioc]
    · push_cast; congr 1; ring
    · exact_mod_cast Nat.mul_le_mul_right L h
    · linarith [L.cast_nonneg (α := ℝ)]
  · exact disjoint_left.2 fun x h1 h2 => absurd h1.2 (not_le.2 h2.1)

/-! ### Bins -/

theorem tally_stretches (h : i₀ ≤ i₁) (k : ℕ) :
    tallyAt f r₀ r₁ (Ioc ((i₀ * L : ℕ) : ℝ) ((i₁ * L : ℕ) : ℝ)) X P k =
      ∑ i ∈ Finset.Ico i₀ i₁, tallyAt f r₀ r₁ (stretch L i) X P k := by
  induction i₁, h using Nat.le_induction with
  | base =>
    rw [tally_eq, Finset.Ico_self, Finset.sum_empty]
    simp [Counted, Last]
  | succ i₁ h ih =>
    rw [(stretch_succ h).1, tally_union (stretch_succ h).2, ih, Finset.sum_Ico_succ_top h]

/-- The two ends. -/
def ends (α β : ℝ) (L i₀ i₁ : ℕ) : Set ℝ := Ioc α ((i₀ * L : ℕ) : ℝ) ∪ Ioo ((i₁ * L : ℕ) : ℝ) β

theorem cover (h : i₀ ≤ i₁) (h0 : α ≤ ((i₀ * L : ℕ) : ℝ)) (h1 : ((i₁ * L : ℕ) : ℝ) < β) :
    Ioo α β = ends α β L i₀ i₁ ∪ Ioc ((i₀ * L : ℕ) : ℝ) ((i₁ * L : ℕ) : ℝ) ∧
      Disjoint (ends α β L i₀ i₁) (Ioc ((i₀ * L : ℕ) : ℝ) ((i₁ * L : ℕ) : ℝ)) := by
  have h2 : ((i₀ * L : ℕ) : ℝ) ≤ ((i₁ * L : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_right L h
  constructor
  · ext x
    constructor
    · rintro ⟨h3, h4⟩
      rcases le_or_gt x ((i₀ * L : ℕ) : ℝ) with h5 | h5
      · exact .inl (.inl ⟨h3, h5⟩)
      · rcases le_or_gt x ((i₁ * L : ℕ) : ℝ) with h6 | h6
        · exact .inr ⟨h5, h6⟩
        · exact .inl (.inr ⟨h6, h4⟩)
    · rintro ((⟨h3, h4⟩ | ⟨h3, h4⟩) | ⟨h3, h4⟩)
      · exact ⟨h3, by linarith⟩
      · exact ⟨by linarith, h4⟩
      · exact ⟨by linarith, by linarith⟩
  · refine disjoint_left.2 ?_
    rintro x (⟨h3, h4⟩ | ⟨h3, h4⟩) ⟨h5, h6⟩ <;> linarith

theorem tally_window (h : i₀ ≤ i₁) (h0 : α ≤ ((i₀ * L : ℕ) : ℝ)) (h1 : ((i₁ * L : ℕ) : ℝ) < β)
    (k : ℕ) : tallyAt f r₀ r₁ (Ioo α β) X P k = tallyAt f r₀ r₁ (ends α β L i₀ i₁) X P k +
      ∑ i ∈ Finset.Ico i₀ i₁, tallyAt f r₀ r₁ (stretch L i) X P k := by
  rw [(cover h h0 h1).1, tally_union (cover h h0 h1).2, tally_stretches h]

/-- The numbers of points in disjoint parts of the stretches add up. -/
theorem num_parts {Ξ : Set ℝ} (hΞ : Ξ.Finite) (I : ℕ → Set ℝ) (hI : ∀ i, I i ⊆ stretch L i)
    (A : Finset ℕ) : ∑ i ∈ A, num Ξ (I i) = num Ξ (⋃ i ∈ A, I i) := by
  classical
  have hd : ∀ i j, i < j → Disjoint (I i) (I j) := fun i j hij => disjoint_left.2 fun x h1 h2 => by
    have h3 := (hI i h1).2
    have h4 := (hI j h2).1
    have : (((i + 1) * L : ℕ) : ℝ) ≤ ((j * L : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right L hij
    push_cast at *
    linarith
  induction A using Finset.induction_on with
  | empty => simp [num]
  | insert a A ha ih =>
    rw [Finset.sum_insert ha, ih, Finset.set_biUnion_insert, num, num, num, inter_union_distrib_left,
      ncard_union_eq _ (hΞ.inter_of_left _) (hΞ.inter_of_left _)]
    refine Disjoint.mono inter_subset_right inter_subset_right ?_
    rw [disjoint_iUnion₂_right]
    intro j hj
    rcases lt_or_gt_of_ne (fun e : a = j => ha (e ▸ hj)) with h | h
    · exact hd _ _ h
    · exact (hd _ _ h).symm

/-! ### The integral -/

theorem mass_preimage (h : Frame f D n M z r₀ r₁ Y) (hJ : MeasurableSet J) (hs : J ⊆ Ioo 0 Y) :
    ∫ x in place f n r₀ ⁻¹' J, n * f x = volume.real J := by
  have hf := h.density
  have := hf.tail
  have hs := Sparse.Prob.spread h J hs hJ
  have hm := (Sparse.Prob.place_cont (n := n) (r₀ := r₀) hf).measurable
  rw [Measure.map_apply hm hJ] at hs
  have h2 := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← measureReal_def, hf.real_eq (hm hJ)] at h2
  rw [integral_const_mul]; exact h2

/-- On a set where `ρ` is nearly constant. -/
theorem near_const (h : Frame f D n M z r₀ r₁ Y) (hJ : MeasurableSet J) (hs : J ⊆ Ioo 0 Y)
    {g : ℝ → ℝ} (hg : IntegrableOn (fun x => g x * (n * f x)) (place f n r₀ ⁻¹' J)) {c w : ℝ}
    (hw : ∀ x, place f n r₀ x ∈ J → |g x - c| ≤ w) :
    |(∫ x in place f n r₀ ⁻¹' J, g x * (n * f x)) - volume.real J * c| ≤ w * volume.real J := by
  have hf := h.density
  have hm := (Sparse.Prob.place_cont (n := n) (r₀ := r₀) hf).measurable hJ
  have hi : IntegrableOn (fun x => (n : ℝ) * f x) (place f n r₀ ⁻¹' J) :=
    (hf.integrable.const_mul _).integrableOn
  rw [← mass_preimage h hJ hs, ← integral_mul_const, ← integral_sub hg (hi.mul_const c),
    ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on
    (hg.sub (hi.mul_const c)).abs (hi.const_mul w) hm fun x hx => ?_)
  have h0 : 0 ≤ (n : ℝ) * f x := mul_nonneg n.cast_nonneg (hf.nonneg x)
  rw [show g x * (n * f x) - n * f x * c = (g x - c) * (n * f x) by ring, abs_mul, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right (hw x hx) h0

theorem integrable_between (h : Frame f D n M z r₀ r₁ Y) (h0 : 0 ≤ α) (h1 : β ≤ Y)
    (hρ : ContinuousOn ρ (Icc ε M)) (hρ1 : ∀ lam ∈ Icc ε M, |ρ lam| ≤ 1)
    (hs : ∀ x ∈ between f n r₀ r₁ α β, ε ≤ strength f n z x) :
    IntegrableOn (fun x => ρ (strength f n z x) * (n * f x)) (place f n r₀ ⁻¹' Ioo α β) := by
  have hf := h.density
  have hb := Assembly.between_eq h h0 h1
  have hmem : ∀ x ∈ place f n r₀ ⁻¹' Ioo α β, strength f n z x ∈ Icc ε M := fun x hx => by
    rw [← hb] at hx; exact ⟨hs x hx, h.small x hx.1⟩
  have hm : MeasurableSet (place f n r₀ ⁻¹' Ioo α β) :=
    (Sparse.Prob.place_cont (n := n) (r₀ := r₀) hf).measurable measurableSet_Ioo
  have hc : ContinuousOn (fun x => ρ (strength f n z x)) (place f n r₀ ⁻¹' Ioo α β) := by
    refine hρ.comp ?_ hmem
    refine continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).mul
      (h.cont.mono fun x hx => ?_))
    rw [← hb] at hx; exact hx.1
  refine Integrable.bdd_mul (c := 1) (hf.integrable.const_mul _).integrableOn
    (hc.aestronglyMeasurable hm) ?_
  exact (ae_restrict_iff' hm).2 (ae_of_all _ fun x hx => hρ1 _ (hmem x hx))

/-- **The Riemann sum.** -/
theorem total_near (h : Frame f D n M z r₀ r₁ Y) (hα : 0 ≤ α) (hβ : β ≤ Y)
    (hρ : ContinuousOn ρ (Icc ε M)) (hρ1 : ∀ lam ∈ Icc ε M, |ρ lam| ≤ 1)
    (hs : ∀ x ∈ between f n r₀ r₁ α β, ε ≤ strength f n z x) (hi : i₀ ≤ i₁)
    (h0 : α ≤ ((i₀ * L : ℕ) : ℝ)) (h1 : ((i₁ * L : ℕ) : ℝ) < β) {c : ℕ → ℝ} {w : ℝ}
    (hw : ∀ i ∈ Finset.Ico i₀ i₁, ∀ x, place f n r₀ x ∈ stretch L i →
      |ρ (strength f n z x) - c i| ≤ w) :
    |total ρ f n z r₀ r₁ α β - ∑ i ∈ Finset.Ico i₀ i₁, L * c i| ≤
      ((i₀ * L : ℕ) - α) + (β - (i₁ * L : ℕ)) + w * (L * (Finset.Ico i₀ i₁).card) := by
  have hf := h.density
  have hint := integrable_between h hα hβ hρ hρ1 hs
  have hb := Assembly.between_eq h hα hβ
  have hV := (Sparse.Prob.place_cont (n := n) (r₀ := r₀) hf).measurable
  have hsub : Ioo α β ⊆ Ioo 0 Y := Ioo_subset_Ioo hα hβ
  obtain ⟨c1, c2⟩ := cover hi h0 h1
  have hme : MeasurableSet (ends α β L i₀ i₁) := measurableSet_Ioc.union measurableSet_Ioo
  rw [total, hb]
  set g := fun x => ρ (strength f n z x) * (n * f x)
  -- the stretches
  have hst : ∀ j, i₀ ≤ j → j ≤ i₁ →
      |(∫ x in place f n r₀ ⁻¹' Ioc ((i₀ * L : ℕ) : ℝ) ((j * L : ℕ) : ℝ), g x) -
        ∑ i ∈ Finset.Ico i₀ j, L * c i| ≤ w * (L * (Finset.Ico i₀ j).card) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; simp
    | succ j hj ih =>
      intro hj1
      have ih := ih (by omega)
      obtain ⟨d1, d2⟩ := stretch_succ (L := L) hj
      have hj' : (((j + 1) * L : ℕ) : ℝ) ≤ ((i₁ * L : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right L hj1
      have hsubj : Ioc ((i₀ * L : ℕ) : ℝ) (((j + 1) * L : ℕ) : ℝ) ⊆ Ioo α β := fun x hx =>
        ⟨h0.trans_lt hx.1, (hx.2.trans hj').trans_lt h1⟩
      rw [d1] at hsubj ⊢
      have a1 := (subset_union_left.trans hsubj)
      have a2 := (subset_union_right.trans hsubj)
      rw [preimage_union, setIntegral_union (d2.preimage _) (hV measurableSet_Ioc)
        (hint.mono_set (preimage_mono a1)) (hint.mono_set (preimage_mono a2)),
        Finset.sum_Ico_succ_top hj, Nat.card_Ico, Nat.succ_sub hj]
      have h3 := near_const (J := stretch L j) h measurableSet_Ioc (a2.trans hsub)
        (hint.mono_set (preimage_mono a2)) (hw j (Finset.mem_Ico.2 ⟨hj, hj1⟩))
      have h4 : volume.real (stretch L j) = L := by
        rw [stretch, Real.volume_real_Ioc_of_le (by linarith [L.cast_nonneg (α := ℝ)])]; ring
      rw [h4] at h3
      rw [Nat.card_Ico] at ih
      rw [add_sub_add_comm]
      refine (abs_add_le _ _).trans ((add_le_add ih h3).trans_eq ?_)
      push_cast; ring
  have he : ends α β L i₀ i₁ ⊆ Ioo α β := c1 ▸ subset_union_left
  have hc : Ioc ((i₀ * L : ℕ) : ℝ) ((i₁ * L : ℕ) : ℝ) ⊆ Ioo α β := c1 ▸ subset_union_right
  have h5 : |∫ x in place f n r₀ ⁻¹' ends α β L i₀ i₁, g x| ≤
      ((i₀ * L : ℕ) - α) + (β - (i₁ * L : ℕ)) := by
    have := near_const (c := 0) (w := 1) h hme (he.trans hsub) (hint.mono_set (preimage_mono he))
      fun x hx => by
        rw [sub_zero]
        have hx' : x ∈ between f n r₀ r₁ α β := hb ▸ he hx
        exact hρ1 _ ⟨hs x hx', h.small x hx'.1⟩
    rw [mul_zero, sub_zero, one_mul] at this
    refine this.trans ((measureReal_union_le _ _).trans_eq ?_)
    rw [Real.volume_real_Ioc_of_le h0, Real.volume_real_Ioo_of_le h1.le]
  rw [c1, preimage_union, setIntegral_union (c2.preimage _) (hV measurableSet_Ioc)
    (hint.mono_set (preimage_mono he)) (hint.mono_set (preimage_mono hc)), add_sub_assoc]
  exact (abs_add_le _ _).trans (add_le_add h5 (hst i₁ hi le_rfl))

/-! ### Numbers -/

/-- Good stretches have small errors, and the bad ones do not matter. -/
theorem sum_compare {ι : Type*} (A : Finset ι) {T Z N e : ι → ℝ} (bad : ι → Prop)
    [DecidablePred bad] (hT : ∀ i ∈ A, 0 ≤ T i ∧ T i ≤ N i) (hZ : ∀ i ∈ A, 0 ≤ Z i ∧ Z i ≤ N i)
    (he : ∀ i ∈ A, 0 ≤ e i) (hg : ∀ i ∈ A, ¬bad i → |T i - Z i| ≤ e i) {b l : ℝ} (hb : 0 < b)
    (hl : 0 < l) : |∑ i ∈ A, T i - ∑ i ∈ A, Z i| ≤
      ∑ i ∈ A, e i + b / l * ∑ i ∈ A, N i ^ 2 + (A.filter bad).card * (l / (4 * b)) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have h2 : 0 ≤ b / l * N i ^ 2 := by positivity
  split_ifs with h
  · have h1 : |T i - Z i| ≤ N i := by
      rw [abs_le]; constructor <;> linarith [hT i hi, hZ i hi]
    have h3 : N i ≤ b / l * N i ^ 2 + l / (4 * b) := by
      have h4 : b / l * N i ^ 2 + l / (4 * b) - N i = b / l * (N i - l / (2 * b)) ^ 2 := by
        field_simp; ring
      have : 0 ≤ b / l * (N i - l / (2 * b)) ^ 2 := by positivity
      linarith
    linarith [he i hi]
  · linarith [hg i hi h]

end TameBins.Profile.Lln
