module

public import RegularSecond.LineSpline.Spline

/-! # The splines of the statement and the splines of the proof -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineSpline

variable {U Ω : Set ℝ} {s s₀ : ℝ → ℝ} {δ x y : ℝ} {j : ℤ}

/-- The domain with its boundary, and without. -/
def Pair (Ω U : Set ℝ) : Prop := (Ω = univ ∧ U = univ) ∨ (Ω = Ici 0 ∧ U = Ioi 0)

theorem Pair.dom (h : Pair Ω U) : IsDom U := h.imp (·.2) (·.2)

theorem Pair.sub (h : Pair Ω U) : U ⊆ Ω := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [subset_rfl, Ioi_subset_Ici_self]

theorem Pair.ae (h : Pair Ω U) : ∀ᵐ x : ℝ, x ∈ Ω → x ∈ U := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .of_forall fun _ _ => mem_univ _
  · have : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
    filter_upwards [this] with x hx h
    exact lt_of_le_of_ne h (Ne.symm hx)

theorem exists_pair (h : Ω ∈ lineDomains) : ∃ U, Pair Ω U := by
  rcases h with rfl | rfl
  exacts [⟨univ, .inl ⟨rfl, rfl⟩⟩, ⟨Ioi 0, .inr ⟨rfl, rfl⟩⟩]

/-- A cell meets U iff its left end is in Ω. -/
theorem Pair.left (h : Pair Ω U) (hδ : 0 < δ) (hx : x ∈ cell δ 0 j) : x ∈ U ↔ (j:ℝ) * δ ∈ Ω := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp
  · constructor
    · intro hU
      have h2 : 0 < x := hU
      have h3 := hx.2
      have h4 : (0:ℝ) < ((j + 1 : ℤ) : ℝ) := by
        push_cast
        by_contra hc
        nlinarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp hc)) hδ.le]
      have h5 : 0 < j + 1 := by exact_mod_cast h4
      have h6 : (0:ℝ) ≤ j := by exact_mod_cast (by omega : 0 ≤ j)
      exact mem_Ici.mpr (by positivity)
    · intro hj
      have hj : 0 ≤ (j:ℝ) * δ := hj
      exact lt_of_le_of_lt (by linarith) hx.1

/-- The slope on cell j of a spline on Ω. -/
def gs (Ω : Set ℝ) [DecidablePred (· ∈ Ω)] (δ : ℝ) (s : ℝ → ℝ) (j : ℤ) : ℝ :=
  if (j:ℝ) * δ ∈ Ω then (s ((j + 1) * δ) - s (j * δ)) / δ else 0

theorem to_spl (P : Pair Ω U) (hδ : 0 < δ) (H : LineSpline Ω δ s₀) : Spl U δ (U.indicator s₀) := by
  classical
  have hU := P.dom
  have lin (j : ℤ) (hj : (j:ℝ) * δ ∈ Ω) (x : ℝ) (hx : x ∈ cell δ 0 j) :
      s₀ x = s₀ (j * δ) + gs Ω δ s₀ j * (x - j * δ) := by
    have h1 := hx.1; have h2 := hx.2
    rw [H.linear j hj x ⟨by linarith, by linarith⟩, gs, ite_eq_left hj]; field_simp
  have hsq : MemLp (U.indicator s₀) 2 volume := H.sq.indicator hU.meas.nullMeasurableSet
  have hG : MemLp (fun x => gs Ω δ s₀ (bin δ 0 x)) 2 volume := by
    refine memLp_step hδ (.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => ?_)
      ((hasSum_cells (a := 0) hδ H.sq.integrable_sq).summable.mul_left (12 / δ ^ 3)))
    by_cases hj : (j:ℝ) * δ ∈ Ω
    · have := (affine_bounds hδ j (lin j hj)).1
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; exact this
    · rw [gs, ite_eq_right hj, zero_pow two_ne_zero]
      exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have hii := ii_of hG
  set W : ℝ → ℝ := fun x => ∫ t in (0:ℝ)..x, gs Ω δ s₀ (bin δ 0 t) with hW
  have hWs (a b : ℝ) : W b - W a = ∫ t in a..b, gs Ω δ s₀ (bin δ 0 t) :=
    intervalIntegral.integral_interval_sub_left (hii _ _) (hii _ _)
  have c1 (j : ℤ) (hj : (j:ℝ) * δ ∈ Ω) (x : ℝ) (hx : x ∈ cell δ 0 j) :
      s₀ x - W x = s₀ (j * δ) - W (j * δ) := by
    have h1 := hx.1; have h2 := hx.2
    have e : W x - W (j * δ) = (x - j * δ) * gs Ω δ s₀ j := by
      rw [hWs, intervalIntegral.integral_congr_ae (g := fun _ => gs Ω δ s₀ j) (.of_forall fun t ht => ?_),
        intervalIntegral.integral_const, smul_eq_mul]
      rw [uIoc_of_le (by linarith)] at ht
      rw [(bin_eq_iff hδ).mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    rw [lin j hj x hx]; linear_combination -e
  have c2 (j : ℤ) (hj : (j:ℝ) * δ ∈ Ω) (i : ℕ) : ((j + i : ℤ) : ℝ) * δ ∈ Ω ∧
      s₀ ((j + i : ℤ) * δ) - W ((j + i : ℤ) * δ) = s₀ (j * δ) - W (j * δ) := by
    induction i with
    | zero => simpa using hj
    | succ i ih =>
      have h1 := (node_mem hδ (j + i)).1
      refine ⟨P.sub ?_, ?_⟩
      · push_cast at h1 ⊢; rw [← add_assoc]
        exact (P.left hδ h1).mpr (by exact_mod_cast ih.1)
      · have := (c1 (j + i) ih.1 _ h1).trans ih.2
        push_cast at this ⊢; rw [← add_assoc]; exact this
  have c3 (x : ℝ) (hx : x ∈ U) (y : ℝ) (hy : y ∈ U) (hxy : x ≤ y) : s₀ y - W y = s₀ x - W x := by
    have h1 := mem_bin hδ x
    have h2 := mem_bin hδ y
    have hb : bin δ 0 x ≤ bin δ 0 y := by
      simp only [bin]; gcongr
    obtain ⟨i, hi⟩ := Int.le.dest hb
    have h3 := (P.left hδ h1).mp hx
    have h4 := c2 _ h3 i
    rw [hi] at h4
    rw [c1 _ h4.1 y h2, h4.2, c1 _ h3 x h1]
  refine (H1.spl (G := gs Ω δ s₀) ⟨hsq, hG, fun x hx => indicator_of_notMem hx _, fun x hx => ?_,
    fun x hx y hy => ?_⟩ hU hδ).1
  · rw [gs, ite_eq_right fun h => hx ((P.left hδ (mem_bin hδ x)).mpr h)]
  · rw [indicator_of_mem hx, indicator_of_mem hy, ← hWs]
    rcases le_total x y with h | h
    · linarith [c3 x hx y hy h]
    · linarith [c3 y hy x hx h]

theorem of_spl (P : Pair Ω U) (hδ : 0 < δ) (H : Spl U δ s) :
    ∃ s₀, LineSpline Ω δ s₀ ∧ ∀ x ∈ U, s₀ x = s x := by
  classical
  have hU := P.dom
  set s₀ : ℝ → ℝ := fun x => if x ∈ U then s x else if x ∈ Ω then s δ - δ * slo δ s 0 else 0 with hs
  have hin (x : ℝ) (hx : x ∈ U) : s₀ x = s x := ite_eq_left hx
  refine ⟨s₀, ⟨fun x hx => ?_, ?_, fun j hj => ?_⟩, hin⟩
  · rw [hs]; dsimp only; rw [ite_eq_right fun h => hx (P.sub h), ite_eq_right hx]
  · refine (H1.sq H).ae_eq ?_
    filter_upwards [P.ae] with x hx
    by_cases h : x ∈ U
    · exact (hin x h).symm
    · rw [H1.off H x h, hs]; dsimp only; rw [ite_eq_right h, ite_eq_right fun h' => h (hx h')]
  · have hc (x : ℝ) (hx : x ∈ cell δ 0 j) : x ∈ U := (P.left hδ hx).mpr hj
    have key (x : ℝ) (hx : x ∈ cell δ 0 j) : s₀ x = s₀ (j * δ) + (x - j * δ) * slo δ s j := by
      have hx' := hc x hx
      rw [hin x hx']
      by_cases h : (j:ℝ) * δ ∈ U
      · rw [hin _ h]
        have h1 := H1.ftc H _ h x hx'
        have h2 : ∫ t in (j:ℝ) * δ..x, sl δ s t = (x - j * δ) * slo δ s j := by
          rw [intervalIntegral.integral_congr_ae (g := fun _ => slo δ s j) (.of_forall fun t ht => ?_),
            intervalIntegral.integral_const, smul_eq_mul]
          rw [uIoc_of_le (by linarith [hx.1])] at ht
          rw [sl, (bin_eq_iff hδ).mpr ⟨by linarith [ht.1], by linarith [ht.2, hx.2]⟩]
        linarith
      · have h0 : (j:ℝ) * δ = 0 := by
          rcases P with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd (mem_univ _) h
          · exact le_antisymm (not_lt.mp h) hj
        have hj0 : j = 0 := by
          have := (mul_eq_zero.mp h0).resolve_right hδ.ne'; exact_mod_cast this
        subst hj0
        have h1 := H.lin hU hδ hx (node_mem hδ 0).1
        rw [hs]; dsimp only; rw [ite_eq_right h, ite_eq_left hj]
        push_cast at h1 ⊢
        rw [zero_add, one_mul] at h1
        linear_combination -h1
    have h1 := key _ (node_mem hδ j).1
    intro x hx
    rw [h1]
    rcases hx.1.eq_or_lt with h2 | h2
    · rw [← h2]; ring
    · rw [key x ⟨by linarith, by linarith [hx.2]⟩]; field_simp; ring

end OracleCount.RegularSecond.LineSpline
