module
public import GridCounts.WindowMomentDepth
public import GridCounts.ConeSampleSelect
import Mathlib.Tactic

/-! # Expected charge for the fixed sample

For oracle/notes/ratio-one-general.md, §3, Corollary 3. Test for common
knots at the two ends of the window, leaving a gap on either side
of the cell. The last cell may be short. The cell second moments
from Lemma 2 remain hypotheses.
-/

open Set MeasureTheory Real Filter
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {n r : ℕ} {T G β₀ a A B L U σ : ℝ}

def flankMiss (n : ℕ) (T G β₀ a A B L U σ : ℝ) (i : Fin r) : Set (Fin n → ℝ) :=
  if windowDepth i ≤ 1 then univ
  else {w | ¬ NaturalKnot n (draw n w) T G β₀ a A B L U σ}

theorem flankMiss_meas (hG : 0 < G) (i : Fin r) :
    MeasurableSet (flankMiss n T G β₀ a A B L U σ i) := by
  unfold flankMiss
  split
  · exact MeasurableSet.univ
  · exact (naturalKnot_meas hG).compl

def cellMiss (n : ℕ) (T G β₀ a A B L U σ : ℝ) (i : Fin r) : Set (Fin n → ℝ) :=
  let s := ((windowDepth i - 1:ℕ):ℝ)/T
  flankMiss n T G β₀ a A B L (L+s) σ i ∪ flankMiss n T G β₀ a A B (U-s) U σ i

/-- A uniform estimate, including windows whose length in natural
units lies strictly between r-1 and r. -/
theorem SampleRate.window_moment {P : Measure ℝ} [IsProbabilityMeasure P]
    {f : ℝ → ℝ} {δ C c : ℝ} {T G : ℕ → ℝ}
    (h : SampleRate P f δ C c) (hc : 0 < c) (hr : SampleRegime T G) (hβ : 0 ≤ β₀) :
    ∀ᶠ n in atTop, ∀ {a A B L U σ Q : ℝ} {r : ℕ} {K : Fin r → (Fin n → ℝ) → ℝ},
      0 ≤ A → A ≤ L → U ≤ B → B ≤ 1 → T n*(B-A) ≤ 2*(Real.log n)^2 →
      δ ≤ |σ| → PhysicalSlope A B σ f → (r:ℝ)-1 < T n*(U-L) →
      0 ≤ Q → (∀ i, MemLp (K i) 2 (iidLaw P n)) →
      (∀ i, (∫ w, (K i w)^2 ∂iidLaw P n) ≤ Q^2) →
      let E := cellMiss (r := r) n (T n) (G n) β₀ a A B L U σ
      Integrable (windowCharge E K) (iidLaw P n) ∧
        (∫ w, windowCharge E K w ∂iidLaw P n) ≤ windowConstant (max 1 (2*C)) c 4 * Q := by
  filter_upwards [h hr hβ,hr.root,hr.size] with n hrate ht hg
  intro a A B L U σ Q r K ha hL hU hb hw hσ hs hlen hQ hk h₂
  refine flanks_moment (C := C) 1 hc hQ
    (fun i => flankMiss_meas hg i) (fun i => flankMiss_meas hg i) ?_ hk h₂
  intro i hi
  simp only [flankMiss,ite_eq_right hi.not_ge]
  let d : ℝ := ((windowDepth i - 1:ℕ):ℝ)
  have hd : 1 ≤ d := by
    dsimp [d]
    exact_mod_cast (by omega : 1 ≤ windowDepth i - 1)
  have hu : d ≤ T n*(U-L) := by
    apply le_trans _ hlen.le
    rw [le_sub_iff_add_le]
    dsimp [d]
    exact_mod_cast (by unfold windowDepth; omega : windowDepth i - 1 + 1 ≤ r)
  have hgap := (div_le_iff₀' ht).mpr hu
  refine ⟨hrate ha hL (by change L + d/T n ≤ B; linarith) hb hw hd ?_ hσ hs,
    hrate ha (by change A ≤ U - d/T n; linarith) hU hb hw hd ?_ hσ hs⟩
  · rw [add_sub_cancel_left,mul_div_cancel₀ _ ht.ne']
  · rw [sub_sub_cancel,mul_div_cancel₀ _ ht.ne']

theorem NaturalSite.enlarge {F : ℝ → ℝ} {l u t : ℝ}
    (h : NaturalSite n F T G β₀ a A B l u σ t) (hl : L ≤ l) (hu : u ≤ U) :
    NaturalSite n F T G β₀ a A B L U σ t := by
  refine ⟨h.1, Icc_subset_Icc hl hu h.2.1,?_⟩
  intro q β x j hq hβ hx hx₀ hxj fit
  refine h.2.2 hq hβ hx (hx₀.trans hl) (hu.trans hxj) ?_
  exact fit.imp_right fun ⟨h₁,h₂,h₃⟩ => ⟨h₁.trans hl,hu.trans h₂,h₃⟩

/-- Unit cells clipped to the window. Both endpoints count. -/
def windowCell (T L U : ℝ) (i : Fin r) :=
  Icc (L+i.val/T) (min U (L+((i.val:ℝ)+1)/T))

theorem windowCell_cover (ht : 0 < T) (hr : 0 < r) (h : T*(U-L) ≤ r) :
    Icc L U ⊆ ⋃ i : Fin r, windowCell T L U i := by
  rintro x ⟨hx,hx'⟩
  let y := T*(x-L)
  have hy : 0 ≤ y := mul_nonneg ht.le (sub_nonneg.mpr hx)
  have hy' : y ≤ r := (mul_le_mul_of_nonneg_left (sub_le_sub hx' (le_refl L)) ht.le).trans h
  let i : Fin r := ⟨min ⌊y⌋₊ (r-1),by omega⟩
  have hi : (i.val:ℝ) ≤ y :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hy)
  have hi' : y ≤ (i.val:ℝ)+1 := by
    rcases le_total ⌊y⌋₊ (r-1) with hf|hf
    · simpa [i,min_eq_left hf] using (Nat.lt_floor_add_one y).le
    · refine hy'.trans_eq ?_
      dsimp [i]
      rw [min_eq_right hf]
      exact_mod_cast (by omega : r = r-1+1)
  refine mem_iUnion.mpr ⟨i,?_,le_min hx' ?_⟩
  · exact le_sub_iff_add_le'.mp ((div_le_iff₀' ht).mpr hi)
  · exact sub_le_iff_le_add'.mp ((le_div_iff₀' ht).mpr hi')

/-- Every uncharged closed cell is strictly between two sites
common to all eligible fits on the full window. -/
theorem cellMiss_bracket {i : Fin r} {z : Fin n → ℝ}
    (ht : 0 < T) (hlen : (r:ℝ)-1 < T*(U-L))
    (h : z ∉ cellMiss n T G β₀ a A B L U σ i) :
    ∃ c d, NaturalSite n (observedMass n (draw n z)) T G β₀ a A B L U σ c ∧
      NaturalSite n (observedMass n (draw n z)) T G β₀ a A B L U σ d ∧
      c < d ∧ windowCell T L U i ⊆ Icc c d := by
  have hi : 1 < windowDepth i := by
    by_contra! hs
    exact h (Or.inl (by simp [flankMiss,hs]))
  simp only [cellMiss,flankMiss,ite_eq_right hi.not_ge,mem_union,mem_ofPred,not_or,not_not] at h
  obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := h
  let k : ℝ := ((windowDepth i - 1:ℕ):ℝ)
  have kl : k < i.val := by
    dsimp [k]
    exact_mod_cast (by unfold windowDepth at *; omega : windowDepth i - 1 < i.val)
  have kr : (i.val:ℝ)+1+k ≤ (r:ℝ)-1 := by
    rw [le_sub_iff_add_le]
    dsimp [k]
    exact_mod_cast (by unfold windowDepth at *; omega : i.val+1+(windowDepth i - 1)+1 ≤ r)
  have hl := div_lt_div_of_pos_right kl ht
  have hu : L+((i.val:ℝ)+1)/T < U-k/T := by
    have hf := (div_lt_iff₀' ht).mpr (kr.trans_lt hlen)
    rw [add_div] at hf
    linarith
  have hgap : L+k/T ≤ U := by
    linarith [div_nonneg (by positivity : 0 ≤ (i.val:ℝ)+1) ht.le]
  have hleft := hc.2.1.2.trans_lt (add_lt_add_right hl L)
  have hright := hu.trans_le hd.2.1.1
  have hcd : c < d := by
    linarith [div_lt_div_of_pos_right (lt_add_one (i.val:ℝ)) ht]
  exact ⟨c,d,hc.enlarge le_rfl hgap,hd.enlarge (by change L ≤ U-k/T; linarith) le_rfl,
    hcd,Icc_subset_Icc hleft.le ((min_le_right _ _).trans hright.le)⟩

end OracleCount.GridCone
