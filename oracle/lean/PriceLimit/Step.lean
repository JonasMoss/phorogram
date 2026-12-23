module

public import PriceLimit.Sure
public import Budget.Main
import Mathlib.Tactic

/-! # One inequality between two prices

`price_step`: if for all curves at once the cost of thinning at price s is at most c times the cost
at price s' plus e per unit length, then P(s) ≤ P(s') + c (P(s') - P(0)) + e. The inputs are Lemmas
A2 and A3. The optimal partition at price s' appears only path by path, so no measurable choice is
needed. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh Budget

/-- Contacts of the path with a curve, with the two ends. -/
def con (d : ℝ) (m : ℕ) (g u : ℕ → ℝ) : Finset ℕ := zer (fun x => path d g x - u x) 1 0 m

theorem mrg_con_nonneg {s d : ℝ} (hs : 0 ≤ s) (hd : 0 < d) (m : ℕ) (g u : ℕ → ℝ) :
    0 ≤ mrg s d (con d m g u) 0 m :=
  mrg_nonneg hs hd (left_mem_zer _ _ _ _) (right_mem_zer _ _ _ _)

/-- Least priced cost along the path g. -/
def mpr (s d : ℝ) (m : ℕ) (g : ℕ → ℝ) : ℝ := best (pcst s d (path d g)) 0 m

theorem mpr_integrable {d : ℝ} (hd : 0 < d) (s : ℝ) (m : ℕ) :
    Integrable (mpr s d m) gaussLaw :=
  (optP_integrable s 1 1 d m).congr (ae_of_all _ fun g => (best_pcst hd s g m).symm)

theorem mpr_integral {d : ℝ} (hd : 0 < d) (s : ℝ) (m : ℕ) :
    ∫ g, mpr s d m g ∂gaussLaw = priceRisk s 1 1 d m :=
  integral_congr_ae (ae_of_all _ fun g => best_pcst hd s g m)

theorem mpr_nonneg {s d : ℝ} (hs : 0 ≤ s) (hd : 0 < d) (m : ℕ) (g : ℕ → ℝ) :
    0 ≤ mpr s d m g := by
  rw [mpr, best_pcst hd]
  exact opt_nonneg (fun _ _ h => costP_nonneg hs zero_le_one hd.le g h) m

theorem mpr_zero {d : ℝ} (hd : 0 < d) (m : ℕ) (g : ℕ → ℝ) :
    mpr 0 d m g = best (cst d (path d g)) 0 m := by rw [mpr, best_pcst hd, best_cst hd]

/-- The two bounds along one path. -/
theorem step_path (hA2 : LemA2) (hA3 : LemA3) {s s' d ζ θ : ℝ} {m : ℕ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hs' : 0 ≤ s') (hd : 0 < d) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hm : 1 ≤ m*d) (g : ℕ → ℝ) : ∃ u : ℕ → ℝ, ene d u 0 m ≤ mpr s' d m g ∧
      mpr s d m g ≤ mpr s' d m g + mrg s d (con d m g u) 0 m +
        rem ζ θ d (path d g) m (mpr s' d m g) ∧
      mrg s' d (con d m g u) 0 m ≤ mpr s' d m g - mpr 0 d m g +
        rem ζ θ d (path d g) m (mpr s' d m g) := by
  obtain ⟨π, h0, h1, h2⟩ := exists_best (pcst s' d (path d g)) (Nat.zero_le m)
  have h3 : tot (cst d (path d g)) π 0 m ≤ mpr s' d m g := (tot_cst_le hs' h1).trans h2.le
  have h4 := rem_mono (W := path d g) (θ := θ) (m := m) hd hζ h3
  have h5 := hA2 s d ζ θ (path d g) m π hs hs1 hd hζ hζ1 hθ hθ1 hm h0 h1
  have h6 := hA3 s' d ζ θ (path d g) m π hs' hd hζ hζ1 hθ hθ1 hm h0 h1
  refine ⟨Itp d (path d g) π, (ene_itp hd π h1).trans h3, ?_, ?_⟩
  · change best _ _ _ ≤ _
    unfold con; linarith
  · rw [mpr_zero hd]
    unfold con mpr at *; linarith

/-- The remainder is small if ζ, then θ, then d are small. -/
theorem rem_small {P η : ℝ} (hP : 0 ≤ P) (hη : 0 < η) : ∃ ζ θ d₀ : ℝ, 0 < ζ ∧ ζ ≤ 1 ∧ 0 < θ ∧
    θ ≤ 1 ∧ 0 < d₀ ∧ ∀ (d E : ℝ) (m : ℕ), 0 < d → d ≤ d₀ → 1 ≤ m*d → 0 ≤ E → E ≤ P*(m*d) →
      50*ζ*(E + m*d) + 16/ζ^2 * ((m*d/ζ+1)*θ + m*(d^2*fourth)/θ + d*E) ≤ η*(m*d) := by
  have hf := fourth_nonneg
  set ζ := min 1 (η/(150*(P+1))) with hζdef
  have hζ : 0 < ζ := lt_min one_pos (by positivity)
  have hζ1 : ζ ≤ 1 := min_le_left _ _
  have a1 : 50*ζ*(P+1) ≤ η/3 := by
    have : ζ ≤ η/(150*(P+1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set A := 16/ζ^2 with hA
  have hA0 : 0 < A := by positivity
  set θ := min 1 (η*ζ/(6*A)) with hθdef
  have hθ : 0 < θ := lt_min one_pos (by positivity)
  have a2 : A*(2/ζ*θ) ≤ η/3 := by
    have : θ ≤ η*ζ/(6*A) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    rw [show A*(2/ζ*θ) = 2*(θ*A)/ζ by ring, div_le_iff₀ hζ]
    linarith
  set D := A*(fourth/θ+P) + 1 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨ζ, θ, η/(3*D), hζ, hζ1, hθ, min_le_left _ _, by positivity,
    fun d E m hd hd1 hm hE0 hE => ?_⟩
  set l := m*d with hl
  have hl0 : 0 < l := by linarith
  rw [le_div_iff₀ (by positivity)] at hd1
  have b1 : 50*ζ*(E+l) ≤ η/3*l := by
    calc _ ≤ 50*ζ*((P+1)*l) := by gcongr; linarith
      _ = 50*ζ*(P+1)*l := by ring
      _ ≤ _ := by gcongr
  have b2 : A*((l/ζ+1)*θ) ≤ η/3*l := by
    have : l/ζ + 1 ≤ 2/ζ*l := by
      rw [show 2/ζ*l = l/ζ + l/ζ by ring]
      gcongr
      rw [le_div_iff₀ hζ]; linarith
    calc _ ≤ A*(2/ζ*l*θ) := by gcongr
      _ = A*(2/ζ*θ)*l := by ring
      _ ≤ _ := by gcongr
  have b3 : A*(m*(d^2*fourth)/θ + d*E) ≤ η/3*l := by
    calc _ ≤ A*(m*(d^2*fourth)/θ + d*(P*l)) := by gcongr
      _ = d*(A*(fourth/θ+P))*l := by rw [hl]; ring
      _ ≤ d*D*l := by gcongr; linarith
      _ ≤ _ := by gcongr; linarith
  calc _ = 50*ζ*(E+l) + A*((l/ζ+1)*θ) + A*(m*(d^2*fourth)/θ + d*E) := by ring
    _ ≤ _ := by linarith

/-- **One inequality between two prices.** -/
theorem price_step (hA2 : LemA2) (hA3 : LemA3) {s s' c e : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hs' : 0 ≤ s') (hs1' : s' ≤ 1) (hc : 0 ≤ c) (he : 0 ≤ e)
    (h : ∀ d₁ : ℝ, 0 < d₁ → ∃ d, 0 < d ∧ d ≤ d₁ ∧ Sure fun m g => ∀ u, Curve d 4 m u →
      mrg s d (con d m g u) 0 m ≤ c * mrg s' d (con d m g u) 0 m + e*(m*d)) :
    priceP s ≤ priceP s' + c*(priceP s' - priceP 0) + e := by
  refine le_of_forall_pos_le_add fun κ hκ => ?_
  set η := κ/(3+2*c) with hηdef
  have hη : 0 < η := by positivity
  have hηκ : η*(3+2*c) = κ := div_mul_cancel₀ _ (by positivity)
  have hP := priceP_nonneg hs'
  obtain ⟨δ₀, L, hδ₀, hL, hnear⟩ := priceRisk_near hs' hη
  obtain ⟨ζ, θ, d₀, hζ, hζ1, hθ, hθ1, hd₀, hrem⟩ :=
    rem_small (P := priceP s' + η) (by positivity) hη
  obtain ⟨d, hd, hd1, hsure⟩ := h (min 1 (min δ₀ d₀)) (by positivity)
  have hd2 : d ≤ 1 := hd1.trans (min_le_left _ _)
  have hd3 : d ≤ δ₀ := hd1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd4 : d ≤ d₀ := hd1.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨D, hD, hev⟩ := (hsure.and (sure_cost hs' hs1' hd hd2)) (η*d) (by positivity)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hev
  -- a large multiple of D
  set m := D*(m₀ + ⌈(L+1)/d⌉₊) with hmdef
  have hmge : m₀ + ⌈(L+1)/d⌉₊ ≤ m := Nat.le_mul_of_pos_left _ hD
  have hml : L + 1 ≤ m*d := by
    rw [← div_le_iff₀ hd]
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
  have hm1 : 1 ≤ m*d := by linarith
  have hl0 : 0 < m*d := by linarith
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hl0; simp at hl0
    · exact h0
  obtain ⟨B, hBm, hBp, hB⟩ := hm₀ m (by omega) (Dvd.intro _ rfl)
  set r : (ℕ → ℝ) → ℝ := fun g => rem ζ θ d (path d g) m (mpr s' d m g) with hr
  obtain ⟨ri, re⟩ := rem_integral (ζ := ζ) (θ := θ) hd.le m (mpr_integrable hd s' m)
  have hE1 : ∫ g, mpr s' d m g ∂gaussLaw ≤ (priceP s' + η)*(m*d) := by
    rw [mpr_integral hd]; exact hnear d m hd hd3 (by linarith)
  have hE0 : 0 ≤ ∫ g, mpr s' d m g ∂gaussLaw := integral_nonneg fun g => mpr_nonneg hs' hd m g
  have hrE : ∫ g, r g ∂gaussLaw ≤ η*(m*d) := by
    rw [hr, re]; exact hrem d _ m hd hd4 hm1 hE0 hE1
  -- the bound along every path
  have key (g : ℕ → ℝ) : mpr s d m g ≤ mpr s' d m g + r g +
      c*(mpr s' d m g - mpr 0 d m g + r g) + e*(m*d) + B.indicator (fun _ => (m:ℝ)) g := by
    obtain ⟨u, hu1, hu2, hu3⟩ := step_path hA2 hA3 hs hs1 hs' hd hζ hζ1 hθ hθ1 hm1 g
    have h1 := (mrg_con_nonneg hs' hd m g u).trans hu3
    have h2 := mul_nonneg hc h1
    by_cases hg : g ∈ B
    · rw [indicator_of_mem hg]
      have h3 := mrg_le (d := d) hs (left_mem_zer (fun x => path d g x - u x) 1 0 m)
        (right_mem_zer _ _ _ _) (Nat.zero_le m)
      have h4 : s * ((m:ℝ) - (0:ℕ)) ≤ m := by
        rw [Nat.cast_zero, sub_zero]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) hs1
      have h5 : 0 ≤ e*(m*d) := by positivity
      unfold con at hu2 h2
      linarith
    · rw [indicator_of_notMem hg]
      obtain ⟨h3, h4⟩ := hB g hg
      have h5 := h3 u (hu1.trans h4)
      have h6 := mul_le_mul_of_nonneg_left hu3 hc
      linarith
  -- integrate
  have i0 := mpr_integrable hd s' m
  have i6 : Integrable r gaussLaw := ri
  have i7 : Integrable (fun g => mpr s' d m g - mpr 0 d m g) gaussLaw :=
    i0.sub (mpr_integrable hd 0 m)
  have i1 : Integrable (fun g => mpr s' d m g + r g) gaussLaw := i0.add i6
  have i2 : Integrable (fun g => c*(mpr s' d m g - mpr 0 d m g + r g)) gaussLaw :=
    (i7.add i6).const_mul c
  have i3 : Integrable (fun g => mpr s' d m g + r g + c*(mpr s' d m g - mpr 0 d m g + r g))
    gaussLaw := i1.add i2
  have i4 : Integrable (fun g => mpr s' d m g + r g + c*(mpr s' d m g - mpr 0 d m g + r g) +
    e*(m*d)) gaussLaw := i3.add (integrable_const _)
  have i5 : Integrable (B.indicator fun _ : ℕ → ℝ => (m:ℝ)) gaussLaw :=
    (integrable_const _).indicator hBm
  have hint := integral_mono (mpr_integrable hd s m) (i4.add i5) key
  rw [integral_add' i4 i5, integral_add i3 (integrable_const _), integral_add i1 i2,
    integral_add i0 i6, integral_const_mul, integral_add i7 i6,
    integral_sub i0 (mpr_integrable hd 0 m),
    integral_indicator_const _ hBm, mpr_integral hd s, mpr_integral hd 0] at hint
  have h1 := priceP_mul_le hs hd hmpos
  have h2 := priceP_mul_le le_rfl hd hmpos
  have h3 : gaussLaw.real B * (m:ℝ) ≤ η*(m*d) := by
    calc _ ≤ η*d*m := by gcongr
      _ = _ := by ring
  simp only [integral_const, probReal_univ, smul_eq_mul] at hint
  have h4 := mul_le_mul_of_nonneg_left (show ∫ g, mpr s' d m g ∂gaussLaw -
    priceRisk 0 1 1 d m + ∫ g, r g ∂gaussLaw ≤ (priceP s' - priceP 0 + 2*η)*(m*d) by linarith) hc
  refine le_of_mul_le_mul_right ?_ hl0
  calc _ ≤ _ := h1
    _ ≤ (priceP s' + η)*(m*d) + η*(m*d) + c*((priceP s' - priceP 0 + 2*η)*(m*d)) + e*(m*d) +
        η*(m*d) := by linarith
    _ = _ := by rw [← hηκ]; ring

end OracleCount.PriceLimit
