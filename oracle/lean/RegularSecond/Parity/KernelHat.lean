module
public import RegularSecond.LineSpline.Dq

/-! # The local equations for a reproducing kernel

Testing against a triangular spline at an interior knot reduces the
reproducing property to the tridiagonal Gram equations there. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Parity
open LineSpline

variable {Ω U : Set ℝ} {k : ℝ → ℝ → ℝ} {h δ x y z : ℝ} {j : ℤ}

private def tent (δ z x : ℝ) := max 0 (1 - |x-z|/δ)

private theorem tent_zero (hd : 0 < δ) (hx : δ ≤ |x-z|) : tent δ z x = 0 := by
  rw [tent, max_eq_left]
  exact sub_nonpos.mpr ((one_le_div hd).mpr hx)

private theorem tent_left (hd : 0 < δ) (hx : x ∈ Icc (z-δ) z) :
    tent δ z x = (x-(z-δ))/δ := by
  rw [tent,abs_of_nonpos (sub_nonpos.mpr hx.2),max_eq_right]
  · field_simp;ring
  · rw [sub_nonneg,div_le_one hd];linarith [hx.1]

private theorem tent_right (hd : 0 < δ) (hx : x ∈ Icc z (z+δ)) :
    tent δ z x = 1 - (x-z)/δ := by
  rw [tent,abs_of_nonneg (sub_nonneg.mpr hx.1),max_eq_right]
  rw [sub_nonneg,div_le_one hd];linarith [hx.2]

theorem positive (P : Pair Ω U) (hx : 0 < x) : x ∈ U := by
  rcases P.dom with rfl|rfl
  · exact mem_univ _
  · exact hx

private theorem tent_spline (P : Pair Ω U) (hd : 0 < δ) (hz : z = j*δ) (hp : δ < z) :
    LineSpline Ω δ (tent δ z) := by
  refine ⟨fun x hx => tent_zero hd ?_,?_,?_⟩
  · have h0 : x ≤ 0 := le_of_not_gt fun h => hx (P.sub (positive P h))
    exact le_trans (by linarith) (neg_le_abs _)
  · have hc : Continuous (tent δ z) := by unfold tent;fun_prop
    have hk : HasCompactSupport (tent δ z) :=
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := z-δ) (b := z+δ)) fun x hx => by
          have h : |x-z| < δ := lt_of_not_ge fun h => hx (tent_zero hd h)
          exact ⟨by linarith [(abs_lt.mp h).1],by linarith [(abs_lt.mp h).2]⟩
    exact hc.memLp_of_hasCompactSupport hk
  · intro i _ x hx
    obtain ⟨hl,hr⟩ := hx
    rcases lt_trichotomy i j with h|rfl|h
    · by_cases he : i + 1 = j
      · have e : (i:ℝ)+1 = j := by exact_mod_cast he
        have e1 : (i:ℝ)*δ = z-δ := by rw [hz,← e];ring
        have e2 : ((i:ℝ)+1)*δ = z := by rw [e,hz]
        rw [e1] at hl
        rw [e2] at hr
        rw [e1,e2,tent_left hd ⟨hl,hr⟩,tent_left hd (left_mem_Icc.mpr (by linarith)),
          tent_left hd (right_mem_Icc.mpr (by linarith))]
        field_simp;ring
      · have e : (i:ℝ)+2 ≤ j := by exact_mod_cast (show i+2 ≤ j by omega)
        have bound := mul_le_mul_of_nonneg_right e hd.le
        have t (u : ℝ) (hu : u ≤ ((i:ℝ)+1)*δ) : tent δ z u = 0 :=
          tent_zero hd (le_trans (by rw [hz];linarith) (neg_le_abs _))
        rw [t x hr, t _ (by linarith),t _ le_rfl];ring
    · have e2 : ((i:ℝ)+1)*δ = z+δ := by rw [hz];ring
      rw [← hz] at hl ⊢
      rw [e2] at hr ⊢
      rw [tent_right hd ⟨hl,hr⟩,tent_right hd (left_mem_Icc.mpr (by linarith)),
        tent_right hd (right_mem_Icc.mpr (by linarith))]
      field_simp;ring
    · have e : (j:ℝ)+1 ≤ i := by exact_mod_cast h
      have bound := mul_le_mul_of_nonneg_right e hd.le
      have t (u : ℝ) (hu : (i:ℝ)*δ ≤ u) : tent δ z u = 0 :=
        tent_zero hd (le_trans (by rw [hz];linarith) (le_abs_self _))
      rw [t x hl,t _ le_rfl,t _ (by linarith)];ring

/-- Exact integration of the product of two affine functions on one cell. -/
private theorem affine_pair (hd : 0 < δ) (a b c d p : ℝ) :
    (∫ t in Ioc p (p+δ), (a + b*(t-p)) * (c+d*(t-p))) =
      a*c*δ + (a*d+b*c)*δ^2/2 + b*d*δ^3/3 := by
  rw [← intervalIntegral.integral_of_le (by linarith)]
  have h (t : ℝ) : HasDerivAt
      (fun t => a*c*(t-p) + (a*d+b*c)*(t-p)^2/2 + b*d*(t-p)^3/3)
      ((a + b*(t-p)) * (c+d*(t-p))) t := by
    have h1 := (hasDerivAt_id' t).sub_const p
    have := ((h1.const_mul (a*c)).add (((h1.pow 2).const_mul (a*d+b*c)).div_const 2)).add
      (((h1.pow 3).const_mul (b*d)).div_const 3)
    refine this.congr_deriv ?_
    push_cast; simp;ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((by fun_prop : Continuous fun t => (a + b*(t-p)) * (c+d*(t-p))).intervalIntegrable _ _)]
  ring

theorem left_linear (P : Pair Ω U) (_hd : 0 < δ) (hz : z = j*δ) (hp : δ < z)
    {s : ℝ → ℝ} (hs : LineSpline Ω δ s) (hx : x ∈ Icc (z-δ) z) :
    s x = s (z-δ) + (x-(z-δ))/δ * (s z-s (z-δ)) := by
  have e1 : ((j-1:ℤ):ℝ)*δ = z-δ := by push_cast;rw [hz];ring
  have e2 : (((j-1:ℤ):ℝ)+1)*δ = z := by push_cast;rw [hz];ring
  have e := hs.linear (j-1) (by rw [e1];exact P.sub (positive P (by linarith))) x
  rw [e1,e2] at e
  exact e hx

theorem right_linear (P : Pair Ω U) (hd : 0 < δ) (hz : z = j*δ) (hp : δ < z)
    {s : ℝ → ℝ} (hs : LineSpline Ω δ s) (hx : x ∈ Icc z (z+δ)) :
    s x = s z + (x-z)/δ * (s (z+δ)-s z) := by
  have e2 : ((j:ℝ)+1)*δ = z+δ := by rw [hz];ring
  have e := hs.linear j (by rw [← hz];exact P.sub (positive P (by linarith))) x
  rw [← hz,e2] at e
  exact e hx

theorem equation (P : Pair Ω U) (H : SplineKernel Ω δ k) (hd : 0 < δ)
    (hz : z = j*δ) (hp : δ < z) (hy : y ∈ U) :
    δ*k (z-δ) y + 4*(δ*k z y) + δ*k (z+δ) y =
      6 * max 0 (1 - |y-z|/δ) := by
  have ht := tent_spline P hd hz hp
  have hs := H.spline y (P.sub hy)
  have hi : Integrable (fun x => k x y * tent δ z x) := hs.sq.integrable_mul ht.sq
  have h := H.reproduces _ ht y (P.sub hy)
  have e : (∫ x in Ioc (z-δ) z, k x y * tent δ z x) +
      (∫ x in Ioc z (z+δ), k x y * tent δ z x) = tent δ z y := by
    have d : Disjoint (Ioc (z-δ) z) (Ioc z (z+δ)) :=
      Set.disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2
    rw [← setIntegral_union d
      measurableSet_Ioc hi.integrableOn hi.integrableOn]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans h
    intro x hx
    have h0 : δ ≤ |x-z| := le_of_not_gt fun hc => hx (by
      rcases le_or_gt x z with h|h
      · exact .inl ⟨by linarith [(abs_lt.mp hc).1],h⟩
      · exact .inr ⟨h,by linarith [(abs_lt.mp hc).2]⟩)
    rw [tent_zero hd h0,mul_zero]
  have h1 := affine_pair hd (k (z-δ) y) ((k z y - k (z-δ) y)/δ) 0 (1/δ) (z-δ)
  rw [sub_add_cancel] at h1
  have h2 := affine_pair hd (k z y) ((k (z+δ) y - k z y)/δ) 1 (-1/δ) z
  have l : (∫ x in Ioc (z-δ) z, k x y * tent δ z x) =
      k (z-δ) y * δ/6 + k z y * δ/3 := by
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioc ?_) (h1.trans ?_)
    · intro x hx
      have hxx := Ioc_subset_Icc_self hx
      dsimp only
      rw [left_linear P hd hz hp hs hxx,tent_left hd hxx]
      field_simp;ring
    · field_simp;ring
  have r : (∫ x in Ioc z (z+δ), k x y * tent δ z x) =
      k z y * δ/3 + k (z+δ) y * δ/6 := by
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioc ?_) (h2.trans ?_)
    · intro x hx
      have hxx := Ioc_subset_Icc_self hx
      dsimp only
      rw [right_linear P hd hz hp hs hxx,tent_right hd hxx]
      field_simp;ring
    · field_simp;ring
  rw [l,r,tent] at e
  linarith

end OracleCount.RegularSecond.Parity
