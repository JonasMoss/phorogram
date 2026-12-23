module

public import GridGeneral.Fits
public import GridGeneral.Risk

/-! # Long bins near a point with nonzero slope

Step 2 of Proposition B4. Let f have slope a ≠ 0 at x. With probability at least 1 - C/R no bin of
a best grid partition reaches further than R² cells beyond a site within R cells of x. For bins of
medium length the two halves have different means of f, and Chebyshev's inequality bounds the count
errors, so a split would lower the cost. A very long bin costs a fixed positive amount, but the
least loss tends to zero. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {n G : ℕ} {X : Fin n → ℝ} {B : Bins} {l t r x a : ℝ} {i j e J M R : ℕ}

/-! ### Splits and means -/

theorem bias_sq (hf : Continuous f) (h : l < r) : SharpRisk.bias f l r =
    (∫ x in l..r, f x ^ 2) - (prim f r - prim f l)^2/(r-l) := by
  have := (sub_pos.2 h).ne'
  have h1 : IntervalIntegrable (fun x => f x ^ 2) volume l r := (hf.pow 2).intervalIntegrable _ _
  have h2 := hf.intervalIntegrable (μ := volume) l r
  rw [SharpRisk.bias]
  set c := (prim f r - prim f l)/(r-l) with hc
  have e (x : ℝ) : (f x - c)^2 = f x ^ 2 - (2*c*f x - c^2) := by ring
  simp only [e]
  rw [intervalIntegral.integral_sub h1 ((h2.const_mul _).sub intervalIntegrable_const),
    intervalIntegral.integral_sub (h2.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, ← prim_sub hf,
    smul_eq_mul, hc]
  field_simp; ring

/-- If a split does not lower the cost, the difference of the means of f is at most the difference
of the count errors. This is (S) of the note. -/
theorem split_means (hf : Continuous f) (hlt : l < t) (htr : t < r)
    (h : binLossOf f X l r ≤ binLossOf f X l t + binLossOf f X t r) :
    |(prim f r - prim f t)/(r-t) - (prim f t - prim f l)/(t-l)| ≤
      |massErr f X l t/(t-l)| + |massErr f X t r/(r-t)| := by
  have h1 := sub_pos.2 hlt
  have h2 := sub_pos.2 htr
  have h3 : r - l = (t-l) + (r-t) := by ring
  have h4 : (∫ x in l..t, f x ^ 2) + (∫ x in t..r, f x ^ 2) = ∫ x in l..r, f x ^ 2 :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hf.pow 2).intervalIntegrable l t) ((hf.pow 2).intervalIntegrable t r)
  rw [binLossOf_bias hf X (hlt.trans htr), binLossOf_bias hf X hlt, binLossOf_bias hf X htr,
    ← massErr_join (f := f) (X := X) hlt.le htr.le] at h
  rw [bias_sq hf (hlt.trans htr), bias_sq hf hlt, bias_sq hf htr, ← h4, h3] at h
  rw [show prim f r - prim f l = (prim f t - prim f l) + (prim f r - prim f t) by ring] at h
  set u := t - l
  set v := r - t
  set P := prim f t - prim f l
  set P' := prim f r - prim f t
  set E := massErr f X l t
  set E' := massErr f X t r
  have h5 : u*v/(u+v) * ((P'/v - P/u)^2 - (E/u - E'/v)^2) ≤ 0 := by
    have : u*v/(u+v) * ((P'/v - P/u)^2 - (E/u - E'/v)^2) =
        P^2/u + P'^2/v - (P+P')^2/(u+v) + (E+E')^2/(u+v) - E^2/u - E'^2/v := by
      field_simp; ring
    rw [this]; linarith
  have h6 : (P'/v - P/u)^2 ≤ (E/u - E'/v)^2 := by
    have : 0 < u*v/(u+v) := by positivity
    by_contra hne
    exact absurd h5 (not_le.2 (mul_pos this (sub_pos.2 (not_le.1 hne))))
  exact (sq_le_sq.1 h6).trans (abs_sub _ _)

/-- The mean of an almost linear function. -/
theorem mean_near (hf : Continuous f) (hlr : l < r) {ε : ℝ}
    (h : ∀ y ∈ Icc l r, |f y - f x - a*(y-x)| ≤ ε) :
    |(prim f r - prim f l)/(r-l) - f x - a*((l+r)/2 - x)| ≤ ε := by
  have hw := sub_pos.2 hlr
  have h1 : (prim f r - prim f l)/(r-l) - f x - a*((l+r)/2 - x) =
      (∫ y in l..r, (f y - f x - a*(y-x)))/(r-l) := by
    have e : ∀ y, f y - f x - a*(y-x) = f y - (a*y + (f x - a*x)) := fun y => by ring
    simp only [e]
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun y => a*y + (f x - a*x)).intervalIntegrable _ _),
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun y : ℝ => a*y).intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const, smul_eq_mul, ← prim_sub hf]
    field_simp; ring
  rw [h1, abs_div, abs_of_pos hw, div_le_iff₀ hw]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := l) (b := r) (C := ε)
    (f := fun y => f y - f x - a*(y-x)) fun y hy => by
      rw [uIoc_of_le hlr.le] at hy; exact h y (Ioc_subset_Icc_self hy)
  rwa [Real.norm_eq_abs, abs_of_pos hw] at h2

/-! ### Bins of medium length -/

/-- The count errors next to the site e are small, up to J cells. -/
def Calm (f : ℝ → ℝ) (X : Fin n → ℝ) (κ : ℝ) (G J M e : ℕ) : Prop := ∀ j ∈ Finset.Ioc 0 J,
  |massErr f X (gp G e) (gp G (e+j))| ≤ κ * (j * max (j:ℝ) M) / (G:ℝ)^2 ∧
    |massErr f X (gp G (e-j)) (gp G e)| ≤ κ * (j * max (j:ℝ) M) / (G:ℝ)^2

theorem medium_bins (hf : Continuous f) (hn : 0 < n) (hG : 0 < G) (h : GridFit f X G B)
    (ha : a ≠ 0) {ρ : ℝ} (hlin : ∀ y, |y-x| ≤ 2*ρ → |f y - f x - a*(y-x)| ≤ |a|/32 * |y-x|)
    (hR : 2 ≤ R) (he : |gp G e - x| ≤ (R+1)/G) (hJ : ((R:ℝ)+1)/G + J/G ≤ 2*ρ)
    (hC : Calm f X (|a|/16) G J (R^2) e) (hb : (gp G i, gp G j) ∈ B) (hie : i < e) (hej : e < j)
    (h1 : e ≤ i + J) (h2 : j ≤ e + J) : e ≤ i + R^2 ∧ j ≤ e + R^2 := by
  by_contra hne
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha' := abs_pos.2 ha
  have c1 := (hC (e-i) (Finset.mem_Ioc.2 ⟨by omega, by omega⟩)).2
  have c2 := (hC (j-e) (Finset.mem_Ioc.2 ⟨by omega, by omega⟩)).1
  rw [show e - (e-i) = i by omega] at c1
  rw [show e + (j-e) = j by omega] at c2
  have hs := fit_split (k := 0) hf hG h (i := i) (j := j) (by simpa using hb) hie hej
  simp only [cost_gp, zero_add, ← mul_add] at hs
  have hs := split_means hf ((gp_lt hG).2 hie) ((gp_lt hG).2 hej) (le_of_mul_le_mul_left hs hn')
  have w1 : gp G e - gp G i = ((e-i:ℕ):ℝ)/G := by
    unfold gp; rw [Nat.cast_sub hie.le]; ring
  have w2 : gp G j - gp G e = ((j-e:ℕ):ℝ)/G := by
    unfold gp; rw [Nat.cast_sub hej.le]; ring
  have k1 : (1:ℝ) ≤ ((e-i:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ e-i)
  have k2 : (1:ℝ) ≤ ((j-e:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ j-e)
  have k3 : ((R^2:ℕ):ℝ) ≤ ((e-i:ℕ):ℝ) + ((j-e:ℕ):ℝ) := by
    exact_mod_cast (by omega : R^2 ≤ (e-i) + (j-e))
  have k4 : (R:ℝ) + 1 ≤ ((e-i:ℕ):ℝ) + ((j-e:ℕ):ℝ) := by
    have : R + 1 ≤ R^2 := by nlinarith
    exact_mod_cast (by omega : R + 1 ≤ (e-i) + (j-e))
  have k5 : ((e-i:ℕ):ℝ) ≤ J := by exact_mod_cast (by omega : e-i ≤ J)
  have k6 : ((j-e:ℕ):ℝ) ≤ J := by exact_mod_cast (by omega : j-e ≤ J)
  have hlt1 := (gp_lt hG).2 hie
  have hlt2 := (gp_lt hG).2 hej
  set u := ((e-i:ℕ):ℝ)
  set v := ((j-e:ℕ):ℝ)
  have hL : 0 < (u+v)/G := by positivity
  -- the count errors
  have bnd (E w : ℝ) (hw : 1 ≤ w) (hw' : w ≤ u+v)
      (hE : |E| ≤ |a|/16 * (w * max w ((R^2:ℕ):ℝ)) / (G:ℝ)^2) :
      |E/(w/G)| ≤ |a|/16 * ((u+v)/G) := by
    have hw0 : 0 < w := by linarith
    rw [abs_div, abs_of_pos (by positivity : 0 < w/G), div_le_iff₀ (by positivity)]
    refine hE.trans ?_
    have : max w ((R^2:ℕ):ℝ) ≤ u+v := max_le hw' k3
    calc _ ≤ |a|/16 * (w * (u+v)) / (G:ℝ)^2 := by gcongr
      _ = _ := by field_simp
  have b1 := bnd _ u k1 (by linarith) c1
  have b2 := bnd _ v k2 (by linarith) c2
  -- the means
  have near (y : ℝ) (hy : y ∈ Icc (gp G i) (gp G j)) :
      |f y - f x - a*(y-x)| ≤ |a|/16 * ((u+v)/G) := by
    have d1 : |y - gp G e| ≤ J/G := by
      have e1 : u/G ≤ J/G := by gcongr
      have e2 : v/G ≤ J/G := by gcongr
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    have d2 : |y - gp G e| ≤ (u+v)/G := by
      have e1 : 0 ≤ u/G := by positivity
      have e2 : 0 ≤ v/G := by positivity
      rw [add_div, abs_le]; constructor <;> linarith [hy.1, hy.2]
    have d3 : |y - x| ≤ |y - gp G e| + |gp G e - x| := abs_sub_le _ _ _
    have d4 : ((R:ℝ)+1)/G ≤ (u+v)/G := by gcongr
    refine (hlin y (by linarith)).trans ?_
    calc |a|/32 * |y-x| ≤ |a|/32 * (2*((u+v)/G)) := by gcongr; linarith
      _ = _ := by ring
  have m1 := mean_near hf hlt1 fun y hy => near y ⟨hy.1, hy.2.trans hlt2.le⟩
  have m2 := mean_near hf hlt2 fun y hy => near y ⟨hlt1.le.trans hy.1, hy.2⟩
  rw [w1] at m1 hs
  rw [w2] at m2 hs
  set A := (prim f (gp G e) - prim f (gp G i))/(u/G)
  set A' := (prim f (gp G j) - prim f (gp G e))/(v/G)
  have m3 : a*((gp G e + gp G j)/2 - x) - a*((gp G i + gp G e)/2 - x) = a*((u+v)/G)/2 := by
    rw [add_div u v, ← w1, ← w2]; ring
  have m4 : |a*((u+v)/G)/2| = |a| * ((u+v)/G)/2 := by
    rw [abs_div, abs_mul, abs_of_pos hL, abs_two]
  have m5 : |a*((u+v)/G)/2| ≤ |A' - A| + (|a|/16 * ((u+v)/G) + |a|/16 * ((u+v)/G)) := by
    rw [abs_le] at m1 m2
    have := le_abs_self (A' - A)
    have := neg_abs_le (A' - A)
    rw [← m3, abs_le]
    constructor <;> linarith [m1.1, m1.2, m2.1, m2.2]
  have : 0 < |a| * ((u+v)/G) := by positivity
  linarith

/-! ### Chebyshev's inequality -/

theorem inv_sq_sum (J : ℕ) : ∑ j ∈ Finset.Ioc 0 J, 1/(j:ℝ)^2 ≤ 2 := by
  have : ∀ J : ℕ, ∑ j ∈ Finset.Ioc 0 (J+1), 1/(j:ℝ)^2 ≤ 2 - 1/((J:ℝ)+1) := by
    intro J
    induction J with
    | zero => norm_num
    | succ J ih =>
      rw [Finset.sum_Ioc_succ_top (by omega)]
      have : 1/((J+1+1:ℕ):ℝ)^2 ≤ 1/((J:ℝ)+1) - 1/((J:ℝ)+1+1) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith [(Nat.cast_nonneg J : (0:ℝ) ≤ J)]
      push_cast at this ⊢
      linarith
  rcases J with _ | J
  · simp
  · have h0 : 0 ≤ 1/((J:ℝ)+1) := by positivity
    linarith [this J]

/-- One count error over j cells. -/
theorem cell_cheb (hD : Dens f g) (hn : 0 < n) (hG : 0 < G) {κ : ℝ} (hκ : 0 < κ) (hM : 0 < M)
    {p : ℕ} (hj : 0 < j) (hp : p + j ≤ G) :
    (iidLaw (densLaw f) n).real
      {X | ¬ |massErr f X (gp G p) (gp G (p+j))| ≤ κ * (j * max (j:ℝ) M) / (G:ℝ)^2} ≤
      (2 + ∫ x in (0:ℝ)..1, g x ^ 2) * ((G:ℝ)^3/n) / (κ^2 * M) * (1/(j:ℝ)^2) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have := hD.prob
  set c := κ * (j * max (j:ℝ) M) / (G:ℝ)^2 with hc
  have hc0 : 0 < c := by positivity
  have h0 := gp_nonneg G p
  have h1 := (gp_lt hG).2 (show p < p+j by omega)
  have h2 := (gp_le_one hG).2 hp
  obtain ⟨hi, hv⟩ := hD.mass_var hn h0 h1.le h2
  have h3 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun X => sq_nonneg _) hi (c^2)
  have h4 := dens_mass_le hD h0 h1.le h2
  set S := 2 + ∫ x in (0:ℝ)..1, g x ^ 2
  have hS : 0 ≤ S := by
    have : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    positivity
  have hw : gp G (p+j) - gp G p = j/G := by unfold gp; push_cast; ring
  rw [hw] at h4
  have h5 : {X : Fin n → ℝ | ¬ |massErr f X (gp G p) (gp G (p+j))| ≤ c} ⊆
      {X | c^2 ≤ massErr f X (gp G p) (gp G (p+j)) ^ 2} := by
    intro X hX
    rw [mem_ofPred_eq, ← sq_abs (massErr f X _ _)]
    exact pow_le_pow_left₀ hc0.le (not_le.1 hX).le 2
  refine (measureReal_mono h5).trans ?_
  have h6 : c^2 * (iidLaw (densLaw f) n).real
      {X | c^2 ≤ massErr f X (gp G p) (gp G (p+j)) ^ 2} ≤ S * (j/G)/n :=
    h3.trans (hv.trans (div_le_div_of_nonneg_right h4 hn'.le))
  rw [← le_div_iff₀' (by positivity)] at h6
  refine h6.trans ?_
  have h7 : κ^2 * (j:ℝ)^3 * M / (G:ℝ)^4 ≤ c^2 := by
    have : (j:ℝ) * M ≤ max (j:ℝ) M ^ 2 := by
      rw [pow_two]
      exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hM'.le
        (hj'.le.trans (le_max_left _ _))
    calc κ^2 * (j:ℝ)^3 * M / (G:ℝ)^4 = κ^2 * (j:ℝ)^2 * (j * M) / (G:ℝ)^4 := by ring
      _ ≤ κ^2 * (j:ℝ)^2 * (max (j:ℝ) M ^ 2) / (G:ℝ)^4 := by gcongr
      _ = c^2 := by rw [hc]; ring
  calc S * (j/G)/n/c^2 ≤ S * (j/G)/n/(κ^2 * (j:ℝ)^3 * M / (G:ℝ)^4) := by gcongr
    _ = _ := by field_simp

/-- All sites within R of i₀ are calm, up to probability of order 1/R. -/
theorem calm_prob (hD : Dens f g) (hn : 0 < n) (hG : 0 < G) {κ : ℝ} (hκ : 0 < κ) (hR : 1 ≤ R)
    {i₀ : ℕ} (h1 : R + J ≤ i₀) (h2 : i₀ + R + J ≤ G) :
    (iidLaw (densLaw f) n).real {X | ∃ e ∈ Finset.Icc (i₀-R) (i₀+R), ¬ Calm f X κ G J (R^2) e} ≤
      12 * (2 + ∫ x in (0:ℝ)..1, g x ^ 2) * ((G:ℝ)^3/n) / κ^2 * (1/R) := by
  have := hD.prob
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  set A := (2 + ∫ x in (0:ℝ)..1, g x ^ 2) * ((G:ℝ)^3/n) / (κ^2 * ((R^2:ℕ):ℝ)) with hA
  have hA0 : 0 ≤ A := by
    have : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    positivity
  let N (p j : ℕ) : Set (Fin n → ℝ) :=
    {X | ¬ |massErr f X (gp G p) (gp G (p+j))| ≤ κ * (j * max (j:ℝ) ((R^2:ℕ):ℝ)) / (G:ℝ)^2}
  have hsub : {X | ∃ e ∈ Finset.Icc (i₀-R) (i₀+R), ¬ Calm f X κ G J (R^2) e} ⊆
      ⋃ e ∈ Finset.Icc (i₀-R) (i₀+R), ⋃ j ∈ Finset.Ioc 0 J, (N e j ∪ N (e-j) j) := by
    rintro X ⟨e, he, hX⟩
    simp only [Calm, not_forall] at hX
    obtain ⟨j, hj, hX⟩ := hX
    simp only [mem_iUnion]
    refine ⟨e, he, j, hj, ?_⟩
    have h3 : e - j + j = e := by
      have := Finset.mem_Icc.1 he; have := Finset.mem_Ioc.1 hj; omega
    simp only [N, mem_union, mem_ofPred_eq, h3]
    exact not_and_or.1 hX
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  have h3 : ∀ e ∈ Finset.Icc (i₀-R) (i₀+R), (iidLaw (densLaw f) n).real
      (⋃ j ∈ Finset.Ioc 0 J, (N e j ∪ N (e-j) j)) ≤ 4 * A := by
    intro e he
    have he := Finset.mem_Icc.1 he
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have h4 : ∀ j ∈ Finset.Ioc 0 J, (iidLaw (densLaw f) n).real (N e j ∪ N (e-j) j) ≤
        2 * A * (1/(j:ℝ)^2) := by
      intro j hj
      have hj := Finset.mem_Ioc.1 hj
      refine (measureReal_union_le _ _).trans ?_
      have h5 := cell_cheb hD hn hG hκ (M := R^2) (by positivity) hj.1 (show e + j ≤ G by omega)
      have h6 := cell_cheb hD hn hG hκ (M := R^2) (by positivity) hj.1
        (show e - j + j ≤ G by omega)
      linarith
    refine (Finset.sum_le_sum h4).trans ?_
    rw [← Finset.mul_sum]
    nlinarith [inv_sq_sum J]
  refine (Finset.sum_le_card_nsmul _ _ _ h3).trans ?_
  have h4 : ((Finset.Icc (i₀-R) (i₀+R)).card:ℝ) ≤ 3 * R := by
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : i₀ + R + 1 - (i₀-R) ≤ 3 * R)
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq ?_
  rw [hA]; push_cast; field_simp; ring

end OracleCount.GridGeneral
