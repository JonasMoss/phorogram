module

public import LineUpper.NearLower

/-! Existence of the setup in a given interval, and the lower bound for partitions that are nearly optimal only on an interval [A,B] around a
Lebesgue point of f'. The proofs are those of `H1Counts.Lower` and `H1Counts.Main`, without the
comparison partition. -/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount
open H1Counts (Good)
variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ}

/-- f stays away from all constants on [u,v] in the mean square. -/
def Varies (f : ℝ → ℝ) (u v : ℝ) : Prop := ∃ c > 0, ∀ k : ℝ, c ≤ ∫ x in u..v, (f x - k)^2

theorem varies_of_slope {a A B lo hi : ℝ} (hD : Dens f g) (s : Spot f lo hi A B)
    (ha : (∫ x in A..B, |g x - a|) < |a| * ((B-A)/4)) :
    Varies f A (A+(B-A)/4) ∧ Varies f (B-(B-A)/4) B := by
  have hAB := s.lt
  have key (u v : ℝ) (hu : A ≤ u) (hv : v ≤ B) (huv : v-u = (B-A)/4) :
      ∃ c > 0, ∀ k : ℝ, c ≤ ∫ x in u..v, (f x - k)^2 := by
    have hlt : u < v := by linarith
    have hw := sub_pos.mpr hlt
    let k₀ := (prim f v - prim f u)/(v-u)
    have hmin (k : ℝ) : (∫ x in u..v, (f x - k₀)^2) ≤ ∫ x in u..v, (f x - k)^2 := by
      have h1 := loss_centered (X := (fun _ : Fin 0 => (0:ℝ))) hD.cont hlt k
      have h2 := loss_centered (X := (fun _ : Fin 0 => (0:ℝ))) hD.cont hlt k₀
      have h3 : prim f v - prim f u - k₀*(v-u) = 0 := by unfold k₀; field_simp; ring
      rw [h3] at h2
      have h4 : 0 ≤ (prim f v - prim f u - k*(v-u))^2/(v-u) := by positivity
      rw [zero_pow two_ne_zero, zero_div, sub_zero] at h2
      linarith
    refine ⟨∫ x in u..v, (f x - k₀)^2, ?_, hmin⟩
    refine lt_of_le_of_ne (intervalIntegral.integral_nonneg_of_forall hlt.le fun _ => sq_nonneg _) ?_
    intro hz
    have hall : ∀ x ∈ Icc u v, f x = k₀ := by
      intro x hx
      by_contra hne
      have : 0 < ∫ x in u..v, (f x - k₀)^2 := intervalIntegral.integral_pos hlt
        ((hD.cont.sub continuous_const).pow 2).continuousOn (fun _ _ => sq_nonneg _)
        ⟨x, hx, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩
      linarith
    have h1 := hD.ftc u v
    rw [hall u (left_mem_Icc.mpr hlt.le), hall v (right_mem_Icc.mpr hlt.le), sub_self] at h1
    have h2 : (∫ x in u..v, (g x - a)) = -(a*(v-u)) := by
      rw [intervalIntegral.integral_sub (hD.int _ _) intervalIntegrable_const, ← h1,
        intervalIntegral.integral_const, smul_eq_mul]; ring
    have h3 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun x => g x - a) hlt.le
    rw [h2, abs_neg, abs_mul, abs_of_pos hw, huv] at h3
    have h4 : (∫ x in u..v, |g x - a|) ≤ ∫ x in A..B, |g x - a| :=
      intervalIntegral.integral_mono_interval hu hlt.le hv
        (Eventually.of_forall fun _ => abs_nonneg _) (hD.dev_int _ _ _)
    linarith
  exact ⟨key A (A+(B-A)/4) le_rfl (by linarith) (by ring),
    key (B-(B-A)/4) B (by linarith) le_rfl (by ring)⟩

theorem Dens.exists_good_on (h : Dens f g) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hne : ∃ x ∈ Icc u v, f x ≠ f u) : ∃ x, Good f g x ∧ x ∈ Ioo u v := by
  have h1 := (h.int 0 1).ae_hasDerivAt_integral
  have h2 := (h.sq 0 1).ae_hasDerivAt_integral
  by_contra! hno
  have hf (x : ℝ) : f x = f 0 + ∫ t in (0:ℝ)..x, g t := by rw [← h.ftc]; ring
  have hfac : AbsolutelyContinuousOnInterval f 0 1 := by
    have h3 := (h.int 0 1).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
    have h4 : f = fun x => f 0 + ∫ t in (0:ℝ)..x, g t := funext hf
    rw [h4]
    exact (contDiff_const (c := f 0) (n := 1)).contDiffOn.absolutelyContinuousOnInterval.fun_add h3
  have hsub : uIcc u v ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le huv.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hu hv
  replace hfac : AbsolutelyContinuousOnInterval f u v := hfac.mono hsub
  have hzero : ∀ᵐ x, x ∈ uIcc u v → HasDerivAt (fun x => f x * f x) 0 x := by
    filter_upwards [h1, h2, Measure.ae_ne volume u, Measure.ae_ne volume v] with x h1 h2 h3 h4 hx
    have hd1 := h1 (hsub hx) 0 (by simp)
    have hd2 := h2 (hsub hx) 0 (by simp)
    rw [uIcc_of_le huv.le] at hx
    have hd : HasDerivAt f (g x) x := by
      have := hd1.const_add (f 0)
      rwa [← funext hf] at this
    have hprod : f x * g x = 0 := by
      by_contra hp
      obtain ⟨p1, p2⟩ := mul_ne_zero_iff.mp hp
      exact hno x ⟨⟨(hu.trans_lt (hx.1.lt_of_ne h3.symm)), (hx.2.lt_of_ne h4).trans_le hv⟩, (h.nonneg x).lt_of_ne p1.symm, p2, hd1, hd2⟩ ⟨hx.1.lt_of_ne h3.symm, hx.2.lt_of_ne h4⟩
    have := hd.fun_mul hd
    convert this using 1
    linarith
  obtain ⟨C, hC⟩ := (hfac.fun_mul hfac).const_of_ae_hasDerivAt_zero hzero
  rw [uIcc_of_le huv.le] at hC
  have hconst : ∀ x ∈ Icc u v, f x = √C := fun x hx => by
    rw [← hC x hx, Real.sqrt_mul_self (h.nonneg x)]
  obtain ⟨x, hx, hx1⟩ := hne
  exact hx1 (by rw [hconst x hx, hconst u ⟨le_rfl, huv.le⟩])

/-- **Lower bound with high probability.** -/
theorem Dens.lower_on (hD : Dens f g) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hne : ∃ x ∈ Icc u v, f x ≠ f u) :
    ∃ A B, u ≤ A ∧ A < B ∧ B ≤ v ∧ Varies f A (A+(B-A)/4) ∧ Varies f (B-(B-A)/4) B ∧ ∃ c > 0, ∀ δ' > 0, ∀ᶠ n : ℕ in atTop, ∃ E : Set (Fin n → ℝ), MeasurableSet E ∧
      (iidLaw (densLaw f) n).real Eᶜ ≤ δ' ∧ ∀ X ∈ E, ∃ ε > 0, ∀ P, NearOn f X P A B ε → InsideMid P A B →
        c*(n:ℝ)^(2/3:ℝ) ≤ occupied X P := by
  obtain ⟨x₀, hx, hxu⟩ := hD.exists_good_on hu huv hv hne
  set a := g x₀ with ha
  have ha0 : a ≠ 0 := hx.slope
  have ha' := abs_pos.mpr ha0
  have hf0 := hx.pos
  let lo := f x₀/2
  let hi := 1 + 2*f x₀
  have hlo : 0 < lo := by positivity
  have hhi1 : 1 ≤ hi := by unfold hi; linarith
  have hhi : 0 < hi := by linarith
  obtain ⟨δ₀, hδ₀, hcont⟩ := Metric.continuous_iff.mp hD.cont x₀ (f x₀/2) (by positivity)
  obtain ⟨A₀, η, β, δ₁, hA₀, hη, hβ, hδ₁, hblock⟩ := block_off
  obtain ⟨L, hwide, hL⟩ := exists_wide (H := A₀+130+1) ha0 hhi1 (by linarith)
  have hL1 := hwide.one
  let V := 2*a^2*((8*L+2)/lo) + 2
  obtain ⟨d, ρ, γ, κ, hpar, hκ⟩ := exists_par (V := V) hwide hlo hL hη (by positivity)
  have hd := hpar.hd
  obtain ⟨q₀, N₀, hq₀, hlaw⟩ := hblock L d γ (by linarith) hd hpar.hd1 hpar.hγ
  let q := min q₀ 1
  let δ := min δ₁ 1
  have hq : 0 < q := lt_min hq₀ one_pos
  have hδ : 0 < δ := lt_min hδ₁ one_pos
  let W := 2*(8*L+2*(8*L+2*d))
  have hW : 0 < W := by positivity
  let θ' := q*lo/(256*W)
  have hθ' : 0 < θ' := by positivity
  let K := hi/(δ*d)*(32/|a|) + 1
  have hK : 0 < K := by positivity
  let t := min 1 (min (|a|/8) (θ'/K))
  have ht : 0 < t := by positivity
  obtain ⟨δ₂, hδ₂, hmean⟩ := hx.mean hD (sq_pos_of_pos ht)
  -- the interval
  let r := min (min δ₀ δ₂) (min (x₀-u) (v-x₀))/2
  have hx1 := hx.mem
  have hr : 0 < r := by
    have := sub_pos.mpr hxu.2; have := sub_pos.mpr hxu.1; positivity
  have r1 : r < δ₀ := by
    have : min (min δ₀ δ₂) (min (x₀-u) (v-x₀)) ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
    unfold r; linarith
  have r2 : r < δ₂ := by
    have : min (min δ₀ δ₂) (min (x₀-u) (v-x₀)) ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    unfold r; linarith
  have r3 : r ≤ x₀-u := by
    have : min (min δ₀ δ₂) (min (x₀-u) (v-x₀)) ≤ x₀-u := (min_le_right _ _).trans (min_le_left _ _)
    unfold r; linarith [hxu.1]
  have r4 : r ≤ v-x₀ := by
    have : min (min δ₀ δ₂) (min (x₀-u) (v-x₀)) ≤ v-x₀ := (min_le_right _ _).trans (min_le_right _ _)
    unfold r; linarith [hxu.2]
  let A := x₀-r
  let B := x₀+r
  have hAB : A < B := by unfold A B; linarith
  have hsp : Spot f lo hi A B := by
    have hb (x) (h : x ∈ Icc A B) : |f x - f x₀| < f x₀/2 := by
      have := hcont x (by
        rw [Real.dist_eq, abs_lt]
        have h1 := h.1; have h2 := h.2
        unfold A at h1; unfold B at h2
        constructor <;> linarith)
      rwa [Real.dist_eq] at this
    refine ⟨by unfold A; linarith, hAB, by unfold B; linarith, hlo, fun x h => ?_, fun x h => ?_⟩
    · have := (abs_lt.mp (hb x h)).1; unfold lo; linarith
    · have := (abs_lt.mp (hb x h)).2; unfold hi; linarith
  have hsq : (∫ x in A..B, (g x - a)^2) ≤ t^2*(B-A) :=
    hmean A B (by unfold A; linarith) (by unfold B; linarith) (by unfold A; linarith)
      (by unfold B; linarith)
  have habs : (∫ x in A..B, |g x - a|) ≤ t*(B-A) := by
    have h1 := integral_cauchy hAB (hD.dev_int a A B) (by
      simp only [sq_abs]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hAB.le).mpr
        ((win_int hD hAB.le).mono_set Ioc_subset_Icc_self))
    simp only [sq_abs] at h1
    refine abs_le_of_sq_le_sq' (h1.trans ?_) (by have := sub_pos.mpr hAB; positivity) |>.2
    calc _ ≤ (B-A)*(t^2*(B-A)) := mul_le_mul_of_nonneg_left hsq (sub_pos.mpr hAB).le
      _ = _ := by ring
  obtain ⟨O, hO, hcalm, hvol⟩ := hD.exists_calm ha0 hAB.le
  have hsmall : (∫ x in A..B, |g x - a|) < |a| * ((B-A)/4) := by
    have h1 : t ≤ |a|/8 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 (sub_pos.mpr hAB).le
    have h3 : 0 < |a| * (B-A) := mul_pos ha' (sub_pos.mpr hAB)
    linarith
  obtain ⟨c₀, hc₀, hins⟩ := inside_of_cheap hD hsp (a := a) hsmall
  have hS : Setup f g a lo hi A B A₀ L d ρ γ V κ η β δ q (2*hi + 4*(lo*η^2)/β) W
      (prim f (B-(B-A)/4) - prim f (A+(B-A)/4)) c₀ O := by
    refine ⟨hsp, hcalm, hO, hpar, rfl, hA₀, hκ, hβ, hδ, min_le_right _ _, hq, min_le_right _ _,
      rfl, rfl, rfl, hc₀, hins, ?_⟩
    have hw := sub_pos.mpr hAB
    have h1 := (hsp.time hD.cont zero_le_one (show A ≤ A+(B-A)/4 by linarith)
      (show A+(B-A)/4 ≤ B-(B-A)/4 by linarith) (by linarith)).1
    have h2 : lo*((B-A)/2) ≤ prim f (B-(B-A)/4) - prim f (A+(B-A)/4) := by
      rw [one_mul, one_mul, one_mul] at h1; linarith
    have h3 : volume.real (O ∩ Icc A B) ≤ 32/|a| * (t*(B-A)) := by
      have hI : 0 ≤ ∫ x in A..B, |g x - a| :=
        intervalIntegral.integral_nonneg_of_forall hAB.le fun _ => abs_nonneg _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left habs (by positivity))
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono inter_subset_left).trans hvol)
    have h4 : t^2 ≤ t := by nlinarith [min_le_left 1 (min (|a|/8) (θ'/K))]
    have h5 : t*K ≤ θ' := (le_div_iff₀ hK).mp ((min_le_right _ _).trans (min_le_right _ _))
    calc _ ≤ hi/(δ*d)*(32/|a| * (t*(B-A))) + t*(B-A) := by
          refine add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity)) (hsq.trans ?_)
          gcongr
      _ = t*K*(B-A) := by unfold K; ring
      _ ≤ θ'*(B-A) := by gcongr
      _ = q/(128*W)*(lo*((B-A)/2)) := by unfold θ'; field_simp; norm_num
      _ ≤ q/(128*W)*(prim f (B-(B-A)/4) - prim f (A+(B-A)/4)) := by gcongr
      _ = _ := by ring
  have hvar := varies_of_slope hD hsp (a := a) hsmall
  refine ⟨A, B, by unfold A; linarith, hAB, by unfold B; linarith, hvar.1, hvar.2, ?_⟩
  refine hS.probability_on hD (N₀ := N₀) fun n T R p h1 h2 h3 h4 h5 h6 D hDs => ?_
  obtain ⟨E, e1, e2, e3⟩ := hlaw n T R p h1 h2 h3 h4 h5 h6 D
    ⟨hDs.meas, hDs.weight, hDs.small.trans (min_le_left _ _)⟩
  exact ⟨E, e1, (min_le_left _ _).trans e2, e3⟩

end OracleCount
