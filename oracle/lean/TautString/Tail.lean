module

public import TautString.Gap

/-! # Large times in the Gaussian model

* `far`: a normal walk stays below the parabola t²/4 from the time K on, up to probability C/K⁵.
* `cross_window`: so the window does not matter: `cross K l u` and `cross K' l u` are close.
* `cross_decay`: `cross K l u` is at most C/u⁵ for large u. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.TautString
open SharpRisk MeshExcess PhiFinite
open SharpCount.Mesh (refl refl_injective comp_prob neg_prob)

variable {K K' l m : ℕ} {u η : ℝ} {g : ℕ → ℝ} {Y : ℕ → ℝ}

/-- The constant of the tail bounds. -/
def tailC : ℝ := 65536

theorem exp_neg_le {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 2/x^2 := by
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos x) (by positivity)]
  nlinarith [Real.quadratic_le_exp_of_nonneg hx.le]

theorem sum_inv_six (hK : 0 < K) (hKK : K ≤ K') :
    ∑ k ∈ Finset.Ico K K', 32768/(k:ℝ)^6 ≤ tailC/(K:ℝ)^5 := by
  have hK' : (1:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
  have hK0 : (0:ℝ) < K := by linarith
  have h1 : ∑ k ∈ Finset.Ico K K', 1/(k:ℝ)^2 ≤ 2/(K:ℝ) - 2/(K':ℝ) := by
    induction K', hKK using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [Finset.sum_Ico_succ_top hj]
      have hj' : (1:ℝ) ≤ (j:ℝ) := hK'.trans (by exact_mod_cast hj)
      have h2 : 1/(j:ℝ)^2 ≤ 2/(j:ℝ) - 2/((j+1:ℕ):ℝ) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith [mul_pos (by linarith : (0:ℝ) < j) (by linarith : (0:ℝ) < j)]
      linarith
  have h2 : ∑ k ∈ Finset.Ico K K', 32768/(k:ℝ)^6 ≤
      32768/(K:ℝ)^4 * ∑ k ∈ Finset.Ico K K', 1/(k:ℝ)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' : (K:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    have hk0 : (0:ℝ) < k := by linarith
    rw [div_mul_div_comm, mul_one]
    gcongr
    calc (K:ℝ)^4*(k:ℝ)^2 ≤ (k:ℝ)^4*(k:ℝ)^2 := by gcongr
      _ = _ := by ring
  refine h2.trans ?_
  have h3 : ∑ k ∈ Finset.Ico K K', 1/(k:ℝ)^2 ≤ 2/(K:ℝ) :=
    h1.trans (sub_le_self _ (by positivity))
  calc _ ≤ 32768/(K:ℝ)^4 * (2/K) := by gcongr
    _ = _ := by rw [div_mul_div_comm, tailC]; norm_num; ring

/-- The walk up to time k+1 against the height k²/4. -/
theorem walk_unit (hl : 0 < l) (b : ℕ) {k : ℕ} (hk : 0 < k) :
    gaussLaw.real {g | ∃ d ≤ (k+1)*l, √l*((k:ℝ)^2/4) < |psum g (b+d) - psum g b|} ≤
      32768/(k:ℝ)^6 := by
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  refine (walk_max_from (by positivity) b ((k+1)*l)).trans ?_
  have e : -(√(l:ℝ)*((k:ℝ)^2/4))^2/(2*(((k+1)*l:ℕ):ℝ)) = -((k:ℝ)^4/(32*(k+1))) := by
    rw [mul_pow, Real.sq_sqrt hl'.le]; push_cast; field_simp; ring
  rw [e]
  have h1 : (k:ℝ)^3/64 ≤ (k:ℝ)^4/(32*(k+1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hk' (pow_nonneg hk0.le 3)]
  calc _ ≤ 4*Real.exp (-((k:ℝ)^3/64)) := by gcongr
    _ ≤ 4*(2/((k:ℝ)^3/64)^2) := by gcongr; exact exp_neg_le (by positivity)
    _ = _ := by field_simp; norm_num

/-- The walk after b is above the parabola at some time in [K, K']. -/
def FarEv (K K' l b : ℕ) : Set (ℕ → ℝ) :=
  {g | ∃ d, K*l ≤ d ∧ d ≤ K'*l ∧ √l*(((d:ℝ)/l)^2/4) < |psum g (b+d) - psum g b|}

/-- **A walk stays below a parabola.** -/
theorem far (hK : 0 < K) (hKK : K ≤ K') (hl : 0 < l) (b : ℕ) :
    gaussLaw.real (FarEv K K' l b) ≤ tailC/(K:ℝ)^5 := by
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hsub : FarEv K K' l b ⊆ ⋃ k ∈ Finset.Ico K (K'+1),
      {g | ∃ d ≤ (k+1)*l, √l*((k:ℝ)^2/4) < |psum g (b+d) - psum g b|} := by
    rintro g ⟨d, h1, h2, h3⟩
    simp only [mem_iUnion]
    refine ⟨d/l, Finset.mem_Ico.mpr ⟨(Nat.le_div_iff_mul_le hl).mpr h1,
      Nat.lt_succ_of_le (Nat.div_le_of_le_mul (by rwa [mul_comm]))⟩, d, ?_, lt_of_le_of_lt ?_ h3⟩
    · rw [mul_comm]; exact (Nat.lt_mul_div_succ d hl).le
    · have : ((d/l:ℕ):ℝ) ≤ (d:ℝ)/l := Nat.cast_div_le
      gcongr
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun k hk => walk_unit hl b
    (hK.trans_le (Finset.mem_Ico.mp hk).1)).trans (sum_inv_six hK (by omega))

/-! ### Backwards -/

theorem psum_refl (g : ℕ → ℝ) {b d : ℕ} (h : d ≤ b) :
    psum (fun l => g (refl b l)) d = psum g b - psum g (b-d) := by
  have h1 := drift_back 0 g h
  simp only [drift, zero_mul, zero_add] at h1
  exact h1.symm

theorem farEv_measurable (K K' l b : ℕ) : MeasurableSet (FarEv K K' l b) := by
  have e : FarEv K K' l b = ⋃ d, ⋃ _ : K*l ≤ d, ⋃ _ : d ≤ K'*l,
      {g | √l*(((d:ℝ)/l)^2/4) < |psum g (b+d) - psum g b|} := by
    ext g; simp only [FarEv, mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [e]
  exact MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp ((psum_measurable _).sub (psum_measurable _)))

/-- `far` for the walk seen backwards from b. -/
theorem far_back (hK : 0 < K) (hKK : K ≤ K') (hl : 0 < l) (b : ℕ) :
    gaussLaw.real {g | ∃ d, K*l ≤ d ∧ d ≤ K'*l ∧ d ≤ b ∧
      √l*(((d:ℝ)/l)^2/4) < |psum g b - psum g (b-d)|} ≤ tailC/(K:ℝ)^5 := by
  refine le_trans ?_ (far hK hKK hl 0)
  rw [← comp_prob (refl_injective b) (farEv_measurable K K' l 0)]
  refine measureReal_mono ?_
  rintro g ⟨d, h1, h2, h3, h4⟩
  refine ⟨d, h1, h2, ?_⟩
  rw [zero_add, psum_zero, sub_zero, psum_refl g h3]
  exact h4

/-! ### The window -/

theorem hill_shift (g : ℕ → ℝ) (m b l : ℕ) (u : ℝ) (i : ℕ) :
    hill m l u (fun l => g (b+l)) i = hill (b+m) l u g (b+i) - (√(l:ℝ))⁻¹ * psum g b := by
  have h1 : psum g (b+i) - psum g b = psum (fun l => g (b+l)) i := by
    rw [psum_sub g (Nat.le_add_right b i), Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    rfl
  rw [hill, hill, ← h1]
  push_cast
  rw [add_sub_add_left_eq_sub]; ring

/-- Times beyond K with a value above the value at 0. -/
theorem far_of_hill (hK : 0 < K) (hKu : 4*|u| ≤ K) (hl : 0 < l) {b d : ℕ} (hd : K*l ≤ d)
    (h : hill b l u g b ≤ hill b l u g (b+d)) :
    √l*(((d:ℝ)/l)^2/4) < |psum g (b+d) - psum g b| := by
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hs : 0 < √(l:ℝ) := Real.sqrt_pos.mpr hl'
  have hKd : (K:ℝ) ≤ (d:ℝ)/l := by rw [le_div_iff₀ hl']; exact_mod_cast hd
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  simp only [hill] at h
  push_cast at h
  rw [sub_self, zero_div, zero_add, add_sub_cancel_left] at h
  set t := (d:ℝ)/l
  have ht : 0 < t := hK'.trans_le hKd
  have h1 : t^2/4 < (√(l:ℝ))⁻¹ * (psum g (b+d) - psum g b) := by
    have h2 : -(t/4) ≤ u := by linarith [neg_abs_le u]
    nlinarith
  rw [lt_inv_mul_iff₀ hs] at h1
  exact h1.trans_le (le_abs_self _)

theorem far_of_hill_left (hK : 0 < K) (hKu : 4*|u| ≤ K) (hl : 0 < l) {b d : ℕ} (hd : K*l ≤ d)
    (hdb : d ≤ b) (h : hill b l u g b ≤ hill b l u g (b-d)) :
    √l*(((d:ℝ)/l)^2/4) < |psum g b - psum g (b-d)| := by
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hs : 0 < √(l:ℝ) := Real.sqrt_pos.mpr hl'
  have hKd : (K:ℝ) ≤ (d:ℝ)/l := by rw [le_div_iff₀ hl']; exact_mod_cast hd
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  simp only [hill] at h
  rw [Nat.cast_sub hdb, sub_self, zero_div, zero_add,
    show ((b:ℝ)-d-b)/l = -((d:ℝ)/l) by ring] at h
  set t := (d:ℝ)/l
  have ht : 0 < t := hK'.trans_le hKd
  have h1 : t^2/4 < (√(l:ℝ))⁻¹ * (psum g (b-d) - psum g b) := by
    have h2 : u ≤ t/4 := by linarith [le_abs_self u]
    nlinarith
  rw [lt_inv_mul_iff₀ hs] at h1
  rw [abs_sub_comm]
  exact h1.trans_le (le_abs_self _)

/-- **The window does not matter.** -/
theorem cross_window (hK : 0 < K) (hKK : K ≤ K') (hKu : 4*|u| ≤ K) (hl : 0 < l) :
    |cross K' l u - cross K l u| ≤ 2*(tailC/(K:ℝ)^5) := by
  set m := K*l
  set m' := K'*l
  have hm : m ≤ m' := Nat.mul_le_mul_right l hKK
  let b := m'-m
  have hb : b + m = m' := Nat.sub_add_cancel hm
  let A := {g : ℕ → ℝ | Beat 0 (hill m' l u g) m'}
  let A' := {g : ℕ → ℝ | Beat 0 (hill m l u fun l => g (b+l)) m}
  have hA : gaussLaw.real A' = cross K l u :=
    comp_prob (σ := fun l => b+l) (add_right_injective b)
      (beat_measurable (fun j => hill_measurable m l u j) 0 m)
  let F := FarEv K K' l m' ∪ {g | ∃ d, K*l ≤ d ∧ d ≤ K'*l ∧ d ≤ m' ∧
      √l*(((d:ℝ)/l)^2/4) < |psum g m' - psum g (m'-d)|}
  have hF : gaussLaw.real F ≤ 2*(tailC/(K:ℝ)^5) := by
    refine (measureReal_union_le _ _).trans ?_
    linarith [far hK hKK hl m', far_back hK hKK hl m']
  have e (g : ℕ → ℝ) (i j : ℕ) : hill m l u (fun l => g (b+l)) i + 0 <
      hill m l u (fun l => g (b+l)) j ↔ hill m' l u g (b+i) < hill m' l u g (b+j) := by
    rw [hill_shift, hill_shift, hb, add_zero, sub_lt_sub_iff_right]
  have h1 : A ⊆ A' ∪ F := by
    rintro g ⟨j, hj, h⟩
    rw [Finset.mem_Ioc] at hj
    simp only [Finset.mem_range, add_zero] at h
    by_cases h2 : j ≤ m' + m
    · refine .inl ⟨j-b, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, fun i hi => ?_⟩
      rw [Finset.mem_range] at hi
      rw [e, Nat.add_sub_cancel' (by omega : b ≤ j)]
      exact h _ (by omega)
    · refine .inr (.inl ⟨j-m', by omega, by omega, ?_⟩)
      refine far_of_hill hK hKu hl (by omega) ?_
      rw [Nat.add_sub_cancel' hj.1.le]
      exact (h m' (by omega)).le
  have h2 : A' ⊆ A ∪ F := by
    rintro g ⟨j, hj, h⟩
    rw [Finset.mem_Ioc] at hj
    simp only [Finset.mem_range, e] at h
    by_cases h2 : ∀ i ∈ Finset.range (m'+1), hill m' l u g i + 0 < hill m' l u g (b+j)
    · exact .inl ⟨b+j, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, h2⟩
    · push Not at h2
      obtain ⟨i, hi, h3⟩ := h2
      rw [Finset.mem_range] at hi
      have h4 : i < b := by
        by_contra! h5
        have := h (i-b) (by omega)
        rw [Nat.add_sub_cancel' h5] at this
        linarith
      have h5 := h m (by omega)
      rw [hb] at h5
      refine .inr (.inr ⟨m'-i, by omega, by omega, by omega, ?_⟩)
      refine far_of_hill_left hK hKu hl (by omega) (by omega) ?_
      rw [Nat.sub_sub_self (by omega)]
      linarith
  have h3 := (measureReal_mono (μ := gaussLaw) h1).trans (measureReal_union_le _ _)
  have h4 := (measureReal_mono (μ := gaussLaw) h2).trans (measureReal_union_le _ _)
  rw [hA] at h3 h4
  change |gaussLaw.real A - _| ≤ _
  rw [abs_le]; constructor <;> linarith

/-! ### Decay -/

/-- **The probability that the right side wins is small for large u.** -/
theorem cross_decay {s : ℕ} (hs : 0 < s) (hsu : (s:ℝ) ≤ u) (hsK : s ≤ K) (hl : 0 < l) :
    cross K l u ≤ 3*(tailC/(s:ℝ)^5) := by
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hr : 0 < √(l:ℝ) := Real.sqrt_pos.mpr hl'
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  set m := K*l
  have hsm : s*l ≤ m := Nat.mul_le_mul_right l hsK
  let F₁ := {g : ℕ → ℝ | ∃ d, s*l ≤ d ∧ d ≤ s*l ∧ d ≤ m ∧
      √l*(((d:ℝ)/l)^2/4) < |psum g m - psum g (m-d)|}
  let F₂ := {g : ℕ → ℝ | ∃ d ≤ (s+1)*l, √l*((s:ℝ)^2/4) < |psum g (m+d) - psum g m|}
  have hsub : {g | Beat 0 (hill m l u g) m} ⊆ F₁ ∪ F₂ ∪ FarEv s K l m := by
    rintro g ⟨j, hj, h⟩
    rw [Finset.mem_Ioc] at hj
    have h1 := h (m-s*l) (Finset.mem_range.mpr (by omega))
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hj.1
    set d' := d+1
    simp only [hill, add_zero] at h1
    rw [Nat.cast_sub hsm] at h1
    have e1 : ((m:ℝ) - ((s*l:ℕ):ℝ) - m)/l = -s := by push_cast; field_simp; ring
    have e2 : (((m+d+1:ℕ):ℝ) - m)/l = (d':ℝ)/l := by simp only [d']; push_cast; ring
    rw [e1, e2] at h1
    set t := (d':ℝ)/l
    have ht : 0 ≤ t := by positivity
    have h2 : t^2 + s^2 < (√(l:ℝ))⁻¹ * (psum g (m+d+1) - psum g (m-s*l)) := by
      nlinarith [mul_nonneg ht (by linarith : 0 ≤ u)]
    rw [lt_inv_mul_iff₀ hr] at h2
    have hd : ((s*l:ℕ):ℝ)/l = s := by push_cast; field_simp
    by_cases h3 : √l*((s:ℝ)^2/4) < |psum g m - psum g (m-s*l)|
    · exact .inl (.inl ⟨s*l, le_rfl, le_rfl, hsm, by rwa [hd]⟩)
    push Not at h3
    have h4 := (abs_le.mp h3).2
    have h5 : √l*(t^2 + s^2) - √l*((s:ℝ)^2/4) < |psum g (m+d') - psum g m| := by
      refine lt_of_lt_of_le ?_ (le_abs_self _)
      change _ < psum g (m+d+1) - _
      linarith
    by_cases h6 : d' ≤ (s+1)*l
    · refine .inl (.inr ⟨d', h6, lt_of_le_of_lt ?_ h5⟩)
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) hr.le
    · have h7 : s*l ≤ (s+1)*l := Nat.mul_le_mul_right l (Nat.le_succ s)
      refine .inr ⟨d', by omega, by omega, lt_of_le_of_lt ?_ h5⟩
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) hr.le
  have h1 : gaussLaw.real F₁ ≤ tailC/(s:ℝ)^5 := far_back hs le_rfl hl m
  have h2 : gaussLaw.real F₂ ≤ tailC/(s:ℝ)^5 := by
    refine (walk_unit hl m hs).trans ?_
    rw [tailC, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (by linarith : (0:ℝ) < s) 5]
  have h3 := far hs hsK hl m
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith [measureReal_union_le (μ := gaussLaw) F₁ F₂]

end OracleCount.TautString
