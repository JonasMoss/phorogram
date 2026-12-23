module

public import SharpCount.MeshCost

/-! # Growth of the Gaussian path

`exists_growth`: around every mesh point z the path grows at most linearly,
|W x - W z| ≤ Y (1 + |x - z|), where Y has a fourth moment that does not depend on the mesh, on z or
on the length of the chain. This replaces the oscillation scale of the note.

The proof is a dyadic recursion for the fourth power of the largest partial sum. No martingale is
needed. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount.Mesh
open GeneralPilot SharpRisk
open scoped NNReal

/-- Fourth moment of a standard normal variable. -/
def fourth : ℝ := ∫ x, x^4 ∂gaussianReal 0 1

theorem fourth_integrable (v : ℝ≥0) : Integrable (fun x : ℝ => x^4) (gaussianReal 0 v) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := v) ((4:ℕ):ENNReal)
    (ENNReal.natCast_ne_top 4)).integrable_norm_pow (by norm_num)
  exact h.congr (ae_of_all _ fun x => Even.pow_abs (by decide) x)

theorem fourth_nonneg : 0 ≤ fourth := integral_nonneg fun x => by positivity

theorem sum_fourth_integrable (s : Finset ℕ) :
    Integrable (fun g : ℕ → ℝ => (∑ l ∈ s, g l)^4) gaussLaw := by
  have h := fourth_integrable s.card
  rw [← (gaussLaw_sum s).map_eq] at h
  exact h.comp_aemeasurable (gaussLaw_sum s).aemeasurable

theorem sum_fourth (s : Finset ℕ) :
    ∫ g, (∑ l ∈ s, g l)^4 ∂gaussLaw = (s.card:ℝ)^2 * fourth := by
  have h : ∫ x, x^4 ∂gaussianReal 0 s.card = (s.card:ℝ)^2 * fourth := by
    have h1 := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(s.card:ℝ))
    have h2 : NNReal.mk (√(s.card:ℝ)^2) (sq_nonneg _) * 1 = s.card := by
      ext; simp
    rw [mul_zero, h2] at h1
    rw [← h1, integral_map (by fun_prop) (by fun_prop), fourth, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (√(s.card:ℝ) * x)^4 = (s.card:ℝ)^2 * x^4
    have h3 : √(s.card:ℝ)^4 = (s.card:ℝ)^2 := by
      rw [show √(s.card:ℝ)^4 = (√(s.card:ℝ)^2)^2 by ring, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [mul_pow, h3]
  rw [← (gaussLaw_sum s).map_eq, integral_map (gaussLaw_sum s).aemeasurable (by fun_prop)] at h
  exact h

/-! ### A bound for all partial sums up to 2^J -/

/-- Recursive bound for the fourth power of the partial sums up to 2^J. -/
def dya : ℕ → (ℕ → ℝ) → ℝ
  | 0, g => g 0 ^ 4
  | J+1, g => dya J g + (216/125 * dya J (fun l => g (2^J+l)) +
      216 * (∑ l ∈ Finset.range (2^J), g l)^4)

theorem dya_zero : dya 0 = fun g => g 0 ^ 4 := funext fun _ => rfl

theorem dya_succ (J : ℕ) : dya (J+1) = fun g => dya J g +
    (216/125 * dya J (fun l => g (2^J+l)) + 216 * (∑ l ∈ Finset.range (2^J), g l)^4) :=
  funext fun _ => rfl

theorem dya_nonneg (J : ℕ) (g : ℕ → ℝ) : 0 ≤ dya J g := by
  induction J generalizing g with
  | zero => unfold dya; positivity
  | succ J ih =>
    have h1 := ih g
    have h2 := ih fun l => g (2^J+l)
    unfold dya; positivity

theorem add_fourth_le (x y : ℝ) : (x+y)^4 ≤ 216/125 * y^4 + 216 * x^4 := by
  have h1 : (x+y)^2 ≤ 6/5 * y^2 + 6 * x^2 := by nlinarith [sq_nonneg (y - 5*x)]
  calc (x+y)^4 = ((x+y)^2)^2 := by ring
    _ ≤ (6/5 * y^2 + 6 * x^2)^2 := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (y^2 - 25*x^2)]

theorem dya_bound (J : ℕ) (g : ℕ → ℝ) {k : ℕ} (hk : k ≤ 2^J) :
    (∑ l ∈ Finset.range k, g l)^4 ≤ dya J g := by
  induction J generalizing g k with
  | zero =>
    have : k = 0 ∨ k = 1 := by simp at hk; omega
    rcases this with rfl | rfl
    · simp [dya]; positivity
    · simp [dya]
  | succ J ih =>
    unfold dya
    have h2 := dya_nonneg J fun l => g (2^J+l)
    rcases le_total k (2^J) with h | h
    · have := ih g h
      have : 0 ≤ (∑ l ∈ Finset.range (2^J), g l)^4 := by positivity
      linarith
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      have h3 := ih (fun l => g (2^J+l)) (k := j) (by rw [pow_succ] at hk; omega)
      have h4 := add_fourth_le (∑ l ∈ Finset.range (2^J), g l)
        (∑ l ∈ Finset.range j, g (2^J+l))
      rw [Finset.sum_range_add]
      linarith [dya_nonneg J g]

theorem dya_measurable (J : ℕ) : Measurable (dya J) := by
  induction J with
  | zero => rw [dya_zero]; fun_prop
  | succ J ih =>
    rw [dya_succ]
    have : Measurable fun g : ℕ → ℝ => dya J fun l => g (2^J+l) := ih.comp (by fun_prop)
    fun_prop

theorem dya_moment (J : ℕ) : Integrable (dya J) gaussLaw ∧
    ∫ g, dya J g ∂gaussLaw ≤ 170 * fourth * 4^J := by
  have hf := fourth_nonneg
  induction J with
  | zero =>
    have h1 := sum_fourth_integrable {0}
    have h2 := sum_fourth {0}
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_pow, one_mul] at h1 h2
    refine ⟨h1, ?_⟩
    unfold dya
    rw [h2]; linarith
  | succ J ih =>
    have hm : Measurable fun (g : ℕ → ℝ) l => g (2^J+l) := by fun_prop
    have hi := ih.1
    rw [← gaussLaw_shift (2^J)] at hi
    have hi' : Integrable (fun g : ℕ → ℝ => dya J fun l => g (2^J+l)) gaussLaw :=
      hi.comp_measurable hm
    have he : ∫ g, dya J (fun l => g (2^J+l)) ∂gaussLaw = ∫ g, dya J g ∂gaussLaw := by
      conv_rhs => rw [← gaussLaw_shift (2^J)]
      exact (integral_map hm.aemeasurable (dya_measurable J).aestronglyMeasurable).symm
    have hs := sum_fourth_integrable (Finset.range (2^J))
    have hs2 : Integrable (fun g : ℕ → ℝ => 216/125 * dya J (fun l => g (2^J+l)) +
        216 * (∑ l ∈ Finset.range (2^J), g l)^4) gaussLaw :=
      (hi'.const_mul (216/125)).add (hs.const_mul 216)
    rw [dya_succ]
    refine ⟨ih.1.add hs2, ?_⟩
    rw [integral_add ih.1 hs2, integral_add (hi'.const_mul _) (hs.const_mul _),
      integral_const_mul, integral_const_mul, he, sum_fourth, Finset.card_range]
    have h4 : ((2^J : ℕ):ℝ)^2 = 4^J := by push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h5 : 0 ≤ fourth * 4^J := by positivity
    rw [h4, pow_succ]
    linarith [ih.2]

/-! ### Linear growth on one side -/

/-- Weighted sum of the dyadic bounds, for blocks of length at least 2^j. -/
def side (δ : ℝ) (j m : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (m+1), 16 * δ^2 * (1/16)^i * dya (j+i) g

theorem side_nonneg (δ : ℝ) (j m : ℕ) (g : ℕ → ℝ) : 0 ≤ side δ j m g :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (dya_nonneg _ g)

theorem side_measurable (δ : ℝ) (j m : ℕ) : Measurable (side δ j m) :=
  Finset.measurable_fun_sum _ fun _ _ => (dya_measurable _).const_mul _

theorem side_moment {δ : ℝ} {j : ℕ} (hδ : 0 < δ) (h : 2^j*δ ≤ 2) (m : ℕ) :
    Integrable (side δ j m) gaussLaw ∧ ∫ g, side δ j m g ∂gaussLaw ≤ 170 * fourth * 86 := by
  have hf := fourth_nonneg
  have hi : ∀ i ∈ Finset.range (m+1), Integrable
      (fun g => 16 * δ^2 * (1/16)^i * dya (j+i) g) gaussLaw :=
    fun _ _ => (dya_moment _).1.const_mul _
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  unfold side
  rw [integral_finsetSum _ hi]
  have h4 : (4:ℝ)^j * δ^2 ≤ 4 := by
    have : (4:ℝ)^j * δ^2 = (2^j*δ)^2 := by
      rw [mul_pow, ← pow_mul, mul_comm j, pow_mul]; norm_num
    rw [this]
    calc _ ≤ (2:ℝ)^2 := by gcongr
      _ = 4 := by norm_num
  calc _ ≤ ∑ i ∈ Finset.range (m+1), 170 * fourth * 64 * (1/4:ℝ)^i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [integral_const_mul]
        have h5 : (1/16:ℝ)^i * 4^i = (1/4)^i := by rw [← mul_pow]; norm_num
        calc _ ≤ 16 * δ^2 * (1/16)^i * (170 * fourth * 4^(j+i)) := by
              gcongr; exact (dya_moment (j+i)).2
          _ = 170 * fourth * 16 * (4^j * δ^2) * ((1/16)^i * 4^i) := by rw [pow_add]; ring
          _ ≤ 170 * fourth * 16 * 4 * (1/4)^i := by rw [h5]; gcongr
          _ = _ := by ring
    _ = 170 * fourth * 64 * ∑ i ∈ Finset.range (m+1), (1/4:ℝ)^i := by rw [Finset.mul_sum]
    _ ≤ 170 * fourth * 64 * (4/3) := by
        gcongr
        have := (summable_geometric_of_lt_one (r := (1/4:ℝ)) (by norm_num)
          (by norm_num)).sum_le_tsum (Finset.range (m+1)) fun _ _ => by positivity
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at this
        norm_num at this ⊢; exact this
    _ ≤ _ := by linarith

theorem side_bound {δ : ℝ} {j : ℕ} (hδ : 0 < δ) (h : 1 ≤ 2^j*δ) {m d : ℕ} (hd : d ≤ m)
    (g : ℕ → ℝ) : (√δ * ∑ l ∈ Finset.range d, g l)^4 ≤ side δ j m g * (1 + d*δ)^4 := by
  have hs := side_nonneg δ j m g
  have h0 : √δ^4 = δ^2 := by
    rw [show √δ^4 = (√δ^2)^2 by ring, Real.sq_sqrt hδ.le]
  have hex : ∃ i, d ≤ 2^(j+i) := ⟨d, Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))⟩
  set i := Nat.find hex with hidef
  have hi : d ≤ 2^(j+i) := Nat.find_spec hex
  have him : i ≤ m := (Nat.find_min' hex (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)))).trans hd
  have h1 : 16 * δ^2 * (1/16)^i * dya (j+i) g ≤ side δ j m g :=
    Finset.single_le_sum (f := fun i => 16 * δ^2 * (1/16)^i * dya (j+i) g)
      (fun i _ => mul_nonneg (by positivity) (dya_nonneg _ g)) (Finset.mem_range.2 (by omega))
  have h2 : (16:ℝ)^i ≤ 16 * (1+d*δ)^4 := by
    rcases Nat.eq_zero_or_pos i with h3 | h3
    · rw [h3, pow_zero]
      have : (1:ℝ) ≤ (1+d*δ)^4 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
      linarith
    · obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_lt h3
      rw [zero_add] at hu
      have h4 := Nat.find_min hex (m := u) (by omega)
      have h5 : (2:ℝ)^u ≤ 1 + d*δ := by
        have h6 : ((2^(j+u) : ℕ):ℝ) ≤ d := Nat.cast_le.2 (not_le.1 h4).le
        push_cast at h6
        calc (2:ℝ)^u ≤ 2^u * (2^j*δ) := le_mul_of_one_le_right (by positivity) h
          _ = 2^(j+u)*δ := by rw [pow_add]; ring
          _ ≤ d*δ := by gcongr
          _ ≤ _ := by linarith
      rw [hu, pow_succ, mul_comm]
      gcongr
      calc (16:ℝ)^u = (2^u)^4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ _ := by gcongr
  have h3 : (1/16:ℝ)^i * 16^i = 1 := by rw [← mul_pow]; norm_num
  have h4 := dya_nonneg (j+i) g
  calc _ = δ^2 * (∑ l ∈ Finset.range d, g l)^4 := by rw [mul_pow, h0]
    _ ≤ δ^2 * dya (j+i) g := by gcongr; exact dya_bound _ _ hi
    _ = δ^2 * dya (j+i) g * (1/16)^i * 16^i := by rw [mul_assoc _ _ ((16:ℝ)^i), h3, mul_one]
    _ ≤ δ^2 * dya (j+i) g * (1/16)^i * (16 * (1+d*δ)^4) := by gcongr
    _ = (16 * δ^2 * (1/16)^i * dya (j+i) g) * (1+d*δ)^4 := by ring
    _ ≤ _ := by gcongr

/-! ### Both sides -/

/-- W grows at most linearly around z, on the mesh points up to m. -/
def Grow (δ : ℝ) (W : ℕ → ℝ) (m z : ℕ) (Y : ℝ) : Prop :=
  ∀ x ≤ m, |W x - W z| ≤ Y * (1 + |(x:ℝ) - z| * δ)

/-- Reflection of the increments before z. -/
def refl (z l : ℕ) : ℕ := if l < z then z-1-l else l

theorem refl_injective (z : ℕ) : Function.Injective (refl z) := by
  intro a b h
  unfold refl at h
  split_ifs at h <;> omega

theorem gaussLaw_comp {σ : ℕ → ℕ} (h : Function.Injective σ) :
    gaussLaw.map (fun g l => g (σ l)) = gaussLaw :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => gaussianReal 0 1) h

/-- A statement about an integral does not change when the increments are permuted. -/
theorem comp_moment {σ : ℕ → ℕ} (h : Function.Injective σ) {F : (ℕ → ℝ) → ℝ} (hF : Measurable F)
    (hi : Integrable F gaussLaw) : Integrable (fun g => F fun l => g (σ l)) gaussLaw ∧
      ∫ g, F (fun l => g (σ l)) ∂gaussLaw = ∫ g, F g ∂gaussLaw := by
  have hm : Measurable fun (g : ℕ → ℝ) l => g (σ l) := by fun_prop
  constructor
  · rw [← gaussLaw_comp h] at hi
    exact hi.comp_measurable hm
  · conv_rhs => rw [← gaussLaw_comp h]
    exact (integral_map hm.aemeasurable hF.aestronglyMeasurable).symm

theorem path_right (δ : ℝ) (g : ℕ → ℝ) {z x : ℕ} (h : z ≤ x) :
    path δ g x - path δ g z = √δ * ∑ l ∈ Finset.range (x-z), g (z+l) := by
  rw [path_sub δ g h, Finset.sum_Ico_eq_sum_range]

theorem path_left (δ : ℝ) (g : ℕ → ℝ) {z x : ℕ} (h : x ≤ z) :
    path δ g z - path δ g x = √δ * ∑ l ∈ Finset.range (z-x), g (refl z l) := by
  rw [path_sub δ g h, Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_range] at hl
  rw [refl, ite_eq_left (by omega)]
  congr 1; omega

theorem exists_dyadic {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) : ∃ j : ℕ, 1 ≤ 2^j*δ ∧ 2^j*δ ≤ 2 := by
  obtain ⟨n, h2, h3⟩ := exists_nat_pow_near (show 1 ≤ 1/δ by rwa [le_div_iff₀ hδ, one_mul])
    (one_lt_two : (1:ℝ) < 2)
  rw [le_div_iff₀ hδ] at h2
  rw [div_lt_iff₀ hδ] at h3
  exact ⟨n+1, h3.le, by rw [pow_succ]; linarith⟩

/-- **Linear growth with a bounded fourth moment**, uniformly in the mesh. -/
theorem exists_growth : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ z m : ℕ,
    ∃ Y : (ℕ → ℝ) → ℝ, Measurable Y ∧ (∀ g, 0 ≤ Y g) ∧ Integrable (fun g => Y g ^ 4) gaussLaw ∧
      ∫ g, Y g ^ 4 ∂gaussLaw ≤ C ∧ ∀ g, Grow δ (path δ g) m z (Y g) := by
  refine ⟨2 * (170 * fourth * 86) + 1, by have := fourth_nonneg; positivity,
    fun δ hδ h1 z m => ?_⟩
  obtain ⟨j, hj1, hj2⟩ := exists_dyadic hδ h1
  obtain ⟨i1, e1⟩ := side_moment hδ hj2 (z+m)
  have hm := side_measurable δ j (z+m)
  obtain ⟨i2, e2⟩ := comp_moment (add_right_injective z) hm i1
  obtain ⟨i3, e3⟩ := comp_moment (refl_injective z) hm i1
  let G (g : ℕ → ℝ) : ℝ := side δ j (z+m) (fun l => g (z+l)) + side δ j (z+m) fun l => g (refl z l)
  have hG0 (g) : 0 ≤ G g := add_nonneg (side_nonneg _ _ _ _) (side_nonneg _ _ _ _)
  have hGm : Measurable G := (hm.comp (by fun_prop)).add (hm.comp (by fun_prop))
  have hY (g) : √(√(G g))^4 = G g := by
    rw [show √(√(G g))^4 = (√(√(G g))^2)^2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (hG0 g)]
  refine ⟨fun g => √(√(G g)), by fun_prop, fun g => Real.sqrt_nonneg _, ?_, ?_, ?_⟩
  · simp only [hY]; exact i2.add i3
  · simp only [hY]
    unfold G
    rw [integral_add i2 i3, e2, e3]
    linarith
  · intro g x hx
    have key {d : ℕ} {σ : ℕ → ℕ} (hd : d ≤ z+m) (hσ : side δ j (z+m) (fun l => g (σ l)) ≤ G g) :
        |√δ * ∑ l ∈ Finset.range d, g (σ l)| ≤ √(√(G g)) * (1 + d*δ) := by
      have h2 := side_bound hδ hj1 hd fun l => g (σ l)
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
      rw [Even.pow_abs (by decide), mul_pow (√(√(G g))), hY]
      exact h2.trans (by gcongr)
    rcases le_total z x with h | h
    · rw [path_right δ g h, show |(x:ℝ) - z| = ((x-z : ℕ):ℝ) by
        rw [Nat.cast_sub h, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]]
      exact key (by omega) (le_add_of_nonneg_right (side_nonneg _ _ _ _))
    · rw [abs_sub_comm, path_left δ g h, abs_sub_comm (x:ℝ), show |(z:ℝ) - x| = ((z-x : ℕ):ℝ) by
        rw [Nat.cast_sub h, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]]
      exact key (by omega) (le_add_of_nonneg_left (side_nonneg _ _ _ _))

/-- Markov's inequality in the form used below. -/
theorem markov {F : (ℕ → ℝ) → ℝ} (h0 : ∀ g, 0 ≤ F g) (hi : Integrable F gaussLaw) {C t : ℝ}
    (ht : 0 < t) (h : ∫ g, F g ∂gaussLaw ≤ C) : gaussLaw.real {g | t < F g} ≤ C/t := by
  rw [le_div_iff₀ ht, mul_comm]
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ h0) hi t).trans h)
  exact mul_le_mul_of_nonneg_left
    (measureReal_mono fun g (hg : t < F g) => show t ≤ F g from hg.le) ht.le

/-- Growth with a large constant fails with small probability. -/
theorem growth_tail : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ (z m : ℕ) (y : ℝ), 0 < y →
    gaussLaw.real {g | ¬ Grow δ (path δ g) m z y} ≤ C/y^4 := by
  obtain ⟨C, hC, h⟩ := exists_growth
  refine ⟨C, hC, fun δ hδ h1 z m y hy => ?_⟩
  obtain ⟨Y, -, h0, hi, he, hg⟩ := h δ hδ h1 z m
  refine le_trans (measureReal_mono fun g h2 => ?_)
    (markov (fun g => pow_nonneg (h0 g) 4) hi (pow_pos hy 4) he)
  change y^4 < Y g^4
  refine pow_lt_pow_left₀ ?_ hy.le (by norm_num)
  by_contra h3
  exact h2 fun x hx => (hg g x hx).trans
    (mul_le_mul_of_nonneg_right (not_lt.1 h3) (by positivity))

end OracleCount.SharpCount.Mesh
