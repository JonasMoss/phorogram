module

public import MenuSharp.Stay
import Mathlib.Tactic

/-! # The mean over the walks that stay nonnegative

`cmean n Φ` is the mean of Φ over the walks from 0 that are nonnegative at the times 0, …, n.

* `cond_lower`: let Φ be increasing in the first n positions. For a much longer walk with any weight
  w ≥ 0 of its end, the mean of Φ is at least `cmean n Φ - ε`. The bound for the length does not
  depend on Φ and w. So nothing has to be known on the end of the walk.
* `cond_upper`: if Φ depends on the first J positions, then `cmean a Φ ≤ cmean k Φ + ε` for all
  a ≥ k ≥ k₀. Here Φ need not be increasing. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

/-- The mean of Φ on the walks from 0 that are nonnegative up to the time n. -/
def num (n : ℕ) (Φ : (ℕ → ℝ) → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ z, ab n (pos 0 z) * Φ (pos 0 z) ∂gaussLaw

/-- The probability to stay nonnegative. -/
def up (n : ℕ) : ℝ≥0∞ := endFn n 1 0

/-- The conditional mean. -/
def cmean (n : ℕ) (Φ : (ℕ → ℝ) → ℝ≥0∞) : ℝ≥0∞ := num n Φ / up n

theorem pos_meas (x : ℝ) : Measurable (pos x) := pos_measurable.comp measurable_prodMk_left

theorem pos_at_meas (x : ℝ) (i : ℕ) : Measurable fun z => pos x z i :=
  (measurable_pi_apply i).comp (pos_meas x)

theorem up_eq (n : ℕ) : up n = ∫⁻ z, ab n (pos 0 z) ∂gaussLaw := by simp [up, endFn]

theorem up_le_one (n : ℕ) : up n ≤ 1 := by
  rw [up_eq]
  refine (lintegral_mono fun z => ab_le_one n _).trans ?_
  simp

theorem ab_anti {m n : ℕ} (h : m ≤ n) (p : ℕ → ℝ) : ab n p ≤ ab m p := by
  by_cases hp : Abv n p
  · have : Abv m p := fun i hi => hp i (hi.trans h)
    rw [ab_of hp, ab_of this]
  · rw [ab_not hp]; exact bot_le

theorem up_anti : Antitone up := fun m n h => by
  rw [up_eq, up_eq]; exact lintegral_mono fun z => ab_anti h _

theorem coord_pos (l : ℕ) : 0 < gaussLaw {g : ℕ → ℝ | 0 ≤ g l} := by
  have h : gaussLaw {g : ℕ → ℝ | 0 ≤ g l} = gaussianReal 0 1 (Ici 0) := by
    rw [← gauss_coord l, Measure.map_apply (measurable_pi_apply l) measurableSet_Ici]; rfl
  rw [h]
  refine pos_iff_ne_zero.mpr fun h4 => ?_
  have := (gaussianReal_absolutelyContinuous' 0 one_ne_zero) h4
  simp at this

/-- The walk stays nonnegative if all steps are. -/
theorem up_pos (n : ℕ) : 0 < up n := by
  have h1 : gaussLaw {g : ℕ → ℝ | ∀ l ∈ Finset.range n, 0 ≤ g l} =
      ∏ l ∈ Finset.range n, gaussianReal 0 1 (Ici (0:ℝ)) := by
    have := Measure.infinitePi_pi (μ := fun _ : ℕ => gaussianReal 0 1) (s := Finset.range n)
      (t := fun _ => Ici (0:ℝ)) (fun _ _ => measurableSet_Ici)
    rw [← this]; rfl
  have h2 : gaussianReal 0 1 (Ici (0:ℝ)) ≠ 0 := by
    intro h4
    have := (gaussianReal_absolutelyContinuous' 0 one_ne_zero) h4
    simp at this
  have h3 : gaussLaw {g : ℕ → ℝ | ∀ l ∈ Finset.range n, 0 ≤ g l} ≤ up n := by
    have hm : MeasurableSet {g : ℕ → ℝ | ∀ l ∈ Finset.range n, 0 ≤ g l} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
        measurableSet_le measurable_const (measurable_pi_apply l)
    rw [up_eq, ← lintegral_indicator_one hm]
    refine lintegral_mono fun g => ?_
    by_cases hg : g ∈ {g : ℕ → ℝ | ∀ l ∈ Finset.range n, 0 ≤ g l}
    · have : Abv n (pos 0 g) := fun i hi => by
        rw [pos, zero_add]
        exact Finset.sum_nonneg fun l hl => hg l (Finset.mem_range.2
          ((Finset.mem_range.1 hl).trans_le hi))
      rw [indicator_of_mem hg, ab_of this]; rfl
    · rw [indicator_of_notMem hg]; exact bot_le
  refine lt_of_lt_of_le ?_ h3
  rw [h1]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.2 fun _ _ => h2)

theorem up_ne (n : ℕ) : up n ≠ 0 := (up_pos n).ne'
theorem up_top (n : ℕ) : up n ≠ ⊤ := ((up_le_one n).trans_lt ENNReal.one_lt_top).ne

/-- A second moment. -/
theorem sq_mean (n : ℕ) : ∫⁻ z, ENNReal.ofReal ((pos 0 z n)^2) ∂gaussLaw = n := by
  have h0 := gaussLaw_sum_sq (Finset.range n)
  have hi := gaussLaw_sum_sq_integrable (Finset.range n)
  rw [Finset.card_range] at h0
  rw [← ofReal_integral_eq_lintegral_ofReal ?_ (.of_forall fun _ => sq_nonneg _)]
  · simp only [pos, zero_add, MeshExcess.psum]
    rw [h0, ENNReal.ofReal_natCast]
  · simpa only [pos, zero_add, MeshExcess.psum] using hi

/-- The factor exp(-c x²) loses at most T c n. -/
theorem num_exp {n : ℕ} {Φ : (ℕ → ℝ) → ℝ≥0∞} {T : ℝ≥0∞} (hT : ∀ p, Φ p ≤ T)
    {c : ℝ} (hc : 0 ≤ c) : num n Φ ≤
      num n (fun p => ENNReal.ofReal (Real.exp (-(c*(p n)^2))) * Φ p) + T*(ENNReal.ofReal c * n) := by
  have hq : Measurable fun z => ENNReal.ofReal ((pos 0 z n)^2) :=
    ((pos_at_meas 0 n).pow_const 2).ennreal_ofReal
  rw [← sq_mean n, ← lintegral_const_mul _ hq, ← lintegral_const_mul _ (hq.const_mul _), num, num,
    ← lintegral_add_right _ ((hq.const_mul _).const_mul _)]
  refine lintegral_mono fun z => ?_
  dsimp only
  have h1 : 1 ≤ ENNReal.ofReal (Real.exp (-(c*(pos 0 z n)^2))) +
      ENNReal.ofReal c * ENNReal.ofReal ((pos 0 z n)^2) := by
    rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity),
      ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have := Real.add_one_le_exp (-(c*(pos 0 z n)^2))
    linarith
  set a := ab n (pos 0 z)
  set b := Φ (pos 0 z)
  calc a*b ≤ a*b*(ENNReal.ofReal (Real.exp (-(c*(pos 0 z n)^2))) +
        ENNReal.ofReal c * ENNReal.ofReal ((pos 0 z n)^2)) := le_mul_of_one_le_right' h1
    _ = a*(ENNReal.ofReal (Real.exp (-(c*(pos 0 z n)^2)))*b) +
        a*b*(ENNReal.ofReal c * ENNReal.ofReal ((pos 0 z n)^2)) := by ring
    _ ≤ _ := by
      gcongr
      calc a*b ≤ 1*T := mul_le_mul' (ab_le_one _ _) (hT _)
        _ = T := one_mul _

/-- The mean of w at the end of n+m steps, over the first n steps. -/
theorem end_split (n m : ℕ) {w : ℝ → ℝ≥0∞} (hw : Measurable w) (x : ℝ) :
    endFn (n+m) w x = ∫⁻ z, ab n (pos x z) * endFn m w (pos x z n) ∂gaussLaw := by
  have := stay_weight n m x (Φ := 1) measurable_one (fun _ _ _ => rfl) hw
  simpa [endFn] using this

/-- The correlation inequality behind `cond_lower`. -/
theorem weight_corr {n m : ℕ} (hm : 0 < m) {Φ : (ℕ → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ)
    (hu : Upto' n Φ) (hmono : Monotone Φ) {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    num n (fun p => ENNReal.ofReal (Real.exp (-(1/(2*m)*(p n)^2))) * Φ p) * endFn (n+m) w 0 ≤
      (∫⁻ z, ab (n+m) (pos 0 z) * w (pos 0 z (n+m)) * Φ (pos 0 z) ∂gaussLaw) * up n := by
  set e : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-(1/(2*m)*x^2)))
  set I : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (x^2/(2*m))) * endFn m w x
  have hI : Monotone I := endFn_mono hm hw
  have he : Measurable e := by fun_prop
  have hEm := endFn_measurable m hw
  have hIm : Measurable I := by
    refine Measurable.mul (by fun_prop) hEm
  have heI (x : ℝ) : e x * I x = endFn m w x := by
    simp only [e, I]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    rw [show -(1/(2*(m:ℝ))*x^2) + x^2/(2*m) = 0 by ring]; simp
  have hee (a b : ℝ) : e a * e b = e (a ⊔ b) * e (a ⊓ b) := by
    rcases le_total a b with h | h <;> simp [h, mul_comm]
  rw [stay_weight n m 0 hΦ hu hw, end_split n m hw]
  have key := walk_four n (f₁ := fun p => ab n p * (e (p n) * Φ p))
    (f₂ := fun p => ab n p * endFn m w (p n))
    (f₃ := fun p => ab n p * endFn m w (p n) * Φ p) (f₄ := fun p => ab n p * e (p n))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun p q h => by simp only [ab_upto n p q h, hu p q h, h n le_rfl])
    (fun p q h => by simp only [ab_upto n p q h, h n le_rfl])
    (fun p q h => by simp only [ab_upto n p q h, hu p q h, h n le_rfl])
    (fun p q h => by simp only [ab_upto n p q h, h n le_rfl])
    (fun p q => by
      rw [← heI, ← heI]
      have h1 := ab_four' (le_refl n) p q
      have h2 : Φ p ≤ Φ (p ⊔ q) := hmono le_sup_left
      have h3 : I (q n) ≤ I ((p ⊔ q) n) := hI le_sup_right
      have h4 : e (p n) * e (q n) = e ((p ⊔ q) n) * e ((p ⊓ q) n) := hee _ _
      calc ab n p * (e (p n) * Φ p) * (ab n q * (e (q n) * I (q n)))
          = (ab n p * ab n q) * (e (p n) * e (q n)) * (Φ p * I (q n)) := by ring
        _ ≤ (ab n (p ⊔ q) * ab n (p ⊓ q)) * (e ((p ⊔ q) n) * e ((p ⊓ q) n)) *
            (Φ (p ⊔ q) * I ((p ⊔ q) n)) := by rw [h4]; gcongr
        _ = _ := by ring) 0 0
  rw [sup_idem, inf_idem] at key
  refine key.trans (mul_le_mul' le_rfl ?_)
  rw [up_eq]
  refine lintegral_mono fun z => ?_
  refine mul_le_of_le_one_right' ?_
  refine ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_)
  have : 0 ≤ 1/(2*(m:ℝ))*(pos 0 z n)^2 := by positivity
  linarith

/-- **The start of a long walk that stays nonnegative**, for every weight of the end. -/
theorem cond_lower (n : ℕ) {T : ℝ≥0∞} (hT : T ≠ ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ m, m₀ ≤ m → ∀ (Φ : (ℕ → ℝ) → ℝ≥0∞), Measurable Φ → Upto' n Φ →
      Monotone Φ → (∀ p, Φ p ≤ T) → ∀ w : ℝ → ℝ≥0∞, Measurable w →
        cmean n Φ * endFn (n+m) w 0 ≤
          (∫⁻ z, ab (n+m) (pos 0 z) * w (pos 0 z (n+m)) * Φ (pos 0 z) ∂gaussLaw) +
            ε * endFn (n+m) w 0 := by
  -- the error goes to 0
  have h1 : Tendsto (fun m : ℕ => T*(ENNReal.ofReal (1/(2*m)) * n) / up n) atTop (𝓝 0) := by
    have h2 : Tendsto (fun m : ℕ => ENNReal.ofReal (1/(2*(m:ℝ)))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    have h3 := ENNReal.Tendsto.const_mul (a := T*n/up n) h2 (.inr (ENNReal.div_ne_top
      (ENNReal.mul_ne_top hT (ENNReal.natCast_ne_top n)) (up_ne n)))
    rw [mul_zero] at h3
    refine h3.congr fun m => ?_
    simp only [div_eq_mul_inv]; ring
  obtain ⟨m₀, hm⟩ := eventually_atTop.1 (h1.eventually_le_const (pos_iff_ne_zero.2 hε))
  refine ⟨m₀+1, m₀.succ_pos, fun m hm0 Φ hΦ hu hmono hTb w hw => ?_⟩
  have h2 := weight_corr (by omega : 0 < m) hΦ hu hmono hw
  have h3 := num_exp (n := n) hTb (c := 1/(2*(m:ℝ))) (by positivity)
  have h4 := hm m (by omega)
  set A := num n (fun p => ENNReal.ofReal (Real.exp (-(1/(2*m)*(p n)^2))) * Φ p)
  set B := ∫⁻ z, ab (n+m) (pos 0 z) * w (pos 0 z (n+m)) * Φ (pos 0 z) ∂gaussLaw
  set E := endFn (n+m) w 0
  calc cmean n Φ * E ≤ (A + T*(ENNReal.ofReal (1/(2*(m:ℝ))) * n)) / up n * E := by
        unfold cmean; gcongr
    _ = A*E/up n + T*(ENNReal.ofReal (1/(2*(m:ℝ))) * n) / up n * E := by
        simp only [div_eq_mul_inv]; ring
    _ ≤ B + ε*E := by
        gcongr
        exact ENNReal.div_le_of_le_mul h2

/-- The growth of the chance to stay nonnegative. -/
theorem up_ratio (i : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    up (i+1) * endFn i 1 x ≤ endFn (i+1) 1 x * up i := by
  have key := walk_four (i+1) (f₁ := ab (i+1)) (f₂ := ab i) (f₃ := ab (i+1)) (f₄ := ab i)
    (ab_measurable _) (ab_measurable _) (ab_measurable _) (ab_measurable _) (ab_upto _)
    (fun p q h => ab_upto i p q fun j hj => h j (by omega)) (ab_upto _)
    (fun p q h => ab_upto i p q fun j hj => h j (by omega))
    (fun p q => ab_four' (Nat.le_succ i) p q) 0 x
  rw [sup_eq_right.2 hx, inf_eq_left.2 hx] at key
  simpa [endFn, up] using key

/-- The ratio of the chances from x and from 0. -/
def ratio (i : ℕ) (x : ℝ) : ℝ≥0∞ := endFn i 1 x / up i

theorem ratio_measurable (i : ℕ) : Measurable (ratio i) :=
  (endFn_measurable i measurable_one).div_const _

theorem ratio_mono {x : ℝ} (hx : 0 ≤ x) : Monotone fun i => ratio i x := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [ratio, ratio, ENNReal.le_div_iff_mul_le (.inl (up_ne _)) (.inl (up_top _)),
    div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm (endFn i 1 x)]
  exact up_ratio i hx

/-- The conditional mean with the ratios. -/
theorem num_ratio (J i : ℕ) {Φ : (ℕ → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) (hu : Upto' J Φ) :
    num (J+i) Φ = up i * ∫⁻ z, ab J (pos 0 z) * ratio i (pos 0 z J) * Φ (pos 0 z) ∂gaussLaw := by
  have h := stay_weight J i 0 hΦ hu (w := 1) measurable_one
  simp only [Pi.one_apply, mul_one] at h
  have hm : Measurable fun z => ab J (pos 0 z) * ratio i (pos 0 z J) * Φ (pos 0 z) :=
    (((ab_measurable J).comp (pos_meas 0)).mul ((ratio_measurable i).comp (pos_at_meas 0 J))).mul
      (hΦ.comp (pos_meas 0))
  rw [num, h, ← lintegral_const_mul _ hm]
  refine lintegral_congr fun z => ?_
  have : endFn i 1 (pos 0 z J) = up i * ratio i (pos 0 z J) :=
    (ENNReal.mul_div_cancel (up_ne i) (up_top i)).symm
  rw [this]; ring

/-- **Longer walks**: the first J positions of a walk that stays nonnegative for a long time have
nearly the same law for all longer times. -/
theorem cond_upper (J : ℕ) {T : ℝ≥0∞} (hT : T ≠ ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ k₀, J ≤ k₀ ∧ ∀ k, k₀ ≤ k → ∀ a, k ≤ a → ∀ (Φ : (ℕ → ℝ) → ℝ≥0∞), Measurable Φ → Upto' J Φ →
      (∀ p, Φ p ≤ T) → cmean a Φ ≤ cmean k Φ + ε := by
  let D : ℕ → ℝ≥0∞ := fun i => ∫⁻ z, ab J (pos 0 z) * ratio i (pos 0 z J) ∂gaussLaw
  have hr (i : ℕ) : Measurable fun z => ab J (pos 0 z) * ratio i (pos 0 z J) :=
    ((ab_measurable J).comp (pos_meas 0)).mul ((ratio_measurable i).comp (pos_at_meas 0 J))
  have hpt {i i' : ℕ} (h : i ≤ i') (z : ℕ → ℝ) : ab J (pos 0 z) * ratio i (pos 0 z J) ≤
      ab J (pos 0 z) * ratio i' (pos 0 z J) := by
    by_cases hz : Abv J (pos 0 z)
    · exact mul_le_mul' le_rfl (ratio_mono (hz J le_rfl) h)
    · rw [ab_not hz]; simp
  have hD : Monotone D := fun i i' h => lintegral_mono (hpt h)
  have hDup (i : ℕ) : up (J+i) = up i * D i := by
    have := num_ratio J i (Φ := 1) measurable_one (fun _ _ _ => rfl)
    simpa [num, up_eq, D] using this
  have hD1 (i : ℕ) : D i ≤ 1 := by
    have h1 : up i * D i ≤ up i * 1 := by
      rw [← hDup, mul_one]; exact up_anti (Nat.le_add_left i J)
    exact (ENNReal.mul_le_mul_iff_right (up_ne i) (up_top i)).1 h1
  have hDt (i : ℕ) : D i ≠ ⊤ := ((hD1 i).trans_lt ENNReal.one_lt_top).ne
  have hD0 : D 0 ≠ 0 := by
    intro h
    have := hDup 0
    rw [h, mul_zero] at this
    exact up_ne _ this
  -- the numbers D i converge
  set S := ⨆ i, D i
  have hS : S ≠ ⊤ := ((iSup_le hD1).trans_lt ENNReal.one_lt_top).ne
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ T*δ ≤ ε*D 0 := by
    by_cases hT0 : T = 0
    · exact ⟨1, one_ne_zero, by simp [hT0]⟩
    · refine ⟨ε*D 0/T, ENNReal.div_ne_zero.2 ⟨mul_ne_zero hε hD0, hT⟩, ?_⟩
      exact ENNReal.mul_div_le
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, S ≤ D i₀ + δ := by
    by_cases hS0 : S = 0
    · exact ⟨0, by rw [hS0]; exact bot_le⟩
    · obtain ⟨i, hi⟩ := lt_iSup_iff.1 (ENNReal.sub_lt_self hS hS0 hδ)
      exact ⟨i, tsub_le_iff_right.1 hi.le⟩
  refine ⟨J+i₀, Nat.le_add_right _ _, fun k hk a ha Φ hΦ hu hb => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right _ _) hk)
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right J i).trans ha)
  have hi : i₀ ≤ i := by omega
  have hii : i ≤ i' := by omega
  let A : ℕ → ℝ≥0∞ := fun i => ∫⁻ z, ab J (pos 0 z) * ratio i (pos 0 z J) * Φ (pos 0 z) ∂gaussLaw
  have hA (i : ℕ) : cmean (J+i) Φ = A i / D i := by
    rw [cmean, num_ratio J i hΦ hu, hDup]
    exact ENNReal.mul_div_mul_left _ _ (up_ne i) (up_top i)
  -- A grows by at most T(D i' - D i)
  have hAA : A i' ≤ A i + T*δ := by
    have h1 : A i' + T*D i ≤ A i + T*D i' := by
      simp only [A, D]
      rw [← lintegral_const_mul _ (hr i), ← lintegral_const_mul _ (hr i'),
        ← lintegral_add_right _ ((hr i).const_mul _), ← lintegral_add_right _ ((hr i').const_mul _)]
      refine lintegral_mono fun z => ?_
      obtain ⟨b, hb1⟩ := exists_add_of_le (hpt hii z)
      obtain ⟨t, ht⟩ := exists_add_of_le (hb (pos 0 z))
      dsimp only
      rw [hb1, ht]
      set x := ab J (pos 0 z) * ratio i (pos 0 z J)
      calc (x+b)*Φ (pos 0 z) + (Φ (pos 0 z)+t)*x ≤
          (x+b)*Φ (pos 0 z) + (Φ (pos 0 z)+t)*x + t*b := le_self_add
        _ = _ := by ring
    have h2 : D i' ≤ D i + δ := (le_iSup D i').trans (hi₀.trans (by gcongr; exact hD hi))
    have h3 : A i' + T*D i ≤ (A i + T*δ) + T*D i := h1.trans (by
      calc A i + T*D i' ≤ A i + T*(D i + δ) := by gcongr
        _ = _ := by ring)
    exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top hT (hDt i))).1 h3
  rw [hA, hA]
  calc A i'/D i' ≤ (A i + T*δ)/D i := ENNReal.div_le_div hAA (hD hii)
    _ = A i/D i + T*δ/D i := ENNReal.add_div
    _ ≤ A i/D i + ε := by
      gcongr
      refine ENNReal.div_le_of_le_mul (hδ'.trans ?_)
      gcongr; exact hD (Nat.zero_le i)

end OracleCount.MenuSharp
