module

public import PhiFinite.LevelDefs
public import PhiFinite.LossBend
public import PhiFinite.LossSums
import Mathlib.Tactic

/-! # Paths under a wedge on both sides of a window

Stage 9, part C, 9.7(a) in `oracle/notes/phi-law-finite.md`. If `Under` holds, the path on the left
of the window, seen backwards, and the path on the right of it stay under a line at every second
time (`under_sides`). The two paths and the window use disjoint steps. So they are independent, and
each side has a probability of order √δ by `stay_any` (`under_count`). -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
@[expose] public section
noncomputable section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess SharpCount.Mesh

/-! ### One side -/

/-- The walk from y is nonnegative at the times 2, 4, …, 2J. -/
def UpEven (μ y : ℝ) (J : ℕ) : Set (ℕ → ℝ) :=
  {g | ∀ j, (1 ≤ j ∧ j ≤ J) → g ∈ {g | 0 ≤ y + drift μ g (2*j)}}

theorem UpEven_sig (μ y : ℝ) {J : ℕ} {S : Set ℕ} (h : ∀ l < 2*J, l ∈ S) :
    MeasurableSet[sig S] (UpEven μ y J) :=
  sig_forall fun _ hj => sig_nonneg ((measurable_const_add y).comp
    (sig_drift μ fun l hl => h l (by omega)))

theorem UpEven_meas (μ y : ℝ) (J : ℕ) : MeasurableSet (UpEven μ y J) :=
  sig_le univ _ (UpEven_sig μ y fun _ _ => mem_univ _)

theorem UpEven_prob : ∃ K : ℝ, 0 < K ∧ ∀ (J : ℕ) (μ y : ℝ), 0 ≤ y →
    gaussLaw.real (UpEven μ y J) ≤ K*(1+y)*(|μ| + 1/√((J:ℝ)+1)) := by
  obtain ⟨K, hK, h⟩ := stay_any
  refine ⟨2*K, by linarith, fun J μ y hy => ?_⟩
  have h2 : (0:ℝ) < √2 := by positivity
  have h2' : √2 ≤ (2:ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h1' : 1 ≤ √(2:ℝ) := Real.one_le_sqrt.2 one_le_two
  have hsub : UpEven μ y J ⊆ groupSum 2 ⁻¹' Up (μ*√2) y J := by
    intro g hg
    refine mem_Up.2 fun j h3 h4 => ?_
    have h5 : 0 ≤ y + drift μ g (2*j) := hg j ⟨h3, h4⟩
    rw [drift_group μ g two_pos] at h5
    push_cast at h5
    refine le_of_mul_le_mul_left ?_ h2
    rw [mul_zero, mul_add]
    nlinarith
  have h3 : gaussLaw.real (groupSum 2 ⁻¹' Up (μ*√2) y J) = gaussLaw.real (Up (μ*√2) y J) := by
    conv_rhs => rw [← gaussLaw_group two_pos]
    rw [measureReal_def, measureReal_def,
      Measure.map_apply (groupSum_measurable 2) (Up_meas _ _ _)]
  refine (measureReal_mono hsub).trans (h3.trans_le ((h J (μ*√2) y hy).trans ?_))
  have h4 : 0 ≤ 1/√((J:ℝ)+1) := by positivity
  have h5 : |μ*√2| ≤ 2*|μ| := by
    rw [abs_mul, abs_of_pos h2, mul_comm]
    exact mul_le_mul_of_nonneg_right h2' (abs_nonneg μ)
  calc _ ≤ K*(1+y)*(2*(|μ| + 1/√((J:ℝ)+1))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-! ### The window and the two sides -/

theorem high_nonneg (a N : ℕ) (g : ℕ → ℝ) : 0 ≤ high a N g := floor_le_top _ _ _

theorem high_measurable (a N : ℕ) : Measurable (high a N) := by
  have h : Measurable (stepsFrom a) := by unfold stepsFrom; fun_prop
  exact (top_measurable 0 (N-1)).comp h

/-- The left path backwards and the right path, both under a line. -/
theorem under_sides {δ K w : ℝ} {a N J : ℕ} {g : ℕ → ℝ} (ha : Even a)
    (hN : Even N) (hJa : 2*J ≤ a) (hJ : δ * (2*J : ℕ) ≤ w) (hδ : 0 < δ) (h : Under δ K w a N g) :
    (fun l => g (refl a l)) ∈ UpEven (K*√δ) (high a N g + K) J ∧
      (fun l => -g (a+N+l)) ∈
        UpEven (K*√δ) (max 0 (high a N g - (psum g (a+N) - psum g a)) + K) J := by
  have hl {j : ℕ} (hj : j ≤ J) : δ * (2*j : ℕ) ≤ w :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.mul_le_mul_left 2 hj)) hδ.le).trans hJ
  constructor
  · rintro j ⟨-, hj⟩
    have h1 : 2*j ≤ a := (Nat.mul_le_mul_left 2 hj).trans hJa
    have h2 : (a:ℝ) - (a-2*j : ℕ) = (2*j : ℕ) := by rw [Nat.cast_sub h1]; ring
    have h3 := (h.2 (a-2*j) ((Nat.even_sub h1).2 (by simp [ha]))).1 (Nat.sub_le _ _)
      (by rw [h2]; exact hl hj)
    rw [h2] at h3
    change 0 ≤ _ + drift (K*√δ) (fun l => g (refl a l)) (2*j)
    rw [← drift_back _ g h1]
    have h4 : drift (K*√δ) g a - drift (K*√δ) g (a-2*j) =
        K*√δ*((a:ℝ) - (a-2*j : ℕ)) + (psum g a - psum g (a-2*j)) := by
      simp only [drift]; ring
    rw [h4, h2]
    linarith
  · rintro j ⟨-, hj⟩
    have h2 : ((a+N+2*j : ℕ):ℝ) - (a+N : ℕ) = (2*j : ℕ) := by push_cast; ring
    have h3 := (h.2 (a+N+2*j) ((ha.add hN).add (even_two_mul j))).2 (Nat.le_add_right _ _)
      (by rw [h2]; exact hl hj)
    rw [h2, OracleCount.PhiFinite.psum_add g (a+N) (2*j)] at h3
    have h4 := le_max_right 0 (high a N g - (psum g (a+N) - psum g a))
    have h5 : MeshExcess.psum (fun l => -g (a+N+l)) (2*j) =
        -MeshExcess.psum (fun l => g (a+N+l)) (2*j) := by
      simp only [MeshExcess.psum, Finset.sum_neg_distrib]
    change 0 ≤ _ + (K*√δ*(2*j : ℕ) + MeshExcess.psum (fun l => -g (a+N+l)) (2*j))
    rw [h5]
    linarith

/-- The path g in the window and the path h outside. -/
def mix (a N : ℕ) (g h : ℕ → ℝ) (l : ℕ) : ℝ := if a ≤ l ∧ l < a + N then g l else h l

theorem mix_measurable (a N : ℕ) :
    Measurable fun x : (ℕ → ℝ) × (ℕ → ℝ) => mix a N x.1 x.2 := by
  refine measurable_pi_iff.2 fun l => ?_
  unfold mix
  split_ifs
  · exact (measurable_pi_apply l).comp measurable_fst
  · exact (measurable_pi_apply l).comp measurable_snd

/-- The window and the outside are independent. -/
theorem mix_fresh (a N : ℕ) :
    MeasurePreserving (fun x : (ℕ → ℝ) × (ℕ → ℝ) => mix a N x.1 x.2)
      (gaussLaw.prod gaussLaw) gaussLaw := by
  refine ⟨mix_measurable a N, ?_⟩
  rw [← gauss_split, Measure.map_map (mix_measurable a N) (by fun_prop)]
  let σ (l : ℕ) : ℕ := if a ≤ l ∧ l < a + N then 2*l else 2*l+1
  have hσ : Function.Injective σ := by
    intro k l h
    simp only [σ] at h
    split_ifs at h <;> omega
  rw [← gaussLaw_comp hσ]
  conv_rhs => rw [gaussLaw_comp hσ]
  conv_lhs => rw [gaussLaw_comp hσ]
  convert gaussLaw_comp hσ using 2
  funext ω l
  simp only [Function.comp, mix, σ]
  split_ifs <;> rfl

theorem mix_high (a N : ℕ) (g h : ℕ → ℝ) : high a N (mix a N g h) = high a N g :=
  top_congr 0 fun l hl => ite_eq_left ⟨Nat.le_add_right a l, by omega⟩

theorem mix_end (a N : ℕ) (g h : ℕ → ℝ) :
    MeshExcess.psum (mix a N g h) (a+N) - MeshExcess.psum (mix a N g h) a =
      MeshExcess.psum g (a+N) - MeshExcess.psum g a := by
  rw [MeshExcess.psum_sub _ (Nat.le_add_right a N), MeshExcess.psum_sub _ (Nat.le_add_right a N)]
  exact Finset.sum_congr rfl fun l hl => ite_eq_left (Finset.mem_Ico.1 hl)

/-- The event depends on the first 2J steps only. -/
theorem UpEven_congr {μ y : ℝ} {J : ℕ} {g h : ℕ → ℝ} (e : ∀ l < 2*J, g l = h l)
    (hg : g ∈ UpEven μ y J) : h ∈ UpEven μ y J := fun j hj => by
  have h1 : 0 ≤ y + (μ*(2*j : ℕ) + MeshExcess.psum g (2*j)) := hg j hj
  rw [psum_congr (n := 2*J) e (by omega)] at h1
  exact h1

theorem under_measurable (δ K w : ℝ) (a N : ℕ) : MeasurableSet {g | Under δ K w a N g} := by
  have imp {P : Prop} {A : Set (ℕ → ℝ)} (h : MeasurableSet A) :
      MeasurableSet {g | P → g ∈ A} := by
    by_cases hP : P <;> simp [hP, h]
  have side (t : ℕ) (C : ℝ) : MeasurableSet {g : ℕ → ℝ |
      MeshExcess.psum g t - MeshExcess.psum g a ≤ high a N g + C} :=
    measurableSet_le ((MeshExcess.psum_measurable t).sub (MeshExcess.psum_measurable a))
      ((high_measurable a N).add_const C)
  have e : {g | Under δ K w a N g} = {_g | w ≤ δ * a} ∩ ⋂ t : ℕ, {g | Even t → g ∈
      {g | t ≤ a → g ∈ {g | δ * ((a:ℝ) - t) ≤ w → g ∈ {g : ℕ → ℝ |
        MeshExcess.psum g t - MeshExcess.psum g a ≤
          high a N g + K * (1 + √δ * ((a:ℝ) - t))}}} ∩
      {g | a + N ≤ t → g ∈ {g | δ * ((t:ℝ) - (a+N : ℕ)) ≤ w → g ∈ {g : ℕ → ℝ |
        MeshExcess.psum g t - MeshExcess.psum g a ≤
          high a N g + K * (1 + √δ * ((t:ℝ) - (a+N : ℕ)))}}}} := by
    ext g
    simp only [Under, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [e]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun t =>
    imp ((imp (imp (side t _))).inter (imp (imp (side t _)))))

/-! ### The count -/

theorem under_count : ∀ K w : ℝ, 0 < K → 0 < w → ∃ K₁ δ₀ : ℝ, 0 < K₁ ∧ 0 < δ₀ ∧
    ∀ (δ : ℝ) (a N : ℕ) (F : (ℕ → ℝ) → ℝ≥0∞), 0 < δ → δ ≤ δ₀ → Even a → 0 < N → Even N →
      Measurable F → (∀ g g' : ℕ → ℝ, (∀ l, a ≤ l → l < a + N → g l = g' l) → F g = F g') →
        ∫⁻ g, {g | Under δ K w a N g}.indicator F g ∂gaussLaw ≤ ENNReal.ofReal (K₁ * δ) *
          ∫⁻ g, F g * ENNReal.ofReal ((1 + high a N g) *
            (1 + max 0 (high a N g - (MeshExcess.psum g (a+N) - MeshExcess.psum g a))))
              ∂gaussLaw := by
  intro K w hK hw
  obtain ⟨K₀, hK₀, H⟩ := UpEven_prob
  obtain ⟨B, hB⟩ : ∃ B, B = K₀*(1+K)*(K + √(2/w)) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  refine ⟨B^2, 1, by positivity, one_pos, fun δ a N F hδ _ ha _ hN hF hFw => ?_⟩
  rcases lt_or_ge (δ*a) w with hwa | hwa
  · -- windows near 0
    have h1 (g : ℕ → ℝ) : {g | Under δ K w a N g}.indicator F g = 0 :=
      indicator_of_notMem (fun h : Under δ K w a N g => absurd h.1 (not_le.2 hwa)) F
    simp only [h1, lintegral_zero]
    exact zero_le
  obtain ⟨J, hJ⟩ : ∃ J, J = ⌊w/(2*δ)⌋₊ := ⟨_, rfl⟩
  have j1 : (J:ℝ) ≤ w/(2*δ) := hJ ▸ Nat.floor_le (by positivity)
  have j2 : w/(2*δ) < J+1 := hJ ▸ Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at j1
  have j3 : δ * (2*J : ℕ) ≤ w := by push_cast; linarith
  have j4 : 2*J ≤ a := by
    have : ((2*J : ℕ):ℝ) ≤ a := le_of_mul_le_mul_left (j3.trans hwa) hδ
    exact_mod_cast this
  -- the probability of one side
  have hs : 0 < √δ := Real.sqrt_pos.2 hδ
  have hroot : |K*√δ| + 1/√((J:ℝ)+1) ≤ √δ*(K + √(2/w)) := by
    have h1 : 1/√((J:ℝ)+1) ≤ √δ*√(2/w) := by
      rw [← Real.sqrt_mul hδ.le, ← Real.sqrt_one, ← Real.sqrt_div zero_le_one, Real.sqrt_one]
      refine Real.sqrt_le_sqrt ?_
      refine (one_div_le_one_div_of_le (by positivity) j2.le).trans (le_of_eq ?_)
      field_simp
    rw [abs_of_pos (mul_pos hK hs)]
    linarith
  have hside {y : ℝ} (hy : 0 ≤ y) :
      gaussLaw.real (UpEven (K*√δ) (y+K) J) ≤ B*√δ*(1+y) := by
    refine (H J (K*√δ) (y+K) (by positivity)).trans ?_
    calc _ ≤ K₀*((1+K)*(1+y))*(√δ*(K + √(2/w))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith) hK₀.le) hroot (by positivity)
            (by positivity)
      _ = _ := by rw [hB]; ring
  -- the two sides together
  let L (y : ℝ) : Set (ℕ → ℝ) := {h | (fun l => h (refl a l)) ∈ UpEven (K*√δ) (y+K) J}
  let R (y : ℝ) : Set (ℕ → ℝ) := {h | (fun l => -h (a+N+l)) ∈ UpEven (K*√δ) (y+K) J}
  have hneg (y : ℝ) : MeasurableSet {g : ℕ → ℝ | (fun l => -g l) ∈ UpEven (K*√δ) y J} :=
    (UpEven_meas _ _ _).preimage (by fun_prop : Measurable fun (g : ℕ → ℝ) l => -g l)
  have hL (y : ℝ) : MeasurableSet[sig (Iio a)] (L y) := by
    have h1 : Measurable[sig (Iio a), sig (Iio (2*J))] fun (g : ℕ → ℝ) l => g (refl a l) :=
      sig_map fun l hl => sig_eval (by
        have : l < 2*J := hl
        simp only [SharpCount.Mesh.refl, mem_Iio]; split_ifs <;> omega)
    exact h1 (UpEven_sig _ _ fun _ hl => hl)
  have hR (y : ℝ) : MeasurableSet[sig (Ici (a+N))] (R y) := shift_sig (a+N) (hneg _)
  have hboth {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
      gaussLaw (L y ∩ R z) ≤ ENNReal.ofReal (B^2*δ) * ENNReal.ofReal ((1+y)*(1+z)) := by
    have h1 : Disjoint (Iio a) (Ici (a+N)) := Set.disjoint_left.2 fun l h2 h3 => by
      have : l < a := h2
      have : a+N ≤ l := h3
      omega
    have h2 : gaussLaw.real (L y) = gaussLaw.real (UpEven (K*√δ) (y+K) J) :=
      comp_prob (refl_injective a) (UpEven_meas _ _ _)
    have h3 : gaussLaw.real (R z) = gaussLaw.real (UpEven (K*√δ) (z+K) J) :=
      (comp_prob (add_right_injective (a+N)) (hneg _)).trans (neg_prob (UpEven_meas _ _ _))
    rw [← ofReal_measureReal, sig_indep h1 (hL y) (hR z), h2, h3,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul (hside hy) (hside hz) measureReal_nonneg (by positivity)).trans_eq ?_
    rw [show B*√δ*(1+y)*(B*√δ*(1+z)) = B^2*(√δ*√δ)*((1+y)*(1+z)) by ring,
      Real.mul_self_sqrt hδ.le]
  -- the mean over the outside, for a given window
  have hm : Measurable ({g | Under δ K w a N g}.indicator F) :=
    hF.indicator (under_measurable δ K w a N)
  rw [← (mix_fresh a N).lintegral_comp hm,
    lintegral_prod (fun x => {g | Under δ K w a N g}.indicator F (mix a N x.1 x.2))
      (hm.comp (mix_measurable a N)).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun g => ?_
  obtain ⟨y, hy⟩ : ∃ y, y = high a N g := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = max 0 (high a N g - (MeshExcess.psum g (a+N) - MeshExcess.psum g a)) :=
    ⟨_, rfl⟩
  have hy0 : 0 ≤ y := hy ▸ high_nonneg a N g
  have hz0 : 0 ≤ z := hz ▸ le_max_left _ _
  have hLR : MeasurableSet (L y ∩ R z) := (sig_le _ _ (hL y)).inter (sig_le _ _ (hR z))
  have key (h : ℕ → ℝ) : {g | Under δ K w a N g}.indicator F (mix a N g h) ≤
      (L y ∩ R z).indicator (fun _ => F g) h := by
    by_cases hU : Under δ K w a N (mix a N g h)
    · have h1 := under_sides ha hN j4 j3 hδ hU
      rw [mix_high, mix_end, ← hz, ← hy] at h1
      have h2 : h ∈ L y ∩ R z := by
        refine ⟨UpEven_congr (fun l hl => ?_) h1.1, UpEven_congr (fun l _ => ?_) h1.2⟩
        · have h3 : refl a l < a := by simp only [SharpCount.Mesh.refl]; split_ifs <;> omega
          exact ite_eq_right (by omega)
        · exact congrArg Neg.neg (ite_eq_right (by omega))
      rw [indicator_of_mem (show mix a N g h ∈ {g | Under δ K w a N g} from hU),
        indicator_of_mem h2]
      exact (hFw _ _ fun l h3 h4 => ite_eq_left ⟨h3, h4⟩).le
    · rw [indicator_of_notMem (show mix a N g h ∉ {g | Under δ K w a N g} from hU)]
      exact zero_le
  refine (lintegral_mono key).trans ?_
  rw [lintegral_indicator_const hLR, ← hz, ← hy]
  refine (mul_le_mul_right (hboth hy0 hz0) _).trans_eq ?_
  ring

end OracleCount.PhiFinite
