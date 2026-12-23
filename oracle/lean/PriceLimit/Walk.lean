module

public import PriceLimit.Hat
public import PriceLimit.Blocks
public import GridGeneral.BestSplit
import Mathlib.Tactic

/-! # Facts on the walk

`gaussLaw_glue`: the increments before and after a fixed index are independent, and the later ones
are again a walk. `hat_walk` is the telescoping sum (1.1). `path_max` bounds the maximum by the last
position: by induction on the first step the maximum exceeds y with at most twice the probability
of the last position. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh

variable {d : ℝ}

/-! ### Glue -/

/-- The first n increments from w.1, the later ones from w.2. -/
def glue (n : ℕ) (w : (ℕ → ℝ) × (ℕ → ℝ)) (l : ℕ) : ℝ := if l < n then w.1 l else w.2 (l-n)

theorem glue_measurable (n : ℕ) : Measurable (glue n) := by
  refine measurable_pi_iff.2 fun l => ?_
  unfold glue
  split_ifs <;> fun_prop

/-- (Glue). -/
theorem gaussLaw_glue (n : ℕ) : (gaussLaw.prod gaussLaw).map
    (fun w : (ℕ → ℝ) × (ℕ → ℝ) => fun l => if l < n then w.1 l else w.2 (l-n)) = gaussLaw := by
  have h1 : (gaussLaw.prod gaussLaw).map (fun p i => (p.1 i, p.2 i)) =
      gaussLaw.map GridGeneral.pairs := by
    rw [GridGeneral.gaussLaw_pairs]
    exact Measure.infinitePi_prod_infinitePi (fun _ : ℕ => gaussianReal 0 1)
  let G (u : ℕ → ℝ × ℝ) (l : ℕ) : ℝ := if l < n then (u l).1 else (u (l-n)).2
  have hG : Measurable G := measurable_pi_iff.2 fun l => by
    simp only [G]; split_ifs <;> fun_prop
  have hp : Measurable GridGeneral.pairs := by unfold GridGeneral.pairs; fun_prop
  have h2 := congrArg (Measure.map G) h1
  rw [Measure.map_map hG (by fun_prop), Measure.map_map hG hp] at h2
  have h3 : G ∘ GridGeneral.pairs = fun g l => g (if l < n then 2*l else 2*(l-n)+1) := by
    funext g l
    simp only [G, Function.comp_apply, GridGeneral.pairs]
    split_ifs <;> rfl
  have h4 : Function.Injective fun l => if l < n then 2*l else 2*(l-n)+1 := fun a b h => by
    simp only at h
    split_ifs at h <;> omega
  rw [h3] at h2
  refine Eq.trans h2 ?_
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => gaussianReal 0 1) h4

theorem glue_law (n : ℕ) : MeasurePreserving (glue n) (gaussLaw.prod gaussLaw) gaussLaw :=
  ⟨glue_measurable n, gaussLaw_glue n⟩

/-- Probabilities with the first n increments fixed. -/
theorem glue_apply (n : ℕ) {S : Set (ℕ → ℝ)} (hS : MeasurableSet S) :
    gaussLaw S = ∫⁻ g, gaussLaw {g' | glue n (g, g') ∈ S} ∂gaussLaw := by
  rw [← (glue_law n).measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply (glue_measurable n hS)]
  rfl

/-- Integrals with the first n increments fixed. -/
theorem glue_integral (n : ℕ) {F : (ℕ → ℝ) → ℝ} (hF : Integrable F gaussLaw) :
    ∫ g, F g ∂gaussLaw = ∫ g, ∫ g', F (glue n (g, g')) ∂gaussLaw ∂gaussLaw := by
  have h1 : Integrable (F ∘ glue n) (gaussLaw.prod gaussLaw) :=
    (glue_law n).integrable_comp_of_integrable hF
  have h2 : ∫ g, F g ∂gaussLaw = ∫ w, F (glue n w) ∂(gaussLaw.prod gaussLaw) := by
    rw [← integral_map (glue_measurable n).aemeasurable
      (by rw [(glue_law n).map_eq]; exact hF.aestronglyMeasurable), (glue_law n).map_eq]
  rw [h2]
  exact integral_prod _ h1

theorem glue_left {n l : ℕ} (h : l < n) (g g' : ℕ → ℝ) : glue n (g, g') l = g l := ite_eq_left h

theorem glue_right (n l : ℕ) (g g' : ℕ → ℝ) : glue n (g, g') (n+l) = g' l := by
  rw [glue, ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem path_glue_left {n k : ℕ} (h : k ≤ n) (g g' : ℕ → ℝ) :
    path d (glue n (g, g')) k = path d g k := by
  rw [path, path, Finset.sum_congr rfl fun l hl =>
    glue_left ((Finset.mem_range.1 hl).trans_le h) g g']

/-- The path after n steps. -/
theorem path_shft (d : ℝ) (n k : ℕ) (g : ℕ → ℝ) :
    path d g (n+k) = path d g n + path d (shft n g) k := by
  rw [path, path, path, Finset.sum_range_add, mul_add]; rfl

theorem shft_glue (n : ℕ) (g g' : ℕ → ℝ) : shft n (glue n (g, g')) = g' :=
  funext fun l => glue_right n l g g'

theorem path_glue (n k : ℕ) (g g' : ℕ → ℝ) :
    path d (glue n (g, g')) (n+k) = path d g n + path d g' k := by
  rw [path_shft, path_glue_left le_rfl, shft_glue]

/-! ### The law of one position -/

theorem path_map (hd : 0 ≤ d) (n : ℕ) :
    gaussLaw.map (fun g => path d g n) = (gaussianReal 0 1).map (√(n*d) * ·) := by
  have h1 := (gaussLaw_sum (Finset.range n)).map_eq
  have h2 : gaussLaw.map (fun g => path d g n) =
      (gaussLaw.map fun g : ℕ → ℝ => ∑ l ∈ Finset.range n, g l).map (√d * ·) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [h2, h1, gaussianReal_map_const_mul, gaussianReal_map_const_mul]
  congr 1
  · ring
  · ext
    push_cast
    rw [Real.sq_sqrt hd, Real.sq_sqrt (by positivity), Finset.card_range]; ring

theorem path_integral (hd : 0 ≤ d) (n : ℕ) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ g, F (path d g n) ∂gaussLaw = ∫ z, F (√(n*d) * z) ∂gaussianReal 0 1 := by
  rw [← integral_map (path_measurable d n).aemeasurable hF.aestronglyMeasurable, path_map hd n,
    integral_map (by fun_prop) hF.aestronglyMeasurable]

theorem path_integrable (d : ℝ) (n : ℕ) : Integrable (fun g => path d g n) gaussLaw := by
  unfold path
  refine (integrable_finsetSum _ fun l _ => ?_).const_mul _
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have h1 : gaussLaw.map (fun g : ℕ → ℝ => g l) = gaussianReal 0 1 :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ => gaussianReal 0 1) l
  rw [← h1] at h
  exact h.comp_aemeasurable (measurable_pi_apply l).aemeasurable

theorem path_abs_integrable (d y : ℝ) (n : ℕ) :
    Integrable (fun g => |y + path d g n|) gaussLaw :=
  ((integrable_const y).add (path_integrable d n)).abs

/-- The mean distance from y after n steps. -/
theorem path_abs (hd : 0 < d) (y : ℝ) (n : ℕ) :
    ∫ g, |y + path d g n| ∂gaussLaw = |y| + √(n*d) * hat (y/√(n*d)) := by
  rw [path_integral hd.le n (F := fun x => |y + x|) (by fun_prop)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hw : 0 < √(n*d) := by positivity
  have h1 (z : ℝ) : |y + √(n*d) * z| = √(n*d) * |y/√(n*d) + z| := by
    rw [← abs_of_pos hw, ← abs_mul, abs_of_pos hw]
    congr 1; field_simp
  simp only [h1]
  rw [integral_const_mul, hat_eq, mul_sub, abs_div, abs_of_pos hw, mul_div_cancel₀ _ hw.ne']
  ring

/-- (1.1): the mean does not change with the scale. -/
theorem hat_walk {b : ℕ} (hd : 0 < d) (_hb : 0 < b) (k : ℕ) (z : ℝ) :
    ∑ i ∈ Finset.range k, ∫ g, √(b*d)*hat ((z + path d g (i*b))/√(b*d)) ∂gaussLaw =
      √(k*b*d)*hat (z/√(k*b*d)) := by
  have h1 (i : ℕ) : ∫ g, √(b*d)*hat ((z + path d g (i*b))/√(b*d)) ∂gaussLaw =
      ∫ g, |z + path d g ((i+1)*b)| ∂gaussLaw - ∫ g, |z + path d g (i*b)| ∂gaussLaw := by
    rw [glue_integral (i*b) (path_abs_integrable d z ((i+1)*b)),
      ← integral_sub ?_ (path_abs_integrable d z (i*b))]
    · refine integral_congr_ae (ae_of_all _ fun g => ?_)
      simp only
      rw [show (i+1)*b = i*b + b by ring]
      simp only [path_glue]
      have h2 := path_abs hd (z + path d g (i*b)) b
      simp only [add_assoc] at h2 ⊢
      rw [h2]; ring
    · exact ((glue_law (i*b)).integrable_comp_of_integrable
        (path_abs_integrable d z ((i+1)*b))).integral_prod_left
  rw [Finset.sum_congr rfl fun i _ => h1 i,
    Finset.sum_range_sub fun i => ∫ g, |z + path d g (i*b)| ∂gaussLaw, path_abs hd]
  simp [path]

/-! ### Tails and the maximum -/

theorem path_neg (d : ℝ) (g : ℕ → ℝ) (n : ℕ) : path d (fun l => -g l) n = -path d g n := by
  simp [path]

theorem neg_law : MeasurePreserving (fun (g : ℕ → ℝ) l => -g l) gaussLaw gaussLaw := by
  refine ⟨by fun_prop, ?_⟩
  have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => gaussianReal 0 1)
    (f := fun _ y => -y) (fun _ => measurable_neg)
  have h1 : (gaussianReal 0 1).map (fun y => -y) = gaussianReal 0 1 := by
    simp [gaussianReal_map_neg]
  simp only [h1] at h
  exact h

/-- One-sided tail of one position. -/
theorem path_tail_one {y : ℝ} {n : ℕ} (hd : 0 < d) (hn : 0 < n) (hy : 0 ≤ y) :
    gaussLaw.real {g | y < path d g n} ≤ Real.exp (-y^2/(2*(n*d))) / 2 := by
  have hw : 0 < √(n*d) := by positivity
  have h1 : gaussLaw.real {g | y < path d g n} = (gaussianReal 0 1).real (Ioi (y/√(n*d))) := by
    have h2 : gaussLaw.real {g | y < path d g n} =
        (gaussLaw.map fun g => path d g n).real (Ioi y) :=
      (map_measureReal_apply (path_measurable d n) measurableSet_Ioi).symm
    rw [h2, path_map hd.le n, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
    congr 1; ext z
    simp only [mem_preimage, mem_Ioi]
    rw [div_lt_iff₀ hw, mul_comm]
  rw [h1]
  refine (gauss_tail_one (div_nonneg hy hw.le)).trans (le_of_eq ?_)
  rw [div_pow, Real.sq_sqrt (by positivity)]
  congr 2; field_simp

theorem max_measurable (d y z : ℝ) (n : ℕ) :
    MeasurableSet {g | ∃ k ≤ n, y < z + path d g k} := by
  have : {g | ∃ k ≤ n, y < z + path d g k} =
      ⋃ k ∈ Finset.range (n+1), {g | y < z + path d g k} := by
    ext g; simp
  rw [this]
  exact Finset.measurableSet_biUnion _ fun k _ =>
    measurableSet_lt measurable_const (measurable_const.add (path_measurable d k))

/-- The maximum exceeds y with at most twice the probability of the last position. -/
theorem max_le_last (hd : 0 < d) (y : ℝ) (n : ℕ) : ∀ z,
    gaussLaw {g | ∃ k ≤ n, y < z + path d g k} ≤ 2 * gaussLaw {g | y < z + path d g n} := by
  -- a start above y
  have above (n : ℕ) (z : ℝ) (hz : y < z) (S : Set (ℕ → ℝ)) :
      gaussLaw S ≤ 2 * gaussLaw {g | y < z + path d g n} := by
    have h1 : 1 ≤ 2 * gaussLaw.real {g | y < z + path d g n} := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have : {g : ℕ → ℝ | y < z + path d g 0} = univ := by ext g; simp [path, hz]
        rw [this]; simp
      have h2 : gaussLaw.real {g | 0 < path d (fun l => -g l) n} ≤ 1/2 := by
        have h3 := path_tail_one hd hn le_rfl
        rw [← neg_law.measureReal_preimage
          (measurableSet_lt measurable_const (path_measurable d n)).nullMeasurableSet] at h3
        simpa using h3
      have h4 : (univ : Set (ℕ → ℝ)) ⊆ {g | y < z + path d g n} ∪
          {g | 0 < path d (fun l => -g l) n} := fun g _ => by
        by_cases h : y < z + path d g n
        · exact .inl h
        · right; simp only [mem_ofPred_eq, path_neg]; linarith
      have h5 := (measureReal_mono (μ := gaussLaw) h4).trans (measureReal_union_le _ _)
      rw [probReal_univ] at h5
      linarith
    have h6 : (1:ENNReal) ≤ 2 * gaussLaw {g | y < z + path d g n} := by
      rw [← ofReal_measureReal, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.one_le_ofReal.2 h1
    exact prob_le_one.trans h6
  induction n with
  | zero =>
    intro z
    have : {g | ∃ k ≤ 0, y < z + path d g k} = {g | y < z + path d g 0} := by ext g; simp
    rw [this]
    exact le_mul_of_one_le_left zero_le one_le_two
  | succ n ih =>
    intro z
    by_cases hz : y < z
    · exact above _ z hz _
    have hm : MeasurableSet {g | y < z + path d g (n+1)} :=
      measurableSet_lt measurable_const ((path_measurable d (n+1)).const_add z)
    rw [glue_apply 1 (max_measurable d y z (n+1)), glue_apply 1 hm,
      ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun g => ?_
    refine le_trans (measure_mono fun g' hg' => ?_) ((ih (z + path d g 1)).trans (le_of_eq ?_))
    · obtain ⟨k, hk, h1⟩ := hg'
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp [path] at h1; exact absurd h1 hz
      · refine ⟨k-1, by omega, ?_⟩
        rw [show k = 1 + (k-1) by omega, path_glue] at h1
        linarith
    · congr 2; ext g'
      simp only [mem_ofPred_eq]
      rw [Nat.add_comm n 1, path_glue, add_assoc]

/-- (Maximum). -/
theorem path_max {y : ℝ} {n : ℕ} (hd : 0 < d) (hn : 0 < n) (hy : 0 ≤ y) :
    gaussLaw.real {g | ∃ k ≤ n, y < |path d g k|} ≤ 2*Real.exp (-y^2/(2*(n*d))) := by
  set S := {g : ℕ → ℝ | ∃ k ≤ n, y < 0 + path d g k} with hS
  have h1 : gaussLaw.real S ≤ Real.exp (-y^2/(2*(n*d))) := by
    have h2 := ENNReal.toReal_mono (by finiteness) (max_le_last hd y n 0)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h2
    simp only [zero_add] at h2
    have h3 := path_tail_one hd hn hy
    simp only [measureReal_def, hS, zero_add] at h3 ⊢
    linarith
  have h2 : {g : ℕ → ℝ | ∃ k ≤ n, y < |path d g k|} ⊆ S ∪ (fun g l => -g l) ⁻¹' S := by
    rintro g ⟨k, hk, h⟩
    rcases lt_abs.1 h with h | h
    · exact .inl ⟨k, hk, by rwa [zero_add]⟩
    · exact .inr ⟨k, hk, by rwa [zero_add, path_neg]⟩
  have h3 := (measureReal_mono (μ := gaussLaw) h2).trans (measureReal_union_le _ _)
  rw [neg_law.measureReal_preimage (max_measurable d y 0 n).nullMeasurableSet] at h3
  linarith

end OracleCount.PriceLimit
