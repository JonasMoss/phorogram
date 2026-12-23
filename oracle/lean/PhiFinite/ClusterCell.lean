module

public import PhiFinite.ClusterWalk
public import PhiFinite.LongMax
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! # The path at one coarse cell

(7.6) of `oracle/notes/phi-law-finite.md`, in the form of the plan at the end of section 10 there.
A coarse cell has m fine cells. The path over the 4m steps from u on has the oscillation
`cellOsc`. To the left and to the right of these steps are the walks `leftW` and `rightW`, with one
step for m steps of the path. The event `Cell` says that both walks stay on one side of a line for
J steps, up to the oscillation.

The three parts are independent. On r ≤ `cellOsc` < r+1 both walks start at the height r+2, so
each stays on its side with probability at most K(r+3)/√J. The oscillation is at least r with
probability at most C/(1+r)⁵. `cell_sum` is the sum over r, for any events on the two sides. It
gives `cell_big` from `stay_side`, `cell_deep` from `stay_above` and `cell_flat` from
`stay_below`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh hiding psum

/-! ### Definitions -/

/-- A bound for the oscillation of the path over the 4m steps after u: twice the greatest distance
from the start, on the scale √m. -/
def cellOsc (m u : ℕ) (g : ℕ → ℝ) : ℝ :=
  2 * (Finset.Icc u (u+4*m)).sup' ⟨u, Finset.mem_Icc.2 ⟨le_rfl, Nat.le_add_right _ _⟩⟩
    (fun l => |psum g l - psum g u|) / √m

/-- The coarse walk to the left. -/
def leftW (m u : ℕ) (g : ℕ → ℝ) (j : ℕ) : ℝ := (psum g (u - m*j) - psum g u) / √m

/-- The coarse walk to the right. -/
def rightW (m u : ℕ) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  (psum g (u + 4*m + m*j) - psum g (u + 4*m)) / √m

/-- Both walks stay on one side of a line. -/
def Cell (m u J : ℕ) (μ s t : ℝ) : Set (ℕ → ℝ) :=
  {g | ∀ j ∈ Finset.Icc 1 J, 0 ≤ cellOsc m u g + 1 + μ*j + s * leftW m u g j ∧
    0 ≤ cellOsc m u g + 1 + μ*j + t * rightW m u g j}

/-! ### The coarse steps -/

/-- The coarse steps of a permuted path, with a sign. -/
def side (m : ℕ) (s : ℝ) (σ : ℕ → ℕ) (g : ℕ → ℝ) (p : ℕ) : ℝ :=
  s * groupSum m (fun l => g (σ l)) p

theorem side_prob {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : s = 1 ∨ s = -1) {σ : ℕ → ℕ}
    (hσ : Function.Injective σ) {E : Set (ℕ → ℝ)} (hE : MeasurableSet E) :
    gaussLaw.real {g | side m s σ g ∈ E} = gaussLaw.real E := by
  let E' : Set (ℕ → ℝ) := {g | (fun p => s * g p) ∈ E}
  have hE' : MeasurableSet E' := hE.preimage (by fun_prop : Measurable fun (g : ℕ → ℝ) p => s * g p)
  have h1 : gaussLaw.real E' = gaussLaw.real E := by
    rcases hs with rfl | rfl
    · simp only [E', one_mul]; rfl
    · simp only [E', neg_one_mul]; exact neg_prob hE
  have hG := hE'.preimage (groupSum_measurable m)
  have h2 : gaussLaw.real (groupSum m ⁻¹' E') = gaussLaw.real E' := by
    conv_rhs => rw [← gaussLaw_group hm]
    rw [measureReal_def, measureReal_def, Measure.map_apply (groupSum_measurable m) hE']
  rw [← h1, ← h2, ← comp_prob hσ hG]
  rfl

/-- A map of paths is measurable for the steps in T if each of these steps is. -/
theorem sig_map {S T : Set ℕ} {F : (ℕ → ℝ) → ℕ → ℝ}
    (h : ∀ l ∈ T, Measurable[sig S] fun g => F g l) : Measurable[sig S, sig T] F := by
  refine measurable_iff_comap_le.mpr ?_
  rw [sig, MeasurableSpace.comap_iSup]
  refine iSup_le fun l => ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun hl => ?_
  rw [MeasurableSpace.comap_comp]
  exact (h l hl).comap_le

theorem side_sig {m J : ℕ} {s : ℝ} {σ : ℕ → ℕ} {S : Set ℕ} (hσ : ∀ l < m*J, σ l ∈ S)
    {E : Set (ℕ → ℝ)} (hE : MeasurableSet[sig (Iio J)] E) :
    MeasurableSet[sig S] {g | side m s σ g ∈ E} := by
  have h : Measurable[sig S, sig (Iio J)] (side m s σ) := by
    refine sig_map fun p hp => ?_
    have h1 : Measurable[sig S] fun g : ℕ → ℝ => ∑ r : Fin m, g (σ (m*p+r)) := by
      refine Finset.measurable_fun_sum _ fun r _ => sig_eval (hσ _ ?_)
      have h2 : p+1 ≤ J := hp
      calc m*p+r < m*p+m := by omega
        _ = m*(p+1) := by ring
        _ ≤ m*J := Nat.mul_le_mul_left m h2
    exact (h1.const_mul (√m)⁻¹).const_mul s
  exact h hE

theorem drift_side (m : ℕ) (μ s : ℝ) (σ : ℕ → ℕ) (g : ℕ → ℝ) (j : ℕ) :
    drift μ (side m s σ g) j = μ*j + s * (psum (fun l => g (σ l)) (m*j) / √m) := by
  have h := sum_groupSum m (fun l => g (σ l)) 0 j j.zero_le
  rw [mul_zero, ← Finset.range_eq_Ico, ← Finset.range_eq_Ico] at h
  simp only [drift, psum, side]
  rw [← Finset.mul_sum, h, div_eq_inv_mul]

theorem drift_right (m u : ℕ) (μ t : ℝ) (g : ℕ → ℝ) (j : ℕ) :
    drift μ (side m t (fun l => u+4*m+l) g) j = μ*j + t * rightW m u g j := by
  have h := drift_add 0 g (u+4*m) (m*j)
  simp only [drift, zero_mul, zero_add] at h
  rw [drift_side, rightW, h, add_sub_cancel_left]

theorem drift_left {m u j : ℕ} (h : m*j ≤ u) (μ s : ℝ) (g : ℕ → ℝ) :
    drift μ (side m (-s) (SharpCount.Mesh.refl u) g) j = μ*j + s * leftW m u g j := by
  have h1 := drift_back 0 g h
  simp only [drift, zero_mul, zero_add] at h1
  rw [drift_side, leftW, ← h1]
  ring

/-! ### The oscillation -/

theorem cellOsc_nonneg (m u : ℕ) (g : ℕ → ℝ) : 0 ≤ cellOsc m u g := by
  refine div_nonneg (mul_nonneg zero_le_two ?_) (Real.sqrt_nonneg _)
  exact (abs_nonneg _).trans (Finset.le_sup' (fun l => |psum g l - psum g u|)
    (Finset.mem_Icc.2 ⟨le_rfl, Nat.le_add_right u (4*m)⟩))

/-- The path between two of the 4m+1 points. -/
theorem cellOsc_le {m u l l' : ℕ} {g : ℕ → ℝ} (h1 : u ≤ l) (h2 : l ≤ u+4*m) (h3 : u ≤ l')
    (h4 : l' ≤ u+4*m) (hm : 0 < m) : |psum g l - psum g l'| ≤ cellOsc m u g * √m := by
  have hr : 0 < √(m:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  rw [cellOsc, div_mul_cancel₀ _ hr.ne']
  have h5 := Finset.le_sup' (fun l => |psum g l - psum g u|) (Finset.mem_Icc.2 ⟨h1, h2⟩)
  have h6 := Finset.le_sup' (fun l => |psum g l - psum g u|) (Finset.mem_Icc.2 ⟨h3, h4⟩)
  have h7 := abs_sub_le (psum g l) (psum g u) (psum g l')
  rw [abs_sub_comm (psum g u)] at h7
  linarith

/-- A walk of 4m steps leaves a band. -/
def Wide (m r : ℕ) : Set (ℕ → ℝ) := {g | ∃ d ≤ 4*m, ((r:ℝ)-1/2)/2*√m < |psum g d|}

theorem Wide_sig (m r : ℕ) : MeasurableSet[sig (Iio (4*m))] (Wide m r) := by
  have e : Wide m r = {g | ∀ d, d ≤ 4*m →
      g ∈ {g | 0 ≤ ((r:ℝ)-1/2)/2*√m + -|psum g d|}}ᶜ := by
    ext g
    simp only [Wide, mem_ofPred_eq, mem_compl_iff, not_forall, not_le, exists_prop]
    refine exists_congr fun d => and_congr_right fun _ => ?_
    constructor <;> intro h <;> linarith
  rw [e]
  refine MeasurableSet.compl (sig_forall fun d hd => sig_nonneg ((measurable_const_add _).comp
    (measurable_neg.comp (measurable_norm.comp (sig_sum fun l hl => ?_)))))
  exact (Finset.mem_range.mp hl).trans_le hd

theorem Wide_osc {m u r : ℕ} (hm : 0 < m) {g : ℕ → ℝ} (h : r ≤ cellOsc m u g) :
    (fun l => g (u+l)) ∈ Wide m r := by
  have hr : 0 < √(m:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  obtain ⟨l, hl, h1⟩ := Finset.exists_mem_eq_sup' (s := Finset.Icc u (u+4*m))
    ⟨u, Finset.mem_Icc.2 ⟨le_rfl, Nat.le_add_right _ _⟩⟩ fun l => |psum g l - psum g u|
  rw [cellOsc, h1, le_div_iff₀ hr] at h
  have h2 := Finset.mem_Icc.mp hl
  refine ⟨l-u, by omega, ?_⟩
  have h3 := drift_add 0 g u (l-u)
  rw [Nat.add_sub_cancel' h2.1] at h3
  simp only [drift, zero_mul, zero_add] at h3
  rw [h3, add_sub_cancel_left] at h
  linarith

/-- Large oscillations are rare. -/
theorem wide_prob : ∃ C : ℝ, 0 < C ∧ ∀ m r : ℕ, 0 < m →
    gaussLaw.real (Wide m r) ≤ C/(1+(r:ℝ))^5 := by
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  refine ⟨4*(8*(6*128^3*Real.exp 1)), by positivity, fun m r hm => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have := measureReal_le_one (μ := gaussLaw) (s := Wide m 0)
    simp only [Nat.cast_zero, add_zero, one_pow, mul_one]; linarith
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 := walk_max (t := ((r:ℝ)-1/2)/2*√m) (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (4*m)
  have h2 : -(((r:ℝ)-1/2)/2*√m)^2/(2*((4*m:ℕ):ℝ)) ≤ -((r:ℝ)^2/128) := by
    rw [mul_pow, Real.sq_sqrt hm'.le]
    push_cast
    have : -((((r:ℝ)-1/2)/2)^2*m)/(2*(4*m)) = -(((r:ℝ)-1/2)^2/32) := by field_simp; ring
    rw [this]
    nlinarith
  have h3 : gaussLaw.real (Wide m r) ≤ 4*Real.exp (-((r:ℝ)^2/128)) :=
    h1.trans (by gcongr)
  have h4 : (1+(r:ℝ))^5 ≤ 8*(1+(r:ℝ)^2)^3 := by
    calc (1+(r:ℝ))^5 ≤ (1+(r:ℝ))^6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = ((1+(r:ℝ))^2)^3 := by ring
      _ ≤ (2*(1+(r:ℝ)^2))^3 := by gcongr; nlinarith [sq_nonneg ((r:ℝ)-1)]
      _ = _ := by ring
  have h5 : (1+(r:ℝ)^2)^3 ≤ 6*128^3*(Real.exp 1*Real.exp ((r:ℝ)^2/128)) := by
    have h6 := Real.pow_div_factorial_le_exp ((1+(r:ℝ)^2)/128) (by positivity) 3
    have h7 : Real.exp ((1+(r:ℝ)^2)/128) ≤ Real.exp 1*Real.exp ((r:ℝ)^2/128) := by
      rw [← Real.exp_add]; gcongr; linarith
    have h8 : ((1+(r:ℝ)^2)/128)^3/(Nat.factorial 3 : ℕ) = (1+(r:ℝ)^2)^3/(6*128^3) := by
      rw [show Nat.factorial 3 = 6 from rfl]; push_cast; ring
    rw [h8, div_le_iff₀ (by positivity)] at h6
    linarith
  have h9 : Real.exp (-((r:ℝ)^2/128))*Real.exp ((r:ℝ)^2/128) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc _ ≤ 4*Real.exp (-((r:ℝ)^2/128))*
        (8*(6*128^3*(Real.exp 1*Real.exp ((r:ℝ)^2/128)))) := by
        gcongr; exact h4.trans (by gcongr)
    _ = 4*(8*(6*128^3*Real.exp 1))*
        (Real.exp (-((r:ℝ)^2/128))*Real.exp ((r:ℝ)^2/128)) := by ring
    _ = _ := by rw [h9, mul_one]

/-! ### The sum over the oscillation -/

/-- **The three parts.** A is an event on which the oscillation is at least R. On
r ≤ `cellOsc` < r+1 it implies E₁ r for the left walk and E₂ r for the right walk, which have
probability at most b₁(r+3) and b₂(r+3). -/
theorem cell_sum : ∃ C : ℝ, 0 < C ∧ ∀ (m u J : ℕ) (s t R b₁ b₂ : ℝ) (E₁ E₂ : ℕ → Set (ℕ → ℝ))
    (A : Set (ℕ → ℝ)), 0 < m → m * J ≤ u → (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → 0 ≤ R →
    0 ≤ b₁ → 0 ≤ b₂ → (∀ r, MeasurableSet[sig (Iio J)] (E₁ r)) →
    (∀ r, MeasurableSet[sig (Iio J)] (E₂ r)) → (∀ g ∈ A, R ≤ cellOsc m u g) →
    (∀ (r : ℕ) (g), g ∈ A → r ≤ cellOsc m u g → cellOsc m u g < r+1 →
      side m (-s) (SharpCount.Mesh.refl u) g ∈ E₁ r ∧ side m t (fun l => u+4*m+l) g ∈ E₂ r) →
    (∀ (r : ℕ) (g), g ∈ A → r ≤ cellOsc m u g → gaussLaw.real (E₁ r) ≤ b₁*(r+3)) →
    (∀ (r : ℕ) (g), g ∈ A → r ≤ cellOsc m u g → gaussLaw.real (E₂ r) ≤ b₂*(r+3)) →
    gaussLaw.real A ≤ C*b₁*b₂/(1+R) := by
  obtain ⟨C, hC, hwide⟩ := wide_prob
  have hsum : Summable fun r : ℕ => 1/((r:ℝ)+1)^2 := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using h
  set T := ∑' r : ℕ, 1/((r:ℝ)+1)^2
  have hT : 0 ≤ T := tsum_nonneg fun r => by positivity
  refine ⟨18*C*T+1, by positivity, ?_⟩
  intro m u J s t R b₁ b₂ E₁ E₂ A hm hJ hs ht hR hb₁ hb₂ m₁ m₂ hAR hA p₁ p₂
  let Z (r : ℕ) : Set (ℕ → ℝ) := A ∩ {g | r ≤ cellOsc m u g ∧ cellOsc m u g < r+1}
  let M := 18*C*b₁*b₂/(1+R)
  have hM : 0 ≤ M := by positivity
  have hs' : -s = 1 ∨ -s = -1 := by
    rcases hs with rfl | rfl
    · exact .inr rfl
    · exact .inl (neg_neg 1)
  have hZ (r : ℕ) : gaussLaw.real (Z r) ≤ M*(1/((r:ℝ)+1)^2) := by
    rcases (Z r).eq_empty_or_nonempty with h | ⟨g₀, h0, h1, h2⟩
    · rw [h, measureReal_empty]; positivity
    let O : Set (ℕ → ℝ) := {g | (fun l => g (u+l)) ∈ Wide m r}
    let L : Set (ℕ → ℝ) := {g | side m (-s) (SharpCount.Mesh.refl u) g ∈ E₁ r}
    let D : Set (ℕ → ℝ) := {g | side m t (fun l => u+4*m+l) g ∈ E₂ r}
    have hO : MeasurableSet[sig (Ico u (u+4*m))] O := by
      have h : Measurable[sig (Ico u (u+4*m)), sig (Iio (4*m))]
          fun (g : ℕ → ℝ) l => g (u+l) :=
        sig_map fun l hl => sig_eval ⟨Nat.le_add_right u l, Nat.add_lt_add_left hl u⟩
      exact h (Wide_sig m r)
    have hL : MeasurableSet[sig (Iio u)] L := side_sig (fun l hl => by
      change SharpCount.Mesh.refl u l < u
      unfold SharpCount.Mesh.refl; split_ifs <;> omega) (m₁ r)
    have hD : MeasurableSet[sig (Ici (u+4*m))] D :=
      side_sig (fun l _ => Nat.le_add_right (u+4*m) l) (m₂ r)
    have hsub : Z r ⊆ (L ∩ O) ∩ D := fun g hg =>
      ⟨⟨(hA r g hg.1 hg.2.1 hg.2.2).1, Wide_osc hm hg.2.1⟩, (hA r g hg.1 hg.2.1 hg.2.2).2⟩
    have d1 : Disjoint (Iio u) (Ico u (u+4*m)) := Set.disjoint_left.mpr fun l h3 h4 =>
      absurd (show l < u from h3) (not_lt.mpr h4.1)
    have d2 : Disjoint (Iio (u+4*m)) (Ici (u+4*m)) := Set.disjoint_left.mpr fun l h3 h4 =>
      absurd (show l < u+4*m from h3) (not_lt.mpr h4)
    have hLO : MeasurableSet[sig (Iio (u+4*m))] (L ∩ O) := MeasurableSet.inter
      (sig_mono (Iio_subset_Iio (Nat.le_add_right _ _)) _ hL) (sig_mono Ico_subset_Iio_self _ hO)
    have q1 : gaussLaw.real L ≤ b₁*(r+3) := by
      rw [side_prob hm hs' (refl_injective u) (sig_le _ _ (m₁ r))]; exact p₁ r g₀ h0 h1
    have q2 : gaussLaw.real D ≤ b₂*(r+3) := by
      rw [side_prob hm ht (add_right_injective (u+4*m)) (sig_le _ _ (m₂ r))]
      exact p₂ r g₀ h0 h1
    have q3 : gaussLaw.real O ≤ C/(1+(r:ℝ))^5 := by
      rw [comp_prob (add_right_injective u) (sig_le _ _ (Wide_sig m r))]; exact hwide m r hm
    have h5 := hAR g₀ h0
    refine (measureReal_mono hsub).trans ?_
    rw [sig_indep d2 hLO hD, sig_indep d1 hL hO]
    calc _ ≤ b₁*(r+3)*(C/(1+(r:ℝ))^5)*(b₂*(r+3)) := by gcongr
      _ ≤ b₁*(3*(1+r))*(C/(1+(r:ℝ))^5)*(b₂*(3*(1+r))) := by gcongr <;> linarith
      _ = 9*C*b₁*b₂*(1/((r:ℝ)+1)^2)*(1/(1+r)) := by field_simp; ring
      _ ≤ 9*C*b₁*b₂*(1/((r:ℝ)+1)^2)*(2/(1+R)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : (0:ℝ) ≤ r := r.cast_nonneg
          linarith
      _ = _ := by simp only [M]; ring
  have hcov : A ⊆ ⋃ r, Z r := fun g hg => mem_iUnion.mpr ⟨⌊cellOsc m u g⌋₊, hg,
    Nat.floor_le (cellOsc_nonneg m u g), Nat.lt_floor_add_one _⟩
  have h1 : gaussLaw A ≤ ENNReal.ofReal (M*T) := by
    calc gaussLaw A ≤ ∑' r, gaussLaw (Z r) := (measure_mono hcov).trans (measure_iUnion_le _)
      _ ≤ ∑' r : ℕ, ENNReal.ofReal (M*(1/((r:ℝ)+1)^2)) := by
          refine tsum_le_tsum fun r => ?_
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (hZ r)
      _ = _ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => by positivity) (hsum.mul_left M),
            tsum_mul_left]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h1).trans ?_
  calc M*T = 18*C*T*(b₁*b₂/(1+R)) := by simp only [M]; ring
    _ ≤ (18*C*T+1)*(b₁*b₂/(1+R)) := by gcongr; linarith
    _ = _ := by ring

/-! ### The events on one side -/

/-- The start at the height r+2 is above the start in `Cell`. -/
theorem Cell_up {m u J : ℕ} {μ s t : ℝ} (hJ : m * J ≤ u) {g : ℕ → ℝ} (hg : g ∈ Cell m u J μ s t)
    {r : ℕ} (hr : cellOsc m u g < r+1) :
    side m (-s) (SharpCount.Mesh.refl u) g ∈ Up μ (r+2) J ∧
      side m t (fun l => u+4*m+l) g ∈ Up μ (r+2) J := by
  constructor <;> refine mem_Up.mpr fun j h1 h2 => ?_
  · have h := (hg j (Finset.mem_Icc.mpr ⟨h1, h2⟩)).1
    rw [drift_left ((Nat.mul_le_mul_left m h2).trans hJ)]; linarith
  · have h := (hg j (Finset.mem_Icc.mpr ⟨h1, h2⟩)).2
    rw [drift_right]; linarith

theorem above_sig (μ y H : ℝ) {J J₁ : ℕ} (h : J₁ ≤ J) :
    MeasurableSet[sig (Iio J)] {g | g ∈ Up μ y J ∧ H ≤ y + drift μ g J₁} := by
  have e : {g | g ∈ Up μ y J ∧ H ≤ y + drift μ g J₁} =
      Up μ y J ∩ {g | 0 ≤ (y-H) + drift μ g J₁} := by
    ext g
    refine and_congr_right fun _ => ?_
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [e]
  exact MeasurableSet.inter (Up_sig μ y fun _ hl => hl) (sig_nonneg
    ((measurable_const_add _).comp (sig_drift μ fun _ hl => hl.trans_le h)))

theorem below_sig (μ y H : ℝ) {J J₁ : ℕ} (h : J₁ ≤ J) :
    MeasurableSet[sig (Iio J)] {g | g ∈ Up μ y J ∧ y + drift μ g J₁ ≤ H} := by
  have e : {g | g ∈ Up μ y J ∧ y + drift μ g J₁ ≤ H} =
      Up μ y J ∩ {g | 0 ≤ (H-y) + -drift μ g J₁} := by
    ext g
    refine and_congr_right fun _ => ?_
    simp only [mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [e]
  exact MeasurableSet.inter (Up_sig μ y fun _ hl => hl) (sig_nonneg
    ((measurable_const_add _).comp (measurable_neg.comp (sig_drift μ fun _ hl => hl.trans_le h))))

/-! ### The theorems -/

/-- Both walks stay on their side and the oscillation is at least r. -/
theorem cell_big : ∃ K : ℝ, 0 < K ∧ ∀ (m u J : ℕ) (μ s t r : ℝ), 0 < m → 1 ≤ J → m * J ≤ u →
    0 ≤ μ → μ * √J ≤ 1 → (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → 0 ≤ r →
    gaussLaw.real (Cell m u J μ s t ∩ {g | r ≤ cellOsc m u g}) ≤ K / (J * (1 + r)) := by
  obtain ⟨C, hC, hsum⟩ := cell_sum
  obtain ⟨K, hK, hside⟩ := stay_side
  refine ⟨C*K^2, by positivity, fun m u J μ s t r hm hJ hu hμ0 hμ hs ht hr => ?_⟩
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hU (i : ℕ) : gaussLaw.real (Up μ (i+2) J) ≤ K/√J*(i+3) :=
    (hside J μ (i+2) hJ (by rwa [abs_of_nonneg hμ0]) (by positivity)).trans_eq (by ring)
  have h := hsum m u J s t r (K/√J) (K/√J) (fun i => Up μ (i+2) J) (fun i => Up μ (i+2) J)
    (Cell m u J μ s t ∩ {g | r ≤ cellOsc m u g})
    hm hu hs ht hr (by positivity) (by positivity) (fun i => Up_sig μ _ fun _ hl => hl)
    (fun i => Up_sig μ _ fun _ hl => hl) (fun g hg => hg.2)
    (fun i g hg _ h2 => Cell_up hu hg.1 h2) (fun i _ _ _ => hU i) fun i _ _ _ => hU i
  refine h.trans_eq ?_
  rw [mul_assoc, div_mul_div_comm, Real.mul_self_sqrt hJ'.le, ← div_div]
  ring

/-- One of the walks is high at the time J₁, on both sides. -/
theorem cell_deep_both : ∃ K : ℝ, 0 < K ∧ ∀ (m u J J₁ : ℕ) (μ s t H : ℝ), 0 < m → 1 ≤ J →
    m * J ≤ u → 0 ≤ μ → μ * √J ≤ 1 → (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → 1 ≤ J₁ →
    2 * J₁ ≤ J → 0 < H →
    gaussLaw.real (Cell m u J μ s t ∩
      {g | H ≤ cellOsc m u g + 1 + μ*J₁ + t * rightW m u g J₁}) ≤
        K / J * ((√J₁ / H)^3 + 1 / H) ∧
    gaussLaw.real (Cell m u J μ s t ∩
      {g | H ≤ cellOsc m u g + 1 + μ*J₁ + s * leftW m u g J₁}) ≤
        K / J * ((√J₁ / H)^3 + 1 / H) := by
  obtain ⟨C, hC, hsum⟩ := cell_sum
  obtain ⟨K, hK, hside⟩ := stay_side
  obtain ⟨K', hK', habove⟩ := stay_above
  obtain ⟨B, hB, hbig⟩ := cell_big
  refine ⟨C*K*K' + 16*B, by positivity,
    fun m u J J₁ μ s t H hm hJ hu hμ0 hμ hs ht h1 h2 hH => ?_⟩
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hμ' : |μ| * √J ≤ 1 := by rwa [abs_of_nonneg hμ0]
  set q := (√J₁ / H)^3
  have hq : 0 ≤ q := by positivity
  let E (i : ℕ) : Set (ℕ → ℝ) := {g | g ∈ Up μ (i+2) J ∧ H ≤ i+2 + drift μ g J₁}
  have hU (i : ℕ) : gaussLaw.real (Up μ (i+2) J) ≤ K/√J*(i+3) :=
    (hside J μ (i+2) hJ hμ' (by positivity)).trans_eq (by ring)
  have hE (i : ℕ) (h : 4*((i:ℝ)+3) ≤ H) : gaussLaw.real (E i) ≤ K'/√J*q*(i+3) :=
    (habove J J₁ μ (i+2) H h1 h2 hμ' (by positivity) (by linarith)).trans_eq (by ring)
  have mU (i : ℕ) : MeasurableSet[sig (Iio J)] (Up μ (i+2) J) := Up_sig μ _ fun _ hl => hl
  have mE (i : ℕ) : MeasurableSet[sig (Iio J)] (E i) := above_sig μ _ H (by omega)
  -- large oscillation
  have hR : gaussLaw.real (Cell m u J μ s t ∩ {g | max 0 (H/4-3) ≤ cellOsc m u g}) ≤
      16*B/J*(1/H) := by
    refine (hbig m u J μ s t _ hm hJ hu hμ0 hμ hs ht (le_max_left _ _)).trans ?_
    have h3 : H/16 ≤ 1+max 0 (H/4-3) := by
      rcases le_total H 16 with h | h
      · linarith [le_max_left 0 (H/4-3)]
      · linarith [le_max_right 0 (H/4-3)]
    calc B/(J*(1+max 0 (H/4-3))) ≤ B/(J*(H/16)) := by gcongr
      _ = _ := by field_simp
  have key (Q : Set (ℕ → ℝ)) (h : gaussLaw.real ((Cell m u J μ s t ∩ Q) ∩
      {g | 4*(cellOsc m u g+3) ≤ H}) ≤ C*K*K'/J*q) :
      gaussLaw.real (Cell m u J μ s t ∩ Q) ≤ (C*K*K'+16*B)/J*(q+1/H) := by
    have h3 : Cell m u J μ s t ∩ Q ⊆ ((Cell m u J μ s t ∩ Q) ∩ {g | 4*(cellOsc m u g+3) ≤ H}) ∪
        (Cell m u J μ s t ∩ {g | max 0 (H/4-3) ≤ cellOsc m u g}) := by
      intro g hg
      rcases le_or_gt (4*(cellOsc m u g+3)) H with h4 | h4
      · exact .inl ⟨hg, h4⟩
      · exact .inr ⟨hg.1, max_le (cellOsc_nonneg m u g) (by linarith)⟩
    refine (measureReal_mono h3).trans ((measureReal_union_le _ _).trans ?_)
    refine (add_le_add h hR).trans ?_
    have h5 : 0 ≤ C*K*K'/J*(1/H) := by positivity
    have h6 : 0 ≤ 16*B/J*q := by positivity
    have e : (C*K*K'+16*B)/J*(q+1/H) = C*K*K'/J*q + 16*B/J*(1/H) +
        (C*K*K'/J*(1/H) + 16*B/J*q) := by ring
    rw [e]; linarith
  have e1 : C*K*K'/J*q = C*(K/√J)*(K'/√J*q)/(1+0) := by
    calc _ = C*K*K'/(√(J:ℝ)*√J)*q := by rw [Real.mul_self_sqrt hJ'.le]
      _ = _ := by rw [add_zero, div_one]; field_simp
  have e2 : C*K*K'/J*q = C*(K'/√J*q)*(K/√J)/(1+0) := by rw [e1]; ring
  have small {i : ℕ} {g : ℕ → ℝ} (h3 : 4*(cellOsc m u g+3) ≤ H) (h4 : i ≤ cellOsc m u g) :
      4*((i:ℝ)+3) ≤ H := by linarith
  constructor
  · refine key _ ?_
    rw [e1]
    refine hsum m u J s t 0 (K/√J) (K'/√J*q) (fun i => Up μ (i+2) J) E _ hm hu hs ht le_rfl
      (by positivity) (by positivity) mU mE (fun g _ => cellOsc_nonneg m u g) ?_
      (fun i _ _ _ => hU i) fun i g hg h3 => hE i (small hg.2 h3)
    intro i g hg _ h4
    have h5 := Cell_up hu hg.1.1 h4
    refine ⟨h5.1, h5.2, ?_⟩
    have h6 : H ≤ cellOsc m u g + 1 + μ*J₁ + t * rightW m u g J₁ := hg.1.2
    rw [drift_right]; linarith
  · refine key _ ?_
    rw [e2]
    refine hsum m u J s t 0 (K'/√J*q) (K/√J) E (fun i => Up μ (i+2) J) _ hm hu hs ht le_rfl
      (by positivity) (by positivity) mE mU (fun g _ => cellOsc_nonneg m u g) ?_
      (fun i g hg h3 => hE i (small hg.2 h3)) fun i _ _ _ => hU i
    intro i g hg _ h4
    have h5 := Cell_up hu hg.1.1 h4
    refine ⟨⟨h5.1, ?_⟩, h5.2⟩
    have h6 : H ≤ cellOsc m u g + 1 + μ*J₁ + s * leftW m u g J₁ := hg.1.2
    rw [drift_left ((Nat.mul_le_mul_left m (by omega : J₁ ≤ J)).trans hu)]; linarith

/-- One of the walks is low at the time J₁, on both sides. -/
theorem cell_flat_both : ∃ K : ℝ, 0 < K ∧ ∀ (m u J J₁ : ℕ) (μ s t H : ℝ), 0 < m → 1 ≤ J →
    m * J ≤ u → 0 ≤ μ → μ * √J ≤ 1 → (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → 1 ≤ J₁ →
    2 * J₁ ≤ J → 0 ≤ H →
    gaussLaw.real (Cell m u J μ s t ∩
      {g | cellOsc m u g + 1 + μ*J₁ + t * rightW m u g J₁ ≤ H}) ≤
        K / J * ((1 + H) / √J₁)^3 ∧
    gaussLaw.real (Cell m u J μ s t ∩
      {g | cellOsc m u g + 1 + μ*J₁ + s * leftW m u g J₁ ≤ H}) ≤
        K / J * ((1 + H) / √J₁)^3 := by
  obtain ⟨C, hC, hsum⟩ := cell_sum
  obtain ⟨K, hK, hside⟩ := stay_side
  obtain ⟨K', hK', hbelow⟩ := stay_below
  refine ⟨8*C*K*K', by positivity,
    fun m u J J₁ μ s t H hm hJ hu hμ0 hμ hs ht h1 h2 hH => ?_⟩
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hμ' : |μ| * √J ≤ 1 := by rwa [abs_of_nonneg hμ0]
  set q := ((1 + H) / √J₁)^3
  have hq : 0 ≤ q := by positivity
  -- the start of the walk is at most 1 higher than in `Cell`
  let E (i : ℕ) : Set (ℕ → ℝ) := {g | g ∈ Up μ (i+2) J ∧ i+2 + drift μ g J₁ ≤ H+1}
  have hU (i : ℕ) : gaussLaw.real (Up μ (i+2) J) ≤ K/√J*(i+3) :=
    (hside J μ (i+2) hJ hμ' (by positivity)).trans_eq (by ring)
  have hE (i : ℕ) : gaussLaw.real (E i) ≤ 8*K'/√J*q*(i+3) := by
    refine (hbelow J J₁ μ (i+2) (H+1) h1 h2 hμ' (by positivity) (by linarith)).trans ?_
    calc _ ≤ K'*(1+((i:ℝ)+2))/√J*((2*(1+H))/√J₁)^3 := by gcongr; linarith
      _ = _ := by simp only [q]; ring
  have mU (i : ℕ) : MeasurableSet[sig (Iio J)] (Up μ (i+2) J) := Up_sig μ _ fun _ hl => hl
  have mE (i : ℕ) : MeasurableSet[sig (Iio J)] (E i) := below_sig μ _ (H+1) (by omega)
  have e1 : 8*C*K*K'/J*q = C*(K/√J)*(8*K'/√J*q)/(1+0) := by
    calc _ = 8*C*K*K'/(√(J:ℝ)*√J)*q := by rw [Real.mul_self_sqrt hJ'.le]
      _ = _ := by rw [add_zero, div_one]; field_simp
  have e2 : 8*C*K*K'/J*q = C*(8*K'/√J*q)*(K/√J)/(1+0) := by rw [e1]; ring
  constructor
  · rw [e1]
    refine hsum m u J s t 0 (K/√J) (8*K'/√J*q) (fun i => Up μ (i+2) J) E _ hm hu hs ht le_rfl
      (by positivity) (by positivity) mU mE (fun g _ => cellOsc_nonneg m u g) ?_
      (fun i _ _ _ => hU i) fun i _ _ _ => hE i
    intro i g hg h3 h4
    have h5 := Cell_up hu hg.1 h4
    refine ⟨h5.1, h5.2, ?_⟩
    have h6 : cellOsc m u g + 1 + μ*J₁ + t * rightW m u g J₁ ≤ H := hg.2
    rw [drift_right]; linarith
  · rw [e2]
    refine hsum m u J s t 0 (8*K'/√J*q) (K/√J) E (fun i => Up μ (i+2) J) _ hm hu hs ht le_rfl
      (by positivity) (by positivity) mE mU (fun g _ => cellOsc_nonneg m u g) ?_
      (fun i _ _ _ => hE i) fun i _ _ _ => hU i
    intro i g hg h3 h4
    have h5 := Cell_up hu hg.1 h4
    refine ⟨⟨h5.1, ?_⟩, h5.2⟩
    have h6 : cellOsc m u g + 1 + μ*J₁ + s * leftW m u g J₁ ≤ H := hg.2
    rw [drift_left ((Nat.mul_le_mul_left m (by omega : J₁ ≤ J)).trans hu)]; linarith

/-- The right walk is high at the time J₁. -/
theorem cell_deep : ∃ K : ℝ, 0 < K ∧ ∀ (m u J J₁ : ℕ) (μ s t H : ℝ), 0 < m → 1 ≤ J →
    m * J ≤ u → 0 ≤ μ → μ * √J ≤ 1 → (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → 1 ≤ J₁ →
    2 * J₁ ≤ J → 0 < H →
    gaussLaw.real (Cell m u J μ s t ∩
      {g | H ≤ cellOsc m u g + 1 + μ*J₁ + t * rightW m u g J₁}) ≤
        K / J * ((√J₁ / H)^3 + 1 / H) := by
  obtain ⟨K, hK, h⟩ := cell_deep_both
  exact ⟨K, hK, fun m u J J₁ μ s t H a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    (h m u J J₁ μ s t H a1 a2 a3 a4 a5 a6 a7 a8 a9 a10).1⟩

/-- The left walk is high at the time J₁. -/
theorem cell_deep_left : ∃ K : ℝ, 0 < K ∧ ∀ (m u J J₁ : ℕ) (μ s t H : ℝ), 0 < m → 1 ≤ J →
    m * J ≤ u → 0 ≤ μ → μ * √J ≤ 1 → (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → 1 ≤ J₁ →
    2 * J₁ ≤ J → 0 < H →
    gaussLaw.real (Cell m u J μ s t ∩
      {g | H ≤ cellOsc m u g + 1 + μ*J₁ + s * leftW m u g J₁}) ≤
        K / J * ((√J₁ / H)^3 + 1 / H) := by
  obtain ⟨K, hK, h⟩ := cell_deep_both
  exact ⟨K, hK, fun m u J J₁ μ s t H a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    (h m u J J₁ μ s t H a1 a2 a3 a4 a5 a6 a7 a8 a9 a10).2⟩

/-- The right walk is low at the time J₁. -/
theorem cell_flat : ∃ K : ℝ, 0 < K ∧ ∀ (m u J J₁ : ℕ) (μ s t H : ℝ), 0 < m → 1 ≤ J →
    m * J ≤ u → 0 ≤ μ → μ * √J ≤ 1 → (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → 1 ≤ J₁ →
    2 * J₁ ≤ J → 0 ≤ H →
    gaussLaw.real (Cell m u J μ s t ∩
      {g | cellOsc m u g + 1 + μ*J₁ + t * rightW m u g J₁ ≤ H}) ≤
        K / J * ((1 + H) / √J₁)^3 := by
  obtain ⟨K, hK, h⟩ := cell_flat_both
  exact ⟨K, hK, fun m u J J₁ μ s t H a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    (h m u J J₁ μ s t H a1 a2 a3 a4 a5 a6 a7 a8 a9 a10).1⟩

/-- The left walk is low at the time J₁. -/
theorem cell_flat_left : ∃ K : ℝ, 0 < K ∧ ∀ (m u J J₁ : ℕ) (μ s t H : ℝ), 0 < m → 1 ≤ J →
    m * J ≤ u → 0 ≤ μ → μ * √J ≤ 1 → (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → 1 ≤ J₁ →
    2 * J₁ ≤ J → 0 ≤ H →
    gaussLaw.real (Cell m u J μ s t ∩
      {g | cellOsc m u g + 1 + μ*J₁ + s * leftW m u g J₁ ≤ H}) ≤
        K / J * ((1 + H) / √J₁)^3 := by
  obtain ⟨K, hK, h⟩ := cell_flat_both
  exact ⟨K, hK, fun m u J J₁ μ s t H a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 =>
    (h m u J J₁ μ s t H a1 a2 a3 a4 a5 a6 a7 a8 a9 a10).2⟩

end OracleCount.PhiFinite
