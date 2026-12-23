module

public import PhiFinite.ClusterCell
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! # Two cells and the walks around them

One pair of cells in Lemma 8(b) of `oracle/notes/phi-law-finite.md`. A cell has m steps. The path
over the 4m steps from u on and from v = u+4m+mJ' on has the oscillations `cellOsc m u` and
`cellOsc m v`. `PairEv` says that, up to these oscillations and a constant B,

* the coarse walks to the left of u and to the right of v+4m stay below a line for J steps,
* the coarse walk of J' steps between the two cells stays below a constant and ends near 0.

`pair_prob`: the probability is at most C/(J·J'^(3/2)), where C depends on B only. The five parts
use disjoint steps. The outer walks give 1/√J each by `stay_side`, the middle one gives J'^(-3/2)
by `stay_ball`, and the sum over the two oscillations converges by `wide_tail`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.PhiFinite
open SharpRisk MeshExcess
open SharpCount.Mesh hiding psum

/-- Large oscillations are rare, with any power. -/
theorem wide_tail (p : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ m r : ℕ, 0 < m →
    gaussLaw.real (Wide m r) ≤ C/(1+(r:ℝ))^p := by
  have hf : (0:ℝ) < p.factorial := by exact_mod_cast p.factorial_pos
  refine ⟨4*(p.factorial*Real.exp 33)+1, by positivity, fun m r hm => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have := measureReal_le_one (μ := gaussLaw) (s := Wide m 0)
    have h : 0 ≤ 4*(p.factorial*Real.exp 33) := by positivity
    simp only [Nat.cast_zero, add_zero, one_pow, mul_one]; linarith
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 := walk_max (t := ((r:ℝ)-1/2)/2*√m)
    (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (4*m)
  have h2 : -(((r:ℝ)-1/2)/2*√m)^2/(2*((4*m:ℕ):ℝ)) ≤ -((r:ℝ)^2/128) := by
    rw [mul_pow, Real.sq_sqrt hm'.le]
    push_cast
    have : -((((r:ℝ)-1/2)/2)^2*m)/(2*(4*m)) = -(((r:ℝ)-1/2)^2/32) := by field_simp; ring
    rw [this]
    nlinarith
  have h3 : gaussLaw.real (Wide m r) ≤ 4*Real.exp (-((r:ℝ)^2/128)) :=
    h1.trans (by gcongr)
  have h4 : (1+(r:ℝ))^p ≤ p.factorial*(Real.exp 33*Real.exp ((r:ℝ)^2/128)) := by
    have h5 := Real.pow_div_factorial_le_exp (1+(r:ℝ)) (by positivity) p
    rw [div_le_iff₀ hf] at h5
    refine h5.trans ?_
    rw [mul_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hf.le
    nlinarith [sq_nonneg ((r:ℝ)-64)]
  have h9 : Real.exp (-((r:ℝ)^2/128))*Real.exp ((r:ℝ)^2/128) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc _ ≤ 4*Real.exp (-((r:ℝ)^2/128))*
        (p.factorial*(Real.exp 33*Real.exp ((r:ℝ)^2/128))) := by gcongr
    _ = 4*(p.factorial*Real.exp 33)*
        (Real.exp (-((r:ℝ)^2/128))*Real.exp ((r:ℝ)^2/128)) := by ring
    _ ≤ _ := by rw [h9, mul_one]; linarith

/-- The walk from y stays nonnegative and ends in [0, 2y]. -/
def Ball (μ y : ℝ) (J : ℕ) : Set (ℕ → ℝ) := {g | g ∈ Up μ y J ∧ y + drift μ g J ≤ 2*y}

theorem stay_ball : ∃ K : ℝ, 0 < K ∧ ∀ (J : ℕ) (μ y : ℝ), 1 ≤ J → |μ| * √J ≤ 1 → 0 ≤ y →
    gaussLaw.real (Ball μ y J) ≤ K * (1 + y)^3 / (J * √J) := by
  obtain ⟨K, hK, hend⟩ := stay_end
  refine ⟨4*K, by positivity, fun J μ y hJ hμ hy => ?_⟩
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  let N := ⌊2*y⌋₊
  have hN : (N:ℝ) ≤ 2*y := Nat.floor_le (by positivity)
  have hsub : Ball μ y J ⊆ ⋃ z ∈ Finset.range (N+1),
      {g | (∀ j ∈ Finset.Icc 1 J, 0 ≤ y + drift μ g j) ∧
        y + drift μ g J ∈ Icc (z:ℝ) (z+1)} := by
    rintro g ⟨h1, h2⟩
    have h3 : 0 ≤ y + drift μ g J := mem_Up.mp h1 J hJ le_rfl
    refine mem_iUnion₂.mpr ⟨⌊y + drift μ g J⌋₊, ?_, h1, Nat.floor_le h3,
      (Nat.lt_floor_add_one _).le⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor h2))
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  calc _ ≤ ∑ _z ∈ Finset.range (N+1), K*(1+y)*(2*(1+y))/(J*√J) := by
        refine Finset.sum_le_sum fun z hz => (hend J μ y z hJ hμ hy z.cast_nonneg).trans ?_
        have h1 : (z:ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
        gcongr
        linarith
    _ = ((N:ℝ)+1)*(K*(1+y)*(2*(1+y))/(J*√J)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
    _ ≤ (2*(1+y))*(K*(1+y)*(2*(1+y))/(J*√J)) := by gcongr; linarith
    _ = _ := by ring

/-! ### The pair -/

/-- The conditions on the three walks around the cells at u and at v. -/
def PairEv (m u v J J' : ℕ) (μ B : ℝ) : Set (ℕ → ℝ) :=
  {g | (∀ x ∈ Finset.Icc 1 J, leftW m u g x ≤ cellOsc m u g + B + μ*x ∧
      rightW m v g x ≤ cellOsc m v g + B + μ*x) ∧
    (∀ x ∈ Finset.Icc 1 J', rightW m u g x ≤ cellOsc m u g + cellOsc m v g + B) ∧
    |rightW m u g J'| ≤ cellOsc m u g + cellOsc m v g + B}

/-- Five independent parts. -/
theorem five_parts {a b c d : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d)
    {L O D O' R : Set (ℕ → ℝ)} (hL : MeasurableSet[sig (Iio a)] L)
    (hO : MeasurableSet[sig (Ico a b)] O) (hD : MeasurableSet[sig (Ico b c)] D)
    (hO' : MeasurableSet[sig (Ico c d)] O') (hR : MeasurableSet[sig (Ici d)] R) :
    gaussLaw.real ((((L ∩ O) ∩ D) ∩ O') ∩ R) = gaussLaw.real L * gaussLaw.real O *
      gaussLaw.real D * gaussLaw.real O' * gaussLaw.real R := by
  have dis (x y : ℕ) : Disjoint (Iio x) (Ico x y) := Set.disjoint_left.mpr fun l h3 h4 =>
    absurd (show l < x from h3) (not_lt.mpr h4.1)
  have dis' : Disjoint (Iio d) (Ici d) := Set.disjoint_left.mpr fun l h3 h4 =>
    absurd (show l < d from h3) (not_lt.mpr h4)
  have step {x y : ℕ} (h : x ≤ y) {A C : Set (ℕ → ℝ)} (hA : MeasurableSet[sig (Iio x)] A)
      (hC : MeasurableSet[sig (Ico x y)] C) : MeasurableSet[sig (Iio y)] (A ∩ C) :=
    MeasurableSet.inter (sig_mono (Iio_subset_Iio h) _ hA) (sig_mono Ico_subset_Iio_self _ hC)
  have m1 := step h1 hL hO
  have m2 := step h2 m1 hD
  have m3 := step h3 m2 hO'
  rw [sig_indep dis' m3 hR, sig_indep (dis c d) m2 hO', sig_indep (dis b c) m1 hD,
    sig_indep (dis a b) hL hO]

theorem wide_sig (m u r : ℕ) :
    MeasurableSet[sig (Ico u (u+4*m))] {g | (fun l => g (u+l)) ∈ Wide m r} := by
  have h : Measurable[sig (Ico u (u+4*m)), sig (Iio (4*m))] fun (g : ℕ → ℝ) l => g (u+l) :=
    sig_map fun l hl => sig_eval ⟨Nat.le_add_right u l, Nat.add_lt_add_left hl u⟩
  exact h (Wide_sig m r)

theorem Ball_sig (μ y : ℝ) (J : ℕ) : MeasurableSet[sig (Iio J)] (Ball μ y J) :=
  below_sig μ y (2*y) le_rfl

/-- **One pair of cells.** -/
theorem pair_prob (B : ℝ) (hB : 0 ≤ B) : ∃ C : ℝ, 0 < C ∧ ∀ (m u v J J' : ℕ) (μ : ℝ), 0 < m →
    v = u + 4*m + m*J' → m*J ≤ u → 1 ≤ J → 1 ≤ J' → 0 ≤ μ → μ * √J ≤ 1 →
    gaussLaw (PairEv m u v J J' μ B) ≤ ENNReal.ofReal (C / (J * (J' * √J'))) := by
  obtain ⟨W, hW, hwide⟩ := wide_tail 6
  obtain ⟨K, hK, hside⟩ := stay_side
  obtain ⟨K', hK', hball⟩ := stay_ball
  let f (r : ℕ) : ℝ := 1/((r:ℝ)+1)^2
  have hf (r : ℕ) : 0 ≤ f r := by positivity
  have hsum : Summable f := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    exact h.congr fun r => by simp only [f, Nat.cast_add, Nat.cast_one]
  set T := ∑' r : ℕ, f r
  have hT : 0 ≤ T := tsum_nonneg hf
  let C₀ := K^2*(2+B)^2*W^2*(K'*(3+B)^3)
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨C₀*T^2+1, by positivity, ?_⟩
  intro m u v J J' μ hm hv hu hJ hJ' hμ0 hμ
  have hJ1 : (0:ℝ) < J := by exact_mod_cast hJ
  have hJ2 : (0:ℝ) < J' := by exact_mod_cast hJ'
  let M := C₀/(J*(J'*√J'))
  have hM : 0 ≤ M := by positivity
  let L (r : ℕ) : Set (ℕ → ℝ) :=
    {g | side m (-(-1)) (SharpCount.Mesh.refl u) g ∈ Up μ (r+1+B) J}
  let O (x r : ℕ) : Set (ℕ → ℝ) := {g | (fun l => g (x+l)) ∈ Wide m r}
  let D (r r' : ℕ) : Set (ℕ → ℝ) := {g | side m (-1) (fun l => u+4*m+l) g ∈ Ball 0 (r+r'+2+B) J'}
  let R (r : ℕ) : Set (ℕ → ℝ) := {g | side m (-1) (fun l => v+4*m+l) g ∈ Up μ (r+1+B) J}
  let Z (r r' : ℕ) : Set (ℕ → ℝ) := (((L r ∩ O u r) ∩ D r r') ∩ O v r') ∩ R r'
  have hUp (r : ℕ) : gaussLaw.real (Up μ (r+1+B) J) ≤ K*((2+B)*(1+r))/√J := by
    refine (hside J μ (r+1+B) hJ (by rwa [abs_of_nonneg hμ0]) (by positivity)).trans ?_
    gcongr
    nlinarith [mul_nonneg hB (r.cast_nonneg (α := ℝ)), r.cast_nonneg (α := ℝ)]
  have hZ (r r' : ℕ) : gaussLaw (Z r r') ≤
      ENNReal.ofReal M * (ENNReal.ofReal (f r) * ENNReal.ofReal (f r')) := by
    have hL : MeasurableSet[sig (Iio u)] (L r) := side_sig (fun l hl => by
      change SharpCount.Mesh.refl u l < u
      unfold SharpCount.Mesh.refl; split_ifs <;> omega) (Up_sig μ _ fun _ hl => hl)
    have hD : MeasurableSet[sig (Ico (u+4*m) v)] (D r r') := side_sig (fun l hl => by
      exact ⟨Nat.le_add_right _ _, by omega⟩) (Ball_sig 0 _ J')
    have hR : MeasurableSet[sig (Ici (v+4*m))] (R r') :=
      side_sig (fun l _ => Nat.le_add_right (v+4*m) l) (Up_sig μ _ fun _ hl => hl)
    have q1 : gaussLaw.real (L r) ≤ K*((2+B)*(1+r))/√J := by
      rw [side_prob hm (.inl (neg_neg 1)) (refl_injective u) (Up_meas μ _ J)]; exact hUp r
    have q2 (x r : ℕ) : gaussLaw.real (O x r) ≤ W/(1+(r:ℝ))^6 := by
      rw [comp_prob (add_right_injective x) (sig_le _ _ (Wide_sig m r))]; exact hwide m r hm
    have q3 : gaussLaw.real (D r r') ≤ K'*((3+B)*((1+r)*(1+r')))^3/(J'*√J') := by
      rw [side_prob hm (.inr rfl) (add_right_injective (u+4*m)) (sig_le _ _ (Ball_sig 0 _ J'))]
      refine (hball J' 0 (r+r'+2+B) hJ' (by simp) (by positivity)).trans ?_
      have h1 : 0 ≤ (r:ℝ)*r' := by positivity
      have h2 : 1 ≤ (1+(r:ℝ))*(1+r') := by
        nlinarith [r.cast_nonneg (α := ℝ), r'.cast_nonneg (α := ℝ)]
      have h3 := mul_le_mul_of_nonneg_left h2 hB
      gcongr
      nlinarith [r.cast_nonneg (α := ℝ), r'.cast_nonneg (α := ℝ)]
    have q5 : gaussLaw.real (R r') ≤ K*((2+B)*(1+r'))/√J := by
      rw [side_prob hm (.inr rfl) (add_right_injective (v+4*m)) (Up_meas μ _ J)]; exact hUp r'
    rw [← ENNReal.ofReal_mul (hf r), ← ENNReal.ofReal_mul hM, ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [five_parts (Nat.le_add_right _ _) (by omega) (Nat.le_add_right _ _) hL (wide_sig m u r) hD
      (wide_sig m v r') hR]
    calc _ ≤ K*((2+B)*(1+r))/√J*(W/(1+(r:ℝ))^6)*(K'*((3+B)*((1+r)*(1+r')))^3/(J'*√J'))*
          (W/(1+(r':ℝ))^6)*(K*((2+B)*(1+r'))/√J) := by
          gcongr
          exacts [q2 u r, q2 v r']
      _ = K^2*(2+B)^2*W^2*(K'*(3+B)^3)/((√J*√J)*(J'*√J'))*(f r*f r') := by
          simp only [f]; field_simp; ring
      _ = _ := by rw [Real.mul_self_sqrt hJ1.le]
  have hcov : PairEv m u v J J' μ B ⊆ ⋃ r, ⋃ r', Z r r' := by
    rintro g ⟨h1, h2, h3⟩
    set o := cellOsc m u g
    set o' := cellOsc m v g
    have ho := Nat.floor_le (cellOsc_nonneg m u g)
    have ho' := Nat.floor_le (cellOsc_nonneg m v g)
    have hl := Nat.lt_floor_add_one o
    have hl' := Nat.lt_floor_add_one o'
    refine mem_iUnion.mpr ⟨⌊o⌋₊, mem_iUnion.mpr ⟨⌊o'⌋₊, ⟨⟨⟨?_, Wide_osc hm ho⟩, ?_, ?_⟩,
      Wide_osc hm ho'⟩, ?_⟩⟩
    · refine mem_Up.mpr fun x h4 h5 => ?_
      have h6 := (h1 x (Finset.mem_Icc.mpr ⟨h4, h5⟩)).1
      rw [drift_left ((Nat.mul_le_mul_left m h5).trans hu)]; linarith
    · refine mem_Up.mpr fun x h4 h5 => ?_
      have h6 := h2 x (Finset.mem_Icc.mpr ⟨h4, h5⟩)
      rw [drift_right]; linarith
    · have h6 := (abs_le.mp h3).1
      rw [drift_right]; linarith
    · refine mem_Up.mpr fun x h4 h5 => ?_
      have h6 := (h1 x (Finset.mem_Icc.mpr ⟨h4, h5⟩)).2
      rw [drift_right]; linarith
  have hTe : ∑' r, ENNReal.ofReal (f r) = ENNReal.ofReal T :=
    (ENNReal.ofReal_tsum_of_nonneg hf hsum).symm
  calc _ ≤ ∑' r, ∑' r', gaussLaw (Z r r') := (measure_mono hcov).trans
        ((measure_iUnion_le _).trans (tsum_le_tsum fun r => measure_iUnion_le _))
    _ ≤ ∑' r, ∑' r', ENNReal.ofReal M * (ENNReal.ofReal (f r) * ENNReal.ofReal (f r')) :=
        tsum_le_tsum fun r => tsum_le_tsum fun r' => hZ r r'
    _ = ENNReal.ofReal M * (ENNReal.ofReal T * ENNReal.ofReal T) := by
        simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, hTe]
    _ = ENNReal.ofReal (M*(T*T)) := by rw [← ENNReal.ofReal_mul hT, ← ENNReal.ofReal_mul hM]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : M*(T*T) = C₀*T^2/(J*(J'*√J')) := by simp only [M]; ring
        rw [this]
        gcongr
        linarith

end OracleCount.PhiFinite
