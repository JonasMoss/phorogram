module

public import TameBins.FlatTube
import Mathlib.Tactic

/-!
# The number of up-crossings is stable under small moves of the line

`tube_stable`: with high probability, in each of `K` cells, the number of up-crossings of all lines
within `η √k` of the diagonal is that of the diagonal up to `ε √k / K`. `tube_moment`: a bound with
four moments for all lines within `r √k` of the diagonal, of order `r √k`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
@[expose] public section
namespace TameBins.FlatPiece
open OracleCount (draw iidLaw HasEnergyOn preState windowJumps)
open OracleCount.SharpCount
open FreeCuts (below upto)

variable {k K : ℕ} {Y : Fin k → ℝ} {v v' : ℝ → ℝ} {a b c d h p ε : ℝ} {I : Set ℝ}

/-! ### Adding cells -/

theorem ups_add (v : ℝ → ℝ) (Y : Fin k → ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    ups v Y (Ioc a b) + ups v Y (Ioc b c) = ups v Y (Ioc a c) := by
  unfold ups
  rw [← Set.ncard_union_eq _ (toFinite _) (toFinite _)]
  · congr 1; ext i
    rw [← Ioc_union_Ioc_eq_Ioc hab hbc]
    exact ⟨fun h => h.elim (fun h => ⟨.inl h.1, h.2⟩) fun h => ⟨.inr h.1, h.2⟩,
      fun h => h.1.imp (fun h1 => ⟨h1, h.2⟩) fun h1 => ⟨h1, h.2⟩⟩
  · rw [disjoint_left]
    rintro i ⟨h1, -⟩ ⟨h2, -⟩
    exact absurd h1.2 (not_le.mpr h2.1)

theorem ups_mono (v : ℝ → ℝ) (Y : Fin k → ℝ) {I I' : Set ℝ} (h : I ⊆ I') :
    ups v Y I ≤ ups v Y I' :=
  Set.ncard_le_ncard (fun _ hi => ⟨h hi.1, hi.2⟩) (toFinite _)

/-- The `i`th of the cells of length `h`. -/
def cellAt (h : ℝ) (i : ℕ) : Set ℝ := Ioc (i*h) (i*h+h)

theorem ups_sum (v : ℝ → ℝ) (Y : Fin k → ℝ) (hh : 0 ≤ h) (K : ℕ) :
    ups v Y (Ioc 0 (K*h)) = ∑ i ∈ Finset.range K, ups v Y (cellAt h i) := by
  induction K with
  | zero => simp [ups]
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih, cellAt, ups_add _ _ (by positivity) (by linarith)]
    congr 2; push_cast; ring

/-! ### Moments -/

theorem sum_pow_four (K : ℕ) {q : ℕ → ℝ} (hq : ∀ i, 0 ≤ q i) :
    (∑ i ∈ Finset.range K, q i)^4 ≤ K^3 * ∑ i ∈ Finset.range K, q i^4 := by
  have := pow_sum_le_card_mul_sum_pow (s := Finset.range K) (f := q) (fun i _ => hq i) 3
  simpa using this

/-- **All lines of a given steepness.** -/
theorem tube_moment : ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ) (r : ℝ), 1 ≤ r → ∃ S : (Fin k → ℝ) → ℝ,
    Measurable S ∧ (∀ Y, 0 ≤ S Y) ∧ Integrable (fun Y => S Y^4) (iidLaw uniformLaw k) ∧
    ∫ Y, S Y^4 ∂iidLaw uniformLaw k ≤ C * r^4 * k^2 ∧ ∀ᵐ Y ∂iidLaw uniformLaw k, ∀ c d : ℝ,
      |c| ≤ r*√k → |c+d-k| ≤ r*√k → (ups (line c d) Y (Ioc 0 1) : ℝ) ≤ S Y := by
  obtain ⟨M, hM, H⟩ := cell_charge
  refine ⟨25*(1+M 4), by have := hM 4; positivity, fun k r hr => ?_⟩
  let K := ⌈4*r^2⌉₊
  have hK1 : 4*r^2 ≤ K := Nat.le_ceil _
  have hK2 : (K:ℝ) ≤ 5*r^2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4*r^2 by positivity)
    change (K:ℝ) < _ at this; nlinarith
  have hK4 : (4:ℝ) ≤ K := by nlinarith
  have hK0 : (0:ℝ) < K := by linarith
  rcases lt_or_ge k K with hkK | hkK
  · refine ⟨fun _ => k, measurable_const, fun _ => k.cast_nonneg, integrable_const _, ?_,
      ae_of_all _ fun Y c d _ _ => Nat.cast_le.mpr (ups_le _ _ _)⟩
    simp only [integral_const, probReal_univ, one_smul]
    have h1 : (k:ℝ) ≤ 5*r^2 := (by exact_mod_cast hkK.le : (k:ℝ) ≤ K).trans hK2
    have h2 := hM 4
    calc (k:ℝ)^4 = k^2*k^2 := by ring
      _ ≤ (5*r^2)^2*k^2 := by gcongr
      _ = 25*r^4*k^2 := by ring
      _ ≤ 25*(1+M 4)*r^4*k^2 := by gcongr; linarith
  have hk0 : (0:ℝ) < k := hK0.trans_le (by exact_mod_cast hkK)
  let h : ℝ := 1/K
  have hh : 0 < h := by positivity
  have hkh : 1 ≤ (k:ℝ)*h := by
    rw [mul_one_div, one_le_div hK0]; exact_mod_cast hkK
  have hKh : (K:ℝ)*h = 1 := by simp only [h]; field_simp
  have cell (i : ℕ) (hi : i < K) := H k (i*h) h (by positivity) hh (by
    have : ((i:ℝ)+1) ≤ K := by exact_mod_cast hi
    calc (i:ℝ)*h+h = (i+1)*h := by ring
      _ ≤ K*h := by gcongr
      _ = 1 := hKh) ((div_le_div_iff₀ hK0 two_pos).mpr (by linarith)) hkh
  choose! Q h1 h2 h3 h4 using cell
  refine ⟨fun Y => √(k*h) * ∑ i ∈ Finset.range K, if i < K then Q i Y else 0, ?_, ?_, ?_⟩
  · refine (Finset.measurable_sum _ fun i hi => ?_).const_mul _
    simp only [Finset.mem_range.mp hi, ite_true]; exact h1 i (Finset.mem_range.mp hi)
  · intro Y
    refine mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun i hi => ?_)
    simp only [Finset.mem_range.mp hi, ite_true]; exact h2 i (Finset.mem_range.mp hi) Y
  have hq (Y : Fin k → ℝ) (i : ℕ) : 0 ≤ if i < K then Q i Y else 0 := by
    split_ifs with hi
    · exact h2 i hi Y
    · exact le_rfl
  let T (Y : Fin k → ℝ) : ℝ := (k*h)^2 * (K^3 * ∑ i ∈ Finset.range K, (if i < K then Q i Y else 0)^4)
  have hi4 (i : ℕ) (hi : i ∈ Finset.range K) :
      Integrable (fun Y => (if i < K then Q i Y else 0)^4) (iidLaw uniformLaw k) := by
    simp only [Finset.mem_range.mp hi, ite_true]; exact (h3 i (Finset.mem_range.mp hi) 4).1
  have hT : Integrable T (iidLaw uniformLaw k) :=
    ((integrable_finsetSum _ hi4).const_mul _).const_mul _
  have hle (Y : Fin k → ℝ) :
      (√(k*h) * ∑ i ∈ Finset.range K, if i < K then Q i Y else 0)^4 ≤ T Y := by
    rw [mul_pow, show √((k:ℝ)*h)^4 = (√((k:ℝ)*h)^2)^2 by ring, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left (sum_pow_four K (hq Y)) (by positivity)
  have hSm : Measurable fun Y : Fin k → ℝ =>
      √((k:ℝ)*h) * ∑ i ∈ Finset.range K, if i < K then Q i Y else 0 := by
    refine (Finset.measurable_sum _ fun i hi => ?_).const_mul _
    simp only [Finset.mem_range.mp hi, ite_true]; exact h1 i (Finset.mem_range.mp hi)
  have hS4 : Integrable (fun Y => (√(k*h) * ∑ i ∈ Finset.range K, if i < K then Q i Y else 0)^4)
      (iidLaw uniformLaw k) := hT.mono' (hSm.pow_const 4).aestronglyMeasurable
    (ae_of_all _ fun Y => by rw [Real.norm_of_nonneg (by positivity)]; exact hle Y)
  refine ⟨hS4, ?_, ?_⟩
  · refine (integral_mono hS4 hT hle).trans ?_
    simp only [T]
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ hi4]
    have h5 : ∑ i ∈ Finset.range K, ∫ Y, (if i < K then Q i Y else 0)^4 ∂iidLaw uniformLaw k ≤
        K * M 4 := by
      refine (Finset.sum_le_card_nsmul _ _ (M 4) fun i hi => ?_).trans_eq (by simp)
      simp only [Finset.mem_range.mp hi, ite_true]
      exact (h3 i (Finset.mem_range.mp hi) 4).2
    calc _ ≤ ((k:ℝ)*h)^2*(K^3*(K*M 4)) := by gcongr
      _ = k^2*K^2*M 4*(K*h)^2 := by ring
      _ = K^2*M 4*k^2 := by rw [hKh]; ring
      _ ≤ (5*r^2)^2*M 4*k^2 := by have := hM 4; gcongr
      _ ≤ (25*(1+M 4))*r^4*k^2 := by nlinarith [show 0 ≤ r^4*(k:ℝ)^2 by positivity]
  · have h6 : ∀ᵐ Y ∂iidLaw uniformLaw k, ∀ i : ℕ, i < K → ∀ v,
        HasEnergyOn (cellCurve v Y (i*h) h) 0 1 1 →
          (ups v Y (cellAt h i) : ℝ) ≤ √(k*h) * Q i Y := by
      refine ae_all_iff.mpr fun i => ?_
      by_cases hi : i < K
      · exact (h4 i hi).mono fun Y hY _ => hY
      · exact ae_of_all _ fun Y hi' => absurd hi' hi
    filter_upwards [h6] with Y hY c d hc hd
    rw [← hKh, ups_sum _ _ hh.le, Finset.mul_sum]
    push_cast
    refine Finset.sum_le_sum fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    simp only [hi, ite_true]
    refine hY i hi _ (cell_energy hh hk0 ?_)
    have g1 : |d - k| ≤ 2*r*√k := by
      have := abs_sub (c+d-k) c
      rw [show c+d-k-c = d-k by ring] at this; linarith
    have g2 : (d-k)^2 ≤ 4*r^2*k := by
      rw [← sq_abs]
      calc |d-k|^2 ≤ (2*r*√k)^2 := by gcongr
        _ = 4*r^2*(√(k:ℝ))^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hk0.le]
    calc (d-k)^2*h ≤ (4*r^2*k)*h := by gcongr
      _ ≤ (K*k)*h := by gcongr
      _ = k*(K*h) := by ring
      _ = k := by rw [hKh, mul_one]

/-! ### Stability -/

/-- In each cell all lines close to the diagonal have about as many up-crossings as the diagonal, and
the diagonal has few of them. -/
def Stable (K : ℕ) (η ε : ℝ) (Y : Fin k → ℝ) : Prop := ∀ i < K,
  (ups (line 0 k) Y (cellAt (1/K) i) : ℝ) ≤ ε*√k ∧
  ∀ c d : ℝ, |line c d (i*(1/K)) - k*(i*(1/K))| ≤ η*√k →
    |line c d (i*(1/K)+1/K) - k*(i*(1/K)+1/K)| ≤ η*√k →
    |(ups (line c d) Y (cellAt (1/K) i) : ℝ) - ups (line 0 k) Y (cellAt (1/K) i)| ≤ ε*√k/K

theorem likely_tube {δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν) : ∃ a ε₀ : ℝ, 0 < a ∧ 0 < ε₀ ∧
    OracleCount.SharpCount.Likely (TubeGood a δ) ε₀ ν := by
  obtain ⟨a, ha, h⟩ := unit_tube.{0} hδ hν
  obtain ⟨ε₀, hε, h⟩ := h a ha le_rfl
  exact ⟨a, ε₀, ha, hε, fun {_} _ {_} _ {_} {_} hM hε => h hM hε⟩

/-- Two lines that are close at both ends of a cell are close in the cell. -/
theorem line_close {e : ℝ} {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (h1 : |line c d p| ≤ e)
    (h2 : |line c d (p+h)| ≤ e) : |line c d (p+h*x)| ≤ e := by
  have h3 : line c d (p+h*x) = (1-x)*line c d p + x*line c d (p+h) := by unfold line; ring
  rw [abs_le] at *
  rw [h3]
  constructor <;> nlinarith [hx.1, hx.2, h1.1, h1.2, h2.1, h2.2]

theorem alg_one {q κ s : ℝ} (hq : 0 < q) (h : q*q = κ) :
    a^2*ε/(2*κ)*(s*q) = ε/(2*q)*a^2*s := by subst h; field_simp

theorem alg_two {q κ s : ℝ} (hq : 0 < q) (h : q*q = κ) : ε/q*s = ε*(s*q)/κ := by
  subst h; field_simp

/-- **Stability under small moves of the line.** The number `K` of cells may be taken large. -/
theorem tube_stable {ε : ℝ} (hε : 0 < ε) (K₀ : ℕ) : ∃ (K : ℕ) (η : ℝ), K₀ ≤ K ∧ 0 < K ∧ 0 < η ∧
    ∀ᶠ k : ℕ in atTop, ∃ F : Set (Fin k → ℝ), MeasurableSet F ∧
      (iidLaw uniformLaw k).real F ≤ ε ∧ ∀ᵐ Y ∂iidLaw uniformLaw k, Y ∉ F → Stable K η ε Y := by
  obtain ⟨M, hM, H⟩ := cell_charge
  obtain ⟨C, hC, HC⟩ := cell_failure
  have hM4 := hM 4
  obtain ⟨K, hK⟩ := exists_nat_ge (max (max (K₀:ℝ) 2) (2*M 4/ε^5))
  obtain ⟨hK, hKM⟩ := max_le_iff.mp hK
  obtain ⟨hKK, hK2⟩ := max_le_iff.mp hK
  have hK0 : (0:ℝ) < K := by linarith
  have hsK : 0 < √(K:ℝ) := Real.sqrt_pos.mpr hK0
  have hsK2 : √(K:ℝ)*√K = K := Real.mul_self_sqrt hK0.le
  obtain ⟨a, ε₀, ha, hε₀, hT⟩ := likely_tube (δ := ε/(4*√K)) (ν := ε/(2*C*K)) (by positivity)
    (by positivity)
  refine ⟨K, min (1/(2*√K)) (a^2*ε/(2*K)), by exact_mod_cast hKK, by exact_mod_cast hK0,
    by positivity, ?_⟩
  set η := min (1/(2*√K)) (a^2*ε/(2*K)) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1/(2*√K) := min_le_left _ _
  have hη2 : η ≤ a^2*ε/(2*K) := min_le_right _ _
  filter_upwards [eventually_ge_atTop K, tendsto_natCast_atTop_atTop.eventually_gt_atTop (K/ε₀^2)]
    with k hkK hkε
  have hk0 : (0:ℝ) < k := hK0.trans_le (by exact_mod_cast hkK)
  have hk1 : 0 < k := by exact_mod_cast hk0
  let h : ℝ := 1/K
  have hh : 0 < h := by positivity
  have hKh : (K:ℝ)*h = 1 := by simp only [h]; field_simp
  have hkh : 1 ≤ (k:ℝ)*h := by rw [mul_one_div, one_le_div hK0]; exact_mod_cast hkK
  have hs : 0 < √((k:ℝ)*h) := Real.sqrt_pos.mpr (by linarith)
  have hsk : √((k:ℝ)*h)*√K = √k := by
    rw [← Real.sqrt_mul (by positivity), mul_assoc, mul_comm h, hKh, mul_one]
  have hsε : 1/√((k:ℝ)*h) < ε₀ := by
    rw [one_div_lt hs hε₀]
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [div_pow, one_pow, mul_one_div, lt_div_iff₀ hK0, one_div_mul_eq_div]
    exact hkε
  have hh2 : h ≤ 1/2 := (div_le_div_iff₀ hK0 two_pos).mpr (by linarith)
  have hend (i : ℕ) (hi : i < K) : (i:ℝ)*h+h ≤ 1 := by
    have : ((i:ℝ)+1) ≤ K := by exact_mod_cast hi
    calc (i:ℝ)*h+h = (i+1)*h := by ring
      _ ≤ K*h := by gcongr
      _ = 1 := hKh
  have cell (i : ℕ) (hi : i < K) := H k (i*h) h (by positivity) hh (hend i hi) hh2 hkh
  choose! Q h1 h2 h3 h4 using cell
  have tube (i : ℕ) (hi : i < K) := HC _ _ _ hT _ _ dens_one' k (i*h) h hk1 (by positivity) hh
    (hend i hi) hh2 hkh hsε
  choose! F f1 f2 f3 using tube
  let B (i : ℕ) : Set (Fin k → ℝ) := {Y | ε*√K ≤ Q i Y} ∪ F i
  have hB (i : ℕ) (hi : i < K) : MeasurableSet (B i) :=
    (measurableSet_le measurable_const (h1 i hi)).union (f1 i hi)
  have hBp (i : ℕ) (hi : i < K) : (iidLaw uniformLaw k).real (B i) ≤ ε/K := by
    refine (measureReal_union_le _ _).trans ?_
    have g1 : (iidLaw uniformLaw k).real {Y | ε*√K ≤ Q i Y} ≤ ε/(2*K) := by
      have g2 := mul_meas_ge_le_integral_of_nonneg (μ := iidLaw uniformLaw k)
        (f := fun Y => Q i Y^4)
        (ae_of_all _ fun Y => pow_nonneg (h2 i hi Y) 4) (h3 i hi 4).1 ((ε*√K)^4)
      have g3 : (iidLaw uniformLaw k).real {Y | ε*√K ≤ Q i Y} ≤
          (iidLaw uniformLaw k).real {Y | (ε*√K)^4 ≤ Q i Y^4} :=
        measureReal_mono fun Y (hY : ε*√K ≤ Q i Y) =>
          show (ε*√K)^4 ≤ Q i Y^4 from pow_le_pow_left₀ (by positivity) hY 4
      have g4 : (ε*√K)^4 = ε^4*K^2 := by
        rw [mul_pow, show √(K:ℝ)^4 = (√(K:ℝ)*√K)^2 by ring, hsK2]
      have g5 : ε^4*K^2*(iidLaw uniformLaw k).real {Y | ε*√K ≤ Q i Y} ≤ M 4 := by
        rw [← g4]
        exact (mul_le_mul_of_nonneg_left g3 (by positivity)).trans (g2.trans (h3 i hi 4).2)
      rw [div_le_iff₀ (by positivity)] at hKM
      rw [le_div_iff₀ (by positivity)]
      refine le_of_mul_le_mul_left (a := ε^4*K) ?_ (by positivity)
      linarith
    have g2 : (iidLaw uniformLaw k).real (F i) ≤ ε/(2*K) := by
      have := f2 i hi
      rw [dens_one] at this
      refine this.trans_eq ?_
      field_simp
    calc _ ≤ ε/(2*K) + ε/(2*K) := add_le_add g1 g2
      _ = ε/K := by field_simp; ring
  refine ⟨⋃ i ∈ Finset.range K, B i, Finset.measurableSet_biUnion _ fun i hi =>
    hB i (Finset.mem_range.mp hi), ?_, ?_⟩
  · refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (ε/K) fun i hi => hBp i (Finset.mem_range.mp hi)).trans_eq ?_
    simp; field_simp
  have h6 : ∀ᵐ Y ∂iidLaw uniformLaw k, ∀ i : ℕ, i < K → ∀ v,
      HasEnergyOn (cellCurve v Y (i*h) h) 0 1 1 → (ups v Y (cellAt h i) : ℝ) ≤ √(k*h) * Q i Y := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases hi : i < K
    · exact (h4 i hi).mono fun Y hY _ => hY
    · exact ae_of_all _ fun Y hi' => absurd hi' hi
  filter_upwards [h6, ae_inj k] with Y hY hinj hYF i hi
  have hYB : Y ∉ B i := fun h => hYF (mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, h⟩)
  have hQ : Q i Y < ε*√K := not_le.mp fun h => hYB (.inl h)
  have hG := f3 i hi Y fun h => hYB (.inr h)
  rw [times_one] at hG
  have en0 : HasEnergyOn (cellCurve (line 0 k) Y (i*h) h) 0 1 1 :=
    cell_energy hh hk0 (by simp)
  refine ⟨(hY i hi _ en0).trans ?_, fun c d hc hd => ?_⟩
  · calc √((k:ℝ)*h) * Q i Y ≤ √((k:ℝ)*h)*(ε*√K) := by gcongr
      _ = ε*(√((k:ℝ)*h)*√K) := by ring
      _ = ε*√k := by rw [hsk]
  change |line c d (i*h) - k*(i*h)| ≤ _ at hc
  change |line c d (i*h+h) - k*(i*h+h)| ≤ _ at hd
  have el (t : ℝ) : line c d t - k*t = line c (d-k) t := by unfold line; ring
  rw [el] at hc hd
  -- the slope
  have hsl : |(d-k)*h| ≤ 2*(η*√k) := by
    have g1 : (d-k)*h = line c (d-k) (i*h+h) - line c (d-k) (i*h) := by unfold line; ring
    rw [g1]; exact (abs_sub _ _).trans (by linarith)
  have en1 : HasEnergyOn (cellCurve (line c d) Y (i*h) h) 0 1 1 := by
    refine cell_energy hh hk0 ?_
    have g1 : ((d-k)*h)^2 ≤ (√((k:ℝ)*h))^2 := by
      refine sq_le_sq' ?_ ?_ <;> [skip; skip] <;>
      · have g2 : 2*(η*√k) ≤ √((k:ℝ)*h) := by
          rw [← hsk]
          calc 2*(η*(√((k:ℝ)*h)*√K)) ≤ 2*(1/(2*√K)*(√((k:ℝ)*h)*√K)) := by gcongr
            _ = _ := by field_simp
        linarith [abs_le.mp (hsl.trans g2)]
    rw [Real.sq_sqrt (by positivity)] at g1
    refine le_of_mul_le_mul_right (a := h) ?_ hh
    linarith
  have t0 := hG _ en0
  have t1 := hG _ en1
  have i0 := OracleCount.SharpCount.tube_integrable ha en0.continuousOn (1/√((k:ℝ)*h))
    (windowJumps (i*h) h (draw k Y))
  have i1 := OracleCount.SharpCount.tube_integrable ha en1.continuousOn (1/√((k:ℝ)*h))
    (windowJumps (i*h) h (draw k Y))
  have hdiff : |(∫ s in (0:ℝ)..1, tri a (preState (1/√((k:ℝ)*h)) (windowJumps (i*h) h (draw k Y)) s -
      cellCurve (line c d) Y (i*h) h s)) - ∫ s in (0:ℝ)..1, tri a (preState (1/√((k:ℝ)*h))
      (windowJumps (i*h) h (draw k Y)) s - cellCurve (line 0 k) Y (i*h) h s)| ≤ ε/(2*√K) := by
    rw [← intervalIntegral.integral_sub i1 i0]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun s => tri a (preState (1/√((k:ℝ)*h)) (windowJumps (i*h) h (draw k Y)) s -
        cellCurve (line c d) Y (i*h) h s) - tri a (preState (1/√((k:ℝ)*h))
        (windowJumps (i*h) h (draw k Y)) s - cellCurve (line 0 k) Y (i*h) h s))
      (C := ε/(2*√K)) (fun s hs' => by
        rw [uIoc_of_le zero_le_one] at hs'
        refine (bump_lipschitz ha _ _).trans ?_
        have g1 : preState (1/√((k:ℝ)*h)) (windowJumps (i*h) h (draw k Y)) s -
            cellCurve (line c d) Y (i*h) h s - (preState (1/√((k:ℝ)*h))
              (windowJumps (i*h) h (draw k Y)) s - cellCurve (line 0 k) Y (i*h) h s) =
            -(line c (d-k) (i*h+h*s)/√((k:ℝ)*h)) := by
          simp only [cellCurve, line]; field_simp; ring
        rw [g1, abs_neg, abs_div, abs_of_pos hs, div_le_iff₀ (by positivity), div_le_iff₀ hs]
        refine (line_close (Ioc_subset_Icc_self hs') hc hd).trans ?_
        rw [← hsk]
        calc η*(√((k:ℝ)*h)*√K) ≤ a^2*ε/(2*K)*(√((k:ℝ)*h)*√K) := by gcongr
          _ = ε/(2*√K)*a^2*√((k:ℝ)*h) := alg_one hsK hsK2)
    simpa using this
  change |(ups (line c d) Y (Ioc (i*h) (i*h+h)) : ℝ) - ups (line 0 k) Y (Ioc (i*h) (i*h+h))| ≤ _
  rw [ups_cell hinj hh hkh, ups_cell hinj hh hkh]
  have fin : 1/√((k:ℝ)*h) * |(unitUps (1/√((k:ℝ)*h)) 0 (windowJumps (i*h) h (draw k Y))
      (cellCurve (line c d) Y (i*h) h) univ : ℝ) - unitUps (1/√((k:ℝ)*h)) 0
      (windowJumps (i*h) h (draw k Y)) (cellCurve (line 0 k) Y (i*h) h) univ| ≤ ε/√K := by
    rw [← abs_of_pos (one_div_pos.mpr hs), ← abs_mul, mul_sub, abs_of_pos (one_div_pos.mpr hs)]
    have e1 : ε/√(K:ℝ) = ε/(4*√K) + ε/(4*√K) + ε/(2*√K) := by field_simp; norm_num
    rw [e1]
    rw [abs_le] at t0 t1 hdiff ⊢
    constructor <;> linarith [t0.1, t0.2, t1.1, t1.2, hdiff.1, hdiff.2]
  rw [one_div_mul_eq_div, div_le_iff₀ hs] at fin
  rw [← hsk]
  exact fin.trans_eq (alg_two hsK hsK2)

end TameBins.FlatPiece
