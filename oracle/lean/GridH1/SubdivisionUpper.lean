module

public import GridH1.StrictUpper
public import GridH1.SubdivisionChain

/-! # Simultaneous marked count for large-denominator subdivisions

Equation (3) of `grid-subdivisions.md`. A positive H¹ density suffices.
The energy constraint in `subdivisionLevel` permits using stopped cells in
place of the Lipschitz bound on the density. The estimates hold for every
optimum with the indicated ties, with no choice of a preferred optimum.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral

variable {f g : ℝ → ℝ} {lam M h : ℝ} {n G m : ℕ}
  {X : Fin n → ℝ} {B : Bins} {k : ℕ → ℕ}

/-- The parameter h in the subdivision bound. -/
def subdivisionScale (n G : ℕ) : ℝ := ((n:ℝ)^2/G)^(1/5:ℝ)

theorem subdivisionScale_sq (hn : 0 < n) (hg : 0 < G) :
    subdivisionScale n G ^ 2 / n = criticalSize n G / G := by
  have hq := criticalSize_pos hn hg
  have hp : subdivisionScale n G ^ 5 = (n:ℝ)^2/G := by
    unfold subdivisionScale
    rw [← rpow_natCast,← rpow_mul (by positivity)]
    norm_num
  refine (pow_left_inj₀ (by positivity) (by positivity) (n := 5) (by norm_num)).mp ?_
  rw [div_pow,div_pow,← pow_mul,mul_comm 2 5,pow_mul,hp,criticalSize_pow]
  field_simp

/-- The denominator condition excludes pairs of consecutive empty bins. -/
theorem LargeTies.occupiedPairs (ht : LargeTies M h X G m k) (hh : 0 < h)
    (hn : 0 < n) (s : GridSeq B G m k) : OccupiedPairs X G m k := by
  intro i hi
  have h₁ := s.lt i (by omega)
  have h₂ := s.lt (i+1) (by omega)
  rw [grid_mass X h₁.le,grid_mass X h₂.le]
  by_contra! hbad
  have zero {a b : ℕ} (hab : a ≤ b)
      (hz : ((gridCum X G b:ℝ)-gridCum X G a)/n ≤ 0) :
      (gridCum X G b:ℝ)-gridCum X G a = 0 := by
    rw [div_le_iff₀ (by positivity),zero_mul] at hz
    exact le_antisymm hz (sub_nonneg.mpr (by exact_mod_cast gridCum_mono X G hab))
  have h₃ := zero h₁.le hbad.1
  have h₄ := zero h₂.le hbad.2
  have he : i ∈ tieIndices X G m k := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),by simp [detCount,subdivisionPoint,h₃,h₄]⟩
  obtain ⟨p,q,_,_,he,hq,_⟩ := ht i he
  have hq' : (0:ℝ) < q := lt_of_lt_of_le (by positivity) hq
  have hlen : 0 < (k (i+1):ℝ)-k i := sub_pos.mpr (by exact_mod_cast h₁)
  simp only [subdivisionPoint,h₃,zero_mul] at he
  exact (mul_pos hq' hlen).ne he

/-- A common envelope on the whole intermediate range, for a density
bounded below on the line. -/
theorem subdivision_upper_dens (hf : PosDens f g lam) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → G ≤ n^2 →
      ∃ W : (Fin n → ℝ) → ℝ, Integrable W (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ W X) ∧
        ∫ X, W X ∂iidLaw (densLaw f) n ≤ C*gridOrder n G ∧
        ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ P, GridFit f X G P → ∀ m k, GridSeq P G m k →
          LargeTies M (subdivisionScale n G) X G m k →
          (m:ℝ) + (tieIndices X G m k).card * log (subdivisionScale n G) ≤ W X := by
  obtain ⟨c,A,hc,hA,chain⟩ := subdivision_level_bound hf hM
  obtain ⟨D,hD,levels⟩ := pair_level_sum hf hc
  refine ⟨4*(4*A+D),by positivity,?_⟩
  filter_upwards [levels,eventually_ge_atTop 1] with n hlev hn G hg hg2
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hT : (1:ℝ) ≤ (n:ℝ)^(1/3:ℝ) := one_le_rpow hn' (by norm_num)
  have hg0 : 0 < G := by exact_mod_cast hT.trans hg
  let h := subdivisionScale n G
  have hh : 0 < h := by unfold h subdivisionScale; positivity
  obtain ⟨Z,zi,z0,ze,za⟩ := chain G n hg0 hn hg2 h hh
  have hr : min 1 (c*criticalSize n G/G) ≤ c*h^2/n := by
    rw [mul_div_assoc c, mul_div_assoc c,subdivisionScale_sq hn hg0]
    exact min_le_right _ _
  obtain ⟨V,vi,v0,ve,va⟩ := hlev G hg hg2 _ hr
  refine ⟨fun X => 4*(Z X + V X),(zi.add vi).const_mul _,fun X => by
    have := z0 X; have := v0 X; positivity,?_,?_⟩
  · rw [integral_const_mul,integral_add zi vi,mul_assoc,add_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add (ze.trans ?_) ve) (by norm_num)
    have hu : 1+log n ≤ 4*gridOrder n G := by
      have h₁ := le_gridOrder hn hg0 (zero_lt_one.trans_le hT) (cube_scale n).2.1 hg
      have h₂ := log_le_rpow_div (Nat.cast_nonneg (α := ℝ) n) (by norm_num : (0:ℝ) < 1/3)
      linarith
    exact (mul_le_mul_of_nonneg_left hu hA.le).trans_eq (by ring)
  · filter_upwards [za,va] with X hz hv P hp m k s ht
    have h₁ := hz P hp m k s ht
    have h₂ := hv P hp m k s (ht.occupiedPairs hh hn s)
    unfold subdivisionLevel at h₁
    change (m:ℝ) + _ * log h ≤ _
    linarith only [h₁,h₂,Nat.cast_nonneg (α := ℝ) m]

/-- **Large-denominator subdivision bound** (3). For every deterministic
grid in the range and almost every sample, one random variable bounds
m + b log h for all optimal chains whose ties satisfy `LargeTies`. Its
expectation is O(n^(4/15) G^(1/5)), uniformly in the grid. -/
theorem grid_subdivision_upper (hf : H1Density f) (h0 : ∀ x ∈ Icc (0:ℝ) 1, 0 < f x)
    (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → G ≤ n^2 →
      ∃ W : (Fin n → ℝ) → ℝ, Integrable W (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ W X) ∧
        ∫ X, W X ∂iidLaw (densLaw f) n ≤ C*gridOrder n G ∧
        ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ P, GridFit f X G P → ∀ m k, GridSeq P G m k →
          LargeTies M (subdivisionScale n G) X G m k →
          (m:ℝ) + (tieIndices X G m k).card * log (subdivisionScale n G) ≤ W X := by
  obtain ⟨lam,hd⟩ := hf.posDens h0
  have hl {n : ℕ} (X : Fin n → ℝ) (P : Bins) : histLoss (ext f) X P = histLoss f X P := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le zero_le_one] at hz
    simp only [ext_eq hz]
  simpa only [hf.law_ext,GridFit,hl] using subdivision_upper_dens hd hM

end OracleCount.GridH1
