module

public import RegularSecond.LineGap.AtomsUp
public import RegularSecond.LineGap.Cum
public import RegularSecond.LineGap.VarArith
public import RegularSecond.Maxima.Scale

/-! # Variances and covariances of the losses of grids with about m bins per unit length

A grid is P = (μ,b), with edges (k+b)/μ - j in the unit interval. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.LineGap

variable {g g' : ℝ → ℝ}

/-- The matrix of minus the loss, in units of its standard deviation. -/
def matB (g : ℝ → ℝ) (M : ℕ) (j : ℤ) (θ₀ m : ℝ) (P : ℝ × ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  (-(θ₀ * P.1 / √m)) • partA (atomP g M) (atomB M (1 / P.1) (P.2 / P.1 - j))

/-- The distance of two grids, up to a factor. -/
def dist2 (P P' : ℝ × ℝ) : ℝ := |P'.1 - P.1| + nd (P'.2 - P.2)

theorem dist2_nonneg (P P' : ℝ × ℝ) : 0 ≤ dist2 P P' := add_nonneg (abs_nonneg _) (nd_nonneg _)

theorem matB_smul (g : ℝ → ℝ) (M : ℕ) (j : ℤ) (θ₀ m : ℝ) (P : ℝ × ℝ) (w : Fin M → ℝ) :
    gForm (matB g M j θ₀ m P) 0 w =
      -(θ₀ * P.1 / √m) * gForm (partA (atomP g M) (atomB M (1 / P.1) (P.2 / P.1 - j))) 0 w := by
  have := Maxima.gForm_smul (-(θ₀ * P.1 / √m)) (partA (atomP g M) (atomB M (1 / P.1) (P.2 / P.1 - j))) 0 w
  rwa [smul_zero] at this

section
variable {F θ κ m : ℝ} {M : ℕ} {j : ℤ} {P P' : ℝ × ℝ}

theorem near_two (hm : 0 < m) (hκ1 : κ ≤ 1 / 2) (h : |P.1 - m| ≤ κ * m) :
    m / 2 ≤ P.1 ∧ P.1 ≤ 2 * m := by
  have h1 : |P.1 - m| ≤ 1 / 2 * m := h.trans (by gcongr)
  rw [abs_le] at h1; constructor <;> linarith [h1.1, h1.2]

theorem binP_grid (hg : UnitH1 g g') (hF : ∀ x, g x ≤ F) (hF0 : 0 < F) (hM : 0 < M)
    (hP0 : 0 < P.1) (hO : OnMesh M (1 / P.1) (P.2 / P.1 - j)) (k : ℤ) :
    binP (atomP g M) (atomB M (1 / P.1) (P.2 / P.1 - j)) k ≤ F * (1 / P.1) :=
  binP_atoms_le hg hF hF0.le hM (by positivity) (onMesh_fits hM (by positivity) hO) k

theorem var_one (hg : UnitH1 g g') (hF : ∀ x, g x ≤ F) (hF0 : 0 < F) (hθ0 : 0 < θ)
    (hθ2 : θ ^ 2 = 1 / (4 * F)) (hκ1 : κ ≤ 1 / 2) (hm1 : 12 * F ≤ m) (hM : 0 < M)
    (hP : |P.1 - m| ≤ κ * m) (hO : OnMesh M (1 / P.1) (P.2 / P.1 - j)) :
    (matB g M j θ m P).IsSymm ∧ OpBound (matB g M j θ m P) (θ * F / √m) ∧
        gVar (matB g M j θ m P) 0 ≤ 2 := by
  have hm0 : 0 < m := by linarith
  have hsm : 0 < √m := by positivity
  have hsm2 : √m ^ 2 = m := sq_sqrt hm0.le
  have hP1 := near_two hm0 hκ1 hP
  have hP0 : 0 < P.1 := by linarith
  have hp := atomP_nonneg (M := M) hg
  have hp1 := atomP_sum hg hM
  have hq := binP_grid hg hF hF0 hM hP0 hO
  refine ⟨(partA_symm _ _).smul _, ?_, ?_⟩
  · have h1 := Maxima.opBound_smul (partA_op hp hp1 (by positivity) hq) (-(θ * P.1 / √m))
    rw [abs_neg, abs_of_nonneg (by positivity)] at h1
    have e : θ * P.1 / √m * (F * (1 / P.1)) = θ * F / √m := by field_simp
    rwa [e] at h1
  · have h1 := (abs_le.1 (partA_cov hp hp1 (by positivity) hq hq)).2
    have h2 := same2_le (β' := atomB M (1 / P.1) (P.2 / P.1 - j)) hp hp1 hq
    have hz := Maxima.gVar_smul (-(θ * P.1 / √m))
      (partA (atomP g M) (atomB M (1 / P.1) (P.2 / P.1 - j))) 0
    rw [smul_zero] at hz
    rw [matB, hz]
    have h3 : gVar (partA (atomP g M) (atomB M (1 / P.1) (P.2 / P.1 - j))) 0 ≤ 4 * F * (1 / P.1) := by
      have h4 : 6 * (F * (1 / P.1)) ^ 2 ≤ 2 * F * (1 / P.1) := by
        have : 6 * F * (1 / P.1) ≤ 1 := by
          rw [mul_one_div, div_le_one hP0]; linarith
        calc _ = (6 * F * (1 / P.1)) * (F * (1 / P.1)) := by ring
          _ ≤ 1 * (F * (1 / P.1)) := by gcongr
          _ ≤ _ := by nlinarith [show 0 ≤ F * (1 / P.1) by positivity]
      rw [gVar]; linarith
    calc _ ≤ (-(θ * P.1 / √m)) ^ 2 * (4 * F * (1 / P.1)) := by gcongr
      _ = θ ^ 2 * (4 * F) * P.1 / √m ^ 2 := by field_simp
      _ = P.1 / m := by rw [hθ2, hsm2]; field_simp
      _ ≤ 2 := by rw [div_le_iff₀ hm0]; exact hP1.2

theorem matB_diff (g : ℝ → ℝ) (M : ℕ) (j : ℤ) (θ : ℝ) (hm : 0 < m) (P P' : ℝ × ℝ) :
    gVar (matB g M j θ m P) 0 - gCov (matB g M j θ m P) 0 (matB g M j θ m P') 0 =
      θ ^ 2 / m * (P.1 ^ 2 * gCov (partA (atomP g M) (atomB M (1 / P.1) (P.2 / P.1 - j))) 0
          (partA (atomP g M) (atomB M (1 / P.1) (P.2 / P.1 - j))) 0 -
        P.1 * P'.1 * gCov (partA (atomP g M) (atomB M (1 / P.1) (P.2 / P.1 - j))) 0
          (partA (atomP g M) (atomB M (1 / P'.1) (P'.2 / P'.1 - j))) 0) := by
  have e : (θ / √m) ^ 2 = θ ^ 2 / m := by rw [div_pow, sq_sqrt hm.le]
  have hz (t t' : ℝ) (A A' : Matrix (Fin M) (Fin M) ℝ) :
      gCov (t • A) 0 (t' • A') 0 = t * t' * gCov A 0 A' 0 := by
    have := Maxima.gCov_smul t t' A A' 0 0; rwa [smul_zero, smul_zero] at this
  rw [gVar, matB, matB, hz, hz, ← e]; ring

/-- What is known about the shared pairs of two grids, in the notation of `VarArith`. -/
theorem pair_facts (hg : UnitH1 g g') (hF : ∀ x, g x ≤ F) (hF0 : 0 < F) (hκ1 : κ ≤ 1 / 2)
    (hm1 : 12 * F ≤ m) (hm2 : 2 ≤ m) (hM : 0 < M) (hP : |P.1 - m| ≤ κ * m)
    (hP' : |P'.1 - m| ≤ κ * m) (hO : OnMesh M (1 / P.1) (P.2 / P.1 - j))
    {c0 C0 h0 : ℝ} (hmh : 2 / h0 ≤ m) (hh0 : 0 < h0)
    (hlow : ∀ {M : ℕ} {h a h' a' : ℝ}, 0 < M → 0 < h → h ≤ h0 → 0 < h' → Fits M h a →
      Fits M h' a' →
      h * (c0 * min 1 (|1 / h' - 1 / h| + nd (a' / h' - a / h)) - C0 * |1 / h' - 1 / h| * h') ≤
        same2 (atomP g M) (atomB M h a) (atomB M h a) - same2 (atomP g M) (atomB M h a) (atomB M h' a'))
    (hO' : OnMesh M (1 / P'.1) (P'.2 / P'.1 - j)) : ∃ S S' G dd : ℝ,
    gVar (matB g M j θ m P) 0 - gCov (matB g M j θ m P) 0 (matB g M j θ m P') 0 = θ ^ 2 / m * G ∧
    1 / P.1 * (c0 * min 1 (|P'.1 - P.1| + dd) - C0 * |P'.1 - P.1| * (1 / P'.1)) ≤ S - S' ∧
    S - S' ≤ 12 * F ^ 2 * (1 / P.1) * (1 / P.1 * (dd + |P'.1 - P.1|) / (1 / P'.1) +
      1 / (M * (1 / P'.1))) ∧
    |(P'.1 - P.1) * S'| ≤ |P'.1 - P.1| * (F * (1 / P.1)) ∧
    |G - 2 * P.1 * (P.1 * (S - S') - (P'.1 - P.1) * S')| ≤ 192 * F ^ 2 ∧ 0 ≤ dd ∧
    dd ≤ nd (P'.2 - P.2) + |(j:ℝ)| * |P'.1 - P.1| ∧
    nd (P'.2 - P.2) ≤ dd + |(j:ℝ)| * |P'.1 - P.1| := by
  have hm0 : 0 < m := by linarith
  have hp := atomP_nonneg (M := M) hg
  have hp1 := atomP_sum hg hM
  have hinv {P : ℝ × ℝ} (h : |P.1 - m| ≤ κ * m) : 1 / P.1 ≤ 2 / m := by
    have hP := near_two hm0 hκ1 h
    rw [div_le_div_iff₀ (by linarith) hm0]; linarith
  have hP1 := near_two hm0 hκ1 hP
  have hP1' := near_two hm0 hκ1 hP'
  have hP0 : 0 < P.1 := by linarith
  have hP0' : 0 < P'.1 := by linarith
  have hq1 (k) := (binP_grid hg hF hF0 hM hP0 hO k).trans
    (show F * (1 / P.1) ≤ F * (2 / m) by gcongr F * ?_; exact hinv hP)
  have hq1' (k) := (binP_grid hg hF hF0 hM hP0' hO' k).trans
    (show F * (1 / P'.1) ≤ F * (2 / m) by gcongr F * ?_; exact hinv hP')
  have eh : 1 / (1 / P'.1) - 1 / (1 / P.1) = P'.1 - P.1 := by rw [one_div_one_div, one_div_one_div]
  have hfit := onMesh_fits hM (by positivity) hO
  have low := hlow hM (by positivity) ((hinv hP).trans (by
      rw [div_le_iff₀ hh0] at hmh
      rw [div_le_iff₀ hm0]; linarith)) (by positivity) hfit (onMesh_fits hM (by positivity) hO')
  have up := same2_upper (h := 1 / P.1) (a := P.2 / P.1 - j) (h' := 1 / P'.1)
    (a' := P'.2 / P'.1 - j) hg hF hF0.le hM (by positivity) (by positivity) ((hinv hP').trans (by
      rw [div_le_one hm0]; linarith)) hfit
  rw [eh] at low up
  have hd' : (P'.2 / P'.1 - j) / (1 / P'.1) - (P.2 / P.1 - j) / (1 / P.1) =
    (P'.2 - P.2) - j * (P'.1 - P.1) := by field_simp; ring
  rw [hd'] at low up
  refine ⟨_, _, _, _, matB_diff g M j θ hm0 P P', low, up, ?_,
    core_arith hm0 hP0 hP0' hP1.2 hP1'.2 rfl (partA_cov hp hp1 (by positivity) hq1 hq1)
      (partA_cov hp hp1 (by positivity) hq1 hq1'), nd_nonneg _, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (same2_nonneg hp _ _)]; gcongr
    exact same2_le hp hp1 (binP_grid hg hF hF0 hM hP0 hO)
  · rw [← abs_mul]; exact (nd_sub _ _).trans (by gcongr; exact nd_le_abs _)
  · have e : P'.2 - P.2 = (P'.2 - P.2 - j * (P'.1 - P.1)) + j * (P'.1 - P.1) := by ring
    rw [← abs_mul]; nth_rw 1 [e]
    exact (nd_add _ _).trans (by gcongr; exact nd_le_abs _)

end

theorem var_pair (hg : UnitH1 g g') (j : ℤ) : ∃ θ₀ > (0:ℝ), ∃ c > (0:ℝ), ∃ C > (0:ℝ),
    ∃ κ > (0:ℝ), κ ≤ 1 / 2 ∧ ∃ m₁ ≥ (1:ℝ), ∀ m ≥ m₁, ∀ M : ℕ, 0 < M → m ^ 2 ≤ M →
    (∀ P : ℝ × ℝ, |P.1 - m| ≤ κ * m → OnMesh M (1 / P.1) (P.2 / P.1 - j) →
      (matB g M j θ₀ m P).IsSymm ∧ OpBound (matB g M j θ₀ m P) (C / √m) ∧
        gVar (matB g M j θ₀ m P) 0 ≤ 2) ∧
    ∀ P P' : ℝ × ℝ, |P.1 - m| ≤ κ * m → |P'.1 - m| ≤ κ * m →
      OnMesh M (1 / P.1) (P.2 / P.1 - j) → OnMesh M (1 / P'.1) (P'.2 / P'.1 - j) →
      c * min 1 (dist2 P P') - C / m ≤
          gVar (matB g M j θ₀ m P) 0 - gCov (matB g M j θ₀ m P) 0 (matB g M j θ₀ m P') 0 ∧
        gVar (matB g M j θ₀ m P) 0 - gCov (matB g M j θ₀ m P) 0 (matB g M j θ₀ m P') 0 ≤
          C * (dist2 P P' + 1 / m) := by
  obtain ⟨F, hF1, hF⟩ := hg.bounded
  obtain ⟨c0, hc0, C0, hC0, h0, hh0, hlow⟩ := same2_lower hg
  have hF0 : 0 < F := by linarith
  set θ := 1 / (2 * √F) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ2 : θ ^ 2 = 1 / (4 * F) := by
    rw [hθ, div_pow, mul_pow, sq_sqrt hF0.le]; norm_num
  -- s = |j| + 1 compares the phases before and after the shift
  set s := |(j:ℝ)| + 1 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : 1 ≤ s := by linarith [abs_nonneg (j:ℝ)]
  set c1 := c0 / s
  have hc1 : 0 < c1 := by positivity
  set D := 2 * C0 + 2 * F with hD
  have hD0 : 0 < D := by positivity
  set κ := min (1 / 2) (c1 / (4 * D)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 2 := min_le_left _ _
  have hκ2 : 4 * D * κ ≤ c1 := by
    have : κ ≤ c1 / (4 * D) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  set C := (4 * D + 400 * F ^ 2 * s) * θ ^ 2 + θ * F with hC
  have hC' : 0 < C := by positivity
  refine ⟨θ, hθ0, c1 * θ ^ 2 / 2, by positivity, C, hC', κ, hκ0, hκ1, max (12 * F) (2 / h0) + 1,
    by linarith [le_max_left (12 * F) (2 / h0)], fun m hm M hM hMm => ?_⟩
  have hm1 : 12 * F ≤ m := (le_max_left _ (2 / h0)).trans (by linarith)
  have hm2 : 2 / h0 ≤ m := (le_max_right (12 * F) _).trans (by linarith)
  have hm0 : 0 < m := by linarith
  refine ⟨fun P hP hO => ?_, fun P P' hP hP' hO hO' => ?_⟩
  · obtain ⟨a1, a2, a3⟩ := var_one hg hF hF0 hθ0 hθ2 hκ1 hm1 hM hP hO
    refine ⟨a1, ⟨by positivity, fun w => (a2.2 w).trans ?_⟩, a3⟩
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  · obtain ⟨S, S', G, dd, e0, low, up, tS, hG, nd0, hdd, hdd'⟩ := pair_facts (θ := θ) hg hF hF0 hκ1
      hm1 (by linarith) hM hP hP' hO hm2 hh0 hlow hO'
    have hP1 := near_two hm0 hκ1 hP
    have hP1' := near_two hm0 hκ1 hP'
    set t := P'.1 - P.1 with ht
    have ht0 := abs_nonneg t
    have hdist : dist2 P P' = |t| + nd (P'.2 - P.2) := rfl
    have nd1 := nd_nonneg (P'.2 - P.2)
    have j0 := abs_nonneg (j:ℝ)
    have hθm : 0 ≤ θ ^ 2 / m := by positivity
    have j1 := mul_nonneg j0 nd0
    have j2 := mul_nonneg j0 nd1
    have s1 : |t| + nd (P'.2 - P.2) ≤ s * (|t| + dd) := by
      have : s * (|t| + dd) = |(j:ℝ)| * |t| + |(j:ℝ)| * dd + |t| + dd := by rw [hs]; ring
      linarith
    have s2 : dd + |t| ≤ s * (|t| + nd (P'.2 - P.2)) := by
      have : s * (|t| + nd (P'.2 - P.2)) = |(j:ℝ)| * |t| + |(j:ℝ)| * nd (P'.2 - P.2) + |t| +
        nd (P'.2 - P.2) := by rw [hs]; ring
      linarith
    have hκt : |t| ≤ 2 * κ * m := by
      have b1 := abs_le.1 hP
      have b2 := abs_le.1 hP'
      rw [ht, abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
    rw [e0, hdist]
    constructor
    · have h := low_arith hm0 hF0 hP1.1 hP1.2 hP1'.1 hs1 hc1 (by simp only [c1]; field_simp) hC0 hD hκ2
        hκt nd1 s1 low tS hG
      exact low_wrap hm0 hs1 hF0 hθ0 hC h
    · have h := up_arith (by linarith) hF1 hP1.1 hP1.2 hP1'.1 hP1'.2 hs1 nd1 nd0 s2 hMm up tS hG
      exact up_wrap hm0 hs1 hF0 hθ0 hD0 (by positivity) hC h

end OracleCount.RegularSecond.LineGap
