import Greedy.Cubic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The error in the shares is cubic in the width -/

open MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace GreedyShares
variable {f : ℝ → ℝ} {A D : ℝ}

/-- The slope of |f'|^(2/3). -/
theorem weight_slope {S : Set ℝ} {g : ℝ → ℝ} {x g' G' : ℝ} (hS : UniqueDiffWithinAt ℝ S x)
    (h1 : HasDerivWithinAt g g' S x) (h2 : HasDerivWithinAt (fun x => |g x|^(2/3:ℝ)) G' S x) (h0 : g x ≠ 0) :
    3*g x*G' = 2*|g x|^(2/3:ℝ)*g' := by
  have cube (y : ℝ) : (|g y|^(2/3:ℝ))^3 = g y^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  have e1 := h2.pow 3
  have e2 := h1.pow 2
  have e3 : HasDerivWithinAt ((fun x => |g x|^(2/3:ℝ))^3) (((2:ℕ):ℝ)*g x^(2-1)*g') S x :=
    e2.congr (fun y _ => cube y) (cube x)
  have e := hS.eq_deriv _ e1 e3
  have hx := cube x
  push_cast at e
  set G := |g x|^(2/3:ℝ)
  have hG : 0 < G := Real.rpow_pos_of_pos (abs_pos.mpr h0) _
  have : G^2*(3*g x*G') = G^2*(2*G*g') := by
    linear_combination (g x)*e - 2*g'*hx
  exact mul_left_cancel₀ (by positivity) this

/-- **Equal shares up to the third power of the width** (Theorem 2, second part, of oracle/entries/greedy.md).
Let f be four times continuously differentiable on [A,D], with f' ≠ 0 there. There is one constant C for all
bins [a,c] inside [A,D]: every best noiseless cut of [a,c] leaves shares 1/2 ± C (c-a)^3 of the integral of
|f'|^(2/3) on its two sides. -/
theorem cubic_shares (hf : ContDiffOn ℝ 4 f (Icc A D)) (h0 : ∀ x ∈ Icc A D, derivWithin f (Icc A D) x ≠ 0) :
    ∃ C : ℝ, ∀ a c u, A ≤ a → a < c → c ≤ D → BestCut f a c u →
      |share (derivWithin f (Icc A D)) a u c - 1/2| ≤ C*(c-a)^3 := by
  rcases le_or_gt D A with hDA | hAD
  · exact ⟨0, fun a c u h1 h2 h3 => by linarith⟩
  have hS := uniqueDiffOn_Icc hAD
  set g := derivWithin f (Icc A D) with hg
  let G : ℝ → ℝ := fun x => |g x|^(2/3:ℝ)
  have cg : ContDiffOn ℝ 3 g (Icc A D) := hf.derivWithin hS (by norm_num)
  have cG : ContDiffOn ℝ 3 G (Icc A D) := ContDiffOn.rpow_const_of_ne (cg.norm ℝ h0) fun x hx => abs_ne_zero.mpr (h0 x hx)
  obtain ⟨F, F0, F1, hF, M, hM⟩ := exists_chain (n := 4) hAD hf
  obtain ⟨W, W0, W1, hW, N, hN⟩ := exists_chain (n := 3) hAD cG
  rw [← hg] at F1
  have hA : A ∈ Icc A D := ⟨le_rfl, hAD.le⟩
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by omega) A hA)
  have N0 : 0 ≤ N := (abs_nonneg _).trans (hN 0 (by omega) A hA)
  -- lower bounds
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨A, hA⟩ cg.continuousOn.abs
  set β := |g s|
  have hβ : 0 < β := abs_pos.mpr (h0 s hs)
  have hb (x) (hx : x ∈ Icc A D) : β ≤ |g x| := hmin hx
  set γ := β^(2/3:ℝ)
  have hγ : 0 < γ := Real.rpow_pos_of_pos hβ _
  have hG (x) (hx : x ∈ Icc A D) : γ ≤ G x := Real.rpow_le_rpow hβ.le (hb x hx) (by norm_num)
  -- the cut is near the middle
  have fd (x) (hx : x ∈ Icc A D) : HasDerivWithinAt f (g x) (Icc A D) x := by
    have := hF 0 (by omega) x hx; rwa [F0, zero_add, F1] at this
  have lip : ∀ x ∈ Icc A D, ∀ y ∈ Icc A D, |g x - g y| ≤ M*|x-y|^(1:ℝ) := by
    intro x hx y hy
    have h2 : Chain (fun k => F (k+1)) (Icc A D) 1 := fun k hk => hF (k+1) (by omega)
    have := taylor1 h2 (hM 2 (by omega)) hy hx
    rwa [zero_add, F1, ← Real.rpow_one |x-y|] at this
  obtain ⟨C₁, hC₁⟩ := equal_shares one_pos fd lip h0
  set C := 4*|C₁|
  have C0 : 0 ≤ C := by positivity
  set K₁ := 2*M*C^2 + 3*M*C + 4*M
  set K₂ := N*C^2 + N*C + 2*N
  set K := (2*N*K₁)/β + K₂
  have K0 : 0 ≤ K := by positivity
  refine ⟨K/γ, fun a c u ha hac hc hu => ?_⟩
  obtain ⟨hau, huc⟩ := hu.1
  have sub : Icc a c ⊆ Icc A D := Icc_subset_Icc ha hc
  obtain ⟨z, hz⟩ : ∃ z, z = (a+c)/2 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = (c-a)/2 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = u-z := ⟨_, rfl⟩
  have h0' : 0 < h := by linarith
  have near : |δ| ≤ C*h^2 := by
    have := (hC₁ a c u ha hac hc hu).1
    rw [show (1:ℝ)+1 = (2:ℕ) by norm_num, Real.rpow_natCast, ← hz, ← hδ, show c-a = 2*h by linarith] at this
    refine this.trans ?_
    have := mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity : 0 ≤ (2*h)^2)
    linarith
  have fo := hu.first_order (hf.continuousOn.mono sub) (means_ne hau huc
    (fun x hx => (fd x (sub hx)).mono sub) fun x hx => h0 x (sub hx))
  have hsh : |((∫ x in a..u, G x) - ∫ x in u..c, G x)| ≤ K*h^4 ∧ γ*(2*h) ≤ (∫ x in a..u, G x) + ∫ x in u..c, G x := by
    have Gc := cG.continuousOn.mono sub
    have i1 : IntervalIntegrable G volume a u := (Gc.mono (by
      rw [uIcc_of_le hau.le]; exact Icc_subset_Icc le_rfl huc.le)).intervalIntegrable
    have i2 : IntervalIntegrable G volume u c := (Gc.mono (by
      rw [uIcc_of_le huc.le]; exact Icc_subset_Icc hau.le le_rfl)).intervalIntegrable
    refine ⟨?_, ?_⟩
    swap
    · rw [intervalIntegral.integral_add_adjacent_intervals i1 i2]
      have := intervalIntegral.integral_mono_on hac.le intervalIntegrable_const (i1.trans i2)
        fun x hx => hG x (sub hx)
      rw [intervalIntegral.integral_const, smul_eq_mul, show c-a = 2*h by linarith] at this
      exact (mul_comm _ _).trans_le this
    obtain ⟨rfl, rfl, rfl⟩ : a = z-h ∧ c = z+h ∧ u = z+δ := ⟨by linarith, by linarith, by linarith⟩
    have hzm : z ∈ Icc A D := sub ⟨by linarith, by linarith⟩
    have q1 : -h < δ := by linarith
    have q2 : δ < h := by linarith
    have dist (x) (hx : x ∈ Icc (z-h) (z+h)) : |x-z| ≤ h := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have T1 : ∀ x ∈ Icc (z-h) (z+h), |f x - (F 0 z + g z*(x-z) + F 2 z/2*(x-z)^2 + F 3 z/6*(x-z)^3)| ≤ M*h^4 := by
      intro x hx
      have := taylor4 hF (hM 4 le_rfl) hzm (sub hx)
      rw [F0, F1, ← F0] at this
      rw [← F0]
      exact this.trans (by gcongr; exact dist x hx)
    have T2 : ∀ x ∈ Icc (z-h) (z+h), |G x - (G z + W 1 z*(x-z) + W 2 z/2*(x-z)^2)| ≤ N*h^3 := by
      intro x hx
      have := taylor3 hW (hN 3 le_rfl) hzm (sub hx)
      rw [W0] at this
      exact this.trans (by gcongr; exact dist x hx)
    have c1 := cut_place q1 q2 (hf.continuousOn.mono sub) T1 fo near
    have c2 := halves q1 q2 Gc T2 near
    have b2 := hM 2 (by omega) z hzm
    have b3 := hM 3 (by omega) z hzm
    have b1' := hN 1 (by omega) z hzm
    have b2' := hN 2 (by omega) z hzm
    have b0' := hN 0 (by omega) z hzm
    rw [W0] at b0'
    have half {t B : ℝ} {k : ℝ} (hk : 1 ≤ k) (hB : 0 ≤ B) (h : |t| ≤ B) : |t/k| ≤ B := by
      rw [abs_div, abs_of_pos (by linarith : 0 < k), div_le_iff₀ (by linarith)]
      nlinarith
    have b2h := half (k := 2) (by norm_num) M0 b2
    have b3h := half (k := 6) (by norm_num) M0 b3
    have b2h' := half (k := 2) (by norm_num) N0 b2'
    have c1' : |g z*δ - 2/3*(F 2 z/2)*h^2| ≤ K₁*h^4 := c1.trans (by simp only [K₁]; gcongr)
    have c2' : |((∫ x in (z-h)..(z+δ), G x) - ∫ x in (z+δ)..(z+h), G x) - (2*G z*δ - W 1 z*h^2)| ≤ K₂*h^4 :=
      c2.trans (by simp only [K₂]; gcongr)
    -- the two leading terms agree
    have d1 : HasDerivWithinAt g (F 2 z) (Icc A D) z := by
      have := hF 1 (by omega) z hzm; rwa [F1] at this
    have d2 : HasDerivWithinAt G (W 1 z) (Icc A D) z := by
      have := hW 0 (by omega) z hzm; rwa [W0] at this
    have sl : 3*g z*W 1 z = 2*G z*F 2 z := weight_slope (hS z hzm) d1 d2 (h0 z hzm)
    have lead : |2*G z*δ - W 1 z*h^2| ≤ 2*N*K₁/β*h^4 := by
      have e : g z*(2*G z*δ - W 1 z*h^2) = 2*G z*(g z*δ - 2/3*(F 2 z/2)*h^2) := by linear_combination -(h^2/3)*sl
      have e' : |g z| * |2*G z*δ - W 1 z*h^2| ≤ 2*N*(K₁*h^4) := by
        rw [← abs_mul, e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        gcongr
      have : β * |2*G z*δ - W 1 z*h^2| ≤ β*(2*N*K₁/β*h^4) :=
        ((mul_le_mul_of_nonneg_right (hb z hzm) (abs_nonneg _)).trans e').trans_eq (by field_simp)
      exact le_of_mul_le_mul_left this hβ
    have := abs_add_le (((∫ x in (z-h)..(z+δ), G x) - ∫ x in (z+δ)..(z+h), G x) - (2*G z*δ - W 1 z*h^2)) (2*G z*δ - W 1 z*h^2)
    rw [sub_add_cancel] at this
    calc _ ≤ K₂*h^4 + 2*N*K₁/β*h^4 := this.trans (add_le_add c2' lead)
      _ = _ := by ring
  have Gc := cG.continuousOn.mono sub
  have i1 : IntervalIntegrable G volume a u := (Gc.mono (by
    rw [uIcc_of_le hau.le]; exact Icc_subset_Icc le_rfl huc.le)).intervalIntegrable
  have i2 : IntervalIntegrable G volume u c := (Gc.mono (by
    rw [uIcc_of_le huc.le]; exact Icc_subset_Icc hau.le le_rfl)).intervalIntegrable
  change |(∫ x in a..u, G x) / (∫ x in a..c, G x) - 1/2| ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  obtain ⟨e1, e2⟩ := hsh
  set P := ∫ x in a..u, G x
  set Q := ∫ x in u..c, G x
  have pos : 0 < P+Q := lt_of_lt_of_le (by positivity) e2
  rw [show P/(P+Q) - 1/2 = (P-Q)/(2*(P+Q)) by field_simp; ring, abs_div,
    abs_of_pos (show 0 < 2*(P+Q) by linarith), div_le_iff₀ (by linarith)]
  refine e1.trans ?_
  rw [show c-a = 2*h by linarith]
  calc K*h^4 ≤ K/γ*(2*h)^3*(2*(γ*(2*h))) := by
        have e : K/γ*(2*h)^3*(2*(γ*(2*h))) = 32*(K*h^4) := by field_simp; ring
        rw [e]
        have : 0 ≤ K*h^4 := by positivity
        linarith
    _ ≤ _ := by gcongr

end GreedyShares
