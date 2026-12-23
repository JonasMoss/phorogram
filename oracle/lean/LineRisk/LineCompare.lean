module

public import LineRisk.CopyBasic

/-! # Block comparison for a fit on the line

One sample and one fit B are moved to [0,1] by an affine map whose window contains all bins of B. So
no bin crosses an end, and the comparison `Setting.compare` for partitions of [0,1] applies. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.LineRisk
open SharpRisk
variable {f : ℝ → ℝ} {o W Λ x y : ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins}

/-- A bound for all end points of bins. -/
def reach (B : Bins) : ℝ := ∑ e ∈ B, (|e.1| + |e.2|)

theorem reach_nonneg (B : Bins) : 0 ≤ reach B := Finset.sum_nonneg fun e _ => by positivity

theorem reach_bins {e : ℝ × ℝ} (he : e ∈ B) : -reach B ≤ e.1 ∧ e.2 ≤ reach B := by
  have h1 : |e.1| + |e.2| ≤ reach B :=
    Finset.single_le_sum (f := fun e : ℝ × ℝ => |e.1| + |e.2|) (fun _ _ => by positivity) he
  constructor <;> linarith [neg_abs_le e.1, le_abs_self e.2, abs_nonneg e.1, abs_nonneg e.2]

/-- The affine image of a fit, completed by empty bins, is a partition of [0,1]. Its histogram is
the rescaled histogram of the fit. -/
theorem exists_unit_fit (hB : LineFit X B) (hΛ : 0 < Λ) (hr : reach B ≤ Λ) :
    ∃ P, FreePartition P ∧ ∀ y ∈ Ico (0:ℝ) 1,
      histogram (fun i => (X i+2*Λ)/(4*Λ)) P y = 4*Λ*histogram X B (-(2*Λ)+4*Λ*y) := by
  obtain ⟨C, hC, hBC, hdis⟩ := fill (B := B) (a := -(2*Λ)) (b := 2*Λ) (by linarith)
    (fun e he => by
      obtain ⟨h1, h2⟩ := reach_bins he
      exact ⟨by linarith, hB.proper e he, by linarith⟩) hB.sep
  have hw : 0 < 1/(4*Λ) := by positivity
  have hP := hC.affine (1/2) hw
  rw [show 1/2+1/(4*Λ)*(-(2*Λ)) = 0 by field_simp; norm_num,
    show 1/2+1/(4*Λ)*(2*Λ) = 1 by field_simp; norm_num] at hP
  have hP' : FreePartition (C.image fun e => (1/2+1/(4*Λ)*e.1, 1/2+1/(4*Λ)*e.2)) :=
    ⟨hP.proper, hP.knots, hP.sep, hP.covers⟩
  refine ⟨_, hP', fun y hy => ?_⟩
  have hx : -(2*Λ)+4*Λ*y ∈ Ico (-(2*Λ)) (2*Λ) :=
    ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
  obtain ⟨e, he, hxe⟩ := hC.covers _ hx
  have hle := (hC.proper e he).2.1
  have hiff (u v : ℝ) : 1/2+1/(4*Λ)*u ≤ (v+2*Λ)/(4*Λ) ↔ u ≤ v := by
    rw [show 1/2+1/(4*Λ)*u = (u+2*Λ)/(4*Λ) by field_simp; ring,
      div_le_div_iff_of_pos_right (by positivity)]
    exact add_le_add_iff_right _
  have hiff' (u v : ℝ) : (v+2*Λ)/(4*Λ) < 1/2+1/(4*Λ)*u ↔ v < u := by
    rw [← not_le, hiff, not_le]
  have hyx : y = ((-(2*Λ)+4*Λ*y)+2*Λ)/(4*Λ) := by field_simp; ring
  have hmem : y ∈ Ico (1/2+1/(4*Λ)*e.1) (1/2+1/(4*Λ)*e.2) := by
    rw [hyx]; exact ⟨(hiff _ _).mpr hxe.1, (hiff' _ _).mpr hxe.2⟩
  rw [hP'.histogram_eq _ (Finset.mem_image_of_mem _ he) hmem]
  have hmass : sampleMass (fun i => (X i+2*Λ)/(4*Λ)) (1/2+1/(4*Λ)*e.1) (1/2+1/(4*Λ)*e.2) =
      sampleMass X e.1 e.2 := by
    rw [sampleMass_card, sampleMass_card]
    congr 2
    refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
    rw [mem_Ico, mem_Ico, hiff, hiff']
  have hheight : sampleHeight (fun i => (X i+2*Λ)/(4*Λ)) (1/2+1/(4*Λ)*e.1) (1/2+1/(4*Λ)*e.2) =
      4*Λ*sampleHeight X e.1 e.2 := by
    have := (sub_pos.mpr hle).ne'
    rw [sampleHeight, sampleHeight, hmass,
      show 1/2+1/(4*Λ)*e.2-(1/2+1/(4*Λ)*e.1) = (e.2-e.1)/(4*Λ) by field_simp; ring]
    field_simp
  rw [hheight]
  by_cases heB : e ∈ B
  · rw [hB.histogram_eq heB hxe]
  · have h0 : histogram X B (-(2*Λ)+4*Λ*y) = 0 := histogram_eq_zero fun d hd hxd =>
      disjoint_left.mp (hdis e he heB d hd) hxe hxd
    have h1 : sampleMass X e.1 e.2 = 0 := by
      refine le_antisymm (not_lt.mp fun h => ?_) (by rw [sampleMass_card]; positivity)
      obtain ⟨i, hi⟩ := sampleMass_pos.mp h
      obtain ⟨d, hd, hk⟩ := hB.covers i
      exact disjoint_left.mp (hdis e he heB d hd) hi hk
    rw [h0, sampleHeight, h1, zero_div]

/-- An exact affine image is a copy. -/
theorem affine_copy {φ : ℝ → ℝ} (hΛ : 0 < Λ)
    (hφ : ∀ y ∈ Icc (1/8:ℝ) (7/8), φ y = 4*Λ*f (-(2*Λ)+4*Λ*y)) (X : Fin n → ℝ) :
    Copy f φ X (fun i => (X i+2*Λ)/(4*Λ)) (-(2*Λ)) (4*Λ) (1/8) (7/8) := by
  refine ⟨by positivity, by norm_num, by norm_num, hφ, fun l r _ _ _ => ?_⟩
  rw [sampleMass_card, sampleMass_card]
  congr 2
  refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
  rw [mem_Ico, mem_Ico, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Block comparison on the line.** B is any fit. The errors do not depend on B. -/
theorem line_compare (h : LineH1 f) (hn : 0 < n) (hB : LineFit X B) {T k : ℕ} (hT : 5 ≤ T)
    (hk : 0 < k) {z D U ε η ω R : ℝ} (hD : 0 < D) (hU : U = k*D) (hε : 0 < ε) (hε1 : ε ≤ 1/3)
    (hη : η ≤ 1) (hkη : 1 ≤ ε*η*k)
    (cell : ∀ i < T*k, ∀ y ∈ Icc (pt z D i) (pt z D (i+1)),
      (n * massErr f X (pt z D i) y)^2 ≤ ω*(n*U))
    (base : ∀ i j, j ≤ T*k → (i = 0 ∨ i = k ∨ j = T*k-k ∨ j = T*k) → i+k ≤ j →
      n * massErr f X (pt z D i) (pt z D j)^2 / (((j:ℝ)-i)*D) ≤ R/4) :
    opt (cellCost f X z D) (T*k) ≤ (1+3*ε)*(n*sqErr f X B z (z+T*U)) +
      8*T/(ε*η^2)*ω + R + 2*η*n*U*(T*U)*en (deriv f) z (z+T*U) +
      9*n*U^2*(en (deriv f) z (z+3*U) + en (deriv f) (z+T*U-3*U) (z+T*U)) := by
  have hT' : (5:ℝ) ≤ T := by exact_mod_cast hT
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hU0 : 0 < U := by rw [hU]; positivity
  have h3U : 3*U ≤ T*U := by gcongr; linarith
  set Λ := reach B + |z| + |z+T*U| + 1 with hΛdef
  have hΛ : 0 < Λ := by have := reach_nonneg B; positivity
  have hzl : -Λ < z := by linarith [neg_abs_le z, reach_nonneg B, abs_nonneg (z+T*U)]
  have hzr : z+T*U < Λ := by linarith [le_abs_self (z+T*U), reach_nonneg B, abs_nonneg z]
  obtain ⟨P, hP, hhist⟩ := exists_unit_fit hB hΛ
    (by linarith [abs_nonneg z, abs_nonneg (z+T*U)])
  obtain ⟨φ, γ, hφD, hφ, hγ⟩ := exists_embed h (-(2*Λ)) (show 0 < 4*Λ by positivity)
  have hc := affine_copy hΛ hφ X
  set Y : Fin n → ℝ := fun i => (X i+2*Λ)/(4*Λ)
  have hfc := lineH1_cont h
  have hend : pt z D (T*k) = z+T*U := by rw [pt, hU]; push_cast; ring
  have hpr (i : ℕ) (hi : i ≤ T*k) : pt z D i ≤ z+T*U := hend ▸ pt_mono z hD.le hi
  have hpl (i : ℕ) : z ≤ pt z D i := by unfold pt; nlinarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  -- positions on [0,1]
  let p (x : ℝ) : ℝ := (x+2*Λ)/(4*Λ)
  have hback (x : ℝ) : -(2*Λ)+4*Λ*p x = x := by simp only [p]; field_simp; ring
  have hpmono {x y : ℝ} (hxy : x ≤ y) : p x ≤ p y := by simp only [p]; gcongr
  have hin (x : ℝ) (h1 : z ≤ x) (h2 : x ≤ z+T*U) : 1/8 < p x ∧ p x < 7/8 := by
    simp only [p]
    rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor <;> linarith
  have hpt (i : ℕ) : pt (p z) (D/(4*Λ)) i = p (pt z D i) := by
    simp only [pt, p]; field_simp; ring
  have hendp : p z + T*(U/(4*Λ)) = p (z+T*U) := by simp only [p]; field_simp; ring
  have hm {l r : ℝ} (h1 : z ≤ l) (h2 : l ≤ r) (h3 : r ≤ z+T*U) :
      massErr φ Y (p l) (p r) = massErr f X l r := by
    rw [copy_massErr hc hfc hφD.cont (hin l h1 (h2.trans h3)).1.le (hpmono h2)
      (hin r (h1.trans h2) h3).2.le, hback, hback]
  have hen {l r : ℝ} (h1 : z ≤ l) (h2 : l ≤ r) (h3 : r ≤ z+T*U) :
      en γ (p l) (p r) = (4*Λ)^3 * en (deriv f) l r := by
    rw [copy_en hγ (hin l h1 (h2.trans h3)).1 (hpmono h2) (hin r (h1.trans h2) h3).2, hback, hback]
  have hz1 : z ≤ z+T*U := by linarith
  have S : Setting φ γ Y P T k (p z) (D/(4*Λ)) (U/(4*Λ)) ε η (4*Λ*ω) (4*Λ*R) :=
    { dens := hφD, n_pos := hn
      obs := fun i => by
        obtain ⟨e, he, hk⟩ := hB.covers i
        have := (reach_bins he).1
        refine div_nonneg ?_ (by positivity)
        linarith [hk.1, abs_nonneg z, abs_nonneg (z+T*U)]
      part := hP, k_pos := hk, five := hT
      D_pos := by positivity
      unit := by rw [hU]; ring
      left := by linarith [(hin z le_rfl hz1).1]
      right := by rw [hendp]; linarith [(hin _ hz1 le_rfl).2]
      ε_pos := hε, ε_le := hε1, η_le := hη, fine := hkη
      cell := fun i hi y hy => by
        rw [hpt, hpt] at hy
        have hy1 : -(2*Λ)+4*Λ*y ∈ Icc (pt z D i) (pt z D (i+1)) := by
          rw [← hback (pt z D i), ← hback (pt z D (i+1))]
          constructor <;> gcongr
          exacts [hy.1, hy.2]
        have hy2 : y = p (-(2*Λ)+4*Λ*y) := by simp only [p]; field_simp; ring
        rw [hpt, hy2, hm (hpl i) hy1.1 (hy1.2.trans (hpr _ hi))]
        refine (cell i hi _ hy1).trans_eq ?_
        field_simp
      base := fun i j hj hij hle => by
        have h1 : i ≤ j := by omega
        rw [hpt, hpt, hm (hpl i) (pt_mono z hD.le h1) (hpr j hj)]
        have h2 := base i j hj hij hle
        have h3 : (0:ℝ) < (j:ℝ)-i := by
          rw [sub_pos]; exact_mod_cast (show i < j by omega)
        calc _ = 4*Λ*(n * massErr f X (pt z D i) (pt z D j)^2 / (((j:ℝ)-i)*D)) := by field_simp
          _ ≤ 4*Λ*(R/4) := by gcongr
          _ = _ := by ring }
  have hS := S.compare
  have e1 : opt (cellCost φ Y (p z) (D/(4*Λ))) (T*k) = 4*Λ*opt (cellCost f X z D) (T*k) := by
    rw [copy_opt hc (by positivity) (hin z le_rfl hz1).1.le (by
      rw [hpt, hend]; exact (hin _ hz1 le_rfl).2.le), hback,
      show 4*Λ*(D/(4*Λ)) = D by field_simp]
  have e2 : sqErr φ Y P (p z) (p (z+T*U)) = 4*Λ*sqErr f X B z (z+T*U) := by
    have h1 := copy_integral (W := 4*Λ) (-(2*Λ)) (fun x => (histogram X B x - f x)^2) (p z)
      (p (z+T*U))
    rw [hback, hback] at h1
    rw [sqErr, sqErr, ← h1, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (hpmono hz1)] at hy
    have h2 := (hin z le_rfl hz1).1.trans_le hy.1
    have h3 := hy.2.trans_lt (hin _ hz1 le_rfl).2
    rw [hhist y ⟨by linarith, by linarith⟩, hφ y ⟨h2.le, h3.le⟩]
    ring
  have e3 : p z + 3*(U/(4*Λ)) = p (z+3*U) := by simp only [p]; field_simp; ring
  have e4 : p (z+T*U) - 3*(U/(4*Λ)) = p (z+T*U-3*U) := by simp only [p]; field_simp; ring
  rw [hendp, e1, e2, e3, e4, hen le_rfl hz1 le_rfl, hen le_rfl (by linarith) (by linarith),
    hen (by linarith) (by linarith) le_rfl] at hS
  have hΛ4 : 0 < 4*Λ := by positivity
  refine le_of_mul_le_mul_left (hS.trans_eq ?_) hΛ4
  field_simp

end OracleCount.LineRisk
