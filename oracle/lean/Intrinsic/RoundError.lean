module

public import Intrinsic.RoundPool
import Mathlib.Tactic

/-! Priced versions of the block and mean estimates in SharpRisk.GridRisk.
Charge the multiplicative error only on the original block costs. -/

open MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.Rounding
open GeneralPilot SharpRisk Budget
variable {N m G n : ℕ} {f g : ℝ → ℝ} {t ε : ℝ}

theorem priced_block (ht : 0 ≤ t) (hD : Dens f g) (X : Fin n → ℝ) (hN : 0 < N) (hm : 0 < m) (hG : 0 < G)
    (hε : 0 < ε) (hε1 : ε ≤ 1/3) (hGm : (N:ℝ)*m ≤ ε*G) {J : ℕ} :
    rounded t f X G N m J ≤ (1+3*ε) * blockP t f X N m J +
      m * (2*n/((G:ℝ)*N) * (∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x ^ 2) +
        8*n*N*m/ε * roundErr f X G N m J) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hS : 0 ≤ roundErr f X G N m J := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hle : ((J:ℝ)-1)/N ≤ ((J:ℝ)+1)/N := by gcongr; linarith
  have hI : 0 ≤ ∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hle fun _ => sq_nonneg _
  have hD0 : 0 < 1/((N:ℝ)*m) := by positivity
  have hh : 1/(G:ℝ) ≤ ε*(1/((N:ℝ)*m)) := by
    rw [mul_one_div, div_le_div_iff₀ hG' (by positivity)]; linarith
  have hhN : 1/(G:ℝ) ≤ 1/N := by
    refine one_div_le_one_div_of_le hN' ?_
    nlinarith
  unfold rounded blockP
  refine opt_affine (by positivity) fun i j hij hj => ?_
  have hmem (i : ℕ) (hi : i ≤ m) : massErr f X (down G (node N m J i)) (node N m J i) ^ 2 ≤
      roundErr f X G N m J :=
    Finset.single_le_sum (f := fun i => massErr f X (down G (node N m J i)) (node N m J i) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_range_succ_iff.mpr hi)
  have h1 : (1:ℝ) ≤ (j:ℝ)-i := by
    have : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
    linarith
  have hlen : 1/((N:ℝ)*m) ≤ node N m J j - node N m J i := by
    rw [node_sub]; exact div_le_div_of_nonneg_right h1 (by positivity)
  have hs := round_bin (X := X) hD hε hε1 (down_le hG (node_nonneg N m J i))
    (down_le hG (node_nonneg N m J j)) (down_gt hG _) (down_gt hG _) hD0 hlen hh
  set l := node N m J i
  set r := node N m J j
  have hr : r ≤ ((J:ℝ)+1)/N := node_le_last hm hj N J
  have hl : (J:ℝ)/N ≤ l := node_ge_first N m J i
  have hl' : ((J:ℝ)-1)/N ≤ down G l := by
    have := down_gt hG l
    rw [sub_div]; linarith
  have hrl : r - down G l ≤ 2/N := by
    have e : ((J:ℝ)+1)/N - ((J:ℝ)-1)/N = 2/N := by ring
    linarith
  have hlr : down G l ≤ r := (down_le hG (node_nonneg N m J i)).trans (by linarith)
  have hint : (∫ x in down G l..r, g x ^ 2) ≤ ∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x ^ 2 :=
    intervalIntegral.integral_mono_interval hl' hlr hr
      (Eventually.of_forall fun _ => sq_nonneg _) (hD.sq _ _)
  have hint0 : 0 ≤ ∫ x in down G l..r, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hlr fun _ => sq_nonneg _
  have h2 : 1/(G:ℝ)*(r - down G l)*(∫ x in down G l..r, g x ^ 2) ≤
      1/(G:ℝ)*(2/N)*(∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x ^ 2) := by gcongr
  have h3 : 4/(ε*(1/((N:ℝ)*m))) * (massErr f X (down G l) l ^ 2 + massErr f X (down G r) r ^ 2) ≤
      4/(ε*(1/((N:ℝ)*m))) * (2 * roundErr f X G N m J) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [hmem i (hij.le.trans hj), hmem j hj]
  have h4 := mul_le_mul_of_nonneg_left (hs.trans (add_le_add (add_le_add le_rfl h2) h3)) hn'
  rw [roundCost, blockCost]
  refine (add_le_add h4 (le_refl t)).trans ?_
  have hprice : t ≤ (1+3*ε)*t := by nlinarith
  refine (add_le_add le_rfl hprice).trans_eq ?_
  field_simp
  ring

def overhead (t ε : ℝ) (f g : ℝ → ℝ) (G N m : ℕ) (X : Fin n → ℝ) :=
  ∑ J ∈ Finset.range N, (3*ε * blockP t f X N m J +
    m * (2*n/((G:ℝ)*N) * (∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x ^ 2) +
      8*n*N*m/ε * roundErr f X G N m J))

theorem overhead_nonneg (ht : 0 ≤ t) (he : 0 < ε) (f g : ℝ → ℝ)
    (G N m : ℕ) (X : Fin n → ℝ) : 0 ≤ overhead t ε f g G N m X := by
  refine Finset.sum_nonneg fun J _ => ?_
  have hle : ((J:ℝ)-1)/N ≤ ((J:ℝ)+1)/N := by gcongr; linarith
  have hi : 0 ≤ ∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hle fun _ => sq_nonneg _
  have hs : 0 ≤ roundErr f X G N m J := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb := blockP_nonneg ht f X N m J
  positivity

theorem overhead_mean (ht : 0 ≤ t) (hD : Dens f g) (hn : 0 < n) (hN : 0 < N) (hm : 0 < m) (hG : 0 < G)
    (hε : 0 < ε) :
    Integrable (overhead t ε f g G N m) (iidLaw (densLaw f) n) ∧
    (∫ X, overhead t ε f g G N m X ∂iidLaw (densLaw f) n) ≤
      3*ε * (∑ J ∈ Finset.range N, ∫ X, blockP t f X N m J ∂iidLaw (densLaw f) n) +
      m * (4*n/((G:ℝ)*N) * (∫ x in (-1:ℝ)..1, g x ^ 2) +
        8*(N:ℝ)^2*m*(m+1)/(ε*G) * (2 + ∫ x in (0:ℝ)..1, g x ^ 2)) := by
  have := hD.prob
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  let W (J : ℕ) : ℝ := ∫ x in ((J:ℝ)-1)/N..((J:ℝ)+1)/N, g x ^ 2
  have hb (J : ℕ) (hJ : J ∈ Finset.range N) :
      Integrable (fun X => blockP t f X N m J) (iidLaw (densLaw f) n) :=
    integrable_blockP ht hD hn hm (Finset.mem_range.mp hJ)
  have he (J : ℕ) (hJ : J ∈ Finset.range N) := roundErr_mean (G := G) (m := m) hD hn hm hG
    (Finset.mem_range.mp hJ)
  have hterm (J : ℕ) (hJ : J ∈ Finset.range N) : Integrable (fun X =>
      (3*ε) * blockP t f X N m J + m * (2*n/((G:ℝ)*N) * W J +
        8*n*N*m/ε * roundErr f X G N m J)) (iidLaw (densLaw f) n) :=
    ((hb J hJ).const_mul _).add (((integrable_const _).add ((he J hJ).1.const_mul _)).const_mul _)
  refine ⟨integrable_finsetSum _ hterm,?_⟩
  unfold overhead
  rw [integral_finsetSum _ hterm]
  have hval (J : ℕ) (hJ : J ∈ Finset.range N) : (∫ X, ((3*ε) * blockP t f X N m J +
      m * (2*n/((G:ℝ)*N) * W J + 8*n*N*m/ε * roundErr f X G N m J)) ∂iidLaw (densLaw f) n) ≤
      (3*ε) * (∫ X, blockP t f X N m J ∂iidLaw (densLaw f) n) + m * (2*n/((G:ℝ)*N) * W J +
        8*n*N*m/ε * (((m:ℝ)+1) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/((G:ℝ)*n)))) := by
    have hi2 : Integrable (fun X => 2*n/((G:ℝ)*N) * W J + 8*n*N*m/ε * roundErr f X G N m J)
        (iidLaw (densLaw f) n) := (integrable_const _).add ((he J hJ).1.const_mul _)
    rw [integral_add ((hb J hJ).const_mul _) (hi2.const_mul _), integral_const_mul,
      integral_const_mul, integral_add (integrable_const _) ((he J hJ).1.const_mul _),
      integral_const, integral_const_mul, probReal_univ, one_smul]
    have := (he J hJ).2
    gcongr
  refine (Finset.sum_le_sum hval).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hw := window_sum hD hN
  have h1 : 2*n/((G:ℝ)*N) * ∑ J ∈ Finset.range N, W J ≤
      4*n/((G:ℝ)*N) * ∫ x in (-1:ℝ)..1, g x ^ 2 := by
    calc _ ≤ 2*n/((G:ℝ)*N) * (2 * ∫ x in (-1:ℝ)..1, g x ^ 2) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring
  have h2 : (N:ℝ) * (8*n*N*m/ε * (((m:ℝ)+1) * ((2 + ∫ x in (0:ℝ)..1, g x ^ 2)/((G:ℝ)*n)))) =
      8*(N:ℝ)^2*m*(m+1)/(ε*G) * (2 + ∫ x in (0:ℝ)..1, g x ^ 2) := by
    field_simp
  rw [h2]
  gcongr

end OracleCount.Intrinsic.Rounding
