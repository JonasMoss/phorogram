module
public import Information.Grid
import Mathlib.Tactic

/-! A weighted count of finite grid partitions with a prescribed bin budget. -/
open Real
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open Information GeneralPilot SharpRisk GridGeneral

def sparseGrid (G : ℕ) (K : ℝ) := (gridPartitions G).filter fun B => (B.card : ℝ) ≤ K

/-- Weight each code by the number of left endpoints, then sum over
all subsets of the grid. The bound does not require an integer budget. -/
private theorem sparse_weight (G : ℕ) (K : ℝ) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    ((sparseGrid G K).card:ℝ) * exp (K*log w) ≤ (1+w)^(G+1) := by
  let pts := (Finset.range (G+1)).image fun j : ℕ => (j:ℝ)/G
  let enc := fun B : Bins => B.image Prod.fst
  let S := sparseGrid G K
  have hg {B : Bins} (hb : B ∈ S) := mem_gridPartitions.mp (Finset.mem_filter.mp hb).1
  have hinj : Set.InjOn enc ↑S := by
    intro B hb C hc he
    exact Finset.Subset.antisymm (subset_of_left (hg hb) (hg hc) he)
      (subset_of_left (hg hc) (hg hb) he.symm)
  have hsub : S.image enc ⊆ pts.powerset := by
    intro s hs
    obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp hs
    apply Finset.mem_powerset.mpr
    intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,hx⟩ := ((hg hb).knots e he).1
    exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),hx.symm⟩
  calc
    _ = ∑ _ ∈ S, exp (K*log w) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ B ∈ S, w^(enc B).card := by
      apply Finset.sum_le_sum
      intro B hb
      have hc : ((enc B).card:ℝ) ≤ K :=
        (Nat.cast_le.mpr Finset.card_image_le).trans (Finset.mem_filter.mp hb).2
      apply (Real.le_log_iff_exp_le (by positivity)).mp
      rw [log_pow]
      exact mul_le_mul_of_nonpos_right hc (log_nonpos hw.le hw1)
    _ = ∑ s ∈ S.image enc, w^s.card := (Finset.sum_image (f := fun s : Finset ℝ => w^s.card) hinj).symm
    _ ≤ ∑ s ∈ pts.powerset, w^s.card :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (1+w)^pts.card := by
      simpa only [Finset.prod_const] using
        (Finset.prod_one_add (f := fun _ : ℝ => w) pts).symm
    _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right hw.le)
      (Finset.card_image_le.trans_eq (Finset.card_range _))

theorem sparse_log {m l : ℝ} (hm : 1 ≤ m) (hl : 1 ≤ l) (hlog : 1 ≤ Real.log l) :
    Real.log (sparseGrid ⌈m*l^40⌉₊ (l*m)).card ≤ m*(44*l*Real.log l) := by
  let G := ⌈m*l^40⌉₊
  let S := sparseGrid G (l*m)
  have hm' : 0 < m := by linarith
  have hl' : 0 < l := by linarith
  have hlog' : 0 < log l := by linarith
  by_cases hS : S.card = 0
  · change log (S.card:ℝ) ≤ _
    rw [hS,Nat.cast_zero,log_zero]
    positivity
  let w := (l^40)⁻¹
  have hw : 0 < w := by unfold w; positivity
  have hw1 : w ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hl)
  have h := log_le_log (by change 0 < (S.card:ℝ)*exp (l*m*log w); positivity)
    (sparse_weight G (l*m) hw hw1)
  have hwlog : log w = -(40*log l) := by unfold w; rw [log_inv,log_pow]; norm_num
  rw [log_mul (by exact_mod_cast hS) (exp_pos _).ne',log_exp,hwlog,log_pow,
    Nat.cast_add,Nat.cast_one] at h
  have h1 : log (1+w) ≤ w := by linarith [log_le_sub_one_of_pos (show 0 < 1+w by positivity)]
  have h2 : ((G:ℝ)+1)*log (1+w) ≤ 3*m := by
    calc
      _ ≤ ((G:ℝ)+1)*w := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (m*l^40+1+1)*w := mul_le_mul_of_nonneg_right
        (add_le_add_left (Nat.ceil_lt_add_one (by positivity : 0 ≤ m*l^40)).le 1) hw.le
      _ = m + 2*w := by unfold w; field_simp; ring
      _ ≤ _ := by linarith
  have h3 := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hl hlog) hm'.le
  change log ((sparseGrid G (l*m)).card:ℝ) ≤ _
  linarith only [h,h2,h3,hm']

end OracleCount.HaarRisk
