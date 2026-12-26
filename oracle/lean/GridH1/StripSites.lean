module

public import GridH1.Clip
public import GridH1.FitError

/-! A deterministic transfer from observations to sites with a single
additive loss term, for any partition and any bounded continuous target. -/
open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral

variable {n G : ℕ} {X : Fin n → ℝ} {B : Bins} {f : ℝ → ℝ} {allowed : ℝ → Prop}

def stripSites (X : Fin n → ℝ) (B : Bins) (G L U : ℕ) (b : ℝ) : Finset ℕ :=
  (Finset.Ico L U).filter fun j : ℕ => |drift X B ((j:ℝ)/G)| ≤ b

theorem strip_transfer_local {L U : ℕ} (hLU : L ≤ U) (hU : U ≤ G) (p : PartitionOn allowed B) (hf : Continuous f)
    (hn : 0 < n) (hG : 0 < G) (hi : Function.Injective X) (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    {M b : ℝ} (hM : 0 ≤ M) (bound : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hb : 1 ≤ b) (hk : (M+1)*(n/G:ℝ) ≤ b)
    (S : Finset (Fin n)) (loc : ∀ i ∈ S, ⌊X i*G⌋₊ ∈ Finset.Ico L U)
    (hs : ∀ i ∈ S, |drift X B (X i)| ≤ b) :
    (S.card:ℝ) ≤ 6*b + (stripSites X B G L U (4*b)).card*((M+1)*(n/G:ℝ)) + n*(∑ j ∈ Finset.Ico L U, cellErr f X B G j) := by
  let F := fun x : ℝ => (n:ℝ)*∫ z in (0:ℝ)..x, histogram X B z
  have eq (x) : n*leftCDF X x - F x = drift X B x := by unfold F drift; ring
  have hg : (0:ℝ) < G := by positivity
  have mass (j : ℕ) (hj : j < G) (u v : ℝ) (hu : (j:ℝ)/G ≤ u) (huv : u ≤ v)
      (hv : v ≤ ((j+1:ℕ):ℝ)/G) :
      F v - F u ≤ (M+1)*(n/G:ℝ) + n*cellErr f X B G j := by
    have h0 := (show (0:ℝ) ≤ (j:ℝ)/G by positivity).trans hu
    have h1 := hv.trans ((div_le_one hg).mpr (by exact_mod_cast hj : ((j+1:ℕ):ℝ) ≤ G))
    have he := fitErr_sq (X := X) p hf hG (q := 1) (by omega : j+1 ≤ G) hu huv hv
    simp only [Nat.cast_one,mul_one,Finset.sum_range_one,Nat.add_zero] at he
    have ha : fitErr f X B u v ≤ (n/G:ℝ) + n*cellErr f X B G j := by
      have hnn := mul_nonneg (Nat.cast_nonneg n) (cellErr_nonneg f X B G j)
      by_contra! h
      have h0' : (0:ℝ) ≤ n/G := by positivity
      nlinarith [sq_nonneg ((n/G:ℝ)-n*cellErr f X B G j)]
    have hh := hist_part p X h0 huv h1
    have hF : F v - F u = fitErr f X B u v + n*∫ z in u..v, f z := by
      unfold F fitErr
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hist_part p X le_rfl h0 (huv.trans h1)) hh,intervalIntegral.integral_sub hh
          (hf.intervalIntegrable u v)]
      ring
    have hm := intervalIntegral.integral_mono_on (μ := volume) huv (f := f) (g := fun _ => M)
      (hf.intervalIntegrable u v) intervalIntegrable_const
      fun z hz => bound z ⟨h0.trans hz.1,hz.2.trans h1⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    have hw : v-u ≤ 1/(G:ℝ) := by
      push_cast at hv
      rw [add_div] at hv
      linarith
    rw [hF]
    have hm' := mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_right hw hM))
      (Nat.cast_nonneg n)
    rw [show (n:ℝ)*(1/G*M) = M*(n/G:ℝ) by ring] at hm'
    linarith
  have h := clip_grid hLU hU hn hG hi hx hb (by positivity) hk F
    (fun j => n*cellErr f X B G j) (fun j => mul_nonneg (Nat.cast_nonneg n)
      (cellErr_nonneg f X B G j)) mass S loc (by intros i his; rw [eq]; exact hs i his)
  simpa only [eq,← Finset.mul_sum,stripSites] using h

theorem strip_transfer {L U : ℕ} (hLU : L ≤ U) (hU : U ≤ G) (p : PartitionOn allowed B) (hf : Continuous f)
    (hn : 0 < n) (hG : 0 < G) (hi : Function.Injective X) (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    {M b : ℝ} (hM : 0 ≤ M) (bound : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hb : 1 ≤ b) (hk : (M+1)*(n/G:ℝ) ≤ b)
    (S : Finset (Fin n)) (loc : ∀ i ∈ S, ⌊X i*G⌋₊ ∈ Finset.Ico L U)
    (hs : ∀ i ∈ S, |drift X B (X i)| ≤ b) :
    (S.card:ℝ) ≤ 6*b + (stripSites X B G L U (4*b)).card*((M+1)*(n/G:ℝ)) + n*lossOf f X B := by
  have h := strip_transfer_local hLU hU p hf hn hG hi hx hM bound hb hk S loc hs
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)))
  rw [← cellErr_total p hf hG]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => Finset.mem_range.mpr ((Finset.mem_Ico.mp hj).2.trans_le hU))
    (fun j _ _ => cellErr_nonneg f X B G j)

end OracleCount.GridH1
