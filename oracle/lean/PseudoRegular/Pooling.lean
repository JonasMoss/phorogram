module

public import PseudoRegular.Deterministic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! Pooling consecutive equal bins for the sampling lower bound. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot SharpRisk

variable {n m q : ℕ} {f : ℝ → ℝ} {d T : ℝ} {B : Bins}

def noise (f : ℝ → ℝ) (X : Fin n → ℝ) (e : ℝ × ℝ) :=
  massErr (ext f) X e.1 e.2 ^ 2 / width e

theorem loss_parts (h : H1Density f) (hb : FreePartition B) (X : Fin n → ℝ) :
    histLoss f X B = ∑ e ∈ B, popBias f e + ∑ e ∈ B, noise f X e := by
  rw [← histLoss_ext f,hb.histLoss_cont _ h.dens.cont,lossOf,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e he => binLossOf_bias h.dens.cont _ (hb.proper e he).2.1

theorem tile_width (a d : ℝ) (i : ℕ) : width (tile a d i) = d := by
  simp only [width,tile]; push_cast; ring

theorem tile_error_sum (f : ℝ → ℝ) (X : Fin n → ℝ) (a : ℝ) (hd : 0 < d) (j q : ℕ) :
    (∑ i ∈ Finset.range q, massErr (ext f) X (a+(j+i:ℕ)*d) (a+(j+i+1:ℕ)*d)) =
      massErr (ext f) X (a+j*d) (a+(j+q:ℕ)*d) := by
  induction q with
  | zero => simp [massErr,sampleMass,show ∀ b : ℝ, (a+j*d ≤ b ∧ b < a+j*d) ↔ False from fun _ => iff_false_intro fun h => h.2.not_ge h.1]
  | succ q ih =>
    rw [Finset.sum_range_succ,ih,← Nat.add_assoc]
    have hl : a+j*d ≤ a+(j+q:ℕ)*d := by gcongr; omega
    have hr : a+(j+q:ℕ)*d ≤ a+(j+q+1:ℕ)*d := add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (j+q)) hd.le) _
    unfold massErr
    rw [← sampleMass_split X hl hr]
    ring

theorem noise_batch (f : ℝ → ℝ) (X : Fin n → ℝ) (a : ℝ) (hd : 0 < d)
    (hq : 0 < q) (j : ℕ) :
    noise f X (tile a (q*d) j) ≤
      ∑ i ∈ Finset.range q, noise f X (tile a d (j*q+i)) := by
  let g := fun i : ℕ => massErr (ext f) X (a+(j*q+i:ℕ)*d) (a+(j*q+i+1:ℕ)*d)
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.range q) (f := g)
  rw [Finset.card_range] at h
  have he : (∑ i ∈ Finset.range q, g i) =
      massErr (ext f) X (tile a (q*d) j).1 (tile a (q*d) j).2 := by
    unfold g
    rw [tile_error_sum f X a hd]
    simp only [tile]
    push_cast
    ring_nf
  rw [he] at h
  simp only [noise,tile_width,← Finset.sum_div]
  rw [div_le_div_iff₀ (by positivity) hd]
  exact (mul_le_mul_of_nonneg_right h hd.le).trans_eq (by unfold g tile; ring)

theorem noise_pool (f : ℝ → ℝ) (X : Fin n → ℝ) (a : ℝ) (hd : 0 < d)
    (hq : 0 < q) (m : ℕ) :
    ∑ j ∈ Finset.range (m/q), noise f X (tile a (q*d) j) ≤
      ∑ i ∈ Finset.range m, noise f X (tile a d i) := by
  have h (k : ℕ) : ∑ j ∈ Finset.range k, noise f X (tile a (q*d) j) ≤
      ∑ i ∈ Finset.range (k*q), noise f X (tile a d i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,Nat.succ_mul,Finset.sum_range_add]
      exact add_le_add ih (noise_batch f X a hd hq k)
  refine (h _).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.div_mul_le_self m q)) fun i _ _ => ?_)
  rw [noise,tile_width]
  positivity

theorem pooled_mass {C : ℝ} (h : H1Density f) (hc : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ C)
    {e : ℝ × ℝ} (hb : FreePartition B) (he : e ∈ B) (hd : 0 < d)
    (hend : (m:ℝ)*d = width e) (hq : 0 < q) (ht : 0 < T) :
    cellInt f e / (T*(q*d)) ≤
      (∑ j ∈ Finset.range (m/q), cellInt f (tile e.1 (q*d) j) / (T*(q*d))) + C/T := by
  let z := fun j : ℕ => e.1 + j*(q*d)
  let k := m/q
  have hp : 0 < (q:ℝ)*d := by positivity
  have hz : Monotone z := fun i j hij => by unfold z; gcongr
  have hz0 : z 0 = e.1 := by simp [z]
  have hzl : e.1 ≤ z k := hz0.ge.trans (hz (Nat.zero_le k))
  have hzr : z k ≤ e.2 := by
    have hh : (k:ℝ)*q ≤ m := by exact_mod_cast Nat.div_mul_le_self m q
    unfold z width at *
    linarith [mul_le_mul_of_nonneg_right hh hd.le]
  have rem : e.2 - z k ≤ (q:ℝ)*d := by
    have hh : (m:ℝ) ≤ (q:ℝ)*(k+1) := by exact_mod_cast (Nat.lt_mul_div_succ m hq).le
    unfold z width at *
    linarith [mul_le_mul_of_nonneg_right hh hd.le]
  obtain ⟨hl,hw,hr⟩ := hb.proper _ he
  have hi (x y : ℝ) (hx : e.1 ≤ x) (hxy : x ≤ y) (hy : y ≤ e.2) :
      IntervalIntegrable f volume x y := (int_density h).mono_set (by
        rw [uIcc_of_le hxy,uIcc_of_le zero_le_one]
        exact Icc_subset_Icc (hl.trans hx) (hy.trans hr))
  have hs : ∑ j ∈ Finset.range k, cellInt f (tile e.1 (q*d) j) = ∫ x in e.1..z k, f x := by
    have heq := intervalIntegral.sum_integral_adjacent_intervals (a := z) (n := k)
      (fun j hj => hi _ _ (hz0.ge.trans (hz (Nat.zero_le j))) (hz (Nat.le_succ j))
        ((hz hj).trans hzr))
    rw [hz0] at heq
    exact heq
  have hC := (h.nonneg e.1 ⟨hl,hw.le.trans hr⟩).trans (hc _ ⟨hl,hw.le.trans hr⟩)
  have hrem := intervalIntegral.integral_mono_on hzr (hi _ _ hzl hzr le_rfl)
    (intervalIntegrable_const (c := C)) (fun x hx => hc _ (Icc_subset_Icc (hl.trans hzl) hr hx))
  rw [intervalIntegral.integral_const,smul_eq_mul] at hrem
  rw [← Finset.sum_div,hs,cellInt,← intervalIntegral.integral_add_adjacent_intervals
    (hi _ _ le_rfl hzl hzr) (hi _ _ hzl hzr le_rfl),add_div]
  refine add_le_add le_rfl ?_
  rw [div_le_div_iff₀ (mul_pos ht hp) ht]
  nlinarith [mul_le_mul_of_nonneg_right (hrem.trans (mul_le_mul_of_nonneg_right rem hC)) ht.le]

end OracleCount.PseudoRegular
