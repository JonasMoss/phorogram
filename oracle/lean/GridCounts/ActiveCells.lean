module

public import GridCounts.GridEnergy
public import GridCounts.ChargedBound

/-! From observations with small drift to grid points with small drift, and
from there to charged points of the bins. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

variable {n G m Q : ℕ} {X : Fin n → ℝ} {B : Bins} {allowed : ℝ → Prop} {g : ℕ → ℕ} {K : ℕ → ℝ}

def activeCells (X : Fin n → ℝ) (B : Bins) (G : ℕ) (a : ℝ) : Finset ℕ :=
  (Finset.range G).filter fun e => |drift X B ((e:ℝ)/G)| ≤ a

/-- The local bound of `cell_max` for one sample. -/
def CellBound (X : Fin n → ℝ) (G : ℕ) (K : ℕ → ℝ) : Prop :=
  ∀ e < G, ∀ x ∈ Ioc ((e:ℝ)/G) (((e:ℝ)+1)/G),
    ((n:ℝ)*leftCDF X x - n*cdf x - (gridCum X G e - n*cdf ((e:ℝ)/G)))^2 ≤ K e*(2*((n:ℝ)/G))

theorem cell_count_le (hX : CellBound X G K) (hK : ∀ e, 0 ≤ K e) (hn : 0 < n) {e : ℕ} (he : e < G) :
    (gridCum X G (e+1):ℝ) - gridCum X G e ≤ 3/2*((n:ℝ)/G) + √(2*K e)*√((n:ℝ)/G) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast (Nat.zero_le e).trans_lt he
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := hX e he (((e:ℝ)+1)/G) ⟨div_lt_div_of_pos_right (lt_add_one _) hG',le_rfl⟩
  have h2 : (n:ℝ)*leftCDF X (((e:ℝ)+1)/G) = gridCum X G (e+1) := by
    have := leftCDF_gridCum X G (e+1)
    push_cast at this
    rw [this]; field_simp
  rw [h2] at h1
  have h3 := abs_le_of_sq_le_sq' (a := (gridCum X G (e+1):ℝ) - n*cdf (((e:ℝ)+1)/G) - (gridCum X G e - n*cdf ((e:ℝ)/G)))
    (b := √(2*K e)*√((n:ℝ)/G)) (by
    rw [mul_pow,sq_sqrt (by have := hK e; positivity),sq_sqrt (by positivity)]
    exact h1.trans (le_of_eq (by ring))) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left (cell_width he).2 hn'.le
  have h5 : (n:ℝ)*(3/(2*(G:ℝ))) = 3/2*((n:ℝ)/G) := by ring
  linarith [h3.2]

private theorem heavy_count {s r k u : ℝ} (hs : 0 < s) (hr : 0 < r) (hrs : r ≤ 2*s) (hu : 0 ≤ u)
    (huk : u^2 = 2*k) (hk : r^2/128 < k) : 3/2*s^2 + u*s ≤ 2*s^2*(112*k/r^2) := by
  let z := k/r^2
  have hz : 1/128 ≤ z := by unfold z; rw [le_div_iff₀ (by positivity)]; linarith
  have hkz : k = z*r^2 := by unfold z; field_simp
  have h1 : r/8 ≤ u := le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hu (by rw [div_pow]; linarith)
  have h2 : u*r ≤ 16*z*r*r := by nlinarith
  have h3 : u ≤ 16*z*r := le_of_mul_le_mul_right h2 hr
  have hz0 : 0 ≤ z := by linarith
  have h4 : 16*z*r ≤ 32*z*s := by nlinarith
  have h5 : u*s ≤ 32*z*s*s := mul_le_mul_of_nonneg_right (h3.trans h4) hs.le
  have h6 : 3/2*s^2 ≤ 192*z*s^2 := by nlinarith [mul_le_mul_of_nonneg_right hz (sq_nonneg s)]
  have h7 : 2*s^2*(112*k/r^2) = 224*z*s^2 := by unfold z; ring
  rw [h7]; nlinarith

theorem active_cells (h : PartitionOn allowed B) (hG : 0 < G) (hn : 0 < n) (hQ : 0 < Q)
    (hX : CellBound X G K) (hK : ∀ e, 0 ≤ K e) (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hQs : (Q:ℝ) ≤ 4*((n:ℝ)/G)) :
    ((Finset.univ.filter fun i : Fin n => |drift X B (X i)| ≤ √((n:ℝ)/G)*√(Q:ℝ)/4).card:ℝ) ≤
      2*((n:ℝ)/G)*(112*(∑ e ∈ Finset.range G, K e)/Q + 64*(n*totalLoss X B)/Q +
        (activeCells X B G (√((n:ℝ)/G)*√(Q:ℝ))).card) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  set s := √((n:ℝ)/G) with hs
  have hs0 : 0 < s := by positivity
  have hss : (n:ℝ)/G = s^2 := (sq_sqrt (by positivity)).symm
  set r := √(Q:ℝ) with hr
  have hr0 : 0 < r := by positivity
  have hrr : (Q:ℝ) = r^2 := (sq_sqrt (by positivity)).symm
  have hrs : r ≤ 2*s := by
    rw [hss,hrr] at hQs
    exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (by nlinarith)
  let c (i : Fin n) : ℕ := ⌊X i*G⌋₊
  have hc (i) : c i < G ∧ (c i:ℝ)/G ≤ X i ∧ X i < ((c i:ℝ)+1)/G := by
    have h0 : 0 ≤ X i*G := mul_nonneg (hx i).1.le hG'.le
    refine ⟨(Nat.floor_lt h0).mpr (by nlinarith [(hx i).2]),(div_le_iff₀ hG').mpr (Nat.floor_le h0),
      (lt_div_iff₀ hG').mpr (Nat.lt_floor_add_one _)⟩
  let S := Finset.univ.filter fun i : Fin n => |drift X B (X i)| ≤ s*r/4
  let N (e : ℕ) := (S.filter fun i => c i = e).card
  have hN (e : ℕ) : (N e:ℝ) ≤ (gridCum X G (e+1):ℝ) - gridCum X G e := by
    have h1 : N e + gridCum X G e ≤ gridCum X G (e+1) := by
      unfold N gridCum
      rw [← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card (Finset.union_subset ?_ ?_)
        · intro i hi
          have h2 := (Finset.mem_filter.mp hi).2
          have h3 := (hc i).2.2
          rw [h2] at h3
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by push_cast; exact h3⟩
        · intro i hi
          have h2 := (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2.trans
            (div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self e) hG')⟩
      · refine Finset.disjoint_left.mpr fun i hi hi' => ?_
        have h2 := (Finset.mem_filter.mp hi).2
        have h3 := (hc i).2.1
        rw [h2] at h3
        exact absurd (Finset.mem_filter.mp hi').2 h3.not_gt
    have : ((N e:ℝ) + gridCum X G e) ≤ gridCum X G (e+1) := by exact_mod_cast h1
    linarith
  have hE0 (e : ℕ) : 0 ≤ cellError X B G e := cellError_nonneg hG e
  have hcell (e : ℕ) (he : e ∈ Finset.range G) : (N e:ℝ) ≤ 2*s^2*(112*K e/Q + 64*(n*cellError X B G e)/Q +
      (if |drift X B ((e:ℝ)/G)| ≤ s*r then 1 else 0)) := by
    have he' := Finset.mem_range.mp he
    have h1 := (hN e).trans (cell_count_le hX hK hn he')
    rw [hss,sqrt_sq hs0.le] at h1
    have hKe := hK e
    have hEe : 0 ≤ (n:ℝ)*cellError X B G e := mul_nonneg hn'.le (hE0 e)
    have t1 : 0 ≤ 112*K e/Q := by positivity
    have t2 : 0 ≤ 64*(n*cellError X B G e)/Q := by positivity
    have t3 : (0:ℝ) ≤ (if |drift X B ((e:ℝ)/G)| ≤ s*r then 1 else 0) := by split <;> norm_num
    have hk2 := sq_sqrt (show 0 ≤ 2*K e by positivity)
    have hk0 := sqrt_nonneg (2*K e)
    rcases le_or_gt (K e) (Q/128) with hk|hk
    · have h2 : √(2*K e) ≤ r/8 := by
        rw [sqrt_le_left (by positivity),div_pow,← hrr]; linarith
      have h3 : (N e:ℝ) ≤ 2*s^2 := by
        have : √(2*K e)*s ≤ r/8*s := by gcongr
        nlinarith
      rcases le_or_gt ((n:ℝ)*cellError X B G e) (Q/64) with hq|hq
      · rcases Nat.eq_zero_or_pos (N e) with h0|h0
        · rw [h0]; push_cast; positivity
        obtain ⟨i,hi⟩ := Finset.card_pos.mp h0
        obtain ⟨hiS,hie⟩ := Finset.mem_filter.mp hi
        have hid := (Finset.mem_filter.mp hiS).2
        obtain ⟨_,hi1,hi2⟩ := hc i
        rw [hie] at hi1 hi2
        have hsub := h.drift_sub X (by positivity) hi1 (hx i).2.le
        have hloc : |(n:ℝ)*leftCDF X (X i) - n*cdf (X i) - (n*leftCDF X ((e:ℝ)/G) - n*cdf ((e:ℝ)/G))| ≤ s*r/8 := by
          have h4 : (n:ℝ)*leftCDF X ((e:ℝ)/G) = gridCum X G e := by
            rw [leftCDF_gridCum X G e]; field_simp
          rw [h4]
          rcases hi1.eq_or_lt with h5|h5
          · rw [← h5,h4,sub_self,abs_zero]; positivity
          · have h6 := hX e he' (X i) ⟨h5,hi2.le⟩
            apply abs_le_of_sq_le_sq _ (by positivity)
            refine h6.trans ?_
            rw [hss,div_pow,mul_pow,← hrr]
            nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg s)]
        have hfit : |fitError X B ((e:ℝ)/G) (X i)| ≤ s*r/8 := by
          have h4 := h.fitError_sq (X := X) hG (q := 1) (by omega : e+1 ≤ G) le_rfl hi1 (by push_cast; exact hi2.le)
          apply abs_le_of_sq_le_sq _ (by positivity)
          refine h4.trans ?_
          rw [hss,div_pow,mul_pow,← hrr]
          simp only [Nat.cast_one,mul_one,Finset.sum_range_one,Nat.add_zero]
          nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg s)]
        have hact : |drift X B ((e:ℝ)/G)| ≤ s*r := by
          have a1 := abs_le.mp hid
          have a2 := abs_le.mp hloc
          have a3 := abs_le.mp hfit
          have : 0 < s*r := by positivity
          exact abs_le.mpr ⟨by linarith [a1.1,a1.2,a2.1,a2.2,a3.1,a3.2],by linarith [a1.1,a1.2,a2.1,a2.2,a3.1,a3.2]⟩
        rw [ite_eq_left hact]
        nlinarith [mul_nonneg (sq_nonneg s) t1,mul_nonneg (sq_nonneg s) t2]
      · have h4 : 1 ≤ 64*(n*cellError X B G e)/Q := by rw [le_div_iff₀ hQ']; linarith
        have h5 : 1 ≤ 112*K e/Q + 64*(n*cellError X B G e)/Q +
          (if |drift X B ((e:ℝ)/G)| ≤ s*r then 1 else 0) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg s)]
    · have h4 := heavy_count hs0 hr0 hrs hk0 hk2 (by rw [← hrr]; exact hk)
      rw [← hrr] at h4
      have h5 : 0 ≤ 2*s^2*(64*(n*cellError X B G e)/Q + (if |drift X B ((e:ℝ)/G)| ≤ s*r then 1 else 0)) :=
        mul_nonneg (by positivity) (add_nonneg t2 t3)
      calc (N e:ℝ) ≤ 2*s^2*(112*K e/Q) := h1.trans h4
        _ ≤ 2*s^2*(112*K e/Q) + _ := le_add_of_nonneg_right h5
        _ = _ := by ring
  have hSN : S.card = ∑ e ∈ Finset.range G, N e :=
    Finset.card_eq_sum_card_fiberwise fun i _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (hc i).1)
  change (S.card:ℝ) ≤ _
  rw [hSN]
  push_cast
  refine (Finset.sum_le_sum hcell).trans (le_of_eq ?_)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div,
    ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,h.cellError_total hG,hss]
  congr 2
  unfold activeCells
  rw [Finset.card_filter]
  push_cast
  rfl

end OracleCount
