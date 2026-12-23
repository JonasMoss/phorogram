module

public import GridH1.CellSup
public import GridH1.FitError

/-! # From observations with small drift to grid points with small drift

`activeAt p X B G a` are the grid cells e with p e at whose left end the drift is at most a. An
observation with drift at most a/4 lies in such a cell, or its cell has a large fluctuation or much
loss. The condition p marks the cells near a point where f' is close to its value at the centre. The
density has to be bounded below only on an interval [A,B] that contains the marked cells. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {lam hi A₀ B₀ : ℝ} {n G Q : ℕ} {X : Fin n → ℝ} {B : Bins}
  {allowed : ℝ → Prop} {K : ℕ → ℝ} {p : ℕ → Prop}

def activeAt (p : ℕ → Prop) (X : Fin n → ℝ) (B : Bins) (G : ℕ) (a : ℝ) : Finset ℕ :=
  (Finset.range G).filter fun e => p e ∧ |drift X B ((e:ℝ)/G)| ≤ a

theorem cell_count_spot (h : Dens f g) (s : Spot f lam hi A₀ B₀) (hX : CellSupOn f X G hi A₀ B₀ K)
    (hK : ∀ e, 0 ≤ K e) (hn : 0 < n) (hG : 0 < G) {e : ℕ} (he : InSpot A₀ B₀ G e) :
    (gridCum X G (e+1):ℝ) - gridCum X G e ≤ hi*((n:ℝ)/G) + √(hi*K e)*√((n:ℝ)/G) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hhi := s.hi_pos
  have h1 := hX e he (((e+1:ℕ):ℝ)/G) ⟨div_lt_div_of_pos_right (by push_cast; linarith) hG', le_rfl⟩
  have h2 : (n:ℝ)*leftCDF X (((e+1:ℕ):ℝ)/G) = gridCum X G (e+1) := by
    rw [leftCDF_gridCum X G (e+1)]; field_simp
  rw [h2] at h1
  have h3 := abs_le_of_sq_le_sq'
    (a := (gridCum X G (e+1):ℝ) - n*prim f (((e+1:ℕ):ℝ)/G) - (gridCum X G e - n*gridTime f G e))
    (b := √(hi*K e)*√((n:ℝ)/G)) (by
    rw [mul_pow, sq_sqrt (by have := hK e; positivity), sq_sqrt (by positivity)]
    exact h1.trans (le_of_eq (by ring))) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left (cell_mass_spot h s hG he).2 hn'.le
  have h5 : (n:ℝ)*(hi/G) = hi*((n:ℝ)/G) := by ring
  have h6 : gridTime f G (e+1) = prim f (((e+1:ℕ):ℝ)/G) := rfl
  rw [h6] at h4
  linarith [h3.2]

theorem cell_count (h : PosDens f g lam) (s : Spot f lam hi 0 1) (hX : CellSup f X G hi K)
    (hK : ∀ e, 0 ≤ K e) (hn : 0 < n) {e : ℕ} (he : e < G) :
    (gridCum X G (e+1):ℝ) - gridCum X G e ≤ hi*((n:ℝ)/G) + √(hi*K e)*√((n:ℝ)/G) :=
  have hG := (Nat.zero_le e).trans_lt he
  cell_count_spot h.toDens s (hX.on hG le_rfl) hK hn hG (inSpot_unit he)

/-- In a cell with large fluctuation the count is bounded by the fluctuation. -/
private theorem heavy {s r k H : ℝ} (hs : 0 < s) (hr : 0 < r) (hrs : r^2 ≤ H*s^2) (hH : 1 ≤ H)
    (hk : r^2/(64*H) < k) : H*s^2 + √(H*k)*s ≤ 2*H*s^2*(64*H*k/r^2) := by
  have hk0 : 0 < k := lt_trans (by positivity) hk
  have hz : 1 ≤ 64*H*k/r^2 := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hk; linarith
  set z := 64*H*k/r^2 with hzd
  have e : H*k = z*r^2/64 := by rw [hzd]; field_simp
  have h1 : √(H*k) ≤ H*z*s := by
    rw [sqrt_le_left (by positivity), e]
    have hz2 : z ≤ z^2 := by nlinarith
    have hH2 : H ≤ H^2 := by nlinarith
    calc z*r^2/64 ≤ z*r^2 := by have : 0 ≤ z*r^2 := by positivity
                                linarith
      _ ≤ z^2*(H*s^2) := by gcongr
      _ ≤ z^2*(H^2*s^2) := by gcongr
      _ = _ := by ring
  have h2 : √(H*k)*s ≤ H*z*s*s := by gcongr
  nlinarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ H*s^2 by positivity)]

/-- The observations of one cell. -/
private theorem one_cell (h : Dens f g) (sp : Spot f lam hi A₀ B₀) (hi1 : 1 ≤ hi)
    (hB : PartitionOn allowed B) (hn : 0 < n) (hG : 0 < G) (hQ : 0 < Q)
    (hQs : (Q:ℝ) ≤ hi*(n/G))
    (hX : CellSupOn f X G hi A₀ B₀ K) (hK : ∀ e, 0 ≤ K e) {e : ℕ} (hp : p e → InSpot A₀ B₀ G e)
    {N : ℕ}
    (hN : (N:ℝ) ≤ (gridCum X G (e+1):ℝ) - gridCum X G e)
    (hw : 0 < N → p e ∧ ∃ x, (e:ℝ)/G ≤ x ∧ x < ((e+1:ℕ):ℝ)/G ∧ x < 1 ∧
      |drift X B x| ≤ √((n:ℝ)/G)*√(Q:ℝ)/4) :
    (N:ℝ) ≤ 2*hi*((n:ℝ)/G)*(64*hi*K e/Q + 64*(n*cellErr f X B G e)/Q +
      (if p e ∧ |drift X B ((e:ℝ)/G)| ≤ √((n:ℝ)/G)*√(Q:ℝ) then 1 else 0)) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  set s := √((n:ℝ)/G) with hs
  have hs0 : 0 < s := by positivity
  have hss : (n:ℝ)/G = s^2 := (sq_sqrt (by positivity)).symm
  set r := √(Q:ℝ) with hr
  have hr0 : 0 < r := by positivity
  have hrr : (Q:ℝ) = r^2 := (sq_sqrt (by positivity)).symm
  have hrs : r^2 ≤ hi*s^2 := by rw [← hrr, ← hss]; exact hQs
  have hKe := hK e
  have hEe : 0 ≤ (n:ℝ)*cellErr f X B G e := mul_nonneg hn'.le (cellErr_nonneg f X B G e)
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · have : (0:ℝ) ≤ if p e ∧ |drift X B ((e:ℝ)/G)| ≤ s*r then 1 else 0 := by split <;> norm_num
    rw [h0]; push_cast; positivity
  have he := hp (hw h0).1
  have heG := he.lt hG sp.right
  have h1 := hN.trans (cell_count_spot h sp hX hK hn hG he)
  rw [hss, sqrt_sq hs0.le] at h1
  have t1 : 0 ≤ 64*hi*K e/Q := by positivity
  have t2 : 0 ≤ 64*(n*cellErr f X B G e)/Q := by positivity
  set I : ℝ := if p e ∧ |drift X B ((e:ℝ)/G)| ≤ s*r then 1 else 0 with hI
  have t3 : 0 ≤ I := by rw [hI]; split <;> norm_num
  have hhs : 0 < hi*s^2 := by positivity
  rw [hss]
  rcases le_or_gt (K e) (Q/(64*hi)) with hk | hk
  · have hk1 : hi*K e ≤ Q/64 := by
      rw [le_div_iff₀ (by positivity)] at hk; linarith
    have h2 : √(hi*K e) ≤ r/8 := by
      rw [sqrt_le_left (by positivity), div_pow, ← hrr]; linarith
    have h3 : (N:ℝ) ≤ 2*(hi*s^2) := by
      have h4 : √(hi*K e)*s ≤ r/8*s := by gcongr
      have h5 : r ≤ hi*s := by
        refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) (hrs.trans ?_)
        rw [mul_pow]; gcongr; nlinarith
      have h6 : r*s ≤ hi*s*s := by gcongr
      have h7 : 0 ≤ r*s := by positivity
      nlinarith
    have goal1 (hh : 1 ≤ 64*hi*K e/Q + 64*(n*cellErr f X B G e)/Q + I) :
        (N:ℝ) ≤ 2*hi*s^2*(64*hi*K e/Q + 64*(n*cellErr f X B G e)/Q + I) := by
      nlinarith [mul_le_mul_of_nonneg_left hh hhs.le]
    rcases le_or_gt ((n:ℝ)*cellErr f X B G e) (Q/64) with hq | hq
    · obtain ⟨hpe, x, hx1, hx2, hx3, hxd⟩ := hw h0
      have hsub := drift_part hB h.cont X (by positivity) hx1 hx3.le
      have hloc : |(n:ℝ)*leftCDF X x - n*prim f x -
          (n*leftCDF X ((e:ℝ)/G) - n*prim f ((e:ℝ)/G))| ≤ s*r/8 := by
        have h4 : (n:ℝ)*leftCDF X ((e:ℝ)/G) = gridCum X G e := by
          rw [leftCDF_gridCum X G e]; field_simp
        rcases hx1.eq_or_lt with h5 | h5
        · rw [← h5, sub_self, abs_zero]; positivity
        · have h6 := hX e he x ⟨h5, hx2.le⟩
          rw [h4]
          apply abs_le_of_sq_le_sq _ (by positivity)
          refine h6.trans ?_
          rw [hss, div_pow, mul_pow, ← hrr]
          nlinarith [mul_le_mul_of_nonneg_right hk1 (sq_nonneg s)]
      have hfit : |fitErr f X B ((e:ℝ)/G) x| ≤ s*r/8 := by
        have h4 := fitErr_sq (X := X) hB h.cont hG (q := 1) (by omega : e+1 ≤ G) le_rfl hx1 hx2.le
        apply abs_le_of_sq_le_sq _ (by positivity)
        refine h4.trans ?_
        rw [hss, div_pow, mul_pow, ← hrr]
        simp only [Nat.cast_one, mul_one, Finset.sum_range_one, Nat.add_zero]
        nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg s)]
      have hact : |drift X B ((e:ℝ)/G)| ≤ s*r := by
        have a1 := abs_le.mp hxd
        have a2 := abs_le.mp hloc
        have a3 := abs_le.mp hfit
        have : 0 < s*r := by positivity
        exact abs_le.mpr ⟨by linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2],
          by linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]⟩
      have hI1 : I = 1 := ite_eq_left ⟨hpe, hact⟩
      exact goal1 (by linarith)
    · have h4 : 1 ≤ 64*(n*cellErr f X B G e)/Q := by rw [le_div_iff₀ hQ']; linarith
      exact goal1 (by linarith)
  · have h4 := heavy hs0 hr0 hrs hi1 (by rw [← hrr]; exact hk)
    rw [← hrr] at h4
    have h5 : 0 ≤ 2*hi*s^2*(64*(n*cellErr f X B G e)/Q + I) :=
      mul_nonneg (by positivity) (add_nonneg t2 t3)
    calc (N:ℝ) ≤ 2*hi*s^2*(64*hi*K e/Q) := h1.trans h4
      _ ≤ 2*hi*s^2*(64*hi*K e/Q) + _ := le_add_of_nonneg_right h5
      _ = _ := by ring

theorem active_count_spot (h : Dens f g) (sp : Spot f lam hi A₀ B₀) (hi1 : 1 ≤ hi)
    (hB : PartitionOn allowed B) (hn : 0 < n) (hG : 0 < G) (hQ : 0 < Q)
    (hQs : (Q:ℝ) ≤ hi*(n/G))
    (hX : CellSupOn f X G hi A₀ B₀ K) (hK : ∀ e, 0 ≤ K e) (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hp : ∀ e, p e → InSpot A₀ B₀ G e) :
    ((Finset.univ.filter fun i : Fin n => p ⌊X i*G⌋₊ ∧
      |drift X B (X i)| ≤ √((n:ℝ)/G)*√(Q:ℝ)/4).card:ℝ) ≤
      2*hi*((n:ℝ)/G)*(64*hi*(∑ e ∈ Finset.range G, K e)/Q + 64*(n*lossOf f X B)/Q +
        (activeAt p X B G (√((n:ℝ)/G)*√(Q:ℝ))).card) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  let c (i : Fin n) : ℕ := ⌊X i*G⌋₊
  have hc (i) : c i < G ∧ (c i:ℝ)/G ≤ X i ∧ X i < ((c i+1:ℕ):ℝ)/G := by
    have h0 : 0 ≤ X i*G := mul_nonneg (hx i).1.le hG'.le
    refine ⟨(Nat.floor_lt h0).mpr (by nlinarith [(hx i).2]),
      (div_le_iff₀ hG').mpr (Nat.floor_le h0), (lt_div_iff₀ hG').mpr ?_⟩
    push_cast; exact Nat.lt_floor_add_one _
  let S := Finset.univ.filter fun i : Fin n => p (c i) ∧
    |drift X B (X i)| ≤ √((n:ℝ)/G)*√(Q:ℝ)/4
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
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
        · intro i hi
          have h2 := (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.trans_le (grid_le G (Nat.le_succ e))⟩
      · refine Finset.disjoint_left.mpr fun i hi hi' => ?_
        have h2 := (Finset.mem_filter.mp hi).2
        have h3 := (hc i).2.1
        rw [h2] at h3
        exact absurd (Finset.mem_filter.mp hi').2 h3.not_gt
    have : ((N e:ℝ) + gridCum X G e) ≤ gridCum X G (e+1) := by exact_mod_cast h1
    linarith
  have hcell (e : ℕ) (_ : e ∈ Finset.range G) := one_cell (p := p) h sp hi1 hB hn hG hQ hQs hX hK
    (hp e) (hN e) (fun h0 => by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp h0
      obtain ⟨hiS, hie⟩ := Finset.mem_filter.mp hi
      obtain ⟨hip, hid⟩ := (Finset.mem_filter.mp hiS).2
      obtain ⟨_, hi1, hi2⟩ := hc i
      rw [hie] at hi1 hi2 hip
      exact ⟨hip, X i, hi1, hi2, (hx i).2, hid⟩)
  have hSN : S.card = ∑ e ∈ Finset.range G, N e :=
    Finset.card_eq_sum_card_fiberwise fun i _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (hc i).1)
  change (S.card:ℝ) ≤ _
  rw [hSN]
  push_cast
  refine (Finset.sum_le_sum hcell).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    cellErr_total hB h.cont hG]
  congr 2
  unfold activeAt
  rw [Finset.card_filter]
  push_cast
  rfl

theorem active_count (h : PosDens f g lam) (sp : Spot f lam hi 0 1) (hi1 : 1 ≤ hi)
    (hB : PartitionOn allowed B) (hn : 0 < n) (hG : 0 < G) (hQ : 0 < Q)
    (hQs : (Q:ℝ) ≤ hi*(n/G))
    (hX : CellSup f X G hi K) (hK : ∀ e, 0 ≤ K e) (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) :
    ((Finset.univ.filter fun i : Fin n => p ⌊X i*G⌋₊ ∧
      |drift X B (X i)| ≤ √((n:ℝ)/G)*√(Q:ℝ)/4).card:ℝ) ≤
      2*hi*((n:ℝ)/G)*(64*hi*(∑ e ∈ Finset.range G, K e)/Q + 64*(n*lossOf f X B)/Q +
        (activeAt p X B G (√((n:ℝ)/G)*√(Q:ℝ))).card) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have h1 := active_count_spot (p := fun e => p e ∧ e < G) h.toDens sp hi1 hB hn hG hQ hQs
    (hX.on hG le_rfl) hK hx fun e he => inSpot_unit he.2
  have e1 : activeAt (fun e => p e ∧ e < G) X B G (√((n:ℝ)/G)*√(Q:ℝ)) =
      activeAt p X B G (√((n:ℝ)/G)*√(Q:ℝ)) := by
    ext e
    simp only [activeAt, Finset.mem_filter, Finset.mem_range]
    tauto
  rw [e1] at h1
  refine le_trans ?_ h1
  exact_mod_cast Finset.card_le_card fun i hi => by
    obtain ⟨-, h2, h3⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h2, ?_⟩, h3⟩
    exact (Nat.floor_lt (mul_nonneg (hx i).1.le hG'.le)).mpr (by nlinarith [(hx i).2])

end OracleCount.GridH1
