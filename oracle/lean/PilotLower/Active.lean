module

public import PilotLower.Gain
public import GridH1.ActiveReward

/-! # Marked cells with small drift, with the loss near the marked cells only

`active_count_spot` and `active_rewarded_spot` of `GridH1`, where the loss of the histogram is summed
over a set I of cells that contains all bins around the marked cells. For a pilot the loss outside of
I may be large. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.PilotLower
open SharpRisk GridH1
variable {f g : ℝ → ℝ} {lam hi A₀ B₀ : ℝ} {n G Q : ℕ} {X : Fin n → ℝ} {B : Bins}
  {allowed : ℝ → Prop} {K : ℕ → ℝ} {p : ℕ → Prop}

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
    (N:ℝ) ≤ 2*hi*((n:ℝ)/G)*(64*hi*K e/Q + 64*(n*GridH1.cellErr f X B G e)/Q +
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
  have hEe : 0 ≤ (n:ℝ)*GridH1.cellErr f X B G e := mul_nonneg hn'.le (cellErr_nonneg f X B G e)
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · have : (0:ℝ) ≤ if p e ∧ |drift X B ((e:ℝ)/G)| ≤ s*r then 1 else 0 := by split <;> norm_num
    rw [h0]; push_cast; positivity
  have he := hp (hw h0).1
  have heG := he.lt hG sp.right
  have h1 := hN.trans (cell_count_spot h sp hX hK hn hG he)
  rw [hss, sqrt_sq hs0.le] at h1
  have t1 : 0 ≤ 64*hi*K e/Q := by positivity
  have t2 : 0 ≤ 64*(n*GridH1.cellErr f X B G e)/Q := by positivity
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
    have goal1 (hh : 1 ≤ 64*hi*K e/Q + 64*(n*GridH1.cellErr f X B G e)/Q + I) :
        (N:ℝ) ≤ 2*hi*s^2*(64*hi*K e/Q + 64*(n*GridH1.cellErr f X B G e)/Q + I) := by
      nlinarith [mul_le_mul_of_nonneg_left hh hhs.le]
    rcases le_or_gt ((n:ℝ)*GridH1.cellErr f X B G e) (Q/64) with hq | hq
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
    · have h4 : 1 ≤ 64*(n*GridH1.cellErr f X B G e)/Q := by rw [le_div_iff₀ hQ']; linarith
      exact goal1 (by linarith)
  · have h4 := heavy hs0 hr0 hrs hi1 (by rw [← hrr]; exact hk)
    rw [← hrr] at h4
    have h5 : 0 ≤ 2*hi*s^2*(64*(n*GridH1.cellErr f X B G e)/Q + I) :=
      mul_nonneg (by positivity) (add_nonneg t2 t3)
    calc (N:ℝ) ≤ 2*hi*s^2*(64*hi*K e/Q) := h1.trans h4
      _ ≤ 2*hi*s^2*(64*hi*K e/Q) + _ := le_add_of_nonneg_right h5
      _ = _ := by ring

/-- The number of observations with small drift in marked cells. Only the loss inside I counts, where
I is a set of cells that contains the marked ones. -/
theorem active_count_in {I : Finset ℕ} (hI : I ⊆ Finset.range G) (hpI : ∀ e, p e → e ∈ I)
    (h : Dens f g) (sp : Spot f lam hi A₀ B₀) (hi1 : 1 ≤ hi)
    (hB : PartitionOn allowed B) (hn : 0 < n) (hG : 0 < G) (hQ : 0 < Q)
    (hQs : (Q:ℝ) ≤ hi*(n/G))
    (hX : CellSupOn f X G hi A₀ B₀ K) (hK : ∀ e, 0 ≤ K e) (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hp : ∀ e, p e → InSpot A₀ B₀ G e) :
    ((Finset.univ.filter fun i : Fin n => p ⌊X i*G⌋₊ ∧
      |drift X B (X i)| ≤ √((n:ℝ)/G)*√(Q:ℝ)/4).card:ℝ) ≤
      2*hi*((n:ℝ)/G)*(64*hi*(∑ e ∈ Finset.range G, K e)/Q + 64*(n*∑ e ∈ I, GridH1.cellErr f X B G e)/Q +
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
  have hcell (e : ℕ) (_ : e ∈ Finset.range G) : (N e:ℝ) ≤ 2*hi*((n:ℝ)/G)*(64*hi*K e/Q +
      64*(n*(if e ∈ I then GridH1.cellErr f X B G e else 0))/Q +
      (if p e ∧ |drift X B ((e:ℝ)/G)| ≤ √((n:ℝ)/G)*√(Q:ℝ) then 1 else 0)) := by
    have hw (h0 : 0 < N e) : p e ∧ ∃ x, (e:ℝ)/G ≤ x ∧ x < ((e+1:ℕ):ℝ)/G ∧ x < 1 ∧
        |drift X B x| ≤ √((n:ℝ)/G)*√(Q:ℝ)/4 := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp h0
      obtain ⟨hiS, hie⟩ := Finset.mem_filter.mp hi
      obtain ⟨hip, hid⟩ := (Finset.mem_filter.mp hiS).2
      obtain ⟨_, hi1, hi2⟩ := hc i
      rw [hie] at hi1 hi2 hip
      exact ⟨hip, X i, hi1, hi2, (hx i).2, hid⟩
    rcases Nat.eq_zero_or_pos (N e) with h0 | h0
    · have t1 : (0:ℝ) ≤ if p e ∧ |drift X B ((e:ℝ)/G)| ≤ √((n:ℝ)/G)*√(Q:ℝ) then 1 else 0 := by
        split <;> norm_num
      have t2 : 0 ≤ if e ∈ I then GridH1.cellErr f X B G e else 0 := by
        split; exacts [cellErr_nonneg f X B G e, le_rfl]
      have t3 := hK e
      rw [h0]; push_cast; positivity
    · rw [ite_eq_left (hpI e (hw h0).1)]
      exact one_cell (p := p) h sp hi1 hB hn hG hQ hQs hX hK (hp e) (hN e) hw
  have hSN : S.card = ∑ e ∈ Finset.range G, N e :=
    Finset.card_eq_sum_card_fiberwise fun i _ => Finset.mem_coe.mpr (Finset.mem_range.mpr (hc i).1)
  change (S.card:ℝ) ≤ _
  rw [hSN]
  push_cast
  refine (Finset.sum_le_sum hcell).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
    ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_ite_mem, Finset.inter_eq_right.mpr hI]
  congr 2
  unfold activeAt
  rw [Finset.card_filter]
  push_cast
  rfl

section
variable {m : ℕ} {k : ℕ → ℕ}

/-- The windows of Q cells with much loss, inside I. -/
theorem steep_in {n G : ℕ} {X : Fin n → ℝ} (Q : ℕ) (I : Finset ℕ) :
    (((steepAt f X B G Q).filter fun c => Finset.Ico c (c+Q) ⊆ I).card:ℝ) ≤
      Q*(n*∑ e ∈ I, GridH1.cellErr f X B G e) := by
  let S := (steepAt f X B G Q).filter fun c => Finset.Ico c (c+Q) ⊆ I
  calc (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ e ∈ S, (n:ℝ)*∑ j ∈ Finset.range Q, GridH1.cellErr f X B G (e+j) :=
      Finset.sum_le_sum fun e he =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2.le
    _ = n*∑ j ∈ Finset.range Q, ∑ e ∈ S, GridH1.cellErr f X B G (e+j) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ n*∑ _ ∈ Finset.range Q, ∑ e ∈ I, GridH1.cellErr f X B G e := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (Nat.cast_nonneg n)
      rw [← Finset.sum_image (f := GridH1.cellErr f X B G) (g := fun e => e+j)
          fun a _ b _ hab => Nat.add_right_cancel hab]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => cellErr_nonneg f X B G e
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      have := Finset.mem_range.mp hj
      exact (Finset.mem_filter.mp he).2 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    _ = _ := by simp; ring

/-- **Marked cells with small drift are rewarded**, up to the edges and the steep windows in I. -/
theorem active_rewarded_in (hf : Dens f g) {d : Walker} (hd : d.Good lam hi) {a₀ b₀ : ℕ}
    (hτ : Agrees f d.G d.τ a₀ b₀) (hda : d.a = √((d.n:ℝ)/d.G)*√(d.Q:ℝ)) {X : Fin d.n → ℝ}
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hC : Counted f d.G X) (s : GridSeq B d.G m k)
    (h : PartitionOn allowed B) {p : ℕ → Prop} {N : ℕ → ℕ → Prop} {I : Finset ℕ}
    (hN : ∀ i < m, ∀ e, p e → k i+d.Q ≤ e → e+d.Q ≤ k (i+1) →
      N (k i) (k (i+1)) ∧ Finset.Ico (k i) (k (i+1)) ⊆ I ∧ a₀ ≤ k i ∧ k (i+1) ≤ b₀) :
    ((activeAt p X B d.G d.a).card:ℝ) ≤ rewarded d N X (times f X) m k true +
      rewarded d N X (times f X) m k false + 6*d.Q*m +
        2*(d.Q*(d.n*∑ e ∈ I, GridH1.cellErr f X B d.G e)) := by
  have hG := hd.clock.gpos
  have hQ := hd.qpos
  have hG' : (0:ℝ) < d.G := by exact_mod_cast hG
  let St := (steepAt f X B d.G d.Q).filter fun c => Finset.Ico c (c+d.Q) ⊆ I
  have hSt : (St.card:ℝ) ≤ d.Q*(d.n*∑ e ∈ I, GridH1.cellErr f X B d.G e) := steep_in d.Q I
  let C (dir : Bool) (i : ℕ) : Finset ℕ :=
    if N (k i) (k (i+1)) then nearSet d X (times f X) k dir i else ∅
  let U : Finset ℕ := (Finset.range m).biUnion fun i => (C true i).image (fun y => k i+y) ∪
    (C false i).image (fun y => k (i+1)-y) ∪ edgeSet d.Q k i
  have hsub : activeAt p X B d.G d.a ⊆ U ∪ (St ∪ St.image fun e => e+d.Q) := by
    intro e he
    obtain ⟨he1, hp, he2⟩ := Finset.mem_filter.mp he
    have heG := Finset.mem_range.mp he1
    by_contra hnot
    obtain ⟨hnU, hnS⟩ := not_or.mp (fun hh => hnot (Finset.mem_union.mpr hh))
    obtain ⟨hnS1, hnS2⟩ := not_or.mp (fun hh => hnS (Finset.mem_union.mpr hh))
    obtain ⟨b, hb, heb⟩ := h.covers ((e:ℝ)/d.G)
      ⟨by positivity, (div_lt_one hG').mpr (by exact_mod_cast heG)⟩
    obtain ⟨i, hi, rfl⟩ := s.all b hb
    have h1 : k i ≤ e := by exact_mod_cast (div_le_div_iff_of_pos_right hG').mp heb.1
    have h2 : e < k (i+1) := by exact_mod_cast (div_lt_div_iff_of_pos_right hG').mp heb.2
    have hnP := fun hh => hnU (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, hh⟩)
    obtain ⟨hnC, hnW⟩ := not_or.mp (fun hh => hnP (Finset.mem_union.mpr hh))
    obtain ⟨hnC1, hnC2⟩ := not_or.mp (fun hh => hnC (Finset.mem_union.mpr hh))
    obtain ⟨k1, k2, -⟩ := edge_cases h1 h2 hnW
    obtain ⟨hNi, hIi, ha₀, hb₀⟩ := hN i hi e hp k1 k2.le
    have hsI (c : ℕ) (hc : k i ≤ c) (hc' : c+d.Q ≤ k (i+1)) : Finset.Ico c (c+d.Q) ⊆ I :=
      (Finset.Ico_subset_Ico hc hc').trans hIi
    have hnS1' : e ∉ steepAt f X B d.G d.Q := fun hc =>
      hnS1 (Finset.mem_filter.mpr ⟨hc, hsI e h1 k2.le⟩)
    have hnS2' : e ∉ (steepAt f X B d.G d.Q).image fun e => e+d.Q := fun hc => by
      obtain ⟨c, hc1, hc2⟩ := Finset.mem_image.mp hc
      exact hnS2 (Finset.mem_image.mpr
        ⟨c, Finset.mem_filter.mpr ⟨hc1, hsI c (by omega) (by omega)⟩, hc2⟩)
    have hCe (dir) : C dir i = nearSet d X (times f X) k dir i := ite_eq_left hNi
    rcases active_point_spot hf hd hτ hda hX hC s h hi ha₀ hb₀ h1 h2 hnW hnS1' hnS2' he2 with h5 | h5
    · exact hnC1 (Finset.mem_image.mpr ⟨_, (hCe true).symm ▸ h5, by omega⟩)
    · exact hnC2 (Finset.mem_image.mpr ⟨_, (hCe false).symm ▸ h5, by omega⟩)
  have hC (dir : Bool) : ∑ i ∈ Finset.range m, (C dir i).card =
      rewarded d N X (times f X) m k dir := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : N (k i) (k (i+1))
    · simp only [C, hi, ite_true]; rfl
    · simp [C, hi]
  have hUc : U.card ≤ rewarded d N X (times f X) m k true +
      rewarded d N X (times f X) m k false + 6*d.Q*m := by
    refine Finset.card_biUnion_le.trans ?_
    calc _ ≤ ∑ i ∈ Finset.range m, ((C true i).card + (C false i).card + 6*d.Q) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (Finset.card_union_le _ _).trans (add_le_add ((Finset.card_union_le _ _).trans
            (add_le_add Finset.card_image_le Finset.card_image_le)) (edgeSet_card hQ k i))
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hC, hC, Finset.sum_const,
          Finset.card_range, smul_eq_mul, mul_comm m]
  have hfin : (activeAt p X B d.G d.a).card ≤ U.card + (St.card + St.card) :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (add_le_add_right
      ((Finset.card_union_le _ _).trans (add_le_add_right Finset.card_image_le _)) _))
  have h1 : ((activeAt p X B d.G d.a).card:ℝ) ≤ rewarded d N X (times f X) m k true +
      rewarded d N X (times f X) m k false + 6*d.Q*m + (St.card+St.card) := by
    exact_mod_cast hfin.trans (Nat.add_le_add_right hUc _)
  linarith

end

end OracleCount.PilotLower
