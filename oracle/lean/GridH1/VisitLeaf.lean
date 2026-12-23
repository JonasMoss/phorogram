module

public import GridCounts.Visited
public import GridH1.RareSample

/-! # One window of the stopping tree, for a fixed set of cells

`leaf_good` in `GridCounts` with two changes. Only cells of a given set count, so the time in the
tube is taken in the union of these cells. And a cell is quiet at strength s if the centered count
moves by at most 21 s square roots of its length. A larger s makes cells that are not quiet more
rare and costs a factor s. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

/-- The centered count moves by at most 21 s square roots of the cell length. -/
def QuietAt (s : ℝ) (n : ℕ) (T : ℝ) (w : Batch) (N k : ℕ) : Prop :=
  ∀ x ∈ Icc (left N k) (right N k),
    |batchZ n T w (T*x) - batchZ n T w (T*left N k)| ≤ 21*s*√(T*width N)

theorem quiet_events_at {n N : ℕ} {T s : ℝ} (hs : 1 ≤ s) (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (hN : 1 ≤ (n:ℝ)*width N) :
    ∃ E : ℕ → Set Batch, (∀ k, MeasurableSet[regionField (treeCell N 0 k)] (E k)) ∧
      (∀ k, (poissonSample uniformTime n).real (E k)ᶜ ≤ 2*exp (-(21*s))) ∧
      ∀ k < 2^N, ∀ w ∈ E k, QuietAt s n T w N k := by
  have hW := width_pos N
  have h (k : ℕ) : ∃ E : Set Batch, MeasurableSet[regionField (treeCell N 0 k)] E ∧
      (poissonSample uniformTime n).real Eᶜ ≤ 2*exp (-(21*s)) ∧
      (k < 2^N → ∀ w ∈ E, QuietAt s n T w N k) := by
    by_cases hk : k < 2^N
    · have hr := right_le hk
      obtain ⟨E, h1, h2, h3⟩ := zone_max (T := T) (a := T*left N k) (b := T*right N k)
        (x := 21*s) hT hn (mul_nonneg hT.le (left_nonneg _ _))
        (mul_lt_mul_of_pos_left (left_lt_right _ _) hT) (mul_le_of_le_one_right hT.le hr)
        (by positivity)
      refine ⟨E, ?_, h2, fun _ w hw x hx => ?_⟩
      · have e : zone T (T*left N k) (T*right N k) = treeCell N 0 k := by
          unfold zone treeCell
          rw [mul_div_cancel_left₀ _ hT.ne', mul_div_cancel_left₀ _ hT.ne']
          unfold right left width
          push_cast
          rw [pow_zero, mul_one, mul_one]
        rwa [e] at h1
      · refine (h3 w hw (T*x) ⟨mul_le_mul_of_nonneg_left hx.1 hT.le,
          mul_le_mul_of_nonneg_left hx.2 hT.le⟩).trans ?_
        have e : 2*(T*right N k-T*left N k)*(21*s) = (42*s)*(T*width N) := by
          rw [← mul_sub, right_sub_left]; ring
        have hTw : 1/T ≤ √(T*width N) := by
          apply le_sqrt_of_sq_le
          rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
          rw [hn] at hN
          calc 1 ≤ T^3*width N := hN
            _ = _ := by ring
        have h7 : √(42*s) ≤ 7*s := by
          rw [sqrt_le_left (by positivity)]; nlinarith
        rw [e, sqrt_mul (by positivity)]
        have h8 := mul_le_mul_of_nonneg_right h7 (sqrt_nonneg (T*width N))
        have h9 := mul_le_mul_of_nonneg_left hTw (show 0 ≤ 14*s by positivity)
        linarith
    · exact ⟨univ, MeasurableSet.univ, by rw [compl_univ, measureReal_empty]; positivity,
        fun h => (hk h).elim⟩
  choose E h1 h2 h3 using h
  exact ⟨E, h1, h2, h3⟩

/-- The cell k in the coordinate of the window (a, a+b]. -/
def cellIn (a b : ℝ) (N k : ℕ) : Set ℝ := Ioc ((left N k-a)/b) ((right N k-a)/b)

theorem volume_cells {a b : ℝ} (hb : 0 < b) (N : ℕ) (S : Finset ℕ) :
    volume.real (⋃ k ∈ S, cellIn a b N k) = (S.card:ℝ)*(width N/b) := by
  have hW := width_pos N
  rw [measureReal_biUnion_finset (h := fun _ _ => by unfold cellIn; exact measure_Ioc_lt_top.ne)]
  · rw [Finset.sum_congr rfl (g := fun _ => width N/b), Finset.sum_const, nsmul_eq_mul]
    intro k _
    have h3 := right_sub_left N k
    have h4 : (right N k-a)/b - (left N k-a)/b = width N/b := by rw [← h3]; ring
    have h5 : 0 < width N/b := by positivity
    rw [cellIn, Real.volume_real_Ioc_of_le (by linarith), h4]
  · intro k _ l _ hkl
    have hmono (i j : ℕ) (hij : i < j) : Disjoint (cellIn a b N i) (cellIn a b N j) := by
      refine disjoint_left.mpr fun x hx hx' => ?_
      have h5 : right N i ≤ left N j := (left_mono N).monotone hij
      have h6 : (right N i-a)/b ≤ (left N j-a)/b :=
        div_le_div_of_nonneg_right (by linarith) hb.le
      linarith [hx.2, hx'.1]
    rcases lt_or_gt_of_ne hkl with h | h
    · exact hmono k l h
    · exact (hmono l k h).symm
  · exact fun _ _ => measurableSet_Ioc

variable {w : Batch} {a b T K s : ℝ} {v : ℝ → ℝ} {N : ℕ}

/-- A quiet cell with a knot lies in the tube of radius 45 s √(width/b). -/
theorem quiet_in_tube {k : ℕ} (hw : Function.Injective w.2) (hb : 0 < b) (hT : 0 < T)
    (hs : 1 ≤ s) (hn : (w.1:ℝ) = T^3) (hN : 1 ≤ (w.1:ℝ)*width N)
    (hu : HasEnergyOn v a (a+b) 1) {u : ℝ → ℝ}
    (hdiff : ∀ x ∈ Ioc a (a+b), preState (1/√((w.1:ℝ)*b)) (windowJumps a b w) ((x-a)/b) -
      u ((x-a)/b) = (before w x - (w.1:ℝ)*x - √(w.1:ℝ)*v x)/√((w.1:ℝ)*b))
    (h1 : a ≤ left N k) (h2 : right N k ≤ a+b) (hq : QuietAt s w.1 T w N k)
    (hky : ∃ y ∈ Ioc (left N k) (right N k), √(w.1:ℝ)*v y = before w y - (w.1:ℝ)*y) :
    cellIn a b N k ⊆ timeTubeSet (preState (1/√((w.1:ℝ)*b)) (windowJumps a b w)) u
      (45*s*√(width N/b)) := by
  have hW := width_pos N
  have hs0 : 0 < s := by linarith
  have hn0 : (0:ℝ) < w.1 := by rw [hn]; positivity
  have hρ : 0 < width N/b := by positivity
  have hsT : √(w.1:ℝ) = T*√T := by
    rw [hn, show T^3 = T^2*T by ring, sqrt_mul (sq_nonneg _), sqrt_sq hT.le]
  have hsb : √((w.1:ℝ)*b) = T*√(T*b) := by
    rw [hn, show T^3*b = T^2*(T*b) by ring, sqrt_mul (sq_nonneg _), sqrt_sq hT.le]
  have hTw : 1/T ≤ √(T*width N) := by
    apply le_sqrt_of_sq_le
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
    rw [hn] at hN
    calc 1 ≤ T^3*width N := hN
      _ = _ := by ring
  obtain ⟨y, hy, hky⟩ := hky
  intro t ht
  have hs1 := (div_lt_iff₀ hb).mp ht.1
  have hs2 := (le_div_iff₀ hb).mp ht.2
  let x := a+t*b
  have hx : x ∈ Ioc (left N k) (right N k) := ⟨by unfold x; linarith, by unfold x; linarith⟩
  have hxs : (x-a)/b = t := by unfold x; field_simp; ring
  have hxa : x ∈ Ioc a (a+b) := ⟨h1.trans_lt hx.1, hx.2.trans h2⟩
  have hya : y ∈ Ioc a (a+b) := ⟨h1.trans_lt hy.1, hy.2.trans h2⟩
  refine ⟨⟨by rw [← hxs]; exact div_pos (sub_pos.mpr hxa.1) hb,
    by rw [← hxs, div_le_one hb]; linarith [hxa.2]⟩, ?_⟩
  change |_ - _| ≤ _
  have hd := hdiff x hxa
  rw [hxs] at hd
  rw [hd]
  have hv : |v x - v y| ≤ √(width N) := by
    refine abs_le_of_sq_le_sq ?_ (sqrt_nonneg _)
    rw [sq_sqrt hW.le]
    have h := hu.oscillation_sq (Ioc_subset_Icc_self hya) (Ioc_subset_Icc_self hxa)
    rw [one_mul, sq_abs] at h
    refine h.trans (abs_le.mpr ?_)
    have := right_sub_left N k
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hz : |batchZ w.1 T w (T*x) - batchZ w.1 T w (T*y)| ≤ 42*s*√(T*width N) := by
    have h3 := hq x (Ioc_subset_Icc_self hx)
    have h4 := hq y (Ioc_subset_Icc_self hy)
    rw [abs_le] at h3 h4 ⊢
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  have hzx (z : ℝ) : (before w z - (w.1:ℝ)*z)/T ≤ batchZ w.1 T w (T*z) ∧
      batchZ w.1 T w (T*z) ≤ (before w z - (w.1:ℝ)*z)/T + 1/T := by
    have hc := before_close hw z
    have e : T*z/T = z := by field_simp
    unfold batchZ
    rw [e, ← add_div]
    constructor <;> apply div_le_div_of_nonneg_right _ hT.le <;> linarith [hc.1, hc.2]
  have h5 := sqrt_nonneg (T*width N)
  have h5s : √(T*width N) ≤ s*√(T*width N) := le_mul_of_one_le_left h5 hs
  have hA : |(before w x - (w.1:ℝ)*x)/T - (before w y - (w.1:ℝ)*y)/T| ≤ 44*s*√(T*width N) := by
    have h3 := hzx x
    have h4 := hzx y
    rw [abs_le] at hz ⊢
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2, hz.1, hz.2]
  have e : before w x - (w.1:ℝ)*x - √(w.1:ℝ)*v x =
      T*((before w x - (w.1:ℝ)*x)/T - (before w y - (w.1:ℝ)*y)/T - √T*(v x - v y)) := by
    have : before w y - (w.1:ℝ)*y = T*√T*v y := by rw [← hky, hsT]
    rw [this, hsT]
    field_simp
    ring
  rw [e, hsb, abs_div, abs_mul, abs_of_pos hT, abs_of_pos (by positivity : 0 < T*√(T*b)),
    mul_div_mul_left _ _ hT.ne', div_le_iff₀ (by positivity)]
  have e2 : 45*s*√(width N/b)*√(T*b) = 45*s*√(T*width N) := by
    rw [mul_assoc (45*s), ← sqrt_mul hρ.le]
    congr 2
    field_simp
  rw [e2]
  have h6 : |√T*(v x - v y)| ≤ √(T*width N) := by
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _), sqrt_mul hT.le]
    exact mul_le_mul_of_nonneg_left hv (sqrt_nonneg _)
  rw [abs_le] at hA h6 ⊢
  constructor <;> linarith [hA.1, hA.2, h6.1, h6.2]

/-- The number of quiet cells of S₀ with a knot, from the time in the tube over the cells of S₀. -/
theorem leaf_good_in {S S₀ : Finset ℕ} (hw : Function.Injective w.2) (hb : 0 < b) (hT : 0 < T)
    (hs : 1 ≤ s) (hn : (w.1:ℝ) = T^3) (hN : 1 ≤ (w.1:ℝ)*width N) (hwb : width N ≤ b)
    (hu : HasEnergyOn v a (a+b) 1) (hSS : S ⊆ S₀) (hK : (S₀.card:ℝ)*(width N/b) ≤ K)
    (htube : ∀ u, HasEnergyOn u 0 1 1 → ∀ r ∈ Icc (1/√((w.1:ℝ)*b)) 1,
      volume.real ((⋃ k ∈ S₀, cellIn a b N k) ∩
        timeTubeSet (preState (1/√((w.1:ℝ)*b)) (windowJumps a b w)) u r) ≤ K*r)
    (hS : ∀ k ∈ S, a ≤ left N k ∧ right N k ≤ a+b ∧ QuietAt s w.1 T w N k ∧
      ∃ y ∈ Ioc (left N k) (right N k), √(w.1:ℝ)*v y = before w y - (w.1:ℝ)*y) :
    (S.card:ℝ)*√(width N/b) ≤ 45*s*K := by
  have hW := width_pos N
  have hn0 : (0:ℝ) < w.1 := by rw [hn]; positivity
  have hnb : 1 ≤ (w.1:ℝ)*b := hN.trans (mul_le_mul_of_nonneg_left hwb hn0.le)
  obtain ⟨u, hu', hdiff⟩ := window_diff hw hb hnb hu
  have hρ : 0 < width N/b := by positivity
  have hsρ : 0 < √(width N/b) := sqrt_pos.mpr hρ
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  set R := 45*s*√(width N/b)
  have hsub : (⋃ k ∈ S, cellIn a b N k) ⊆ (⋃ k ∈ S₀, cellIn a b N k) ∩
      timeTubeSet (preState (1/√((w.1:ℝ)*b)) (windowJumps a b w)) u R := by
    refine subset_inter (biUnion_subset_biUnion_left hSS) (iUnion₂_subset fun k hk => ?_)
    obtain ⟨h1, h2, h3, h4⟩ := hS k hk
    exact quiet_in_tube hw hb hT hs hn hN hu hdiff h1 h2 h3 h4
  have hle : (S.card:ℝ)*(width N/b) ≤ K*R := by
    rcases le_or_gt R 1 with hR | hR
    · rw [← volume_cells (a := a) hb]
      refine (measureReal_mono hsub ((measure_mono inter_subset_right).trans_lt
        (timeTubeSet_finite _ _ _)).ne).trans (htube u hu' R ⟨?_, hR⟩)
      have h1 : 1/√((w.1:ℝ)*b) ≤ √(width N/b) := by
        rw [show 1/√((w.1:ℝ)*b) = √(1/((w.1:ℝ)*b)) by rw [sqrt_div zero_le_one, sqrt_one]]
        apply sqrt_le_sqrt
        rw [div_le_div_iff₀ (by positivity) hb]
        nlinarith
      refine h1.trans (le_mul_of_one_le_left hsρ.le (by linarith))
    · have h1 : (S.card:ℝ) ≤ S₀.card := by exact_mod_cast Finset.card_le_card hSS
      have h2 := mul_le_mul_of_nonneg_right h1 hρ.le
      nlinarith
  refine le_of_mul_le_mul_right ?_ hsρ
  calc _ = (S.card:ℝ)*(width N/b) := by rw [mul_assoc, mul_self_sqrt hρ.le]
    _ ≤ K*R := hle
    _ = _ := by unfold R; ring

end OracleCount.GridH1
