module

public import GridCounts.GoodCells
public import GridCounts.Tree
public import Count.ZoneMax

/-! The number of dyadic cells of depth d+m that contain a knot is at most
A T √(2^m) in mean, uniformly over all partitions with bounded loss. Quiet
cells are counted by the time in the tube. The other cells are charged to
their ancestors through the tree envelope. -/

open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

/-- The index of the half-open dyadic cell of depth N that contains y. -/
def cellOf (N : ℕ) (y : ℝ) : ℕ := ⌈y*2^N⌉₊ - 1

theorem cellOf_spec {N : ℕ} {y : ℝ} (hy : 0 < y) :
    (cellOf N y:ℝ) < y*2^N ∧ y*2^N ≤ (cellOf N y:ℝ)+1 := by
  have h0 : 0 < y*2^N := by positivity
  have h1 : 0 < ⌈y*2^N⌉₊ := Nat.ceil_pos.mpr h0
  have h2 : ((cellOf N y:ℕ):ℝ) + 1 = (⌈y*2^N⌉₊:ℝ) := by
    rw [← Nat.cast_add_one]
    exact congrArg Nat.cast (Nat.sub_add_cancel h1)
  exact ⟨by linarith [Nat.ceil_lt_add_one h0.le],by rw [h2]; exact Nat.le_ceil _⟩

theorem cellOf_unique {N k : ℕ} {y : ℝ} (hy : 0 < y) (h1 : (k:ℝ) < y*2^N) (h2 : y*2^N ≤ (k:ℝ)+1) :
    cellOf N y = k := by
  obtain ⟨h3,h4⟩ := cellOf_spec (N := N) hy
  have h5 : k < cellOf N y+1 := by exact_mod_cast h1.trans_le h4
  have h6 : cellOf N y < k+1 := by exact_mod_cast h3.trans_le h2
  omega

theorem cellOf_div {N j : ℕ} (hj : j ≤ N) {y : ℝ} (hy : 0 < y) : cellOf N y/2^j = cellOf (N-j) y := by
  obtain ⟨h3,h4⟩ := cellOf_spec (N := N) hy
  symm
  have e : (2:ℝ)^N = 2^(N-j)*2^j := by rw [← pow_add,Nat.sub_add_cancel hj]
  have hp : (0:ℝ) < 2^j := by positivity
  rw [e,← mul_assoc] at h3 h4
  have h5 := Nat.div_mul_le_self (cellOf N y) (2^j)
  have h6 := Nat.lt_div_mul_add (a := cellOf N y) (show 0 < 2^j by positivity)
  apply cellOf_unique hy
  · have : ((cellOf N y/2^j*2^j : ℕ):ℝ) ≤ cellOf N y := by exact_mod_cast h5
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at this
    exact lt_of_mul_lt_mul_right (this.trans_lt h3) hp.le
  · have : ((cellOf N y+1:ℕ):ℝ) ≤ ((cellOf N y/2^j*2^j+2^j : ℕ):ℝ) := by exact_mod_cast h6
    push_cast at this
    refine le_of_mul_le_mul_right ?_ hp
    linarith

theorem cellOf_mem {N : ℕ} {y : ℝ} (hy : 0 < y) : y ∈ Ioc (left N (cellOf N y)) (right N (cellOf N y)) := by
  obtain ⟨h1,h2⟩ := cellOf_spec (N := N) hy
  have e : y = y*2^N*width N := by
    have h := width_mul N
    push_cast at h
    rw [mul_assoc,h,mul_one]
  have hW := width_pos N
  constructor
  · rw [left]
    conv_rhs => rw [e]
    exact mul_lt_mul_of_pos_right h1 hW
  · rw [right,left]
    conv_lhs => rw [e]
    push_cast
    exact mul_le_mul_of_nonneg_right h2 hW.le

theorem cellOf_lt {N : ℕ} {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1) : cellOf N y < 2^N := by
  have h1 := (cellOf_spec (N := N) hy).1
  have h2 : y*2^N ≤ 2^N := mul_le_of_le_one_left (by positivity) hy'
  exact_mod_cast h1.trans_le h2

theorem nodes_cellOf (N : ℕ) (P : Finset ℝ) (hP : ∀ y ∈ P, 0 < y) :
    nodes N (P.image (cellOf N)) = ∑ i ∈ Finset.range (N+1), (P.image (cellOf i)).card := by
  unfold nodes
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Finset.image_image]
  congr 1
  refine Finset.image_congr fun y hy => ?_
  change cellOf N y/2^(N+1-1-i) = cellOf i y
  rw [cellOf_div (by omega) (hP y hy)]
  congr 1
  omega

theorem quiet_events {n N : ℕ} {T : ℝ} (hT : 0 < T) (hn : (n:ℝ) = T^3) (hN : 1 ≤ (n:ℝ)*width N) :
    ∃ E : ℕ → Set Batch, (∀ k, MeasurableSet[regionField (treeCell N 0 k)] (E k)) ∧
      (∀ k, (poissonSample uniformTime n).real (E k)ᶜ ≤ 2*exp (-21)) ∧
      ∀ k < 2^N, ∀ w ∈ E k, QuietCell n T w N k := by
  have hW := width_pos N
  have h (k : ℕ) : ∃ E : Set Batch, MeasurableSet[regionField (treeCell N 0 k)] E ∧
      (poissonSample uniformTime n).real Eᶜ ≤ 2*exp (-21) ∧ (k < 2^N → ∀ w ∈ E, QuietCell n T w N k) := by
    by_cases hk : k < 2^N
    · have hr := right_le hk
      obtain ⟨E,h1,h2,h3⟩ := zone_max (T := T) (a := T*left N k) (b := T*right N k) (x := 21) hT hn
        (mul_nonneg hT.le (left_nonneg _ _)) (mul_lt_mul_of_pos_left (left_lt_right _ _) hT)
        (mul_le_of_le_one_right hT.le hr) (by norm_num)
      refine ⟨E,?_,h2,fun _ w hw x hx => ?_⟩
      · have e : zone T (T*left N k) (T*right N k) = treeCell N 0 k := by
          unfold zone treeCell
          rw [mul_div_cancel_left₀ _ hT.ne',mul_div_cancel_left₀ _ hT.ne']
          unfold right left width
          push_cast
          rw [pow_zero,mul_one,mul_one]
        rwa [e] at h1
      · refine (h3 w hw (T*x) ⟨mul_le_mul_of_nonneg_left hx.1 hT.le,mul_le_mul_of_nonneg_left hx.2 hT.le⟩).trans ?_
        have e : 2*(T*right N k-T*left N k)*21 = 42*(T*width N) := by
          rw [← mul_sub,right_sub_left]; ring
        have hTw : 1/T ≤ √(T*width N) := by
          apply le_sqrt_of_sq_le
          rw [div_pow,one_pow,div_le_iff₀ (by positivity)]
          rw [hn] at hN
          calc 1 ≤ T^3*width N := hN
            _ = _ := by ring
        have h7 : √42 ≤ 7 := by
          rw [sqrt_le_left (by norm_num)]; norm_num
        rw [e,sqrt_mul (by norm_num)]
        nlinarith [sqrt_nonneg (T*width N)]
    · exact ⟨univ,MeasurableSet.univ,by rw [compl_univ,measureReal_empty]; positivity,fun h => (hk h).elim⟩
  choose E h1 h2 h3 using h
  exact ⟨E,h1,h2,h3⟩

/-- A discrete Gronwall inequality with explicit weights. -/
theorem past_sum {V F : ℕ → ℝ} (m : ℕ) (hF : ∀ i ≤ m, 0 ≤ F i)
    (h : ∀ i ≤ m, V i ≤ 2*F i + 1/5*∑ j ∈ Finset.range i, V j) :
    V m ≤ 2*∑ i ∈ Finset.range (m+1), (6/5:ℝ)^(m-i)*F i := by
  have key (k : ℕ) (hk : k ≤ m+1) : ∑ i ∈ Finset.range k, V i ≤ 2*∑ i ∈ Finset.range k, (6/5:ℝ)^(k-i)*F i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 := h k (by omega)
      have h3 := hF k (by omega)
      rw [Finset.sum_range_succ,Finset.sum_range_succ (fun i => (6/5:ℝ)^(k+1-i)*F i)]
      have e : ∑ i ∈ Finset.range k, (6/5:ℝ)^(k+1-i)*F i = 6/5*∑ i ∈ Finset.range k, (6/5:ℝ)^(k-i)*F i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have := Finset.mem_range.mp hi
        rw [show k+1-i = (k-i)+1 by omega,pow_succ]
        ring
      rw [e,show k+1-k = 1 by omega,pow_one]
      linarith
  have h1 := h m le_rfl
  have h2 := key m (by omega)
  have h3 : 0 ≤ ∑ i ∈ Finset.range m, (6/5:ℝ)^(m-i)*F i := Finset.sum_nonneg fun i hi => by
    have := hF i (Finset.mem_range.mp hi).le
    positivity
  rw [Finset.sum_range_succ,Nat.sub_self,pow_zero,one_mul]
  linarith

theorem geometric_past (m : ℕ) :
    ∑ i ∈ Finset.range (m+1), (6/5:ℝ)^(m-i)*√((2:ℝ)^i) ≤ 10*√((2:ℝ)^m) := by
  have hs : (4/3:ℝ) ≤ √2 := by
    apply le_sqrt_of_sq_le; norm_num
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ,Nat.sub_self,pow_zero,one_mul]
    have e : ∑ i ∈ Finset.range (m+1), (6/5:ℝ)^(m+1-i)*√((2:ℝ)^i) =
        6/5*∑ i ∈ Finset.range (m+1), (6/5:ℝ)^(m-i)*√((2:ℝ)^i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [show m+1-i = (m-i)+1 by omega,pow_succ]
      ring
    have e2 : √((2:ℝ)^(m+1)) = √((2:ℝ)^m)*√2 := by rw [pow_succ,sqrt_mul (by positivity)]
    rw [e,e2]
    nlinarith [sqrt_nonneg ((2:ℝ)^m)]

/-- Positive left ends of the bins, in the coordinate of the distribution function. -/
def knotTimes (B : Bins) : Finset ℝ := (B.filter fun e => 0 < e.1).image fun e => cdf e.1

theorem visited_cells (A₀ : ℝ) (hA₀ : 0 ≤ A₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ) (d J : ℕ), 1 ≤ T →
    Scales n T d J → ∀ D : (Fin n → ℝ) → ℝ, Measurable D → (∀ X, 0 ≤ D X) →
    Integrable D (iidLaw linearLaw n) → ∫ X, D X ∂iidLaw linearLaw n ≤ A₀*T → ∀ m ≤ J,
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw linearLaw n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw linearLaw n ≤ A*(T*√((2:ℝ)^m)) ∧
      ∀ᵐ X ∂iidLaw linearLaw n, ∀ (allowed : ℝ → Prop) (B : Bins), PartitionOn allowed B →
        (n:ℝ)*totalLoss X B ≤ D X → (((knotTimes B).image (cellOf (d+m))).card:ℝ) ≤ V X := by
  obtain ⟨A,hA,hgood⟩ := good_cells A₀ hA₀
  obtain ⟨R,hR,hrare⟩ := rare_leaves
  refine ⟨20*(A+3*R+1),by positivity,?_⟩
  intro n T d J hT hs D hD hD0 hDi hDm m hm
  have hT' : 0 < T := by linarith
  have hn0 : (0:ℝ) < n := by rw [hs.cube]; positivity
  have hn : 0 < n := by exact_mod_cast hn0
  have hG (i : ℕ) : ∃ F : (Fin n → ℝ) → ℝ, i ≤ m → Integrable F (iidLaw linearLaw n) ∧ (∀ X, 0 ≤ F X) ∧
      ∫ X, F X ∂iidLaw linearLaw n ≤ (A+3*R+1)*(T*√((2:ℝ)^i)) ∧
      ∀ᵐ X ∂iidLaw linearLaw n, ∀ (allowed : ℝ → Prop) (B : Bins), PartitionOn allowed B →
        (n:ℝ)*totalLoss X B ≤ D X → (((knotTimes B).image (cellOf (d+i))).card:ℝ) ≤
          2*F X + 1/5*∑ j ∈ Finset.range i, (((knotTimes B).image (cellOf (d+j))).card:ℝ) := by
    by_cases hi : i ≤ m
    swap
    · exact ⟨fun _ => 0,fun h => (hi h).elim⟩
    obtain ⟨U,hU,hU0,hUm,hUa⟩ := hgood n T d J hT hs i (hi.trans hm) D hD hD0 hDi hDm
    obtain ⟨E,hE1,hE2,hE3⟩ := quiet_events (N := d+i) hT' hs.cube (hs.count i (hi.trans hm))
    obtain ⟨Z,hZ,hZ0,hZm,hZa⟩ := hrare n (d+i) hn E hE1 hE2
    refine ⟨fun X => U X + Z X + T/5,fun _ => ⟨(hU.add hZ).add (integrable_const _),
      fun X => by have := hU0 X; have := hZ0 X; positivity,?_,?_⟩⟩
    · have e1 : ∫ X, (U X+Z X+T/5) ∂iidLaw linearLaw n = (∫ X, (U X+Z X) ∂iidLaw linearLaw n) +
          ∫ _, T/5 ∂iidLaw linearLaw n := integral_add (hU.add hZ) (integrable_const _)
      change ∫ X, (U X+Z X+T/5) ∂iidLaw linearLaw n ≤ _
      rw [e1,integral_add hU hZ]
      have h9 : ∫ _, T/5 ∂iidLaw linearLaw n = T/5 := by simp
      have h1 : 1 ≤ √((2:ℝ)^i) := one_le_sqrt.mpr (one_le_pow₀ (by norm_num))
      have h2 : log n ≤ 3*(T-1) := by
        rw [hs.cube,log_pow]
        push_cast
        linarith [log_le_sub_one_of_pos hT']
      have h3 : R*(1+log n) ≤ 3*R*T := by nlinarith
      have h4 : (3*R+1)*T*1 ≤ (3*R+1)*T*√((2:ℝ)^i) := mul_le_mul_of_nonneg_left h1 (by positivity)
      rw [h9]
      linarith
    · filter_upwards [hUa,hZa,linearLaw_pi_interior n] with X hXU hXZ hX allowed B hB hL
      let P := knotTimes B
      have hP (y) (hy : y ∈ P) : ∃ e ∈ B, y = cdf e.1 ∧ 0 < y ∧ y ≤ 1 := by
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨he,h0⟩ := Finset.mem_filter.mp he
        obtain ⟨_,h1,h2⟩ := hB.proper e he
        have h3 : e.1 ≤ 1 := h1.le.trans h2
        exact ⟨e,he,rfl,by unfold cdf; positivity,by unfold cdf; nlinarith⟩
      let S := P.image (cellOf (d+i))
      have hSlt (k) (hk : k ∈ S) : k < 2^(d+i) := by
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨_,_,_,h0,h1⟩ := hP y hy
        exact cellOf_lt h0 h1
      obtain ⟨v,hv,hknot⟩ := hB.knot_curve hX hT' hs.cube
      have hgoodS := hXU v (hv.mono le_rfl le_rfl (by linarith)) (S.filter fun k => sampleTimes n X ∈ E k)
        fun k hk => by
          obtain ⟨hk,hkE⟩ := Finset.mem_filter.mp hk
          have hlt := hSlt k hk
          obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hk
          obtain ⟨e,he,rfl,h0,h1⟩ := hP y hy
          exact ⟨hlt,hE3 _ hlt _ hkE,_,cellOf_mem h0,hknot e he⟩
      have hbadS := hXZ S hSlt
      rw [nodes_cellOf _ _ (fun y hy => (hP y hy).choose_spec.2.2.1)] at hbadS
      have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun k => sampleTimes n X ∈ E k)
      have hsplit' : (S.card:ℝ) = ((S.filter fun k => sampleTimes n X ∈ E k).card:ℝ) +
          ((S.filter fun k => sampleTimes n X ∉ E k).card:ℝ) := by exact_mod_cast hsplit.symm
      have hsum : ∑ l ∈ Finset.range (d+i+1), (P.image (cellOf l)).card ≤
          2^d + (∑ j ∈ Finset.range i, (P.image (cellOf (d+j))).card) + S.card := by
        rw [Finset.sum_range_succ,Finset.sum_range_add]
        have h1 : ∑ l ∈ Finset.range d, (P.image (cellOf l)).card ≤ 2^d := by
          calc _ ≤ ∑ l ∈ Finset.range d, 2^l := by
                refine Finset.sum_le_sum fun l _ => ?_
                have h2 : P.image (cellOf l) ⊆ Finset.range (2^l) := by
                  intro k hk
                  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hk
                  obtain ⟨_,_,_,h0,h1⟩ := hP y hy
                  exact Finset.mem_range.mpr (cellOf_lt h0 h1)
                exact (Finset.card_le_card h2).trans (Finset.card_range _).le
            _ ≤ _ := by rw [Nat.geomSum_eq (by norm_num)]; have := Nat.one_le_two_pow (n := d); omega
        exact Nat.add_le_add_right (Nat.add_le_add_right h1 _) _
      have hsum' : ((∑ l ∈ Finset.range (d+i+1), (P.image (cellOf l)).card : ℕ):ℝ) ≤
          2*T + (∑ j ∈ Finset.range i, ((P.image (cellOf (d+j))).card:ℝ)) + S.card := by
        refine le_trans (Nat.cast_le.mpr hsum) ?_
        push_cast
        linarith [hs.root]
      have hpast : 0 ≤ ∑ j ∈ Finset.range i, ((P.image (cellOf (d+j))).card:ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have h5 := hU0 X
      have h6 := hZ0 X
      change (S.card:ℝ) ≤ 2*(U X+Z X+T/5) + 1/5*∑ j ∈ Finset.range i, ((P.image (cellOf (d+j))).card:ℝ)
      linarith
  choose F hF using hG
  refine ⟨fun X => 2*∑ i ∈ Finset.range (m+1), (6/5:ℝ)^(m-i)*F i X,?_,?_,?_,?_⟩
  · exact (integrable_finsetSum _ fun i hi => ((hF i (Finset.mem_range_succ_iff.mp hi)).1.const_mul _)).const_mul _
  · intro X
    have := Finset.sum_nonneg fun i hi => mul_nonneg (by positivity : (0:ℝ) ≤ (6/5)^(m-i))
      ((hF i (Finset.mem_range_succ_iff.mp hi)).2.1 X)
    linarith
  · rw [integral_const_mul,integral_finsetSum _ fun i hi => ((hF i (Finset.mem_range_succ_iff.mp hi)).1.const_mul _)]
    simp_rw [integral_const_mul]
    have h1 : ∑ i ∈ Finset.range (m+1), (6/5:ℝ)^(m-i)*∫ X, F i X ∂iidLaw linearLaw n ≤
        (A+3*R+1)*T*∑ i ∈ Finset.range (m+1), (6/5:ℝ)^(m-i)*√((2:ℝ)^i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have h2 := (hF i (Finset.mem_range_succ_iff.mp hi)).2.2.1
      calc _ ≤ (6/5:ℝ)^(m-i)*((A+3*R+1)*(T*√((2:ℝ)^i))) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    have h2 := mul_le_mul_of_nonneg_left (geometric_past m) (by positivity : 0 ≤ (A+3*R+1)*T)
    linarith
  · have hall : ∀ᵐ X ∂iidLaw linearLaw n, ∀ i, i ≤ m → ∀ (allowed : ℝ → Prop) (B : Bins),
        PartitionOn allowed B → (n:ℝ)*totalLoss X B ≤ D X →
        (((knotTimes B).image (cellOf (d+i))).card:ℝ) ≤ 2*F i X +
          1/5*∑ j ∈ Finset.range i, (((knotTimes B).image (cellOf (d+j))).card:ℝ) := by
      refine ae_all_iff.mpr fun i => ?_
      by_cases hi : i ≤ m
      · filter_upwards [(hF i hi).2.2.2] with X hX _ using hX
      · exact ae_of_all _ fun X h => (hi h).elim
    filter_upwards [hall] with X hX allowed B hB hL
    exact past_sum (V := fun i => (((knotTimes B).image (cellOf (d+i))).card:ℝ)) (F := fun i => F i X) m
      (fun i hi => (hF i hi).2.1 X) fun i hi => hX i hi allowed B hB hL

end OracleCount
