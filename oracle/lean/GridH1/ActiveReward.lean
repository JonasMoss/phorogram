module

public import GridH1.Active
public import GridH1.ChargeBound
public import GridH1.SpotCount

/-! # Grid points with small drift are rewarded

A grid point with small drift is a rewarded point of its bin, unless it is within Q of an end or of
the middle of the bin, or a window of Q cells next to it carries much loss. For a density with
zeros this holds for the bins whose cells lie between a₀ and b₀. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {lam hi : ℝ} {m : ℕ} {B : Bins} {allowed : ℝ → Prop} {k : ℕ → ℕ}

/-- Inside one bin the fit error is the slope of the counts minus the expected count. -/
theorem fitErr_bin {n G : ℕ} {X : Fin n → ℝ} (s : GridSeq B G m k) (h : PartitionOn allowed B)
    (hf : Continuous f) (hG : 0 < G) (hn : 0 < n) {i : ℕ} (hi : i < m) {e e' : ℕ} (h1 : k i ≤ e)
    (h2 : e ≤ e') (h3 : e' ≤ k (i+1)) : fitErr f X B ((e:ℝ)/G) ((e':ℝ)/G) =
      binRate X G (k i) (k (i+1))*((e':ℝ)-e) - n*(gridTime f G e' - gridTime f G e) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlt := s.lt i hi
  have hq : (0:ℝ) < (k (i+1):ℝ)-k i := sub_pos.mpr (by exact_mod_cast hlt)
  have hle := grid_le G h2
  have hae : ∫ z in ((e:ℝ)/G)..((e':ℝ)/G), histogram X B z =
      ∫ _ in ((e:ℝ)/G)..((e':ℝ)/G), sampleHeight X ((k i:ℝ)/G) ((k (i+1):ℝ)/G) := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      ← integral_Ico_eq_integral_Ioc, ← integral_Ico_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ico fun z hz => ?_
    exact h.histogram_eq X (s.mem i hi) ⟨(grid_le G h1).trans hz.1, hz.2.trans_le (grid_le G h3)⟩
  have hint := hist_part h X (by positivity : (0:ℝ) ≤ (e:ℝ)/G) hle
    ((div_le_one hG').mpr (by
      have := s.le_of_le (show i+1 ≤ m by omega) le_rfl
      rw [s.last] at this
      exact_mod_cast h3.trans this))
  unfold fitErr binRate gridTime
  rw [intervalIntegral.integral_sub hint (hf.intervalIntegrable _ _), hae,
    intervalIntegral.integral_const, ← prim_sub hf, smul_eq_mul, sampleHeight,
    grid_mass X hlt.le, Nat.cast_sub (gridCum_mono X G hlt.le), Nat.cast_sub hlt.le]
  field_simp

/-- The bridge of a bin is minus the drift. -/
theorem bridge_drift_spot {n G : ℕ} {X : Fin n → ℝ} (s : GridSeq B G m k)
    (h : PartitionOn allowed B) (hG : 0 < G) (hn : 0 < n) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (hC : Counted f G X) {i : ℕ}
    (hi : i < m) (dir : Bool) {y : ℕ} (h0 : 0 < y) (hy : y < k (i+1)-k i) :
    bridge dir (binRate X G (k i) (k (i+1))) y (countIn (dirCell (gridTime f G) dir
      (if dir then k i else k (i+1)) 0 y) (times f X)) =
    -drift X B (((if dir then k i+y else k (i+1)-y : ℕ):ℝ)/G) := by
  have h1 := bridge_counted hC hn hG dir h0 hy
  unfold binRate
  rw [h1, drift, h.integral_eq_fittedCDF (fun j => (hX j).1.le) (s.mem i hi)
    ⟨grid_le G (by split <;> omega), grid_le G (by split <;> omega)⟩]
  ring

theorem bridge_drift (hf : PosDens f g lam) {n G : ℕ} {X : Fin n → ℝ} (s : GridSeq B G m k)
    (h : PartitionOn allowed B) (hG : 0 < G) (hn : 0 < n) (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) {i : ℕ}
    (hi : i < m) (dir : Bool) {y : ℕ} (h0 : 0 < y) (hy : y < k (i+1)-k i) :
    bridge dir (binRate X G (k i) (k (i+1))) y (countIn (dirCell (gridTime f G) dir
      (if dir then k i else k (i+1)) 0 y) (times f X)) =
    -drift X B (((if dir then k i+y else k (i+1)-y : ℕ):ℝ)/G) :=
  bridge_drift_spot s h hG hn hX (fun _ _ hab => gridTime_count hf X G hab) hi dir h0 hy

/-- The expected counts stay close to the chord for Q cells, if the window has little loss. -/
theorem rate_close {n G : ℕ} {X : Fin n → ℝ} (s : GridSeq B G m k) (h : PartitionOn allowed B)
    (hf : Continuous f) (hG : 0 < G) (hn : 0 < n) {i : ℕ} (hi : i < m) {c Q : ℕ} (h1 : k i ≤ c)
    (h2 : c+Q ≤ k (i+1)) (hs : c ∉ steepAt f X B G Q) {e e' : ℕ} (h3 : c ≤ e) (h4 : e ≤ e')
    (h5 : e' ≤ c+Q) (hQ : 0 < Q) :
    |binRate X G (k i) (k (i+1))*((e':ℝ)-e) - n*(gridTime f G e' - gridTime f G e)| ≤
      √((n:ℝ)/G)*√(Q:ℝ) := by
  have hkG : k (i+1) ≤ G := by
    have := s.le_of_le (show i+1 ≤ m by omega) le_rfl
    rwa [s.last] at this
  have h6 : (n:ℝ)*∑ j ∈ Finset.range Q, cellErr f X B G (c+j) ≤ 1 := by
    by_contra! hc
    exact hs (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hc⟩)
  have h7 := fitErr_sq (X := X) h hf hG (show c+Q ≤ G by omega) (grid_le G h3) (grid_le G h4)
    (grid_le G h5)
  rw [← fitErr_bin s h hf hG hn hi (h1.trans h3) h4 (h5.trans h2)]
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  refine h7.trans ?_
  calc _ ≤ (n:ℝ)/G*Q*1 := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := mul_one _

/-- The rewarded points of bin i, as distances from its left or right end. -/
def nearSet (d : Walker) (X : Fin d.n → ℝ) (w : Batch) (k : ℕ → ℕ) (dir : Bool) (i : ℕ) :
    Finset ℕ :=
  (Finset.range (k (i+1)-k i+1)).filter fun y => d.Q ≤ y ∧ 2*(y+d.Q) ≤ k (i+1)-k i ∧
    d.Near dir (if dir then k i else k (i+1)) (binRate X d.G (k i) (k (i+1))) y
      (countIn (dirCell d.τ dir (if dir then k i else k (i+1)) 0 y) w)

/-- Points within Q of an end or of the middle of bin i. -/
def edgeSet (Q : ℕ) (k : ℕ → ℕ) (i : ℕ) : Finset ℕ :=
  (Finset.range Q).image (fun t => k i+t) ∪ (Finset.range Q).image (fun t => k (i+1)-1-t) ∪
    (Finset.range (2*Q+2)).image (fun t => k i+(k (i+1)-k i)/2-Q+t)

theorem edgeSet_card {Q : ℕ} (hQ : 0 < Q) (k : ℕ → ℕ) (i : ℕ) : (edgeSet Q k i).card ≤ 6*Q := by
  unfold edgeSet
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_union_le ((Finset.range Q).image (fun t => k i+t))
    ((Finset.range Q).image (fun t => k (i+1)-1-t))
  have h2 := (Finset.card_image_le (s := Finset.range Q) (f := fun t => k i+t))
  have h3 := (Finset.card_image_le (s := Finset.range Q) (f := fun t => k (i+1)-1-t))
  have h4 := (Finset.card_image_le (s := Finset.range (2*Q+2))
    (f := fun t => k i+(k (i+1)-k i)/2-Q+t))
  rw [Finset.card_range] at h2 h3 h4
  omega

theorem edge_cases {Q e i : ℕ} {k : ℕ → ℕ} (h1 : k i ≤ e) (h2 : e < k (i+1))
    (h : e ∉ edgeSet Q k i) : k i+Q ≤ e ∧ e+Q < k (i+1) ∧
      (2*(e-k i+Q) ≤ k (i+1)-k i ∨ 2*(k (i+1)-e+Q) ≤ k (i+1)-k i) := by
  obtain ⟨h12, h3⟩ := not_or.mp (fun hh => h (Finset.mem_union.mpr hh))
  obtain ⟨h4, h5⟩ := not_or.mp (fun hh => h12 (Finset.mem_union.mpr hh))
  have k1 : k i+Q ≤ e := by
    by_contra hc
    exact h4 (Finset.mem_image.mpr ⟨e-k i, Finset.mem_range.mpr (by omega), by omega⟩)
  have k2 : e+Q < k (i+1) := by
    by_contra hc
    exact h5 (Finset.mem_image.mpr ⟨k (i+1)-1-e, Finset.mem_range.mpr (by omega), by omega⟩)
  refine ⟨k1, k2, ?_⟩
  by_contra! hc
  exact h3 (Finset.mem_image.mpr ⟨e-(k i+(k (i+1)-k i)/2-Q), Finset.mem_range.mpr (by omega),
    by omega⟩)

/-- One grid point with small drift. -/
theorem active_point_spot_at {v : ℝ} (hf : Dens f g) {d : Walker} (hd : d.GoodAt lam hi v) {a₀ b₀ : ℕ}
    (hτ : Agrees f d.G d.τ a₀ b₀) (hda : d.a = √((d.n:ℝ)/d.G)*√(d.Q:ℝ)) {X : Fin d.n → ℝ}
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hC : Counted f d.G X) (s : GridSeq B d.G m k)
    (h : PartitionOn allowed B) {i e : ℕ} (hi : i < m) (ha₀ : a₀ ≤ k i) (hb₀ : k (i+1) ≤ b₀)
    (h1 : k i ≤ e) (h2 : e < k (i+1)) (hE : e ∉ edgeSet d.Q k i)
    (h3 : e ∉ steepAt f X B d.G d.Q)
    (h4 : e ∉ (steepAt f X B d.G d.Q).image fun e => e+d.Q)
    (ha : |drift X B ((e:ℝ)/d.G)| ≤ d.a) :
    e-k i ∈ nearSet d X (times f X) k true i ∨ k (i+1)-e ∈ nearSet d X (times f X) k false i := by
  have hQ := hd.qpos
  have hG := hd.clock.gpos
  have hn := hd.clock.npos
  obtain ⟨k1, k2, k3⟩ := edge_cases h1 h2 hE
  rcases k3 with k3 | k3
  · refine Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, k3, ?_, ?_⟩)
    · have hb := bridge_drift_spot (f := f) s h hG hn hX hC hi true (y := e-k i)
        (by omega) (by omega)
      rw [hτ.cell ha₀ hb₀ true (Nat.zero_le _) (by omega) (by omega), hb, abs_neg]
      simp only [ite_true]
      rwa [show k i+(e-k i) = e by omega]
    · intro j hj
      have hr := rate_close s h hf.cont hG hn hi (c := e) (Q := d.Q) h1 (by omega) h3 (e := e)
        (e' := e+j) le_rfl (by omega) (by omega) hQ
      rw [← hda] at hr
      push_cast at hr
      rw [add_sub_cancel_left] at hr
      simp only [ite_true, dirRate]
      rwa [show k i+(e-k i+j) = e+j by omega, show k i+(e-k i) = e by omega,
        hτ (e+j) (by omega) (by omega), hτ e (by omega) (by omega)]
  · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, k3, ?_, ?_⟩)
    · have hb := bridge_drift_spot (f := f) s h hG hn hX hC hi false (y := k (i+1)-e)
        (by omega) (by omega)
      rw [hτ.cell ha₀ hb₀ false (Nat.zero_le _) (by omega) (by omega), hb, abs_neg]
      simp only [Bool.false_eq_true, ite_false]
      rwa [show k (i+1)-(k (i+1)-e) = e by omega]
    · intro j hj
      have hc : e-d.Q ∉ steepAt f X B d.G d.Q := fun hc =>
        h4 (Finset.mem_image.mpr ⟨e-d.Q, hc, by omega⟩)
      have hr := rate_close s h hf.cont hG hn hi (c := e-d.Q) (Q := d.Q) (by omega) (by omega) hc
        (e := e-j) (e' := e) (by omega) (by omega) (by omega) hQ
      rw [← hda, Nat.cast_sub (show j ≤ e by omega), sub_sub_cancel] at hr
      simp only [Bool.false_eq_true, ite_false, dirRate]
      rwa [show k (i+1)-(k (i+1)-e+j) = e-j by omega, show k (i+1)-(k (i+1)-e) = e by omega,
        hτ (e-j) (by omega) (by omega), hτ e (by omega) (by omega)]

theorem active_point_spot (hf : Dens f g) {d : Walker} (hd : d.Good lam hi) {a₀ b₀ : ℕ}
    (hτ : Agrees f d.G d.τ a₀ b₀) (hda : d.a = √((d.n:ℝ)/d.G)*√(d.Q:ℝ)) {X : Fin d.n → ℝ}
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hC : Counted f d.G X) (s : GridSeq B d.G m k)
    (h : PartitionOn allowed B) {i e : ℕ} (hi : i < m) (ha₀ : a₀ ≤ k i) (hb₀ : k (i+1) ≤ b₀)
    (h1 : k i ≤ e) (h2 : e < k (i+1)) (hE : e ∉ edgeSet d.Q k i)
    (h3 : e ∉ steepAt f X B d.G d.Q)
    (h4 : e ∉ (steepAt f X B d.G d.Q).image fun e => e+d.Q)
    (ha : |drift X B ((e:ℝ)/d.G)| ≤ d.a) :
    e-k i ∈ nearSet d X (times f X) k true i ∨ k (i+1)-e ∈ nearSet d X (times f X) k false i :=
  active_point_spot_at hf (hd.atHeight 0) hτ hda hX hC s h hi ha₀ hb₀ h1 h2 hE h3 h4 ha

theorem active_point (hf : PosDens f g lam) {d : Walker} (hd : d.Good lam hi)
    (hτ : d.τ = gridTime f d.G) (hda : d.a = √((d.n:ℝ)/d.G)*√(d.Q:ℝ)) {X : Fin d.n → ℝ}
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (s : GridSeq B d.G m k) (h : PartitionOn allowed B) {i e : ℕ}
    (hi : i < m) (h1 : k i ≤ e) (h2 : e < k (i+1)) (hE : e ∉ edgeSet d.Q k i)
    (h3 : e ∉ steepAt f X B d.G d.Q)
    (h4 : e ∉ (steepAt f X B d.G d.Q).image fun e => e+d.Q)
    (ha : |drift X B ((e:ℝ)/d.G)| ≤ d.a) :
    e-k i ∈ nearSet d X (times f X) k true i ∨ k (i+1)-e ∈ nearSet d X (times f X) k false i := by
  have hC : Counted f d.G X := fun a b hab => gridTime_count hf X d.G hab
  refine active_point_spot hf.toDens hd (a₀ := 0) (b₀ := d.G) (fun a _ _ => by rw [hτ]) hda hX
    hC s h hi (Nat.zero_le _) ?_ h1 h2 hE h3 h4 ha
  have := s.le_of_le (show i+1 ≤ m by omega) le_rfl
  rwa [s.last] at this

/-- `active_rewarded` for the bins between a₀ and b₀. -/
theorem active_rewarded_spot_at {v : ℝ} (hf : Dens f g) {d : Walker} (hd : d.GoodAt lam hi v) {a₀ b₀ : ℕ}
    (hτ : Agrees f d.G d.τ a₀ b₀) (hda : d.a = √((d.n:ℝ)/d.G)*√(d.Q:ℝ)) {X : Fin d.n → ℝ}
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hC : Counted f d.G X) (s : GridSeq B d.G m k)
    (h : PartitionOn allowed B) {p : ℕ → Prop} {N : ℕ → ℕ → Prop}
    (hN : ∀ i < m, ∀ e, p e → k i+d.Q ≤ e → e+d.Q ≤ k (i+1) →
      N (k i) (k (i+1)) ∧ a₀ ≤ k i ∧ k (i+1) ≤ b₀) :
    ((activeAt p X B d.G d.a).card:ℝ) ≤ rewarded d N X (times f X) m k true +
      rewarded d N X (times f X) m k false + 6*d.Q*m + 2*(d.Q*(d.n*lossOf f X B)) := by
  have hG := hd.clock.gpos
  have hQ := hd.qpos
  have hG' : (0:ℝ) < d.G := by exact_mod_cast hG
  let St := steepAt f X B d.G d.Q
  have hSt : (St.card:ℝ) ≤ d.Q*(d.n*lossOf f X B) := steepAt_card h hf.cont hG d.Q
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
    obtain ⟨hNi, ha₀, hb₀⟩ := hN i hi e hp k1 k2.le
    have hCe (dir) : C dir i = nearSet d X (times f X) k dir i := ite_eq_left hNi
    rcases active_point_spot_at hf hd hτ hda hX hC s h hi ha₀ hb₀ h1 h2 hnW hnS1 hnS2 he2 with h5 | h5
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

theorem active_rewarded_spot (hf : Dens f g) {d : Walker} (hd : d.Good lam hi) {a₀ b₀ : ℕ}
    (hτ : Agrees f d.G d.τ a₀ b₀) (hda : d.a = √((d.n:ℝ)/d.G)*√(d.Q:ℝ)) {X : Fin d.n → ℝ}
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hC : Counted f d.G X) (s : GridSeq B d.G m k)
    (h : PartitionOn allowed B) {p : ℕ → Prop} {N : ℕ → ℕ → Prop}
    (hN : ∀ i < m, ∀ e, p e → k i+d.Q ≤ e → e+d.Q ≤ k (i+1) →
      N (k i) (k (i+1)) ∧ a₀ ≤ k i ∧ k (i+1) ≤ b₀) :
    ((activeAt p X B d.G d.a).card:ℝ) ≤ rewarded d N X (times f X) m k true +
      rewarded d N X (times f X) m k false + 6*d.Q*m + 2*(d.Q*(d.n*lossOf f X B)) :=
  active_rewarded_spot_at hf (hd.atHeight 0) hτ hda hX hC s h hN

/-- **Grid points with small drift are rewarded**, up to the edges and the steep windows. -/
theorem active_rewarded (hf : PosDens f g lam) {d : Walker} (hd : d.Good lam hi)
    (hτ : d.τ = gridTime f d.G) (hda : d.a = √((d.n:ℝ)/d.G)*√(d.Q:ℝ)) {X : Fin d.n → ℝ}
    (hX : ∀ i, X i ∈ Ioo (0:ℝ) 1) (s : GridSeq B d.G m k) (h : PartitionOn allowed B)
    {p : ℕ → Prop} {N : ℕ → ℕ → Prop}
    (hN : ∀ i < m, ∀ e, p e → k i+d.Q ≤ e → e+d.Q ≤ k (i+1) → N (k i) (k (i+1))) :
    ((activeAt p X B d.G d.a).card:ℝ) ≤ rewarded d N X (times f X) m k true +
      rewarded d N X (times f X) m k false + 6*d.Q*m + 2*(d.Q*(d.n*lossOf f X B)) := by
  have hC : Counted f d.G X := fun a b hab => gridTime_count hf X d.G hab
  refine active_rewarded_spot hf.toDens hd (a₀ := 0) (b₀ := d.G) (fun a _ _ => by rw [hτ]) hda hX
    hC s h fun i hi e h1 h2 h3 => ⟨hN i hi e h1 h2 h3, Nat.zero_le _, ?_⟩
  have := s.le_of_le (show i+1 ≤ m by omega) le_rfl
  rwa [s.last] at this

end OracleCount.GridH1
