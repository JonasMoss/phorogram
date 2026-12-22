module

public import GridCounts.Walk

/-! The product of the rewards along half a bin, times the indicator of the
count of the whole bin. The far half is independent and keeps the count spread
out, so the mean is at most C/√(expected count). -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount

structure WalkData where
  n : ℕ
  G : ℕ
  Q : ℕ
  a : ℝ
  h : ℝ
  c : ℝ≥0∞

variable (d : WalkData)

/-- i rewarded blocks from distance y, then the rest of the bin of q cells. -/
def walk (dir : Bool) (o q k : ℕ) (v : ℝ) : ℕ → ℕ → ℕ → Batch → ℝ≥0∞
  | 0, y, U, w => if U + countIn (stepCell d.G dir o y q) w = k then 1 else 0
  | i+1, y, U, w => reward d.n d.G d.Q d.a d.h d.c dir o v y U w *
      walk dir o q k v i (y+d.Q) (U + countIn (stepCell d.G dir o y (y+d.Q)) w) w

/-- The scale at which every reward has mean at most one. -/
structure WalkData.Good : Prop where
  npos : 0 < d.n
  gpos : 0 < d.G
  qpos : 0 < d.Q
  one : 1 ≤ d.c
  mean : ∀ (dir : Bool) (o y z U : ℕ) (v : ℝ), y+d.Q ≤ z → Fits d.G dir o z →
    ∫⁻ w, reward d.n d.G d.Q d.a d.h d.c dir o v y U w ∂poissonSample uniformTime d.n ≤ 1

variable {d}

theorem walk_measurable (dir : Bool) (o q k : ℕ) (v : ℝ) (i y U : ℕ) (hy : y+i*d.Q ≤ q) :
    Measurable[regionField (stepCell d.G dir o y q)] (walk d dir o q k v i y U) := by
  induction i generalizing y U with
  | zero =>
    refine Measurable.ite ?_ measurable_const measurable_const
    exact region_count (measurableSet_stepCell _ _ _ _ _) (measurableSet_stepCell _ _ _ _ _) Subset.rfl
      (MeasurableSet.of_discrete (s := {x : ℕ | U+x = k}))
  | succ i ih =>
    have hy' : y+d.Q+i*d.Q ≤ q := by rw [add_mul,one_mul] at hy; omega
    have hy2 : y+d.Q ≤ q := by omega
    exact (region_step 1 (measurableSet_stepCell _ _ _ _ _) (measurableSet_stepCell _ _ _ _ _)
      (measurableSet_stepCell _ _ _ _ _) (measurableSet_stepCell d.G dir o y (y+d.Q))
      (stepCell_disjoint le_rfl) Subset.rfl (stepCell_subset le_rfl hy2) (stepCell_subset (by omega) le_rfl)
      (reward_measurable d.n d.G d.Q d.a d.h d.c dir o v y U)
      (g := fun x => walk d dir o q k v i (y+d.Q) (U+x)) (fun x => ih _ _ hy')).1

theorem walk_mean (hd : d.Good) (dir : Bool) (o q k : ℕ) (v : ℝ) (hf : Fits d.G dir o q) (Y : ℕ) (hYq : Y ≤ q)
    (ω : ℝ≥0∞) (hω : ∀ x : ℕ, (poissonSample uniformTime d.n) {w | countIn (stepCell d.G dir o Y q) w = x} ≤ ω)
    (i y U : ℕ) (hy : y+i*d.Q = Y) :
    ∫⁻ w, walk d dir o q k v i y U w ∂poissonSample uniformTime d.n ≤ ω := by
  induction i generalizing y U with
  | zero =>
    have hyY : y = Y := by simpa using hy
    subst hyY
    have hm : MeasurableSet {w | countIn (stepCell d.G dir o y q) w = k-U} :=
      measurable_countIn (measurableSet_stepCell _ _ _ _ _) (measurableSet_singleton _)
    refine le_trans ?_ (hω (k-U))
    refine le_trans (lintegral_mono (g := {w | countIn (stepCell d.G dir o y q) w = k-U}.indicator 1)
      fun w => ?_) (lintegral_indicator_one hm).le
    change (if U + countIn (stepCell d.G dir o y q) w = k then (1:ℝ≥0∞) else 0) ≤ _
    split
    · next h =>
      have h' : w ∈ {w | countIn (stepCell d.G dir o y q) w = k-U} := by
        change countIn _ w = _; omega
      rw [indicator_of_mem h']; rfl
    · exact zero_le
  | succ i ih =>
    have hy' : y+d.Q+i*d.Q = Y := by rw [add_mul,one_mul] at hy; omega
    have hy2 : y+d.Q ≤ q := by omega
    refine ((region_step d.n (measurableSet_stepCell _ _ _ _ _) (measurableSet_stepCell _ _ _ _ _)
      (measurableSet_stepCell _ _ _ _ _) (measurableSet_stepCell d.G dir o y (y+d.Q))
      (stepCell_disjoint le_rfl) Subset.rfl (stepCell_subset le_rfl hy2) (stepCell_subset (by omega) le_rfl)
      (reward_measurable d.n d.G d.Q d.a d.h d.c dir o v y U)
      (g := fun x => walk d dir o q k v i (y+d.Q) (U+x))
      (fun x => walk_measurable dir o q k v i _ _ (by omega))).2 ω fun x => ih _ _ hy').trans ?_
    calc _ ≤ 1*ω := mul_le_mul_left (hd.mean dir o y q U v hy2 hf) _
      _ = ω := one_mul _

/-- Half of a bin of q cells with total count k, blocks at distances φ+Q, φ+2Q, … -/
def halfBin (d : WalkData) (φ : ℕ) (dir : Bool) (o q k : ℕ) (w : Batch) : ℝ≥0∞ :=
  if 2*(φ+d.Q) ≤ q then
    walk d dir o q k ((k:ℝ)/q) ((q/2-(φ+d.Q))/d.Q) (φ+d.Q) (countIn (stepCell d.G dir o 0 (φ+d.Q)) w) w
  else if countIn (stepCell d.G dir o 0 q) w = k then 1 else 0

private theorem half_steps {φ Q q : ℕ} (h : 2*(φ+Q) ≤ q) : 2*(φ+Q+(q/2-(φ+Q))/Q*Q) ≤ q := by
  have := Nat.div_mul_le_self (q/2-(φ+Q)) Q
  omega

theorem halfBin_measurable (φ : ℕ) (dir : Bool) (o q k : ℕ) :
    Measurable[regionField (stepCell d.G dir o 0 q)] (halfBin d φ dir o q k) := by
  unfold halfBin
  split
  · next h =>
    have hs := half_steps h
    have h1 := (region_step 1 (f := fun _ => 1) (measurableSet_stepCell d.G dir o 0 (φ+d.Q))
      (measurableSet_stepCell d.G dir o (φ+d.Q) q) (measurableSet_stepCell d.G dir o 0 q)
      (measurableSet_stepCell d.G dir o 0 (φ+d.Q))
      (stepCell_disjoint le_rfl) Subset.rfl (stepCell_subset le_rfl (by omega)) (stepCell_subset (by omega) le_rfl)
      measurable_const (g := fun x => walk d dir o q k ((k:ℝ)/q) ((q/2-(φ+d.Q))/d.Q) (φ+d.Q) x)
      (fun x => walk_measurable dir o q k _ _ _ _ (by omega))).1
    simpa only [one_mul] using h1
  · refine Measurable.ite ?_ measurable_const measurable_const
    exact region_count (measurableSet_stepCell _ _ _ _ _) (measurableSet_stepCell _ _ _ _ _) Subset.rfl
      (measurableSet_singleton k)

theorem halfBin_mean : ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : WalkData), d.Good → ∀ (φ : ℕ) (dir : Bool) (o q k : ℕ),
    0 < q → Fits d.G dir o q →
    ∫⁻ w, halfBin d φ dir o q k w ∂poissonSample uniformTime d.n ≤
      min 1 (ENNReal.ofReal (C/(√((d.n:ℝ)/d.G)*√(q:ℝ)))) := by
  obtain ⟨C,hC,hatom⟩ := stepCell_atom
  refine ⟨2*C,by linarith,fun d hd φ dir o q k hq hf => ?_⟩
  have hn' : (0:ℝ) < d.n := by exact_mod_cast hd.npos
  have hG' : (0:ℝ) < d.G := by exact_mod_cast hd.gpos
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  set ω := min 1 (ENNReal.ofReal (2*C/(√((d.n:ℝ)/d.G)*√(q:ℝ))))
  have key (Y : ℕ) (hY : 2*Y ≤ q) (x : ℕ) :
      (poissonSample uniformTime d.n) {w | countIn (stepCell d.G dir o Y q) w = x} ≤ ω := by
    refine le_min prob_le_one ?_
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    refine (hatom d.n d.G dir o Y q q hd.npos hd.gpos (by omega) le_rfl hf x).trans ?_
    have h1 : (q:ℝ)/4 ≤ (q:ℝ)-Y := by
      have : (2:ℝ)*Y ≤ q := by exact_mod_cast hY
      linarith
    have h2 : √(q:ℝ)/2 ≤ √((q:ℝ)-Y) := by
      apply le_sqrt_of_sq_le
      rw [div_pow,sq_sqrt hq'.le]; linarith
    have h3 : 0 < √(q:ℝ) := by positivity
    have h4 : 0 < √((d.n:ℝ)/d.G) := by positivity
    rw [div_le_div_iff₀ (mul_pos h4 (by linarith)) (by positivity)]
    have h5 : C*√((d.n:ℝ)/d.G)*(√(q:ℝ)/2) ≤ C*√((d.n:ℝ)/d.G)*√((q:ℝ)-Y) := by gcongr
    nlinarith
  unfold halfBin
  split
  · next h =>
    have hs := half_steps h
    have h1 := (region_step d.n (f := fun _ => 1) (measurableSet_stepCell d.G dir o 0 (φ+d.Q))
      (measurableSet_stepCell d.G dir o (φ+d.Q) q) (measurableSet_stepCell d.G dir o 0 q)
      (measurableSet_stepCell d.G dir o 0 (φ+d.Q))
      (stepCell_disjoint le_rfl) Subset.rfl (stepCell_subset le_rfl (by omega)) (stepCell_subset (by omega) le_rfl)
      measurable_const (g := fun x => walk d dir o q k ((k:ℝ)/q) ((q/2-(φ+d.Q))/d.Q) (φ+d.Q) x)
      (fun x => walk_measurable dir o q k _ _ _ _ (by omega))).2 ω fun x =>
        walk_mean hd dir o q k _ hf (φ+d.Q+(q/2-(φ+d.Q))/d.Q*d.Q) (by omega) ω (key _ hs) _ _ _ rfl
    simpa only [one_mul,lintegral_one,measure_univ] using h1
  · have hm : MeasurableSet {w | countIn (stepCell d.G dir o 0 q) w = k} :=
      measurable_countIn (measurableSet_stepCell _ _ _ _ _) (measurableSet_singleton _)
    have e : (fun w => if countIn (stepCell d.G dir o 0 q) w = k then (1:ℝ≥0∞) else 0) =
        {w | countIn (stepCell d.G dir o 0 q) w = k}.indicator (fun _ => 1) := by
      ext w; simp [indicator]
    rw [e,lintegral_indicator_const hm,one_mul]
    exact key 0 (by omega) k

/-- Along a bin without profitable splits every reward is collected. -/
theorem walk_value {dir : Bool} {o q k : ℕ} {v : ℝ} {w : Batch}
    (hk : countIn (stepCell d.G dir o 0 q) w = k)
    (hsafe : ∀ y, d.Q ≤ y → y+d.Q ≤ q → 2*y ≤ q →
      ¬ (0 < bridge dir v y (countIn (stepCell d.G dir o 0 y) w) ∧
        bridge dir v y (countIn (stepCell d.G dir o 0 y) w) < d.h)) (hQ : 0 < d.Q)
    (i y : ℕ) (hy : d.Q ≤ y) (hyq : 2*(y+i*d.Q) ≤ q) :
    walk d dir o q k v i y (countIn (stepCell d.G dir o 0 y) w) w =
      d.c^((Finset.range i).filter fun j =>
        Charged d.n d.G d.Q d.a dir o v (y+j*d.Q) (countIn (stepCell d.G dir o 0 (y+j*d.Q)) w)).card := by
  induction i generalizing y with
  | zero =>
    have h := stepCell_split (G := d.G) (dir := dir) (o := o) (Nat.zero_le y) (show y ≤ q by omega) w
    simp only [walk,Finset.range_zero,Finset.filter_empty,Finset.card_empty,pow_zero]
    exact ite_eq_left (by omega)
  | succ i ih =>
    rw [add_mul,one_mul] at hyq
    have h := stepCell_split (G := d.G) (dir := dir) (o := o) (Nat.zero_le y) (show y ≤ y+d.Q by omega) w
    have ih' := ih (y+d.Q) (by omega) (by omega)
    rw [walk,← h,ih']
    have hav : Avoids d.G d.Q d.h dir o v y (countIn (stepCell d.G dir o 0 y) w) w := by
      intro t ht
      have ht' := Finset.mem_Ioc.mp ht
      have h2 := stepCell_split (G := d.G) (dir := dir) (o := o) (Nat.zero_le y) (show y ≤ y+t by omega) w
      rw [← h2]
      exact hsafe (y+t) (by omega) (by omega) (by omega)
    have hcard : ((Finset.range (i+1)).filter fun j =>
        Charged d.n d.G d.Q d.a dir o v (y+j*d.Q) (countIn (stepCell d.G dir o 0 (y+j*d.Q)) w)).card =
        ((Finset.range i).filter fun j =>
          Charged d.n d.G d.Q d.a dir o v (y+d.Q+j*d.Q) (countIn (stepCell d.G dir o 0 (y+d.Q+j*d.Q)) w)).card +
        (if Charged d.n d.G d.Q d.a dir o v y (countIn (stepCell d.G dir o 0 y) w) then 1 else 0) := by
      rw [Finset.card_filter,Finset.sum_range_succ',Finset.card_filter]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [show y+(j+1)*d.Q = y+d.Q+j*d.Q by ring]
      · rw [Nat.zero_mul,Nat.add_zero]
    rw [hcard,reward]
    split
    · rw [pow_succ,mul_comm]
    · rw [one_mul,Nat.add_zero]

end OracleCount
