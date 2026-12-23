module

public import GridCounts.HalfBin

/-! Half a bin with rewards only when the height of the bin is admissible. The
height is fixed by the ends and the count of the bin, so the choice does not
depend on the walk inside the bin. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridFine

/-- Every reward has mean at most one in bins of admissible height. -/
structure FineGood (d : WalkData) (ok : ℝ → Prop) : Prop where
  npos : 0 < d.n
  gpos : 0 < d.G
  qpos : 0 < d.Q
  one : 1 ≤ d.c
  mean : ∀ (dir : Bool) (o y z U : ℕ) (v : ℝ), ok v → y+d.Q ≤ z → Fits d.G dir o z →
    ∫⁻ w, reward d.n d.G d.Q d.a d.h d.c dir o v y U w ∂poissonSample uniformTime d.n ≤ 1

variable {d : WalkData}

theorem fine_walk_mean {ok : ℝ → Prop} (hd : FineGood d ok) (dir : Bool) (o q k : ℕ) (v : ℝ)
    (hv : ok v) (hf : Fits d.G dir o q) (Y : ℕ) (hYq : Y ≤ q)
    (ω : ℝ≥0∞) (hω : ∀ x : ℕ, (poissonSample uniformTime d.n)
        {w | countIn (stepCell d.G dir o Y q) w = x} ≤ ω)
    (i y U : ℕ) (hy : y+i*d.Q = Y) :
    ∫⁻ w, walk d dir o q k v i y U w ∂poissonSample uniformTime d.n ≤ ω := by
  induction i generalizing y U with
  | zero =>
    have hyY : y = Y := by simpa using hy
    subst hyY
    have hm : MeasurableSet {w | countIn (stepCell d.G dir o y q) w = k-U} :=
      measurable_countIn (measurableSet_stepCell _ _ _ _ _) (measurableSet_singleton _)
    refine le_trans ?_ (hω (k-U))
    refine le_trans (lintegral_mono (g := {w | countIn (stepCell d.G dir o y q) w = k-U}.indicator
        1)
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
      (stepCell_disjoint le_rfl) Subset.rfl (stepCell_subset le_rfl hy2)
          (stepCell_subset (by omega) le_rfl)
      (reward_measurable d.n d.G d.Q d.a d.h d.c dir o v y U)
      (g := fun x => walk d dir o q k v i (y+d.Q) (U+x))
      (fun x => walk_measurable dir o q k v i _ _ (by omega))).2 ω fun x => ih _ _ hy').trans ?_
    calc _ ≤ 1*ω := mul_le_mul_left (hd.mean dir o y q U v hv hy2 hf) _
      _ = ω := one_mul _

/-- The rewarded half bin if the height k/q is admissible, else the plain count. -/
def fineBin (d : WalkData) (ok : ℝ → Prop) (φ : ℕ) (dir : Bool) (o q k : ℕ) (w : Batch) : ℝ≥0∞ :=
  if ok ((k:ℝ)/q) then halfBin d φ dir o q k w
  else if countIn (stepCell d.G dir o 0 q) w = k then 1 else 0

private theorem half_steps {φ Q q : ℕ} (h : 2*(φ+Q) ≤ q) : 2*(φ+Q+(q/2-(φ+Q))/Q*Q) ≤ q := by
  have := Nat.div_mul_le_self (q/2-(φ+Q)) Q
  omega

theorem fineBin_measurable (ok : ℝ → Prop) (φ : ℕ) (dir : Bool) (o q k : ℕ) :
    Measurable[regionField (stepCell d.G dir o 0 q)] (fineBin d ok φ dir o q k) := by
  unfold fineBin
  split
  · exact halfBin_measurable φ dir o q k
  · refine Measurable.ite ?_ measurable_const measurable_const
    exact region_count (measurableSet_stepCell _ _ _ _ _) (measurableSet_stepCell _ _ _ _ _)
      Subset.rfl (measurableSet_singleton k)

theorem fineBin_mean : ∃ C : ℝ, 1 ≤ C ∧ ∀ (d : WalkData) (ok : ℝ → Prop), FineGood d ok →
    ∀ (φ : ℕ) (dir : Bool) (o q k : ℕ),
    0 < q → Fits d.G dir o q →
    ∫⁻ w, fineBin d ok φ dir o q k w ∂poissonSample uniformTime d.n ≤
      min 1 (ENNReal.ofReal (C/(√((d.n:ℝ)/d.G)*√(q:ℝ)))) := by
  obtain ⟨C,hC,hatom⟩ := stepCell_atom
  refine ⟨2*C,by linarith,fun d ok hd φ dir o q k hq hf => ?_⟩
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
  have hplain : ∫⁻ w, (if countIn (stepCell d.G dir o 0 q) w = k then (1:ℝ≥0∞) else 0)
      ∂poissonSample uniformTime d.n ≤ ω := by
    have hm : MeasurableSet {w | countIn (stepCell d.G dir o 0 q) w = k} :=
      measurable_countIn (measurableSet_stepCell _ _ _ _ _) (measurableSet_singleton _)
    have e : (fun w => if countIn (stepCell d.G dir o 0 q) w = k then (1:ℝ≥0∞) else 0) =
        {w | countIn (stepCell d.G dir o 0 q) w = k}.indicator (fun _ => 1) := by
      ext w; simp [indicator]
    rw [e,lintegral_indicator_const hm,one_mul]
    exact key 0 (by omega) k
  unfold fineBin
  split
  · next hv =>
    unfold halfBin
    split
    · next h =>
      have hs := half_steps h
      have h1 := (region_step d.n (f := fun _ => 1) (measurableSet_stepCell d.G dir o 0 (φ+d.Q))
        (measurableSet_stepCell d.G dir o (φ+d.Q) q) (measurableSet_stepCell d.G dir o 0 q)
        (measurableSet_stepCell d.G dir o 0 (φ+d.Q))
        (stepCell_disjoint le_rfl) Subset.rfl (stepCell_subset le_rfl (by omega))
            (stepCell_subset (by omega) le_rfl)
        measurable_const (g := fun x => walk d dir o q k ((k:ℝ)/q) ((q/2-(φ+d.Q))/d.Q) (φ+d.Q) x)
        (fun x => walk_measurable dir o q k _ _ _ _ (by omega))).2 ω fun x =>
          fine_walk_mean hd dir o q k _ hv hf (φ+d.Q+(q/2-(φ+d.Q))/d.Q*d.Q) (by omega) ω (key _ hs)
              _ _ _ rfl
      simpa only [one_mul,lintegral_one,measure_univ] using h1
    · exact hplain
  · exact hplain

end OracleCount.GridFine
