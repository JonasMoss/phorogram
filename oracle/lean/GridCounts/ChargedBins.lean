module

public import GridCounts.HalfBin
public import GridCounts.Tree
public import GridCounts.Levels

/-! The number of charged grid points in the bins of a minimizer. Up to one
variable of logarithmic mean per phase, it is at most a constant times Q times
the number of bins plus the sum of the levels. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount

/-- Charged points in one half of a bin, away from its ends and its middle. -/
def halfCharged (d : WalkData) (dir : Bool) (o q : ℕ) (v : ℝ) (w : Batch) : ℕ :=
  ((Finset.range (q+1)).filter fun y => d.Q ≤ y ∧ 2*(y+d.Q) ≤ q ∧
    Charged d.n d.G d.Q d.a dir o v y (countIn (stepCell d.G dir o 0 y) w)).card

def phaseCharged (d : WalkData) (φ : ℕ) (dir : Bool) (o q : ℕ) (v : ℝ) (w : Batch) : ℕ :=
  ((Finset.range ((q/2-(φ+d.Q))/d.Q)).filter fun j =>
    Charged d.n d.G d.Q d.a dir o v (φ+d.Q+j*d.Q) (countIn (stepCell d.G dir o 0 (φ+d.Q+j*d.Q)) w)).card

theorem halfCharged_le {d : WalkData} (hQ : 0 < d.Q) (dir : Bool) (o q : ℕ) (v : ℝ) (w : Batch) :
    halfCharged d dir o q v w ≤ ∑ φ ∈ Finset.range d.Q, phaseCharged d φ dir o q v w := by
  unfold halfCharged phaseCharged
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun y => ⟨y%d.Q,y/d.Q-1⟩) ?_ ?_
  · intro y hy
    obtain ⟨_,h1,h2,h3⟩ := Finset.mem_filter.mp hy
    have h4 := Nat.div_add_mod y d.Q
    have h5 : 1 ≤ y/d.Q := (Nat.one_le_div_iff hQ).mpr h1
    have e : y%d.Q+d.Q+(y/d.Q-1)*d.Q = y := by
      obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le h5
      rw [hb,Nat.add_sub_cancel_left]
      rw [hb] at h4
      linarith
    refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hQ),
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_⟩⟩)
    · change y/d.Q-1 < (q/2-(y%d.Q+d.Q))/d.Q
      rw [← Nat.add_one_le_iff,Nat.le_div_iff_mul_le hQ,add_mul,one_mul]
      omega
    · change Charged _ _ _ _ _ _ _ (y%d.Q+d.Q+(y/d.Q-1)*d.Q) _
      rw [e]; exact h3
  · intro y hy y' hy' h
    have h1 := (Finset.mem_filter.mp hy).2.1
    have h2 := (Finset.mem_filter.mp hy').2.1
    simp only [Sigma.mk.injEq,heq_eq_eq] at h
    have h3 : 1 ≤ y/d.Q := (Nat.one_le_div_iff hQ).mpr h1
    have h4 : 1 ≤ y'/d.Q := (Nat.one_le_div_iff hQ).mpr h2
    rw [← Nat.div_add_mod y d.Q,← Nat.div_add_mod y' d.Q,h.1,show y/d.Q = y'/d.Q by omega]

def lowerStep (d : WalkData) (φ : ℕ) (dir : Bool) (ρ κ : ℝ) (K : ℕ) : ChainStep where
  next P Q := (Finset.range (d.G+1) ×ˢ Finset.range (d.n+1)).filter
    (fun R => Q.1 < R.1 ∧ Mergeable ρ P Q R)
  weight P _ R := ENNReal.ofReal (κ*(1/16:ℝ)^(lvl d.Q K P.1 R.1))
  bin P R w := if P.2 ≤ R.2 then
    halfBin d φ dir (if dir then P.1 else R.1) (R.1-P.1) (R.2-P.2) w else 0

theorem stepCell_bin (G : ℕ) (dir : Bool) {a b : ℕ} (hab : a ≤ b) :
    stepCell G dir (if dir then a else b) 0 (b-a) = gridCell G a b := by
  cases dir
  · change gridCell G (b-(b-a)) (b-0) = _
    rw [Nat.sub_sub_self hab,Nat.sub_zero]
  · change gridCell G (a+0) (a+(b-a)) = _
    rw [Nat.add_sub_cancel' hab,Nat.add_zero]

theorem lowerStep_bounded : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ (d : WalkData), d.Good → ∀ (φ K : ℕ) (dir : Bool),
    d.G ≤ d.Q*2^K →
    2*(√((d.n:ℝ)/d.G)/d.G)*(√(d.Q:ℝ)*d.Q*d.Q) + 3*√(d.Q:ℝ)/√((d.n:ℝ)/d.G) ≤ 40 →
    ∃ ω : ℕ × ℕ → ℕ × ℕ → ℝ≥0∞, (∀ P R, ω P R ≤ 1) ∧
      (lowerStep d φ dir ((d.n:ℝ)/d.G^2) κ K).Bounded d.G d.n ω := by
  obtain ⟨C,hC,hbin⟩ := halfBin_mean
  have hC0 : 0 < C := by linarith
  refine ⟨1/(40*C),by positivity,(div_le_one (by positivity)).mpr (by linarith),?_⟩
  intro d hd φ K dir hK hb
  have hG' : (0:ℝ) < d.G := by exact_mod_cast hd.gpos
  have hn' : (0:ℝ) < d.n := by exact_mod_cast hd.npos
  refine ⟨fun Q R => min 1 (ENNReal.ofReal (C/(√((d.n:ℝ)/d.G)*√((R.1:ℝ)-Q.1)))),
    fun _ _ => min_le_left _ _,?_,?_,?_,?_⟩
  · intro P Q R hR
    obtain ⟨h1,h2,_⟩ := Finset.mem_filter.mp hR
    exact ⟨h2,Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp h1).1)⟩
  · intro P R
    change Measurable[regionField (gridCell d.G P.1 R.1)] fun w => if P.2 ≤ R.2 then
      halfBin d φ dir (if dir then P.1 else R.1) (R.1-P.1) (R.2-P.2) w else 0
    split
    · rcases le_total P.1 R.1 with h|h
      · have h1 := halfBin_measurable (d := d) φ dir (if dir then P.1 else R.1) (R.1-P.1) (R.2-P.2)
        rwa [stepCell_bin d.G dir h] at h1
      · have h1 := halfBin_measurable (d := d) φ dir (if dir then P.1 else R.1) (R.1-P.1) (R.2-P.2)
        refine h1.mono (region_mono (measurableSet_stepCell _ _ _ _ _) (measurableSet_gridCell _ _ _) ?_) le_rfl
        have he : stepCell d.G dir (if dir then P.1 else R.1) 0 (R.1-P.1) = ∅ := by
          rw [Nat.sub_eq_zero_of_le h]
          unfold stepCell gridCell
          cases dir <;> simp
        rw [he]; exact empty_subset _
    · exact measurable_const
  · intro P R h1 h2
    change ∫⁻ w, (if P.2 ≤ R.2 then
      halfBin d φ dir (if dir then P.1 else R.1) (R.1-P.1) (R.2-P.2) w else 0)
        ∂poissonSample uniformTime d.n ≤ _
    split
    · have hf : Fits d.G dir (if dir then P.1 else R.1) (R.1-P.1) := by
        cases dir
        · exact ⟨Nat.sub_le _ _,h2⟩
        · change P.1+(R.1-P.1) ≤ d.G; omega
      have h := hbin d hd φ dir (if dir then P.1 else R.1) (R.1-P.1) (R.2-P.2) (by omega) hf
      rwa [Nat.cast_sub h1.le] at h
    · simp
  · intro P Q hP _
    have h := step_sum (Q₀ := d.Q) (K := K) (G := d.G) (n := d.n) (s := √((d.n:ℝ)/d.G)) (C := C)
      (κ := 1/(40*C)) (ρ := (d.n:ℝ)/d.G^2) hd.qpos hd.gpos hK (sqrt_pos.mpr (by positivity))
      (by linarith) (by positivity) (by rw [sq_sqrt (by positivity)]; field_simp)
      (by
        have e : 1/(40*C)*C = 1/40 := by field_simp
        rw [e]; linarith) P Q hP
    calc _ ≤ ∑ R ∈ (Finset.range (d.G+1) ×ˢ Finset.range (d.n+1)).filter
          (fun R => Q.1 < R.1 ∧ Mergeable ((d.n:ℝ)/d.G^2) P Q R),
          ENNReal.ofReal (1/(40*C)*(1/16:ℝ)^(lvl d.Q K P.1 R.1) *
            (C/(√((d.n:ℝ)/d.G)*√((R.1:ℝ)-Q.1)))) := by
          refine Finset.sum_le_sum fun R _ => ?_
          rw [ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_right (min_le_right _ _) _
      _ = ENNReal.ofReal (∑ R ∈ (Finset.range (d.G+1) ×ˢ Finset.range (d.n+1)).filter
          (fun R => Q.1 < R.1 ∧ Mergeable ((d.n:ℝ)/d.G^2) P Q R),
          1/(40*C)*(1/16:ℝ)^(lvl d.Q K P.1 R.1) * (C/(√((d.n:ℝ)/d.G)*√((R.1:ℝ)-Q.1)))) :=
        (ENNReal.ofReal_sum_of_nonneg fun R _ => by positivity).symm
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal h
      _ = 1 := ENNReal.ofReal_one

end OracleCount
