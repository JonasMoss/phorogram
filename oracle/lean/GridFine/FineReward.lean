module

public import GridFine.AvoidPoints
public import GridFine.HeightSum
public import GridCounts.Walk

/-! Lemma D3. In a bin whose height is not bad, the next Q cells after a
charged point contain a profitable split with probability bounded below. So the
rewards of GridCounts.Walk have mean at most one there. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridFine

/-- The sign of the height seen from the two ends of a bin. -/
def turn (dir : Bool) (v : ℝ) : ℝ := if dir then v else -v

/-- Cells of the window at which v e mod 1 is in the right strip. -/
def sites (h : ℝ) (dir : Bool) (v : ℝ) (y Q : ℕ) : Finset ℕ :=
  (Finset.Ioc (Q/2) Q).filter fun i =>
    0 < Int.fract (turn dir v*((y+i:ℕ):ℝ)) ∧ Int.fract (turn dir v*((y+i:ℕ):ℝ)) < h

/-- The count that puts the bridge into the strip at a site. -/
def siteCount (dir : Bool) (v : ℝ) (y i : ℕ) : ℤ :=
  if dir then ⌊v*((y+i:ℕ):ℝ)⌋ else -⌊-v*((y+i:ℕ):ℝ)⌋

theorem sites_card {h v : ℝ} {Q : ℕ} (hh0 : 0 < h) (hh : h ≤ 1/4) (hQ : 32 ≤ h*Q)
    (hv : 16 ≤ v*Q) (hb : ¬ BadHeight h Q v) (dir : Bool) (y : ℕ) :
    h*Q/100 ≤ ((sites h dir v y Q).card:ℝ) := by
  have h1 := height_hits (N := Q-Q/2) hh0 hh hQ hv hb ((y+Q/2+1:ℕ):ℤ)
    (by exact_mod_cast (by omega : Q ≤ 2*(Q-Q/2)))
  have h2 : hits h (turn dir v) ((y+Q/2+1:ℕ):ℤ) (Q-Q/2:ℕ) ⊆
      (sites h dir v y Q).image fun i => ((y+i:ℕ):ℤ) := by
    intro x hx
    obtain ⟨h3,h4⟩ := Finset.mem_filter.mp hx
    obtain ⟨h5,h6⟩ := Finset.mem_Ico.mp h3
    have e : ((y+(x-y).toNat:ℕ):ℤ) = x := by push_cast; omega
    refine Finset.mem_image.mpr ⟨(x-y).toNat,Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩,e⟩
    have e' : ((y+(x-y).toNat:ℕ):ℝ) = (x:ℝ) := by exact_mod_cast e
    rw [e']; exact h4
  have h3 := Nat.cast_le (α := ℝ).mpr ((Finset.card_le_card h2).trans Finset.card_image_le)
  refine le_trans ?_ h3
  cases dir
  · exact h1.2
  · exact h1.1

/-- Two sites differ by a multiple of v close to an integer. -/
theorem sites_close {h v : ℝ} {dir : Bool} {y Q i j : ℕ} (hi : i ∈ sites h dir v y Q)
    (hj : j ∈ sites h dir v y Q) (hij : i < j) : Close h v (j-i) := by
  obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hi
  obtain ⟨_,h3,h4⟩ := Finset.mem_filter.mp hj
  have e1 := Int.floor_add_fract (turn dir v*((y+i:ℕ):ℝ))
  have e2 := Int.floor_add_fract (turn dir v*((y+j:ℕ):ℝ))
  set a := ⌊turn dir v*((y+i:ℕ):ℝ)⌋
  set b := ⌊turn dir v*((y+j:ℕ):ℝ)⌋
  have e : turn dir v*((j-i:ℕ):ℝ) - ((b-a:ℤ):ℝ) =
      Int.fract (turn dir v*((y+j:ℕ):ℝ))-Int.fract (turn dir v*((y+i:ℕ):ℝ)) := by
    rw [Nat.cast_sub hij.le]
    push_cast at e1 e2 ⊢
    linarith
  have h5 : |turn dir v*((j-i:ℕ):ℝ) - ((b-a:ℤ):ℝ)| < h := by
    rw [e,abs_lt]; constructor <;> linarith
  cases dir
  · refine ⟨-(b-a),?_⟩
    have e3 : v*((j-i:ℕ):ℝ)-((-(b-a):ℤ):ℝ) = -(turn false v*((j-i:ℕ):ℝ) - ((b-a:ℤ):ℝ)) := by
      unfold turn; push_cast; ring
    rw [e3,abs_neg]; exact h5
  · exact ⟨b-a,h5⟩

theorem sites_crowd {h v ν : ℝ} {Q : ℕ} (hh0 : 0 < h) (hh : h ≤ 1/4) (hν : 0 < ν) (hv0 : 0 < v)
    (hμ : 1 ≤ h*√((Q:ℝ)/ν)) (hb : ¬ BadHeight h Q v)
    (hsmall : v ≤ h/4 → h/v ≤ h*√((Q:ℝ)/ν)) (dir : Bool) (y : ℕ) {i : ℕ}
    (hi : i ∈ sites h dir v y Q) :
    ∑ j ∈ (sites h dir v y Q).filter (fun j => i < j), min 1 (1/(√ν*√((j:ℝ)-i))) ≤
      40*(h*√((Q:ℝ)/ν)) := by
  refine le_trans ?_ (height_sum hh0 hh hν hv0 hμ hb hsmall)
  have hF {j} (hj : j ∈ (sites h dir v y Q).filter (fun j => i < j)) :
      j ∈ sites h dir v y Q ∧ i < j := Finset.mem_filter.mp hj
  have e : ∀ j ∈ (sites h dir v y Q).filter (fun j => i < j),
      min 1 (1/(√ν*√((j:ℝ)-i))) = min 1 (1/√(ν*((j-i:ℕ):ℝ))) := by
    intro j hj
    rw [Nat.cast_sub (hF hj).2.le,sqrt_mul hν.le]
  rw [Finset.sum_congr rfl e,← Finset.sum_image (f := fun r : ℕ => min 1 (1/√(ν*(r:ℝ))))
    (g := fun j => j-i)]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro r hr
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨h1,h2⟩ := hF hj
    have h3 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,sites_close hi h1 h2⟩
  · intro j hj j' hj' he
    have h1 := (hF hj).2
    have h2 := (hF hj').2
    simp only at he
    omega

/-- At a site the right count puts the bridge into the strip. -/
theorem site_bridge {h v : ℝ} {dir : Bool} {y Q i U N : ℕ} (hi : i ∈ sites h dir v y Q)
    (hN : ((U+N:ℕ):ℤ) = siteCount dir v y i) :
    0 < bridge dir v (y+i) (U+N) ∧ bridge dir v (y+i) (U+N) < h := by
  obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp hi
  have hN' : ((U+N:ℕ):ℝ) = (siteCount dir v y i:ℝ) := by exact_mod_cast hN
  have e := Int.self_sub_floor (turn dir v*((y+i:ℕ):ℝ))
  unfold bridge
  rw [hN']
  cases dir
  · simp only [turn,siteCount,Bool.false_eq_true,ite_false] at h1 h2 e ⊢
    push_cast at h1 h2 e ⊢
    constructor <;> linarith
  · simp only [turn,siteCount,ite_true] at h1 h2 e ⊢
    constructor <;> linarith

theorem siteCount_near (dir : Bool) (v : ℝ) (y i : ℕ) :
    |(siteCount dir v y i:ℝ)-v*((y+i:ℕ):ℝ)| ≤ 1 := by
  rw [abs_le]
  cases dir
  · have h1 := Int.floor_le (-v*((y+i:ℕ):ℝ))
    have h2 := Int.lt_floor_add_one (-v*((y+i:ℕ):ℝ))
    simp only [siteCount,Bool.false_eq_true,ite_false]
    push_cast at h1 h2 ⊢
    constructor <;> linarith
  · have h1 := Int.floor_le (v*((y+i:ℕ):ℝ))
    have h2 := Int.lt_floor_add_one (v*((y+i:ℕ):ℝ))
    simp only [siteCount,ite_true]
    constructor <;> linarith

/-- The mean of the count along the window is close to the chord. -/
theorem drift_near {n G Q o y z i : ℕ} {dir : Bool} {a v : ℝ} (hG : 0 < G) (hQ : 0 < Q)
    (hi : i ≤ Q) (hyz : y+Q ≤ z) (hf : Fits G dir o z)
    (hd : |v*Q - stepRate n G dir o y (y+Q)| ≤ a) :
    |v*i - stepRate n G dir o y (y+i)| ≤ a+(n:ℝ)/G^2*Q^2/2 := by
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have hiQ : (i:ℝ) ≤ Q := by exact_mod_cast hi
  have hi0 : (0:ℝ) ≤ i := by positivity
  have hq := stepRate_quadratic (n := n) hG hi hyz hf
  have e : (Q:ℝ)*(v*i - stepRate n G dir o y (y+i)) = i*(v*Q - stepRate n G dir o y (y+Q)) +
      (i*stepRate n G dir o y (y+Q) - Q*stepRate n G dir o y (y+i)) := by ring
  refine le_of_mul_le_mul_left ?_ hQ'
  calc _ = |(Q:ℝ)*(v*i - stepRate n G dir o y (y+i))| := by rw [abs_mul,abs_of_pos hQ']
    _ ≤ i*|v*Q - stepRate n G dir o y (y+Q)| +
        |i*stepRate n G dir o y (y+Q) - Q*stepRate n G dir o y (y+i)| := by
      rw [e]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg hi0]
    _ ≤ Q*a + (n:ℝ)/G^2*Q*Q*Q/2 := by
      refine add_le_add (mul_le_mul hiQ hd (abs_nonneg _) hQ'.le) (hq.trans ?_)
      have h2 : (Q:ℝ)-i ≤ Q := by linarith
      have h3 : 0 ≤ (Q:ℝ)-i := by linarith
      gcongr
    _ = _ := by ring

/-- Lemma D3 in the form of rewards with mean at most one. -/
theorem fine_reward_mean : ∃ c : ℝ, 1 < c ∧ ∀ (n G Q : ℕ) (dir : Bool) (o y z U : ℕ) (a h v : ℝ),
    0 < n → 0 < G → 0 < Q → y+Q ≤ z → Fits G dir o z → 0 < h → h ≤ 1/4 → 32 ≤ h*Q →
    1 ≤ h*√((Q:ℝ)/((n:ℝ)/G)) → (n:ℝ)/G^2*Q^2 ≤ 2*(√((n:ℝ)/G)*√(Q:ℝ)) →
    64 ≤ √((n:ℝ)/G)*√(Q:ℝ) → a ≤ √((n:ℝ)/G)*√(Q:ℝ) → ¬ BadHeight h Q v →
    ∫⁻ w, reward n G Q a h (ENNReal.ofReal c) dir o v y U w ∂poissonSample uniformTime n ≤ 1 := by
  obtain ⟨p,hp,hp1,havoid⟩ := avoid_points 5 (by norm_num)
  refine ⟨1/(1-p),(one_lt_div (by linarith)).mpr (by linarith),?_⟩
  intro n G Q dir o y z U a h v hn hG hQ hyz hf hh0 hh hhQ hμ hcurv hbig ha hb
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have hc0 : 0 ≤ 1/(1-p) := by apply div_nonneg <;> linarith
  unfold reward
  split
  swap
  · simp
  next hch =>
  obtain ⟨hbr,hdr⟩ := hch
  have hν : 0 < (n:ℝ)/G := by positivity
  set ν := (n:ℝ)/G with hνd
  set S := √ν*√(Q:ℝ) with hS
  have hSS : S^2 = ν*Q := by rw [hS,mul_pow,sq_sqrt hν.le,sq_sqrt hQ'.le]
  have hrate := (stepRate_bounds (n := n) hG (show y ≤ y+Q by omega) hyz hf).1
  push_cast at hrate
  rw [show (y:ℝ)+Q-y = Q by ring,← hνd,← hSS] at hrate
  have hvQ : S^2/4 ≤ v*Q := by
    have := (abs_le.mp hdr).1
    nlinarith
  have hvν : ν/4 ≤ v := by
    refine le_of_mul_le_mul_right ?_ hQ'
    calc ν/4*Q = S^2/4 := by rw [hSS]; ring
      _ ≤ _ := hvQ
  have hv0 : 0 < v := by linarith
  have hsmall : v ≤ h/4 → h/v ≤ h*√((Q:ℝ)/ν) := by
    intro _
    rw [div_le_iff₀ hv0]
    have h1 : √((Q:ℝ)/ν)*ν = S := by
      rw [hS,sqrt_div hQ'.le]
      have : √ν*√ν = ν := mul_self_sqrt hν.le
      have h0 : 0 < √ν := sqrt_pos.mpr hν
      calc √(Q:ℝ)/√ν*ν = √(Q:ℝ)/√ν*(√ν*√ν) := by rw [this]
        _ = _ := by field_simp
    have h2 : 1 ≤ √((Q:ℝ)/ν)*v := by
      calc (1:ℝ) ≤ S/4 := by linarith
        _ = √((Q:ℝ)/ν)*(ν/4) := by rw [← h1]; ring
        _ ≤ _ := by gcongr
    calc h = h*1 := (mul_one h).symm
      _ ≤ h*(√((Q:ℝ)/ν)*v) := by gcongr
      _ = _ := by ring
  let I := sites h dir v y Q
  let μ := h*√((Q:ℝ)/ν)
  have hμS : μ*S = h*Q := by
    unfold μ
    rw [hS,sqrt_div hQ'.le]
    have h0 : 0 < √ν := sqrt_pos.mpr hν
    have h1 : √(Q:ℝ)*√(Q:ℝ) = Q := mul_self_sqrt hQ'.le
    calc _ = h*(√(Q:ℝ)*√(Q:ℝ)) := by field_simp
      _ = _ := by rw [h1]
  let t (i : ℕ) : ℕ := (siteCount dir v y i-U).toNat
  have hnear (i) (hi : i ∈ I) : |((siteCount dir v y i:ℝ)-U) - stepRate n G dir o y (y+i)| ≤ 5*S :=
      by
    have hi' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1).2
    have h1 := siteCount_near dir v y i
    have h2 := drift_near (n := n) hG hQ hi' hyz hf hdr
    have h3 : |v*y-U| ≤ a := by
      unfold bridge at hbr
      cases dir
      · simp only [Bool.false_eq_true,ite_false] at hbr; rwa [abs_sub_comm]
      · exact hbr
    rw [abs_le] at h1 h2 h3 ⊢
    push_cast at h1
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]
  have htc (i) (hi : i ∈ I) : (t i:ℤ) = siteCount dir v y i-U := by
    refine Int.toNat_of_nonneg ?_
    obtain ⟨hi1,hi2⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hi).1
    have h1 := (stepRate_bounds (n := n) hG (show y ≤ y+i by omega) (show y+i ≤ z by omega) hf).1
    push_cast at h1
    rw [show (y:ℝ)+i-y = i by ring,← hνd] at h1
    have h2 : (Q:ℝ)/2 ≤ i := by
      have : (Q:ℝ) ≤ 2*i := by exact_mod_cast (by omega : Q ≤ 2*i)
      linarith
    have h3 : S^2/4 ≤ ν*i/2 := by rw [hSS]; nlinarith
    have h4 := (abs_le.mp (hnear i hi)).1
    have h5 : (0:ℝ) ≤ (siteCount dir v y i:ℝ)-U := by nlinarith
    exact_mod_cast h5
  have h1 := havoid n G Q dir o y z I t μ hn hG hQ hyz hf (Finset.filter_subset _ _) hμ
    (by rw [hμS]; exact sites_card hh0 hh hhQ (by nlinarith) hb dir y)
    (fun i hi => sites_crowd hh0 hh hν hv0 hμ hb hsmall dir y hi) (by linarith)
    (fun i hi => by
      have e : (t i:ℝ) = (siteCount dir v y i:ℝ)-U := by exact_mod_cast htc i hi
      rw [e]; exact hnear i hi)
  have hm : MeasurableSet {w | Avoids G Q h dir o v y U w} := by
    have e : {w | Avoids G Q h dir o v y U w} = ⋂ i ∈ Finset.Ioc (Q/2) Q,
        countIn (stepCell G dir o y (y+i)) ⁻¹'
          {k : ℕ | ¬ (0 < bridge dir v (y+i) (U+k) ∧ bridge dir v (y+i) (U+k) < h)} := by
      ext w; simp [Avoids]
    rw [e]
    exact Finset.measurableSet_biInter _ fun i _ =>
      measurable_countIn (measurableSet_stepCell _ _ _ _ _) MeasurableSet.of_discrete
  have e2 : ∫⁻ w, (if Avoids G Q h dir o v y U w then ENNReal.ofReal (1/(1-p)) else 0)
      ∂poissonSample uniformTime n = ENNReal.ofReal (1/(1-p)) *
        (poissonSample uniformTime n) {w | Avoids G Q h dir o v y U w} :=
    lintegral_indicator_const hm _
  rw [e2,← ofReal_measureReal,← ENNReal.ofReal_mul hc0,← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have hsub : {w | Avoids G Q h dir o v y U w} ⊆
      {w | ∀ i ∈ I, countIn (stepCell G dir o y (y+i)) w ≠ t i} := by
    intro w hw i hi he
    refine hw i (Finset.mem_filter.mp hi).1 (site_bridge hi ?_)
    rw [he]
    push_cast
    rw [htc i hi]
    ring
  calc _ ≤ 1/(1-p)*(1-p) :=
        mul_le_mul_of_nonneg_left ((measureReal_mono hsub (measure_ne_top _ _)).trans h1) hc0
    _ = 1 := by field_simp [show 1-p ≠ 0 by linarith]

end OracleCount.GridFine
