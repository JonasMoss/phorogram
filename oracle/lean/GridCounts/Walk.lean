module

public import GridCounts.HitProb

/-! A functional of the counts in half a bin. At every grid point where the
bridge is close to zero and the drift is small, the next block of Q cells
must avoid the strip of profitable splits. Each such avoidance is rewarded by
a factor larger than one, and still the mean stays below one. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount

theorem region_step (r : ℝ≥0) {A B E C : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hE : MeasurableSet E) (hC : MeasurableSet C) (hd : Disjoint A B) (hCA : C ⊆ A)
    (hAE : A ⊆ E) (hBE : B ⊆ E) {f : Batch → ℝ≥0∞} {g : ℕ → Batch → ℝ≥0∞}
    (hf : Measurable[regionField A] f) (hg : ∀ x, Measurable[regionField B] (g x)) :
    Measurable[regionField E] (fun w => f w * g (countIn C w) w) ∧
    ∀ ω : ℝ≥0∞, (∀ x, ∫⁻ w, g x w ∂poissonSample uniformTime r ≤ ω) →
      ∫⁻ w, f w * g (countIn C w) w ∂poissonSample uniformTime r ≤
        (∫⁻ w, f w ∂poissonSample uniformTime r) * ω := by
  let I (x : ℕ) (w : Batch) : ℝ≥0∞ := if countIn C w = x then f w else 0
  have hI (x) : Measurable[regionField A] (I x) := by
    refine Measurable.ite ?_ hf measurable_const
    exact region_count hA hC hCA (measurableSet_singleton x)
  have heq (w) : f w * g (countIn C w) w = ∑' x, I x w * g x w := by
    rw [tsum_eq_single (countIn C w)]
    · simp [I]
    · intro x hx
      simp [I,hx.symm]
  have hIs (w) : ∑' x, I x w = f w := by
    rw [tsum_eq_single (countIn C w)]
    · simp [I]
    · intro x hx
      simp [I,hx.symm]
  constructor
  · have h : Measurable[regionField E] (fun w => ∑' x, I x w * g x w) := by
      let _ : MeasurableSpace Batch := regionField E
      exact Measurable.tsum fun x => ((hI x).mono (region_mono hA hE hAE) le_rfl).mul
        ((hg x).mono (region_mono hB hE hBE) le_rfl)
    exact (funext heq) ▸ h
  · intro ω hω
    simp_rw [heq]
    have hI' (x) : Measurable (I x) := (hI x).mono (region_le hA) le_rfl
    have hg' (x) : Measurable (g x) := (hg x).mono (region_le hB) le_rfl
    rw [lintegral_tsum (f := fun x w => I x w * g x w) fun x => ((hI' x).mul (hg' x)).aemeasurable]
    calc _ ≤ ∑' x, (∫⁻ w, I x w ∂poissonSample uniformTime r) * ω := by
          refine ENNReal.tsum_le_tsum fun x => ?_
          rw [region_lintegral_mul r hA hB hd (hI x) (hg x)]
          exact mul_le_mul_right (hω x) _
      _ = _ := by
        rw [ENNReal.tsum_mul_right,← lintegral_tsum fun x => (hI' x).aemeasurable]
        simp_rw [hIs]

/-- The bridge at distance y from the end of the bin, U counts passed so far. -/
def bridge (dir : Bool) (v : ℝ) (y U : ℕ) : ℝ := if dir then v*y-U else U-v*y

/-- Close to the chord, with small drift over the next Q cells. -/
def Charged (n G Q : ℕ) (a : ℝ) (dir : Bool) (o : ℕ) (v : ℝ) (y U : ℕ) : Prop :=
  |bridge dir v y U| ≤ a ∧ |v*Q - stepRate n G dir o y (y+Q)| ≤ a

def Avoids (G Q : ℕ) (h : ℝ) (dir : Bool) (o : ℕ) (v : ℝ) (y U : ℕ) (w : Batch) : Prop :=
  ∀ i ∈ Finset.Ioc (Q/2) Q, ¬ (0 < bridge dir v (y+i) (U+countIn (stepCell G dir o y (y+i)) w) ∧
    bridge dir v (y+i) (U+countIn (stepCell G dir o y (y+i)) w) < h)

def reward (n G Q : ℕ) (a h : ℝ) (c : ℝ≥0∞) (dir : Bool) (o : ℕ) (v : ℝ) (y U : ℕ) (w : Batch) : ℝ≥0∞ :=
  if Charged n G Q a dir o v y U then (if Avoids G Q h dir o v y U w then c else 0) else 1

theorem reward_measurable (n G Q : ℕ) (a h : ℝ) (c : ℝ≥0∞) (dir : Bool) (o : ℕ) (v : ℝ) (y U : ℕ) :
    Measurable[regionField (stepCell G dir o y (y+Q))] (reward n G Q a h c dir o v y U) := by
  unfold reward
  split
  · refine Measurable.ite ?_ measurable_const measurable_const
    have e : {w | Avoids G Q h dir o v y U w} = ⋂ i ∈ Finset.Ioc (Q/2) Q,
        countIn (stepCell G dir o y (y+i)) ⁻¹'
          {k : ℕ | ¬ (0 < bridge dir v (y+i) (U+k) ∧ bridge dir v (y+i) (U+k) < h)} := by
      ext w; simp [Avoids]
    let _ : MeasurableSpace Batch := regionField (stepCell G dir o y (y+Q))
    rw [e]
    refine Finset.measurableSet_biInter _ fun i hi => ?_
    have hi' := (Finset.mem_Ioc.mp hi).2
    exact region_count (measurableSet_stepCell _ _ _ _ _) (measurableSet_stepCell _ _ _ _ _)
      (stepCell_subset le_rfl (by omega)) MeasurableSet.of_discrete
  · exact measurable_const

theorem stepRate_quadratic {n G o y i Q z : ℕ} {dir : Bool} (hG : 0 < G) (hi : i ≤ Q)
    (hz : y+Q ≤ z) (hf : Fits G dir o z) :
    |(i:ℝ)*stepRate n G dir o y (y+Q) - Q*stepRate n G dir o y (y+i)| ≤ (n:ℝ)/G^2*i*(Q-i)*Q/2 := by
  have hiQ : (i:ℝ) ≤ Q := by exact_mod_cast hi
  have h0 : 0 ≤ (n:ℝ)/G^2*i*(Q-i)*Q/2 := by
    have : 0 ≤ (Q:ℝ)-i := by linarith
    positivity
  cases dir
  · obtain ⟨h3,h4⟩ := hf
    have h := gridRate_quadratic (n := n) (G := G) (a := o-(y+Q)) (b := o-(y+i)) (c := o-y) hG
    have hadd := gridRate_add n G (o-(y+Q)) (o-(y+i)) (o-y)
    rw [Nat.cast_sub (by omega : y+Q ≤ o),Nat.cast_sub (by omega : y+i ≤ o),
      Nat.cast_sub (by omega : y ≤ o)] at h
    push_cast at h
    change |(i:ℝ)*gridRate n G (o-(y+Q)) (o-y) - Q*gridRate n G (o-(y+i)) (o-y)| ≤ _
    have e : (i:ℝ)*gridRate n G (o-(y+Q)) (o-y) - Q*gridRate n G (o-(y+i)) (o-y) =
        -((n:ℝ)/G^2*i*(Q-i)*Q/2) := by
      rw [← hadd]
      have e1 : (o:ℝ)-(y+i)-(o-(y+Q)) = Q-i := by ring
      have e2 : (o:ℝ)-y-(o-(y+i)) = i := by ring
      have e3 : (o:ℝ)-y-(o-(y+Q)) = Q := by ring
      rw [e1,e2,e3] at h
      linarith
    rw [e,abs_neg,abs_of_nonneg h0]
  · have h := gridRate_quadratic (n := n) (G := G) (a := o+y) (b := o+(y+i)) (c := o+(y+Q)) hG
    have hadd := gridRate_add n G (o+y) (o+(y+i)) (o+(y+Q))
    push_cast at h
    change |(i:ℝ)*gridRate n G (o+y) (o+(y+Q)) - Q*gridRate n G (o+y) (o+(y+i))| ≤ _
    have e : (i:ℝ)*gridRate n G (o+y) (o+(y+Q)) - Q*gridRate n G (o+y) (o+(y+i)) =
        (n:ℝ)/G^2*i*(Q-i)*Q/2 := by
      rw [← hadd]
      have e1 : (o:ℝ)+(y+i)-(o+y) = i := by ring
      have e2 : (o:ℝ)+(y+Q)-(o+(y+i)) = Q-i := by ring
      have e3 : (o:ℝ)+(y+Q)-(o+y) = Q := by ring
      rw [e1,e2,e3] at h
      linarith
    rw [e,abs_of_nonneg h0]

/-- The rewards have mean at most one. -/
theorem reward_mean : ∃ c : ℝ, 1 < c ∧ ∀ (n G Q : ℕ) (dir : Bool) (o y z U : ℕ) (a h v : ℝ),
    0 < n → 0 < G → 0 < Q → y+Q ≤ z → Fits G dir o z →
    h = (n:ℝ)/G^2*Q^2 → 2 ≤ h → h ≤ 2*(√((n:ℝ)/G)*√(Q:ℝ)) → √((n:ℝ)/G) ≤ h*√(Q:ℝ) →
    40 ≤ √((n:ℝ)/G)*√(Q:ℝ) → a ≤ √((n:ℝ)/G)*√(Q:ℝ) →
    ∫⁻ w, reward n G Q a h (ENNReal.ofReal c) dir o v y U w ∂poissonSample uniformTime n ≤ 1 := by
  obtain ⟨p,hp,hp1,havoid⟩ := avoid_strip 5 (by norm_num)
  refine ⟨1/(1-p),(one_lt_div (by linarith)).mpr (by linarith),?_⟩
  intro n G Q dir o y z U a h v hn hG hQ hyz hf hh hh2 hhs hU hbig ha
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  have hc0 : 0 ≤ 1/(1-p) := by apply div_nonneg <;> linarith
  unfold reward
  split
  swap
  · simp
  next hch =>
  obtain ⟨hb,hdr⟩ := hch
  set S := √((n:ℝ)/G)*√(Q:ℝ)
  let x (i : ℕ) : ℝ := if dir then v*((y+i:ℕ):ℝ)-U-h else v*((y+i:ℕ):ℝ)-U
  have hx (i) (hi : i ∈ Finset.Ioc (Q/2) Q) : |x i - stepRate n G dir o y (y+i)| ≤ 5*S := by
    have hi' := (Finset.mem_Ioc.mp hi).2
    have hiQ : (i:ℝ) ≤ Q := by exact_mod_cast hi'
    have hi0 : (0:ℝ) ≤ i := by positivity
    have hq := stepRate_quadratic (n := n) hG hi' hyz hf
    have hd2 : |v*i - stepRate n G dir o y (y+i)| ≤ a+h/2 := by
      have e : (Q:ℝ)*(v*i - stepRate n G dir o y (y+i)) = i*(v*Q - stepRate n G dir o y (y+Q)) +
          (i*stepRate n G dir o y (y+Q) - Q*stepRate n G dir o y (y+i)) := by ring
      have h1 : (Q:ℝ)*|v*i - stepRate n G dir o y (y+i)| ≤ Q*(a+h/2) := by
        calc _ = |(Q:ℝ)*(v*i - stepRate n G dir o y (y+i))| := by rw [abs_mul,abs_of_pos hQ']
          _ ≤ i*|v*Q - stepRate n G dir o y (y+Q)| +
              |i*stepRate n G dir o y (y+Q) - Q*stepRate n G dir o y (y+i)| := by
            rw [e]; refine (abs_add_le _ _).trans ?_
            rw [abs_mul,abs_of_nonneg hi0]
          _ ≤ Q*a + (n:ℝ)/G^2*Q*Q*Q/2 := by
            refine add_le_add (mul_le_mul hiQ hdr (abs_nonneg _) hQ'.le) (hq.trans ?_)
            have h2 : (Q:ℝ)-i ≤ Q := by linarith
            have h3 : 0 ≤ (Q:ℝ)-i := by linarith
            gcongr
          _ = _ := by rw [hh]; ring
      exact le_of_mul_le_mul_left h1 hQ'
    rw [abs_le] at hb hd2 ⊢
    unfold x bridge at *
    cases dir
    · simp only [Bool.false_eq_true,ite_false] at hb ⊢
      push_cast
      constructor <;> linarith [hb.1,hb.2,hd2.1,hd2.2]
    · simp only [ite_true] at hb ⊢
      push_cast
      constructor <;> linarith [hb.1,hb.2,hd2.1,hd2.2]
  have h1 := havoid n G Q dir o y z h x hn hG hQ hyz hf hh2 (by linarith) hU (by linarith) hx
  have hset : {w | Avoids G Q h dir o v y U w} = {w | ∀ i ∈ Finset.Ioc (Q/2) Q,
        ¬ (x i < (countIn (stepCell G dir o y (y+i)) w:ℝ) ∧
          (countIn (stepCell G dir o y (y+i)) w:ℝ) < x i+h)} := by
    ext w
    refine forall₂_congr fun i _ => not_congr ?_
    unfold x bridge
    cases dir
    · simp only [Bool.false_eq_true,ite_false]
      push_cast
      constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
    · simp only [ite_true]
      push_cast
      constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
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
  rw [e2,← ofReal_measureReal,← ENNReal.ofReal_mul hc0,← ENNReal.ofReal_one,hset]
  apply ENNReal.ofReal_le_ofReal
  calc _ ≤ 1/(1-p)*(1-p) := mul_le_mul_of_nonneg_left h1 hc0
    _ = 1 := by field_simp [show 1-p ≠ 0 by linarith]

end OracleCount
