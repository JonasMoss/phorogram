module
public import RegularSecond.AIC.Slack

/-! # Sharp window extrema for the tilted noise
See oracle/notes/regular-ranking.md section 15.3. -/
open Filter MeasureTheory Real Finset
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.AIC
variable {f f' : ℝ → ℝ} {n m : ℕ}

def tilted (t : ℝ) (j : ℕ) := if j=0 then 1+t else 0

def width (f f' : ℝ → ℝ) (t : ℝ) := √((deviation f f')^2 + 2*t+t^2)

theorem width_zero (f f' : ℝ → ℝ) : width f f' 0 = deviation f f' := by
  simp [width, sqrt_sq (show 0 ≤ deviation f f' by unfold deviation; positivity)]

theorem size_eq (hf : UnitH1 f f') (t : ℝ) :
    formSize f f' 0 (tilted t) 2 = width f f' t := by
  have h := slopeRatio_nonneg hf
  unfold width deviation
  rw [sq_sqrt (by positivity)]
  norm_num [formSize,tilted]
  congr 1
  ring

theorem form_eq (t : ℝ) (X : Fin n → ℝ) :
    form 0 (tilted t) 2 f m X = noiseScore f m X + t*Q f m X := by
  simp [form,noiseScore,Q,quadPart,lagTotal,tilted,lossWeights]
  ring

theorem sharp_window (hf : UnitDensity f f') (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1/4 ∧ Likely f fun n X =>
      (∀ m ∈ window f' η n, noiseScore f m X + t*Q f m X ≤
        (width f f' t + ε)*unitScale f f' n) ∧
      ∃ m ∈ window f' (-η) n, (width f f' t - ε)*unitScale f f' n ≤
        noiseScore f m X + t*Q f m X := by
  have z : ∀ j : ℕ, 0 < j → tilted t j = 0 := fun j hj => by simp [tilted,hj.ne']
  have H := (noise_facts f f' hf).2 0 (tilted t) 2 z
  obtain ⟨a,ha,A⟩ := H.upper (ε/2) (half_pos he)
  obtain ⟨b,hb,B⟩ := H.lower (ε/2) (half_pos he)
  obtain ⟨c,hc,C⟩ := H.mean (ε/2) (half_pos he)
  obtain ⟨η,hη,hu,h1,h2,h3⟩ : ∃ η : ℝ, 0 < η ∧ η < 1/4 ∧ η < a ∧ η < b ∧ η < c := by
    have p : 0 < min (1/4) (min a (min b c)) := by positivity
    exact ⟨_,half_pos p,by simpa only [lt_min_iff] using half_lt_self p⟩
  let Z := fun {n : ℕ} m (X : Fin n → ℝ) => form 0 (tilted t) 2 f m X
  let W := fun {n : ℕ} (X : Fin n → ℝ) => windowMean f' η n (fun k => Z k X)
  have u : Likely f fun n X => ¬ ∃ m ∈ window f' η n,
      (width f f' t + ε/2)*unitScale f f' n < Z m X - W X := by
    simpa only [Likely,not_not,size_eq hf.toUnitH1] using A η ⟨hη,h1⟩
  have l : Likely f fun n X => ¬ ∀ m ∈ window f' (-η) n,
      Z m X - W X < (width f f' t - ε/2)*unitScale f f' n := by
    simpa only [Likely,not_not,size_eq hf.toUnitH1] using B η ⟨hη,h2⟩
  have w : Likely f fun n X => |W X| ≤ ε/2*unitScale f f' n := by
    simpa only [Likely,not_le] using C η ⟨hη,h3⟩
  refine ⟨η,hη,hu,((u.and l).and w).mono (.of_forall fun n X h => ?_)⟩
  obtain ⟨⟨up,lo⟩,mean⟩ := h
  push Not at up lo
  obtain ⟨m,hm,p⟩ := lo
  constructor
  · intro k hk
    rw [← form_eq]
    change Z k X ≤ _
    linarith [up k hk,(abs_le.mp mean).2]
  · refine ⟨m,hm,?_⟩
    rw [← form_eq]
    change _ ≤ Z m X
    linarith [(abs_le.mp mean).1]

def calm (f f' : ℝ → ℝ) (C : ℝ) (n : ℕ) (X : Fin n → ℝ) :=
  ∀ m : ℕ, 0 < m → m ≤ n^4 →
    |Q f m X| + |slopePart f m X| ≤ C * unitScale f f' n + excess f n m / 16

theorem gain_bounds {d t C ε : ℝ} {X : Fin n → ℝ} (hm : 0 < m) (hu : m ≤ n^4)
    (hg : 0 < unitScale f f' n) (h : calm f f' C n X)
    (hd : 1 ≤ d) (hd' : d ≤ 2) (ht : |t| ≤ 1/4) (he : (d-1)*2*C ≤ ε) :
    let g := unitScale f f' n
    let b := excess f n m
    let z := noiseScore f m X + t*Q f m X
    gain f d t m X ≤ 5*C*g - b/4 ∧
    -(5*C*g + 2*b) ≤ gain f d t m X ∧
    gain f d t m X ≤ z + ε*g ∧ z - ε*g - 2*b ≤ gain f d t m X := by
  have hp : 0 ≤ excess f n m := sub_nonneg.mpr (risk_min f n hm)
  let a := C*unitScale f f' n + excess f n m / 16
  have hh : |Q f m X| + |slopePart f m X| ≤ a := h m hm hu
  have hn : |noiseScore f m X| ≤ 2*a := by
    unfold noiseScore
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_nonneg (Q f m X)]
  have p : 0 ≤ a := by linarith [abs_nonneg (noiseScore f m X)]
  have j : |d*noiseScore f m X| ≤ 4*a := by
    rw [abs_mul,abs_of_pos (by linarith : 0 < d)]
    exact (mul_le_mul hd' hn (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have k : |t*Q f m X| ≤ a/4 := by
    rw [abs_mul]
    exact (mul_le_mul ht (by linarith [abs_nonneg (slopePart f m X)] : |Q f m X| ≤ a)
      (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have l : |(d-1)*noiseScore f m X| ≤ ε*unitScale f f' n + excess f n m / 8 := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hd)]
    refine (mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr hd)).trans ?_
    unfold a
    linarith [mul_le_mul_of_nonneg_right he hg.le,mul_le_mul_of_nonneg_right hd' hp]
  have v := mul_le_mul_of_nonneg_right (abs_le.mp ht).1 hp
  have w := mul_le_mul_of_nonneg_right (abs_le.mp ht).2 hp
  dsimp only [gain]
  unfold a at j k p
  obtain ⟨j1,j2⟩ := abs_le.mp j
  obtain ⟨k1,k2⟩ := abs_le.mp k
  obtain ⟨l1,l2⟩ := abs_le.mp l
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

def peak (f f' : ℝ → ℝ) (C t ε : ℝ) (n : ℕ) (X : Fin n → ℝ) :=
  ∀ d : ℝ, 1 ≤ d → d ≤ 1+2/((n:ℝ)-1) → calm f f' C n X →
    (∀ m : ℕ, 0 < m → m ≤ n^4 → gain f d t m X ≤ (width f f' t+ε)*unitScale f f' n) ∧
    ∃ m : ℕ, 0 < m ∧ m ≤ n^4 ∧ (width f f' t-ε)*unitScale f f' n ≤ gain f d t m X

theorem d_small {C ε : ℝ} (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, d ≤ 1+2/((n:ℝ)-1) → d ≤ 2 ∧ (d-1)*2*C ≤ ε := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (3+4*C/ε)]
    with n hn d hd
  have p : 0 < 4*C/ε := by positivity
  change 3+4*C/ε ≤ (n:ℝ) at hn
  have h : 0 < (n:ℝ)-1 := by linarith
  have a : 2/((n:ℝ)-1) ≤ 1 := (div_le_iff₀ h).mpr (by linarith)
  have b : 4*C/ε ≤ (n:ℝ)-1 := by linarith
  have e : 2/((n:ℝ)-1)*2*C ≤ ε := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ h]
    linarith [(div_le_iff₀ he).mp b]
  exact ⟨by linarith, (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (by norm_num : (0:ℝ) ≤ 2)) hc.le).trans e⟩

theorem peaks (hf : UnitDensity f f') {C ε t : ℝ} (hc : 0 < C) (he : 0 < ε)
    (ht : |t| ≤ 1/4) : Likely f (peak f f' C t ε) := by
  have hp : 0 < ε/4 := by positivity
  obtain ⟨η,hη,hu,u⟩ := sharp_window hf t hp
  refine u.mono ?_
  filter_upwards [outer_risk hf (by positivity : 0 < 20*C) hη,
    inner_risk hf hp hη hu,d_small hc hp,unitScale_pos hf.toUnitH1,eventually_gt_atTop 0]
    with n o i a g hn X hx d hd hd' h
  obtain ⟨p,q⟩ := a d hd'
  constructor
  · intro m hm hm'
    have b := gain_bounds hm hm' g h hd p ht q
    by_cases v : excess f n m ≤ 20*C*unitScale f f' n
    · linarith [b.2.2.1,hx.1 m (o m hm v),mul_pos he g]
    · have w : 0 ≤ width f f' t := sqrt_nonneg _
      linarith [b.1,mul_nonneg w g.le,mul_pos he g]
  · obtain ⟨m,hm,v⟩ := hx.2
    obtain ⟨j,k,e⟩ := i m hm
    have l := k.trans (Nat.le_self_pow (by decide : 4 ≠ 0) n)
    refine ⟨m,j,l,?_⟩
    change excess f n m ≤ _ at e
    linarith [(gain_bounds j l g h hd p ht q).2.2.2]

end OracleCount.RegularSecond.AIC
