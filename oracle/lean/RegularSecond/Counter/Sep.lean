module
public import RegularSecond.Counter.Unit
public import RegularSecond.Counter.Drift

/-! # Risk separation and flat spline scores at the same sample sizes -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open Values
variable {g h : ℝ → ℝ} {N m n : ℕ}

open Formula
variable {c : ℝ}

/-- How flat the spline criterion must be at one stage. -/
def FlatAt (c : ℝ) : Test := fun v d N n =>
  ∀ m : ℕ, N ≤ m → (m:ℝ) ≤ N + √N →
    |trend (dens v) (Spline.cells c n) n m - trend (dens v) (Spline.cells c n) n N| ≤
      d * Values.scale N

def Dips (c : ℝ) (v : ℝ → ℝ) :=
  Swings v (fun v d N n => Low v d N n ∧ ∃ e, 0 < e ∧ e ≤ d ∧ FlatAt c v e N n)

theorem exists_dips (hc : 0 < c) :
    ∃ v, Adm v ∧ AlmostHalf v ∧ Dips c v := by
  obtain ⟨M, h16, hN, H, S⟩ := construct (P := FlatAt c)
    (fun _ hg _ hd => trend_flat hg hd hc)
  exact ⟨_,H,almost h16 hN,S⟩

private theorem count_near (H : Adm h) (hn : 0 < n) (hN : 0 < N) {T : ℕ}
    (ht : 20 ≤ T) {ε : ℝ} (he : ε ≤ 1 / (4 * T))
    (hs : |slopeEnergy h * n / (6 * N ^ 3) - 1| ≤ ε) :
    Near h (2*T) n N := by
  have ht' : (20:ℝ) ≤ T := by exact_mod_cast ht
  have ht0 : (0:ℝ) < T := by linarith
  have hn' : (0:ℝ) < N := by exact_mod_cast hN
  have hb := bestCount_pos H.energy hn
  have h3 := bestCount_cube H.energy n
  let b := bestCount h n
  have h0 : (0:ℝ) < b := hb
  have e : |b^3 - (N:ℝ)^3| ≤ 1 / (4*T) * N^3 := by
    have : slopeEnergy h * n / (6 * N ^ 3) - 1 = (b^3 - (N:ℝ)^3) / (N:ℝ)^3 := by
      unfold b; rw [h3]; field_simp
    rw [this, abs_div, abs_of_pos (by positivity : 0 < (N:ℝ)^3)] at hs
    exact (div_le_iff₀ (by positivity)).mp (hs.trans he)
  have d : |(N:ℝ) - b| ≤ 1 / (4*T) * N := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (N:ℝ)^2)
    calc
      _ ≤ |(N:ℝ)-b| * ((N:ℝ)^2 + b*N + b^2) := by gcongr; nlinarith
      _ = |b^3 - (N:ℝ)^3| := by
        rw [← abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^2+b*N+b^2), ← abs_mul, abs_sub_comm (b^3)]
        congr 1; ring
      _ ≤ _ := e.trans (le_of_eq (by ring))
  have w := mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 4*(T:ℝ))
  rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at w
  unfold Near
  push_cast
  change 2 * (T:ℝ) * |(N:ℝ)-b| ≤ b
  nlinarith [le_abs_self ((N:ℝ)-b), mul_le_mul_of_nonneg_right ht' (abs_nonneg ((N:ℝ)-b))]

structure StageAt (v : ℝ → ℝ) (c R : ℝ) (T n N : ℕ) : Prop where
  pos : 0 < N
  near : Near v (2*T) n N
  near20 : Near v 20 n N
  top : riskAt (dens v) n N ≤ unitRisk (dens v) n + unitScale (dens v) v n
  gap : ∀ m : ℕ, Near v 20 n m → m ≠ N →
    riskAt (dens v) n N + R * unitScale (dens v) v n ≤ riskAt (dens v) n m
  flat : ∀ m : ℕ, N ≤ m → (m:ℝ) ≤ N + √N →
    |trend (dens v) (Spline.cells c n) n m - trend (dens v) (Spline.cells c n) n N| ≤
      1/200 * unitScale (dens v) v n
  err : ∀ m : ℕ, N ≤ m → (m:ℝ) ≤ N + √N →
    |riskAt (dens v) n m + (∫ x, dens v x ^ 2) / n - rough v n m| ≤
      1/200 * unitScale (dens v) v n

theorem stages (H : Adm h) (S : Dips c h) {T : ℕ} (ht : 20 ≤ T) {R : ℝ} (hr : 0 < R) :
    ∃ᶠ n : ℕ in atTop, ∃ N, StageAt h c R T n N := by
  have hf := H.unitH1
  obtain ⟨D,hD,hR⟩ := risk_rough H
  let A := slopeEnergy h
  have ha : 0 < A := H.energy
  let B := 100 + 4 * (T:ℝ) + (R+1)*A + 200 * 48 * (D+1) / A
  have hb : 0 < B := by unfold B; positivity
  have hl : 100 + 4 * (T:ℝ) + (R+1)*A ≤ B := by unfold B; exact le_add_of_nonneg_right (by positivity)
  have hl' : 200 * 48 * (D+1) / A ≤ B := by unfold B; exact le_add_of_nonneg_left (by positivity)
  have ht' : (20:ℝ) ≤ T := by exact_mod_cast ht
  have hj : 0 < (R+1)*A := by positivity
  rw [frequently_iff]
  intro U hU
  have hp : ∀ᶠ n in atTop, n ∈ U := hU
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hp.and ((level_window hf (T := 20) (by norm_num)).and
    (unitScale_pos hf)))
  let ε := min (1/B) (1/(A*k+1))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨N,n,hN,hn,hs,d,hd,hd',low,e,he0,he',flat⟩ := S ε he
  have hB : B ≤ N := by
    rw [← one_div_one_div B]
    exact (one_div_le_one_div_of_le he (min_le_left _ _)).trans hN
  have h100 : (100:ℝ) ≤ N := by linarith
  have h10 : 10 ≤ N := by exact_mod_cast (by linarith : (10:ℝ) ≤ N)
  have hn0 : 0 < N := by omega
  have hN0 : (0:ℝ) < N := by positivity
  have hsmall : ε ≤ 1/B := min_le_left _ _
  have h4 : ε ≤ 1/(4*T) := hsmall.trans (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hε : ε ≤ 1/100 := hsmall.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have near := count_near H hn hn0 ht h4 hs
  have near' : Near h 20 n N := by
    apply le_trans _ near
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 20 ≤ 2*T)) (abs_nonneg _)
  obtain ⟨c1,c2,c3,c4⟩ := stage_scales H h10 hn hε hs
  have hkN : A*k + 1 ≤ N := by
    rw [← one_div_one_div (A*k+1)]
    exact (one_div_le_one_div_of_le he (min_le_right _ _)).trans hN
  have hkn : (k:ℝ) ≤ n := by
    refine le_trans ?_ c4
    rw [le_div_iff₀ H.energy]
    change _ * A ≤ _
    linarith [show (N:ℝ) ≤ N^3 from le_self_pow₀ (by linarith) three_ne_zero]
  obtain ⟨hu,hwin,hγ⟩ := hk n (by exact_mod_cast hkn)
  have hsc := Values.scale_pos (by omega : 2 ≤ N)
  have htiny : 1/B * (D+1) * Values.scale N ≤ 1/200 * unitScale (dens h) h n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left c2 (by norm_num : (0:ℝ) ≤ 1/200))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hsc.le
    rw [div_le_iff₀ ha] at hl'
    change _ ≤ 1/200 * (A/48)
    field_simp; linarith
  have err (m : ℕ) (hw : Win N m) :
      |riskAt (dens h) n m + (∫ x, dens h x ^ 2) / n - rough h n m| ≤
      1/200 * unitScale (dens h) h n := by
    refine (hR N n m h10 hn c4 hw).trans (le_trans ?_ htiny)
    apply mul_le_mul_of_nonneg_right _ hsc.le
    rw [show 1/B * (D+1) = (D+1) / B by ring]; gcongr; linarith
  have lift : (R+1)*unitScale (dens h) h n ≤ Values.scale N / d := by
    have h1 : (R+1)*A ≤ 1/d :=
      (show (R+1)*A ≤ B by linarith).trans (by
        rw [le_div_iff₀ hd, mul_comm]; exact (le_div_iff₀ hb).mp (hd'.trans hsmall))
    calc
      _ ≤ (R+1)*(A*Values.scale N) := by gcongr
      _ = (R+1)*A*Values.scale N := by ring
      _ ≤ 1/d*Values.scale N := by gcongr
      _ = _ := by ring
  have gap (m : ℕ) (hw : Win N m) (hne : m ≠ N) :
      riskAt (dens h) n N + R * unitScale (dens h) h n ≤ riskAt (dens h) n m := by
    linarith only [low m hw hne, (abs_le.mp (err N ⟨hn0, by simp⟩)).2,
      (abs_le.mp (err m hw)).1, lift, hγ]
  refine ⟨n,hu,N,hn0,near,near',?_,?_,?_,?_⟩
  · obtain ⟨m,hm,hk⟩ := exists_risk (dens h) n hγ
    by_cases eq : m = N
    · rwa [eq] at hk
    have hw := win_of_near c1 hm h10 (hwin m hm (by linarith))
    linarith [gap m hw eq, mul_pos hr hγ]
  · intro m hm
    have hb0 := bestCount_pos H.energy hn
    have hm0 : 0 < m := by
      by_contra hz
      rw [Near, Nat.eq_zero_of_not_pos hz] at hm
      simp only [Nat.cast_zero, zero_sub, abs_neg, abs_of_pos hb0, Nat.cast_ofNat] at hm
      linarith
    exact gap m (win_of_near c1 hm0 h10 ((mem_win (by norm_num) hb0).mpr hm))
  · intro m hm hle
    refine (flat m hm hle).trans (le_trans ?_ htiny)
    apply mul_le_mul_of_nonneg_right _ hsc.le
    exact (he'.trans (hd'.trans hsmall)).trans (le_mul_of_one_le_right (by positivity) (by linarith))
  · intro m hm hle
    have hnm : (N:ℝ) ≤ m := by exact_mod_cast hm
    have hsqrt : 10 * √N ≤ N := by
      have : 10 ≤ √N := by exact Real.le_sqrt_of_sq_le (by linarith)
      nlinarith [sq_sqrt hN0.le]
    exact err m ⟨by omega,by rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ m - (N:ℝ))]; linarith⟩

end OracleCount.RegularSecond.Counter
