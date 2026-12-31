import OneFraction.Cut
import Mathlib.Tactic

/-! # All cuts of narrow bins on a calm sample are good

`good_cut` puts `gain_bounds` in terms of the sample. -/
open Real MeasureTheory Set
noncomputable section
namespace OracleCount.OneFraction
open AllowedBins AllowedBins.CutTree SharpRisk Penalised Penalised.Extreme.Fast.Bias

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {F : ℝ → ℝ → ℝ} {η a M K l r m ω θ τ κ : ℝ} {t : CutTree}

/-- The number of observations and the standardized number on the left of the cut. -/
def cutSt (f : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (X : Fin n → ℝ) (l r : ℝ) : ℝ :=
  st (share f F l r) (num X (Ico l r)) (num X (Ico l (cut F l r)))

/-- What is asked of one bin and its two parts. -/
def Tidy (f : ℝ → ℝ) (X : Fin n → ℝ) (θ x y : ℝ) : Prop := |massErr f X x y| ≤ θ*(y-x)

theorem tidy_height (h : Tidy f X θ l r) (hlr : l < r) : |sampleHeight X l r - avg f (l,r)| ≤ θ := by
  have w := sub_pos.2 hlr
  have e : massErr f X l r = (r-l)*(sampleHeight X l r - avg f (l,r)) := by
    unfold massErr sampleHeight avg; field_simp
  unfold Tidy at h
  rw [e, abs_mul, abs_of_pos w, mul_comm] at h
  exact le_of_mul_le_mul_right h w

set_option maxHeartbeats 1000000 in
theorem good_cut (s : Score) (hf : Dens f g) (hm0 : 0 < m) (hm : ∀ x ∈ Icc (0:ℝ) 1, m ≤ f x) (hF : Away F η)
    (hω0 : 0 < ω) (hω : ω ≤ 1/8) (h0 : 0 ≤ l) (hlr : l < r) (h1 : r ≤ 1) (hn : 0 < n)
    (hτ : r-l ≤ τ) (hθ : 16*θ ≤ ω*m) (hθκ : 6*θ ≤ κ*m) (hE : (τ*slopeEnergy g)*16^2 ≤ (ω*m)^2)
    (T : Tidy f X θ l r) (T1 : Tidy f X θ l (cut F l r)) (T2 : Tidy f X θ (cut F l r) r) :
    (∀ M, avg f (l,cut F l r) ≤ M → n*change (part s X) l (cut F l r) r ≤
      (1+8*ω)*(1+ω)^3*size s M*cutSt f F X l r^2 +
        biasC m ω*(n*-change (fun e => bias f e.1 e.2) l (cut F l r) r)) ∧
    (∀ c, 0 ≤ c → c ≤ avg f (l,cut F l r) → (1-8*ω)*(1-ω)^3*size s c*cutSt f F X l r^2 -
        biasC m ω*(n*-change (fun e => bias f e.1 e.2) l (cut F l r) r) ≤ n*change (part s X) l (cut F l r) r) ∧
    |(num X (Ico l (cut F l r)):ℝ) - num X (Ico l r)*share f F l r| ≤ κ*num X (Ico l r) ∧
    n*(r-l)*(m/2) ≤ num X (Ico l r) := by
  obtain ⟨k1, k2, -⟩ := hF.halves hlr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have w := sub_pos.2 hlr
  set c := cut F l r
  set p := F l r
  have p0 : 0 < p := hF.proper.pos l r
  have p1 : p < 1 := hF.proper.lt l r
  obtain ⟨x, hx, ex⟩ := avg_attained hf.cont (e := (l,r)) ⟨h0, hlr, h1⟩
  obtain ⟨y, hy, ey⟩ := avg_attained hf.cont (e := (l,c)) ⟨h0, k1, k2.le.trans h1⟩
  obtain ⟨y', hy', ey'⟩ := avg_attained hf.cont (e := (c,r)) ⟨h0.trans k1.le, k2, h1⟩
  set Z := avg f (l,r)
  set U := avg f (l,c)
  set V := avg f (c,r)
  set z := sampleHeight X l r
  set u := sampleHeight X l c
  set v := sampleHeight X c r
  have I (x : ℝ) (a : l ≤ x) (b : x ≤ r) : x ∈ Icc (0:ℝ) 1 := ⟨h0.trans a, b.trans h1⟩
  have hZ : m ≤ Z := ex ▸ hm x (I x hx.1.le hx.2.le)
  have hU : m ≤ U := ey ▸ hm y (I y hy.1.le (hy.2.le.trans k2.le))
  have hV : m ≤ V := ey' ▸ hm y' (I y' (k1.le.trans hy'.1.le) hy'.2.le)
  have ωm : 0 < ω*m := mul_pos hω0 hm0
  have o (x : ℝ) (a : l ≤ x) (b : x ≤ r) : |f x - f l| ≤ ω*m/16 := by
    have h2 := NoFloor.osc hf h0 a (b.trans h1)
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h3 := mul_le_mul_of_nonneg_right (show x-l ≤ τ by linarith) (slopeEnergy_nonneg g)
    have : (f x - f l)^2*16^2 ≤ (ω*m)^2 := by nlinarith
    calc _ ≤ (ω*m)^2/16^2 := by rw [le_div_iff₀ (by norm_num)]; exact this
      _ = _ := by ring
  have oZ := abs_le.1 (ex ▸ o x hx.1.le hx.2.le)
  have oU := abs_le.1 (ey ▸ o y hy.1.le (hy.2.le.trans k2.le))
  have oV := abs_le.1 (ey' ▸ o y' (k1.le.trans hy'.1.le) hy'.2.le)
  have tz := abs_le.1 (tidy_height T hlr)
  have tu := abs_le.1 (tidy_height T1 k1)
  have tv := abs_le.1 (tidy_height T2 k2)
  change -θ ≤ z - Z ∧ z - Z ≤ θ at tz
  change -θ ≤ u - U ∧ u - U ≤ θ at tu
  change -θ ≤ v - V ∧ v - V ≤ θ at tv
  have m8 : ω*m ≤ m/8 := by nlinarith
  have hz : m/2 ≤ z := by linarith
  have z0 : 0 < z := by linarith
  have Z0 : 0 < Z := by linarith
  have ωz : ω*m/2 ≤ ω*z := by nlinarith
  have ωZ : ω*m ≤ ω*Z := by nlinarith
  obtain ⟨ch, cz⟩ := change_part s X hF hlr
  obtain ⟨cb, cZ⟩ := change_bias hf.cont hF hlr
  change change (part s X) l c r = (r-l)*rise s p u v at ch
  change z = p*u+(1-p)*v at cz
  change _ = (r-l)*(p*(1-p)*(U-V)^2) at cb
  change Z = p*U+(1-p)*V at cZ
  have hcl : Close s p u v U V z Z m ω := by
    refine ⟨cz, hz, ?_, ?_, ?_, ?_, ?_, Z0⟩ <;> rw [abs_le] <;> constructor <;> linarith
  -- counts
  have cN : (num X (Ico l r):ℝ) = n*(r-l)*z := by
    have := mass_num X l r
    rw [mass_height X hlr] at this
    change (r-l)*z = _ at this
    rw [eq_div_iff hn'.ne'] at this; linarith
  have ca : (num X (Ico l c):ℝ) = n*(r-l)*(p*u) := by
    have := mass_num X l c
    rw [mass_height X k1, show c-l = p*(r-l) by simp only [c, cut, p]; ring] at this
    change p*(r-l)*u = _ at this
    rw [eq_div_iff hn'.ne'] at this; linarith
  have eq : share f F l r = p*U/Z := by rw [share, ite_eq_left ⟨h0, hlr, h1⟩]
  have qq : p*U/Z*(1-p*U/Z) = p*(1-p)*(U*V/Z^2) := by
    field_simp; rw [show Z-p*U = (1-p)*V by linarith]; ring
  have dev : (num X (Ico l c):ℝ) - num X (Ico l r)*share f F l r = n*(r-l)*(p*(1-p)*((u-v) - z/Z*(U-V))) := by
    have : p*u - z*(p*U/Z) = p*(1-p)*((u-v) - z/Z*(U-V)) := by
      field_simp; linear_combination (-Z)*cz + z*cZ
    rw [ca, cN, eq, ← this]; ring
  have Q0 : 0 < n*(r-l) := mul_pos hn' w
  have P0 : 0 < p*(1-p) := mul_pos p0 (by linarith)
  have hs : n*(r-l)*(p*(1-p))*((u-v) - z/Z*(U-V))^2 = cutSt f F X l r^2*(z*(U*V/Z^2)) := by
    have U0 : 0 < U := by linarith
    have V0 : 0 < V := by linarith
    have pos : 0 < (num X (Ico l r):ℝ)*(share f F l r*(1-share f F l r)) := by
      rw [cN, eq, qq]; positivity
    rw [cutSt, st_sq pos, dev, eq, qq, cN]
    field_simp
  obtain ⟨b1, b2⟩ := gain_bounds s hcl hm0 p0.le p1.le hω0 hω Q0.le (sq_nonneg (cutSt f F X l r)) hs
  refine ⟨fun M hM => ?_, fun c' c0 hc => ?_, ?_, ?_⟩
  · have := b1 M hM; rw [ch, cb]; linarith
  · have := b2 c' c0 hc; rw [ch, cb]; linarith
  · rw [ca, cN, eq]
    have e : n*(r-l)*(p*u) - n*(r-l)*z*(p*U/Z) = n*(r-l)*p*((u-U) - U/Z*(z-Z)) := by field_simp; ring
    have UZ : U/Z ≤ 2 := by rw [div_le_iff₀ Z0]; linarith
    have UZ0 : 0 ≤ U/Z := div_nonneg (by linarith) Z0.le
    have b : |(u-U) - U/Z*(z-Z)| ≤ 3*θ := by
      have h4 := abs_sub (u-U) (U/Z*(z-Z))
      have h5 : |U/Z*(z-Z)| ≤ 2*θ := by
        rw [abs_mul, abs_of_nonneg UZ0]; exact mul_le_mul UZ (abs_le.2 tz) (abs_nonneg _) (by norm_num)
      linarith [abs_le.2 tu]
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    have b3 : |(u-U) - U/Z*(z-Z)| ≤ κ*z := b.trans (by
      have κ0 : 0 ≤ κ := by
        have : 0 ≤ κ*m := le_trans (by linarith) hθκ
        exact (mul_nonneg_iff_of_pos_right hm0).1 this
      nlinarith)
    calc _ ≤ n*(r-l)*1*(κ*z) := by gcongr
      _ = _ := by ring
  · rw [cN]; exact mul_le_mul_of_nonneg_left hz Q0.le
end OracleCount.OneFraction
