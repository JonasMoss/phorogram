module
public import BestCount.Exists
import Mathlib.Tactic

/-! **Prices above Λ in the local model.** On [0,L] the data are x²/2+W(x), and Λ = 2 log(1/d). At the price qΛ
with q > 1 the loss of an exact fit is about q^(2/3)·(6Λ)^(2/3)/12 per unit of length: only the bias is left. The
proof compares the fit with equal bins of width (6qΛ)^(1/3). See oracle/notes/price-per-bin.md. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.PriceSides
open Penalised.Local BestWidth DropCuts BestCount

variable {W : Path} {d L H Λ e ε s t β σ k δ : ℝ} {l : List Bin} {r : ℕ}

/-- One inequality for the fit and one for each width force bias s²/12, long bins 1/(6s), and no short bins. -/
theorem above_num (hs : 1 < s) (ht : 0 < t) (ht1 : t ≤ 1/20) (hδ : 0 ≤ δ) (hδ1 : δ ≤ t^2) (hσ : 0 ≤ σ)
    (hA : β+s^3*k+(s^3-1)*σ ≤ s^2/4+δ) (hJ : ∀ x, 0 ≤ x → x ≤ 2*s → x^2/4-x^3*k-δ ≤ β) :
    |β-s^2/12| ≤ 3*t*s^2 ∧ (s^3-1)*σ ≤ 2*δ := by
  have s0 : 0 < s := by linarith
  have s3 : 1 < s^3 := one_lt_pow₀ hs (by decide)
  have s2 : 1 < s^2 := one_lt_pow₀ hs (by decide)
  have j0 := hJ s s0.le (by linarith)
  have hσ' : 0 ≤ (s^3-1)*σ := mul_nonneg (by linarith) hσ
  have tt : t^2 ≤ t*(1/20) := by nlinarith
  have δ2 : δ ≤ t^2*s^2 := hδ1.trans (by nlinarith [sq_nonneg t])
  refine ⟨?_,by linarith⟩
  -- μ is the number of long bins, in units of its value at price Λ
  obtain ⟨μ,hμ⟩ : ∃ μ, μ = s*k := ⟨_,rfl⟩
  have e0 : s^3*k = s^2*μ := by rw [hμ]; ring
  have j1 := hJ (s*(1+t)) (by positivity) (by nlinarith)
  have j2 := hJ (s*(1-t)) (mul_nonneg s0.le (by linarith)) (by nlinarith)
  have e1 : (s*(1+t))^2/4-(s*(1+t))^3*k = s^2*((1+t)^2/4-(1+t)^3*μ) := by rw [hμ]; ring
  have e2 : (s*(1-t))^2/4-(s*(1-t))^3*k = s^2*((1-t)^2/4-(1-t)^3*μ) := by rw [hμ]; ring
  rw [e1] at j1
  rw [e2] at j2
  rw [e0] at hA j0
  have S : 0 < s^2 := by positivity
  have lo : 1/6-2*t ≤ μ := by
    have h : s^2*(t*((2+t)/4-2*t)) ≤ s^2*(t*(μ*(3+3*t+t^2))) := by nlinarith
    have h := le_of_mul_le_mul_left (le_of_mul_le_mul_left h S) ht
    by_contra hc
    have : μ*(3+3*t+t^2) ≤ (1/6-2*t)*(3+3*t+t^2) := mul_le_mul_of_nonneg_right (not_le.mp hc).le (by positivity)
    nlinarith [pow_pos ht 3]
  have hi : μ ≤ 1/6+2*t := by
    have h : s^2*(t*(μ*(3-3*t+t^2))) ≤ s^2*(t*((2-t)/4+2*t)) := by nlinarith
    have h := le_of_mul_le_mul_left (le_of_mul_le_mul_left h S) ht
    by_contra hc
    have : (1/6+2*t)*(3-3*t+t^2) ≤ μ*(3-3*t+t^2) := mul_le_mul_of_nonneg_right (not_le.mp hc).le (by nlinarith)
    nlinarith [pow_pos ht 3]
  have a1 := mul_le_mul_of_nonneg_left lo S.le
  have a2 := mul_le_mul_of_nonneg_left hi S.le
  have a3 : t^2*s^2 ≤ t*s^2 := by gcongr; nlinarith
  rw [abs_le]; constructor <;> nlinarith

/-- Equal bins of width about sH, at the price s³Λ. -/
theorem equal_bins (z : Sizes e d L H Λ r) (he1 : e ≤ 1/100) (hd : d ≤ 1/4) (hL : 1 ≤ L) (hs : 1 < s)
    (hX : ∀ l, BestWidth.Wide d 0 L l → |2*total (cross W 1) l| ≤ e*total (Penalised.Local.bias 1) l+e*(H^2*L)) :
    ∃ l, BestWidth.Wide d 0 L l ∧ total (cost W 1 (s^3*Λ) 0) l ≤ (s^2/4+(2*s^2+s^3+1)*e)*(H^2*L) := by
  have d0 := z.d0
  have L0 := z.L0
  have H0 := z.H0
  have he : 0 < e := by by_contra hc; have := z.H1; nlinarith
  have H100 : 100 ≤ H := by nlinarith [z.H1]
  have sH : 100 ≤ s*H := by nlinarith
  set m := ⌈L/(s*H)⌉₊
  have m1 : L ≤ m*(s*H) := by have := Nat.le_ceil (L/(s*H)); rwa [div_le_iff₀ (by positivity)] at this
  have m2 : (m:ℝ) ≤ L/(s*H)+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have m0 : (0:ℝ) < m := by
    by_contra hc
    have : (m:ℝ) = 0 := le_antisymm (not_lt.mp hc) (Nat.cast_nonneg m)
    rw [this,zero_mul] at m1; linarith
  have m3 : m*d ≤ L := by
    have : L/(s*H) ≤ L := div_le_self L0.le (by linarith)
    nlinarith
  obtain ⟨l,g1,g2,g3⟩ := row (d := d) (g := L/m) (by rw [le_div_iff₀ m0]; linarith) m 0 0
  simp only [Nat.cast_zero,zero_mul,zero_add] at g1
  rw [mul_div_cancel₀ _ m0.ne'] at g1
  refine ⟨l,g1,?_⟩
  have P0 : 0 < H^2*L := by positivity
  have b1 : total (Penalised.Local.bias 1) l ≤ s^2/12*(H^2*L) := by
    rw [g3]
    have : L/m ≤ s*H := by rw [div_le_iff₀ m0]; linarith
    calc m*((L/m)^3/12) = (L/m)^2*L/12 := by field_simp
      _ ≤ (s*H)^2*L/12 := by gcongr
      _ = _ := by ring
  have b2 : s^3*Λ*m ≤ s^2/6*(H^2*L)+s^3*(e*(H^2*L)) := by
    have hΛ : 0 ≤ Λ := by have := z.cube; have : 0 < H^3 := by positivity
                          linarith
    calc s^3*Λ*m ≤ s^3*Λ*(L/(s*H)+1) := by gcongr
      _ = s^3*(H^3/6)*(L/(s*H))+s^3*Λ := by rw [z.cube]; ring
      _ = s^2/6*(H^2*L)+s^3*Λ := by field_simp
      _ ≤ _ := by gcongr; exact z.L1
  have n0 := Wide.noise_nonneg (W := W) d0 g1
  have x0 := (abs_le.mp (hX l g1)).2
  have b3 : e*total (Penalised.Local.bias 1) l ≤ e*(s^2/12*(H^2*L)) := by gcongr
  rw [price,cost_parts,g2]
  have : 0 ≤ s^2*(e*(H^2*L)) := by positivity
  nlinarith

/-- The same with the errors of the noise and of the cross term still in place. -/
theorem above_abs (hs : 1 < s) (ht : 0 < t) (ht1 : t ≤ 1/20) : ∃ e₀ > 0, e₀ ≤ 1/100 ∧ ∀ e β σ k : ℝ, 0 < e → e ≤ e₀ →
    0 ≤ β → 0 ≤ σ → 0 ≤ k → (1-e)*β+(s^3-e)*k+(s^3-1-e)*σ ≤ s^2/4+(2*s^2+s^3+3)*e →
    (∀ x, 0 ≤ x → x^2/4*(1-6*e*σ)-x^3*k ≤ β) → |β-s^2/12| ≤ 3*t*s^2 ∧ (1+e)*σ+e*k+e ≤ t*s^2 := by
  have s3 : 1 < s^3 := one_lt_pow₀ hs (by decide)
  have s2 : 1 < s^2 := one_lt_pow₀ hs (by decide)
  obtain ⟨q,hq⟩ : ∃ q, q = s^3-1 := ⟨_,rfl⟩
  have q0 : 0 < q := by linarith
  obtain ⟨C,hC⟩ : ∃ C, C = 2*s^2+s^3+3 := ⟨_,rfl⟩
  have C1 : 1 ≤ C := by linarith
  obtain ⟨K,hK⟩ : ∃ K, K = 2*(s^2/4+C) := ⟨_,rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  obtain ⟨R,hR⟩ : ∃ R, R = K+K/q := ⟨_,rfl⟩
  have R0 : 0 < R := by rw [hR]; positivity
  obtain ⟨δ,hδ⟩ : ∃ δ, δ = min (t^2) (min (t*q/8) (t/4)) := ⟨_,rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have δ1 : δ ≤ t^2 := by rw [hδ]; exact min_le_left _ _
  have δ2 : δ ≤ t*q/8 := by rw [hδ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have δ3 : δ ≤ t/4 := by rw [hδ]; exact (min_le_right _ _).trans (min_le_right _ _)
  have D0 : 0 < C+R+6*s^2*R := by positivity
  refine ⟨min (1/100) (min (q/2) (δ/(C+R+6*s^2*R))),by positivity,min_le_left _ _,
    fun e β σ k he hle β0 σ0 k0 A0 J => ?_⟩
  obtain ⟨he1,hle⟩ := le_min_iff.mp hle
  obtain ⟨he2,he3⟩ := le_min_iff.mp hle
  rw [le_div_iff₀ D0] at he3
  have he4 : e*C+e*R+6*(e*(s^2*R)) ≤ δ := by linarith
  rw [← hC,← hq,show s^3 = q+1 by linarith] at A0
  have p1 : 0 ≤ e*C := by positivity
  have p2 : 0 ≤ e*R := by positivity
  have p3 : 0 ≤ e*(s^2*R) := by positivity
  have A1 : β+k+q*σ ≤ K := by
    have q1 : e*C ≤ 1*C := by gcongr; linarith
    have q2 : e*β ≤ 1/2*β := by gcongr; linarith
    have q3 : e*σ ≤ q/2*σ := by gcongr
    have q4 : e*k ≤ 1/2*k := by gcongr; linarith
    have q5 : 0 ≤ q*k := by positivity
    rw [hK]; linarith
  have qσ : 0 ≤ q*σ := by positivity
  have A2 : β+σ+k ≤ R := by
    have : σ ≤ K/q := by rw [le_div_iff₀ q0]; linarith
    rw [hR]; linarith
  have A4 : e*(β+σ+k) ≤ e*R := by gcongr
  have A3 : β+s^3*k+(s^3-1)*σ ≤ s^2/4+δ := by
    rw [← hq,show s^3 = q+1 by linarith]; linarith
  have J' (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 2*s) : x^2/4-x^3*k-δ ≤ β := by
    have h1 := J x hx
    have h2 : x^2/4*(6*e*σ) ≤ (2*s)^2/4*(6*e*R) := by gcongr; linarith
    linarith
  obtain ⟨c1,c2⟩ := above_num hs ht ht1 δ0.le δ1 σ0 A3 J'
  refine ⟨c1,?_⟩
  have c3 : σ ≤ t/4 := by
    have : q*σ ≤ q*(t/4) := by rw [← hq] at c2; linarith
    exact le_of_mul_le_mul_left this q0
  have h2 : e*1 ≤ e*C := by gcongr
  have h5 : 0 ≤ e*β := by positivity
  have h6 : t*1 ≤ t*s^2 := by gcongr
  linarith

/-- The loss of an exact fit at the price s³Λ, for one path. The noise is small. -/
theorem above_det (hs : 1 < s) (ht : 0 < t) (ht1 : t ≤ 1/20) : ∃ e₀ > 0, ∀ e, 0 < e → e ≤ e₀ → ∀ {d L H Λ r W l},
    Sizes e d L H Λ r → Fine e d L H Λ r W → d ≤ 1/4 → 1 ≤ L → IsFit d (s^3*Λ) L W l →
    |total (risk W 1) l-s^2/12*(H^2*L)| ≤ 4*t*s^2*(H^2*L) ∧ total (noise W) l ≤ t*s^2*(H^2*L) := by
  obtain ⟨e₀,h0,h01,num⟩ := above_abs hs ht ht1
  refine ⟨e₀,h0,fun e he hle d L H Λ r W l z f hd hL hl => ?_⟩
  obtain ⟨w,opt⟩ := hl
  have H0 := z.H0
  have L0 := z.L0
  have Λ0 : 0 < Λ := by have := z.cube; have : 0 < H^3 := by positivity
                        linarith
  obtain ⟨l',w',g⟩ := equal_bins (s := s) z (hle.trans h01) hd hL hs f.cross
  have g := (opt l' w').trans g
  rw [price,cost_parts,← short_add_long l] at g
  have fN := f.noise l w
  have fX := abs_le.mp (f.cross l w)
  have B0 := bias_nonneg z.d0 w
  have N0 := Wide.noise_nonneg (W := W) z.d0 w
  have s0 := short_nonneg l
  have k0 := long_nonneg l
  have J := fun x hx => bias_units (x := x) z w hx
  rw [risk_parts]
  generalize total (Penalised.Local.bias 1) l = B at *
  generalize total (noise W) l = N at *
  generalize total (cross W 1) l = X at *
  generalize short l = a at *
  generalize long l = b at *
  have P0 : 0 < H^2*L := by positivity
  generalize H^2*L = P at *
  obtain ⟨β,hβ⟩ : ∃ β, β = B/P := ⟨_,rfl⟩
  obtain ⟨σ,hσ⟩ : ∃ σ, σ = Λ*a/P := ⟨_,rfl⟩
  obtain ⟨k,hk⟩ : ∃ k, k = Λ*b/P := ⟨_,rfl⟩
  have eβ : B = β*P := by rw [hβ]; field_simp
  have eσ : Λ*a = σ*P := by rw [hσ]; field_simp
  have ek : Λ*b = k*P := by rw [hk]; field_simp
  rw [← hβ,← hσ,← hk] at J
  have e1 : (1+e)*Λ*a+e*Λ*b = ((1+e)*σ+e*k)*P := by linear_combination (1+e)*eσ+e*ek
  have e2 : s^3*Λ*(a+b) = s^3*(σ+k)*P := by linear_combination s^3*(eσ+ek)
  rw [e1] at fN
  rw [e2,eβ] at g
  rw [eβ] at fX ⊢
  obtain ⟨c1,c2⟩ := num e β σ k he hle (by rw [hβ]; positivity) (by rw [hσ]; positivity) (by rw [hk]; positivity) (by
    refine le_of_mul_le_mul_right ?_ P0
    linarith [fX.1]) J
  have c3 := mul_le_mul_of_nonneg_right c2 P0.le
  have hN : N ≤ t*s^2*P := by linarith
  refine ⟨?_,hN⟩
  have c4 := abs_le.mp c1
  have c5 := mul_le_mul_of_nonneg_right c4.1 P0.le
  have c6 := mul_le_mul_of_nonneg_right c4.2 P0.le
  rw [abs_le]; constructor <;> linarith

/-- **The loss at the price qΛ, q > 1, in the local model.** For small least widths d and then long intervals, every
exact least squares fit with the price q·2 log(1/d) per bin has loss q^(2/3)·(6^(2/3)/12)·(2 log(1/d))^(2/3) per unit
of length, up to a factor near 1 and with probability near 1. -/
theorem local_above {q : ℝ} (hq : 1 < q) (hε : 0 < ε) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ L : ℝ in atTop,
    wiener {W | ∃ l, IsFit d (q*(2*Real.log (1/d))) L W l ∧
      ε ≤ |total (risk W 1) l/((2*Real.log (1/d))^(2/3:ℝ)*L)-q^(2/3:ℝ)*(6^(2/3:ℝ)/12)|} ≤ ENNReal.ofReal ε := by
  have q0 : 0 < q := by linarith
  set s := q^(1/3:ℝ)
  have hs : 1 < s := Real.one_lt_rpow hq (by norm_num)
  have e3 : s^3 = q := by simp only [s]; rw [← Real.rpow_natCast,← Real.rpow_mul q0.le]; norm_num
  have e2 : s^2 = q^(2/3:ℝ) := by simp only [s]; rw [← Real.rpow_natCast,← Real.rpow_mul q0.le]; norm_num
  set c : ℝ := 6^(2/3:ℝ)
  have c0 : 0 < c := by positivity
  set t := min (1/20) (ε/(8*s^2*c))
  have t0 : 0 < t := by simp only [t]; positivity
  have t2 : 4*t*s^2*c < ε := by
    have : t ≤ ε/(8*s^2*c) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨e₀,he₀,main⟩ := above_det hs t0 (min_le_left _ _)
  have em : 0 < min e₀ (1/100) := by positivity
  filter_upwards [fine_event em (min_le_right _ _) hε,logs_tendsto.eventually (eventually_gt_atTop 0),self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iic_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with d h1 Λ0 hd hd4
  filter_upwards [h1,eventually_ge_atTop 1] with L ⟨z,Z,iZ,pZ,mZ,hZ⟩ hL
  have L0 := z.L0
  have hsub : {W | ∃ l, IsFit d (q*(2*Real.log (1/d))) L W l ∧
      ε ≤ |total (risk W 1) l/((2*Real.log (1/d))^(2/3:ℝ)*L)-q^(2/3:ℝ)*(c/12)|} ⊆ {W | 1 ≤ Z W} := by
    rintro W ⟨l,hl,hW⟩
    by_contra hc
    rw [← e3] at hl
    have h := (main _ em (min_le_left _ _) z (hZ W (not_le.mp hc)) hd4 hL hl).1
    rw [real_sq Λ0.le] at h
    have p : 0 < logs d^(2/3:ℝ)*L := by positivity
    change ε ≤ |total (risk W 1) l/(logs d^(2/3:ℝ)*L)-q^(2/3:ℝ)*(c/12)| at hW
    have e4 : total (risk W 1) l/(logs d^(2/3:ℝ)*L)-q^(2/3:ℝ)*(c/12) =
        (total (risk W 1) l-s^2/12*(c*logs d^(2/3:ℝ)*L))/(logs d^(2/3:ℝ)*L) := by rw [← e2]; field_simp
    rw [e4,abs_div,abs_of_pos p,le_div_iff₀ p] at hW
    have : 4*t*s^2*c*(logs d^(2/3:ℝ)*L) < ε*(logs d^(2/3:ℝ)*L) := mul_lt_mul_of_pos_right t2 p
    have e5 : 4*t*s^2*(c*logs d^(2/3:ℝ)*L) = 4*t*s^2*c*(logs d^(2/3:ℝ)*L) := by ring
    linarith
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ pZ) iZ 1
  linarith

end OracleCount.PriceSides
