module
public import RegularSecond.Split.WaveEnvelope

/-! # Uniform projection estimates on the ten-percent window -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split.Wave
open LineValues
variable {ψ ψ' : ℝ → ℝ} {N : ℕ} {R h a ω b β I V W D ε κ T : ℝ}

private theorem approximation (H : Bdd ψ ψ' R) (hh : 0 < h) (β : ℝ) (N : ℕ) (a : ℝ) :
    let F := env ψ (freq N h) (arg h a)
    let F' := env' ψ ψ' (freq N h) (arg h a)
    |S β ψ N h a - 4 * β^2 * (1/h)^2 * J ψ (freq N h) (arg h a)| ≤
      β^2 * (4 * (1/h) * (∫ x, |2*F x*F' x|) + ∫ x, F' x ^ 2) := by
  intro F F'
  have Q := bdd H (freq N h) (arg h a)
  have e1 := Q.square.riemann hh a
  have e2 := (Q.incr hh a).2
  let X := ∑' k : ℤ, F (a + k*h)^2
  let Y := ∑' k : ℤ, (F (a + (k+1:ℤ)*h) - F (a + k*h))^2
  let A := J ψ (freq N h) (arg h a)
  change |h * X - A| ≤ h * (∫ x, |2*F x*F' x|) at e1
  change Y ≤ h * ∫ x, F' x ^ 2 at e2
  have e3 : 0 ≤ Y := tsum_nonneg fun _ => sq_nonneg _
  have e : S β ψ N h a - 4 * β^2 * (1/h)^2 * A =
      β^2 * (4 / h^2 * (h*X - A) - (1/h)*Y) := by
    rw [alternating H hh]
    change β^2/h * (4*X - Y) - 4 * β^2 * (1/h)^2 * A = _
    field_simp; ring
  rw [e,abs_mul,abs_of_nonneg (sq_nonneg β)]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (sq_nonneg _)
  rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 4 / h^2 by positivity),
    abs_of_pos (show (0:ℝ) < 1/h by positivity),abs_of_nonneg e3]
  refine (add_le_add (mul_le_mul_of_nonneg_left e1 (by positivity))
    (mul_le_mul_of_nonneg_left e2 (by positivity))).trans_eq ?_
  field_simp

/-- Within the resonant band, replace the edge sum by the integral
of the squared slowly modulated bump, uniformly over origins. -/
theorem near (H : Bdd ψ ψ' R) (hI : ∫ x, ψ x ^ 2 = I) (hI0 : 0 < I)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hV : ∫ x, |2*ψ x*ψ' x| ≤ κ*N*I)
    (hW : ∫ x, ψ' x ^ 2 ≤ κ*N^2*I) (hw : Win N h) (hb : band N κ h) (β a : ℝ) :
    |S β ψ N h a - 4 * β^2 * N^2 * J ψ (freq N h) (arg h a)| ≤
      120 * κ * (β^2 * N^2 * I) := by
  obtain ⟨hh,_,hμ,_⟩ := hw.bounds
  have hμ' : 1/h ≤ 2*N := by linarith
  have hω : |freq N h| ≤ 4 * (κ * N) := by
    rw [freq,abs_mul,abs_of_pos pi_pos,abs_sub_comm]
    exact mul_le_mul pi_lt_four.le hb (abs_nonneg _) (by norm_num)
  have hω2 : |freq N h|^2 ≤ 16 * (κ*N^2) := by
    calc _ ≤ (4*(κ*N))^2 := pow_le_pow_left₀ (abs_nonneg _) hω _
         _ = 16 * (κ^2 * N^2) := by ring
         _ ≤ _ := by gcongr; nlinarith
  let ω := freq N h
  let b := arg h a
  let F := env ψ ω b
  let F' := env' ψ ψ' ω b
  have v : (∫ x, |2*F x*F' x|) ≤ 9 * κ * N * I := by
    refine (variation H ω b).trans ?_
    rw [hI]
    calc _ ≤ κ*N*I + 2*(4*(κ*N))*I := by gcongr
         _ = _ := by ring
  have w : (∫ x, F' x ^ 2) ≤ 34 * κ * N^2 * I := by
    refine (energy H ω b).trans ?_
    rw [hI]
    calc _ ≤ 2*(κ*N^2*I) + 2*(16*(κ*N^2))*I := by gcongr
         _ = _ := by ring
  have e : |(1/h)^2 - (N:ℝ)^2| ≤ 3*κ*N^2 := by
    rw [sq_sub_sq,abs_mul,abs_of_pos (show 0 < 1/h + (N:ℝ) by positivity)]
    calc _ ≤ 3*N * (κ*N) := mul_le_mul (by linarith) hb (abs_nonneg _) (by positivity)
         _ = _ := by ring
  have hj : J ψ ω b ≤ I := (J_le H ω b).trans_eq hI
  have hj0 : 0 ≤ J ψ ω b := integral_nonneg fun _ => sq_nonneg _
  have hi : 0 ≤ ∫ x, |2*F x*F' x| := integral_nonneg fun _ => abs_nonneg _
  refine (abs_sub_le _ (4 * β^2 * (1/h)^2 * J ψ ω b) _).trans ?_
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hj0,
    abs_of_nonneg (show 0 ≤ 4*β^2 by positivity)]
  refine (add_le_add (approximation H hh β N a)
    (mul_le_mul (mul_le_mul_of_nonneg_left e (by positivity)) hj hj0 (by positivity))).trans ?_
  change β^2 * (4 * (1/h) * (∫ x, |2*F x*F' x|) + (∫ x, F' x ^ 2)) + _ ≤ _
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hμ' (by norm_num)) v hi
      (by positivity)) w) (sq_nonneg _)) le_rfl).trans ?_
  linarith [show 0 ≤ κ * β^2 * N^2 * I by positivity]

/-- Outside a fixed number of resonant frequencies the oscillatory
sum bound costs at most three units per wave. -/
theorem far (H : Bdd ψ ψ' R) (hI : ∫ x, ψ x ^ 2 = I)
    (hV : ∫ x, |2*ψ x*ψ' x| = V) (hI0 : 0 < I) (hT0 : 0 < T)
    (hT : 4*V ≤ T*I) (hNV : 40 * V ≤ N * I) (hw : Win N h)
    (ht : T ≤ |1/h - N|) (β a : ℝ) :
    S β ψ N h a ≤ 3 * (β^2 * N^2 * I) := by
  obtain ⟨hh,w1,w2,w3,w4⟩ := hw.bounds
  have V0 : 0 ≤ V := hV ▸ integral_nonneg fun _ => abs_nonneg _
  have s1 := sin_ge hw
  have s2 : 0 < 2 * (h * T) := by positivity
  have s3 : 2 * (h * T) ≤ |sin (π * (N * h))| := le_trans (by gcongr) s1
  have b1 := H.wave_le (β := β) hh a (abs_pos.mp (s2.trans_le s3))
  rw [hI, hV] at b1
  set S1 := ∑' k : ℤ, (wave β ψ N (a + (k + 1 : ℤ) * h) - wave β ψ N (a + k * h)) ^ 2
  have hβ : 0 ≤ β ^ 2 := sq_nonneg _
  have c1 : V / (2 * |sin (π * (N * h))|) ≤ I / 16 / h := by
    calc _ ≤ V / (2 * (2 * (h * T))) := by gcongr
      _ ≤ T * I / 4 / (2 * (2 * (h * T))) := by gcongr; linarith
      _ = _ := by field_simp; norm_num
  have c2 : V ≤ I / 32 / h := by
    rw [le_div_iff₀ hh]
    nlinarith [mul_le_mul_of_nonneg_right hNV hh.le]
  have c3 : S1 / h ≤ 35 / 16 * (β ^ 2 * (1 / h) ^ 2 * I) := by
    rw [div_le_iff₀ hh]
    calc _ ≤ 2 * β ^ 2 * (I / h + I / 32 / h + I / 16 / h) := b1.trans (by gcongr)
      _ = 35 / 16 * (β ^ 2 * (1 / h) ^ 2 * I) * h := by field_simp; ring
  have c4 : S1 / h ≤ 3 * (β ^ 2 * N ^ 2 * I) := by
    calc _ ≤ 35 / 16 * (β ^ 2 * (11 / 10 * N) ^ 2 * I) := c3.trans (by gcongr)
      _ = 847 / 320 * (β ^ 2 * N ^ 2 * I) := by ring
      _ ≤ _ := by gcongr; norm_num
  exact c4

end OracleCount.RegularSecond.Split.Wave
