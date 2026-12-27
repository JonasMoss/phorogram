module
public import Penalised.FastWienerError
import Mathlib.Tactic

/-! Quantitative cost comparison on the actual mesh and horizon. See oracle/notes/response-tubes.md, From the derivative to the pressure. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.WienerNear
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local PressureTuple PressureGrid PressureGaussian SurvivalMenu WienerCost WienerClock WienerEdge WienerReserve WienerRule WienerAverage WienerPool WienerMap PressureSlope WienerCut WienerRepair WienerAffine WienerTile WienerLimit SurvivalGrid WienerFloor WienerPerturb WienerMove WienerGrid FlankMesh FlankExample
open scoped Classical

variable {m D L : ℕ} {G : Grid m} {p t H : ℝ}

theorem moment (hp : 1 ≤ p) (ha : WienerClock.moment 8 ≤ p)
    (hg : Family G p D L) (hs : G.step ≤ 1/p^30) :
    (∫ W, fine G W ∂wiener) ≤ (1/p^6)^10 := by
  have h₀ := zero_lt_one.trans_le hp
  have hm := hg.dimension
  rw [rpow_ofNat] at hm
  have hn : (m:ℝ)+1 ≤ p^40 := by linarith [show (1:ℝ) ≤ m from by exact_mod_cast G.size]
  have hv : 0 ≤ WienerClock.moment 8 := integral_nonneg fun _ => by dsimp; positivity
  rw [fine_avg]
  calc
    _ ≤ p^40*((1/p^30)^4*p^20) := by
      apply mul_le_mul hn _ (by positivity) (by positivity)
      exact mul_le_mul (pow_le_pow_left₀ G.pos.le hs _) (ha.trans (le_self_pow₀ hp (by decide)))
        hv (by positivity)
    _ = _ := by field_simp

theorem combine (hp : 125 ≤ p) (hh : p^8 ≤ H) (ha : WienerRepair.price ≤ p)
    (hk : 2*K+4 ≤ p) :
    WienerRepair.price + H*((2*K+4)*(1/p^6)) ≤ H*(pos p^4)^2 := by
  have h₀ : 0 < p := by linarith
  have h₁ : 1 ≤ p := by linarith
  have hh' : 0 ≤ H := (pow_nonneg h₀.le 8).trans hh
  have he : (pos p^4)^2 * p^6 = p^2 := by
    calc
      _ = p^2*(p*(pos p)^2)^4 := by ring
      _ = _ := by rw [PressureWindow.sq h₀,one_pow,mul_one]
  apply le_of_mul_le_mul_right _ (show 0 < p^6 by positivity)
  rw [mul_assoc H ((pos p^4)^2),he,add_mul,mul_assoc H, mul_assoc (2*K+4),one_div,
    inv_mul_cancel₀ (by positivity),mul_one]
  have hq : WienerRepair.price * p^6 ≤ H := by
    calc
      _ ≤ p*p^6 := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = p^7 := by ring
      _ ≤ H := (pow_le_pow_right₀ h₁ (by decide : 7 ≤ 8)).trans hh
  linarith only [hq,mul_le_mul_of_nonneg_left (show 1+(2*K+4) ≤ p^2 by nlinarith) hh']

theorem near :
    ∀ᶠ p : ℝ in atTop, ∀ {m D L : ℕ} {G : Grid m}, Family G p D L →
      p^8 ≤ m*G.step → G.step ≤ 1/p^30 →
      ∀ t ∈ Icc (pos (p+2)) (pos (p-1)),
        obj (tuple (m*G.step) (pick G t)) t ≤ F pool t + (pos p^4)^2 := by
  filter_upwards [eventually_ge_atTop (125:ℝ),eventually_ge_atTop (WienerClock.moment 8),
    eventually_ge_atTop WienerRepair.price,eventually_ge_atTop (2*K+4),
    FlankMesh.growing.eventually (eventually_ge_atTop 1025)]
    with p hp ha hb hk hlen m D L G hg hh hs t ht
  have h₀ : 0 < p := by linarith
  have h₁ : 1 ≤ p := by linarith
  have hT : 4 ≤ m*G.step := by linarith [le_self_pow₀ h₁ (by decide : 8 ≠ 0)]
  have hu : aligned G (1/2) := by
    have := aligned_add G (x := 0) ⟨0,by simp⟩ (FlankMesh.divs hg hlen).1 512
    norm_num at this ⊢
    exact this
  have ht' : |t| ≤ 1 := by
    obtain ⟨h,_,_,_,hd,_⟩ := PressureWindow.window (p := p) (by linarith)
    rw [abs_of_pos (h.trans_le ht.1)]
    exact ht.2.trans hd
  have hl : G.step ≤ 1/p^6 :=
    hs.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h₁ (by decide)))
  have hm : G.step ≤ 1/2 :=
    hl.trans (one_div_le_one_div_of_le (by norm_num) (by linarith [le_self_pow₀ h₁ (by decide : 6 ≠ 0)]))
  have hv := WienerError.comparison hg.full hu hm (by positivity) hl ht' hT (moment h₁ ha hg hs)
  apply le_of_mul_le_mul_left _ (by linarith : 0 < (m:ℝ)*G.step)
  linarith only [hv,combine hp hh hb hk]

end OracleCount.Penalised.Extreme.Fast.WienerNear
