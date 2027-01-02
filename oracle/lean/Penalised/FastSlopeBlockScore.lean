module
public import Penalised.FastSlopeBlockTaylor
import Mathlib.Tactic

/-! Empirical power score with the price correction retained in the affine baseline. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockScore
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}

def physical (y h r : ℝ) (e : Bin) := WienerMap.pair (coord y h r) e

def height (X : Fin n → ℝ) (y h r : ℝ) (e : Bin) :=
  sampleHeight X (coord y h r e.1) (coord y h r e.2)

def scoreError (α p u r h L M δ : ℝ) :=
  L*r*u^(α-1)*err α M (h*M/u) δ + 4*u^α*(|p| *(modulus α*(h*M/u)))

theorem correction {x l t : ℝ} (hu : 0 < u) (hn : h*M/u ≤ 1/2)
    (hx : |x-u| ≤ h*M) (α p : ℝ) (X : Fin n → ℝ) :
    |p*((x/u)^α-1)*(1-sampleMass X l t)| ≤ |p| *(modulus α*(h*M/u)) := by
  have ht := relative hu hx
  have hp := (mod_bound α _ (ht.trans hn)).trans
    (mul_le_mul_of_nonneg_left ht (mod_nonneg α))
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (mass_bounds X l t).2)]
  exact (mul_le_of_le_one_right (by positivity) (sub_le_self _ (mass_bounds X l t).1)).trans
    (mul_le_mul_of_nonneg_left hp (abs_nonneg _))

theorem score (s : Scale b u r h L) (k : Window u h M δ)
    (hc : (n:ℝ)*h^3 = L) (ha : 0 ≤ α) (p : ℝ)
    (he : 1/4 ≤ e.2-e.1)
    (hx : Near u h M δ (height X y h r e) (SlopeBlockModel.target b L W e)) :
    let l := coord y h r e.1
    let t := coord y h r e.2
    |u^α * (actual α p u X l t - affine α p u X l t - (SlopeBlockModel.gain L W e - p))| ≤
      (e.2-e.1)*scoreError α p u r h L M δ := by
  intro l t
  have hu := s.height
  have hh := s.width
  have hr := s.length
  have hL := s.level
  have hm := k.size
  have ht : e.1 < e.2 := by linarith
  have hw : l < t := s.mono y ht
  have ha' := rpow_pos_of_pos hu α
  let z := SlopeBlockModel.target b L W e
  let a := powerDev α (height X y h r e) u
  have hd : |(n:ℝ)*(t-l)*a-u^α*SlopeBlockModel.gain L W e| ≤
      (e.2-e.1)*(L*r*u^(α-1)*err α M (h*M/u) δ) := by
    have hv := k.approx ha hx k.anchor
    rw [sub_zero] at hv
    have eq : u^α*SlopeBlockModel.gain L W e = (n:ℝ)*(t-l)*(u^(α-1)*h^2*z^2) := by
      rw [← s.gain_eq ht W,rpow_sub hu,rpow_one,length_eq]
      unfold z
      nth_rw 1 [← hc]
      ring
    rw [eq,← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hw.le))]
    refine (mul_le_mul_of_nonneg_left hv (mul_nonneg (Nat.cast_nonneg n)
      (sub_nonneg.mpr hw.le))).trans_eq ?_
    rw [length_eq,← hc]
    ring
  let c := p*((height X y h r e/u)^α-1)*(1-sampleMass X l t)
  have hp : |u^α*c| ≤ (e.2-e.1)*(4*u^α*(|p| *(modulus α*(h*M/u)))) := by
    rw [abs_mul,abs_of_pos ha']
    refine (mul_le_mul_of_nonneg_left (correction hu k.narrow hx.1 α p X) ha'.le).trans ?_
    have := mod_nonneg α
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right he (by positivity))
  rw [local_identity hw hu]
  change |u^α*((n:ℝ)*(t-l)/u^α*a - p - c - (SlopeBlockModel.gain L W e - p))| ≤ _
  rw [show u^α*((n:ℝ)*(t-l)/u^α*a - p - c - (SlopeBlockModel.gain L W e - p)) =
    (n:ℝ)*(t-l)*a-u^α*SlopeBlockModel.gain L W e-u^α*c by field_simp; ring,scoreError,mul_add]
  exact (abs_sub ..).trans (add_le_add hd hp)

end OracleCount.Penalised.Extreme.Fast.SlopeBlockScore
