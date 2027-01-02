module
public import Penalised.FastSlopeBlockRate
import Mathlib.Tactic

/-! A deterministic error budget independent of slope position, tilt sign and competitor. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockBudget
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt SlopeBlockClock SlopeBlockMesh SlopeBlockEvent SlopeBlockSite SlopeBlockIncrements SlopeBlockHeight SlopeBlockRate ScanSampleRate
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}
variable {B : Path} {Z T σ : ℝ}
variable {m ε : ℝ}

variable {N : ℕ → ℕ} {V H U Y : ℕ → ℝ}

variable {l A : ℝ}

def rho (l h Z : ℝ) := h*reach Z/l

def bound (α γ l A h Z ε : ℝ) :=
  Z*Z*(A^α/l)*err α (reach Z) (rho l h Z) (precision h Z ε) +
  4*A^α*(2*Z*(modulus α*rho l h Z)) +
  Z*(A^γ/l)*err γ (reach Z) (rho l h Z) (precision h Z ε)

theorem estimate (ha : 0 ≤ α) (hg : 0 ≤ γ) (hl : 0 < l) (hu : u ∈ Icc l A)
    (hh : 0 < h) (hL : L ∈ Icc (0:ℝ) Z) (hr : r ∈ Icc (0:ℝ) Z)
    (hp : |p| ≤ 2*Z) (hv : |v| ≤ 1) (he : 0 ≤ ε) :
    SlopeBlockCompare.budget α γ p v u r h L (reach Z) (precision h Z ε) ≤
    bound α γ l A h Z ε := by
  have hu' := hl.trans_le hu.1
  have hA := hu'.trans_le hu.2
  have h₁ := hL.1
  have h₂ := hr.1
  have hz := h₁.trans hL.2
  have hc : h*reach Z/u ≤ rho l h Z :=
    div_le_div_of_nonneg_left (by unfold reach; positivity) hl hu.1
  have hm : 0 ≤ reach Z := by unfold reach; positivity
  have hd : 0 ≤ precision h Z ε := by unfold precision; positivity
  have ht : 0 ≤ rho l h Z := by unfold rho;positivity
  have hpow {j : ℝ} (hj : 0 ≤ j) : u^(j-1) ≤ A^j/l := by
    rw [rpow_sub hu',rpow_one]
    exact (div_le_div_of_nonneg_right (rpow_le_rpow hu'.le hu.2 hj) hu'.le).trans
      (div_le_div_of_nonneg_left (by positivity) hl hu.1)
  have her (j : ℝ) : err j (reach Z) (h*reach Z/u) (precision h Z ε) ≤
      err j (reach Z) (rho l h Z) (precision h Z ε) := by
    have := mod_nonneg (j-1)
    unfold err
    gcongr
  have h₃ := mod_nonneg α
  have h₄ := err_nn α _ ht hd hm
  have h₅ := err_nn γ _ ht hd hm
  have h₆ := err_nn α _ (show 0 ≤ h*reach Z/u by positivity) hd hm
  have h₇ := err_nn γ _ (show 0 ≤ h*reach Z/u by positivity) hd hm
  unfold SlopeBlockCompare.budget scoreError lossError bound
  rw [← one_mul (Z*(A^γ/l)*_)]
  gcongr
  all_goals first | exact hL.2 | exact hr.2 | exact hpow ha | exact hpow hg | exact her α | exact her γ | exact hu.2

theorem rapid_rho (reg : Regime atTop N V H U) (l : ℝ) :
    Rapid N (fun i => rho l (H i) (capN (N i))) := by
  exact (((height_rate reg).shift 6).right (64/l)).change (fun i => by unfold rho reach; ring)

theorem rapid_precision (reg : Regime atTop N V H U) (hy : Rapid N Y) :
    Rapid N (fun i => precision (H i) (capN (N i)) (Y i)) :=
  hy.add ((((sqrt_rate reg).shift 6).const 52).change (fun i => by ring))

theorem rapid_err (reg : Regime atTop N V H U) (hy : Rapid N Y) (l j : ℝ) :
    Rapid N (fun i => err j (reach (capN (N i))) (rho l (H i) (capN (N i)))
      (precision (H i) (capN (N i)) (Y i))) := by
  have hr := rapid_rho reg l
  have hd := rapid_precision reg hy
  exact (((hr.shift 12).const (modulus (j-1)*128^2)).add
    (((hd.shift 6).const 512).add ((hd.mul hd).const 4))).change fun i => by
      unfold err reach
      ring

theorem rapid_bound (reg : Regime atTop N V H U) (hy : Rapid N Y) (α γ l A : ℝ) :
    Rapid N (fun i => bound α γ l A (H i) (capN (N i)) (Y i)) := by
  exact ((((rapid_err reg hy l α).shift 2).const (A^α/l)).add
    ((rapid_rho reg l).bump.const (8*A^α*modulus α)) |>.add
    ((rapid_err reg hy l γ).bump.const (A^γ/l))).change fun i => by unfold bound; ring

end OracleCount.Penalised.Extreme.Fast.SlopeBlockBudget
