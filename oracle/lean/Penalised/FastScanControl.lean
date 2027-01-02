module
public import Penalised.FastScanWindowLaw
public import Penalised.FastScanGood
import Mathlib.Tactic

/-! From numerical error budgets and the simultaneous good event to
the control needed for all the anchor replacements in an interior cell. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanControl
open MeasureTheory Filter Set Real ScanPhysical ScanTransfer ScanDensityClock
open ScanClock ScanHungarian ScanBlocks ScanUniform ScanGood
open OracleCount.Penalised.Local

variable {n m : ℕ} {f F Y : ℝ → ℝ}
  {h y τ σ C x b M V z ε e δ L Z a : ℝ} {u : Input m}

def height (τ L : ℝ) := √(48*log L)*√τ
def modBound (a L : ℝ) := √72*√(a*log L)

/-- Constants b and M control the density and slope on the tile.
V bounds the oscillation of the slope relative to the left endpoint.
The two error budgets can be enlarged without affecting the tests. -/
structure Accuracy (n m : ℕ) (h τ f₀ p σ C x b M V z ε e δ L Z a : ℝ) : Prop where
  scale : L = n*h^3
  mesh : a = 1/L^3
  floor : 0 < b
  upper : 0 ≤ M
  count : |(m:ℝ)/(n*p)-1| ≤ z
  close : z+(1+z)*(M*(h*τ)/b) ≤ ε
  slow : (1+ε)*(h*M)/(2*b) ≤ ε
  cap : ScanUniform.cap L + δ ≤ Z
  long : let N := (n:ℝ)*h*f₀
         let ξ := fluct m σ N (n*p)
         let R := height τ L
         (C*log m+x)/√N + √(n*h^3/f₀)*V*τ^2/2 +
            (2*ε*(1+τ)*R + M*h/b*τ*(|ξ|+R)) + 4*modBound a L ≤ e
  short : let N := (n:ℝ)*h*f₀
          let ξ := fluct m σ N (n*p)
          2*((C*log m+x)/√N)/√(width L) + √(n*h^3/f₀)*M*τ*a +
            (ε*ScanUniform.cap L + a*ScanFreeze.cost τ ε (height τ L) (1/τ+M*h/b) ξ) +
            2*modBound a L ≤ δ

variable {H : Tile f F y h τ}


theorem freeze_bounds (hn : 0 < n) (hσ : |σ| = 1)
    (hf : ∀ t ∈ Icc y (y+h*τ), b ≤ f t)
    (hd : ∀ t ∈ Icc y (y+h*τ), |F t| ≤ M)
    (acc : Accuracy n m h τ (f y) (ScanDensityClock.mass f y h τ) σ C x b M V z ε e δ L Z a)
    {hp : 0 < a} (hg : Good hp τ C L x u) :
    ScanFreeze.Bounds (ScanDensityClock.weight H σ) (paths u).1 τ σ
      (√(m:ℝ)/√(n*h*f y)) ε (height τ L) := by
  refine freeze H hσ acc.floor hf hd (by positivity) ?_ acc.close acc.slow hg.start hg.bound
  rw [count_ratio H (by positivity) (by positivity)]
  exact acc.count

theorem level (hn : 0 < n) (hσ : |σ| = 1) (hor : σ*F y = |F y|)
    (hf : ∀ t ∈ Icc y (y+h*τ), b ≤ f t)
    (hd : ∀ t ∈ Icc y (y+h*τ), |F t| ≤ M)
    (hv : ∀ t ∈ Icc y (y+h*τ), |F t-F y| ≤ V)
    (acc : Accuracy n m h τ (f y) (ScanDensityClock.mass f y h τ) σ C x b M V z ε e δ L Z a)
    {hp : 0 < a} (hg : Good hp τ C L x u)
    (fit : Fit (ScanDensityClock.weight H σ) τ σ (n*h*f y) (n*ScanDensityClock.mass f y h τ) u Y)
    (t : ℝ) (ht : t ∈ Icc 0 τ) :
    |Y t - (|F y|/√(f y)*√L*t^2/2 + (pair hp τ u).1 t +
      slope hp τ σ (n*h*f y) (n*ScanDensityClock.mass f y h τ) u*t)| ≤ e := by
  have he := transfer_long H (show (0:ℝ) < n by positivity) hσ hor hv ht
  rw [← acc.scale] at he
  have hj : |time (ScanDensityClock.weight H σ) t - t/τ| ≤ M*h/b*τ :=
    (clock_time H hσ acc.floor hf hd ht).trans
      (mul_le_mul_of_nonneg_left ht.2 (div_nonneg (mul_nonneg acc.upper H.scale.le) acc.floor.le))
  rw [add_assoc,← sub_sub]
  have hx := ScanTransfer.long fit hp (freeze_bounds hn hσ hf hd acc hg)
    (time_one H hσ) hg.mesh ht hj he
  refine hx.trans (le_trans ?_ acc.long)
  dsimp only [height, modBound]
  rw [acc.scale]
  gcongr
  exact hg.count


theorem increments (hn : 0 < n) (hσ : |σ| = 1)
    (hf : ∀ t ∈ Icc y (y+h*τ), b ≤ f t)
    (hd : ∀ t ∈ Icc y (y+h*τ), |F t| ≤ M)
    (acc : Accuracy n m h τ (f y) (ScanDensityClock.mass f y h τ) σ C x b M V z ε e δ L Z a)
    {hp : 0 < a} (hg : Good hp τ C L x u)
    (fit : Fit (ScanDensityClock.weight H σ) τ σ (n*h*f y) (n*ScanDensityClock.mass f y h τ) u Y)
    {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ τ) (hw : t-s ∈ Icc (width L) (1/L^6)) :
    |(Y t-Y s)/√(t-s) - ((pair hp τ u).2 t-(pair hp τ u).2 s)/√(t-s)| ≤ δ := by
  have hq : 0 < width L := exp_pos _
  have hst := sub_pos.mp (hq.trans_le hw.1)
  have he := transfer_short H (show (0:ℝ) < n by positivity) hσ hd hs hst.le ht
  have hj : ∀ t ∈ Icc 0 τ, (ScanDensityClock.weight H σ).g t ^ 2 ≤ 1/τ + M*h/b := by
    intro t h
    linarith only [(abs_le.mp (clock_error H hσ acc.floor hf hd h)).2]
  have heq : a^2 = 1/L^6 := by rw [acc.mesh,div_pow,one_pow,← pow_mul]
  have hx := ScanTransfer.short fit hp (freeze_bounds hn hσ hf hd acc hg)
    hg.mesh hj hs ht hq (by rwa [heq]) (hg.raw _ _ hs ht hw.1) he
  refine hx.trans (le_trans ?_ acc.short)
  dsimp only [height,modBound]
  gcongr
  exact hg.count


/-- The remaining observation envelope is for the longs on the enlargement.
No bound on observed short increments is required. -/
theorem control (hn : 0 < n) (hσ : |σ| = 1) (hor : σ*F y = |F y|)
    (hf : ∀ t ∈ Icc y (y+h*τ), b ≤ f t)
    (hd : ∀ t ∈ Icc y (y+h*τ), |F t| ≤ M)
    (hv : ∀ t ∈ Icc y (y+h*τ), |F t-F y| ≤ V)
    (acc : Accuracy n m h τ (f y) (ScanDensityClock.mass f y h τ) σ C x b M V z ε e δ L Z a)
    {hp : 0 < a} (hg : Good hp τ C L x u)
    (fit : Fit (ScanDensityClock.weight H σ) τ σ (n*h*f y) (n*ScanDensityClock.mass f y h τ) u Y)
    {o T r A B R : ℝ} (ho : 0 ≤ o) (hT : o+T+1/L^6 ≤ τ)
    (hr : 0 < r) (hZ : 0 ≤ Z) (hm : 2*R ≤ Z*√r)
    (henv : ∀ t ∈ Icc A B, |Y t| ≤ R) :
    ScanObserved.Control Y (pair hp τ u).1 (pair hp τ u).2 A B o T (|F y|/√(f y))
      (slope hp τ σ (n*h*f y) (n*ScanDensityClock.mass f y h τ) u) L r Z e δ := by
  refine ScanObserved.control_of_tile ho hT hr hZ hm henv
    (level hn hσ hor hf hd hv acc hg fit) ?_
  intro t ht d hd' ht'
  have he : t+d-t ∈ Icc (width L) (1/L^6) := by rwa [add_sub_cancel_left]
  have hu := hg.fresh t (t+d) ht.1 ht' he.1
  have hi := increments hn hσ hf hd acc hg fit ht.1 ht' he
  rw [add_sub_cancel_left] at hu hi
  exact ⟨(add_le_add_left hu δ).trans acc.cap,hi⟩

end OracleCount.Penalised.Extreme.Fast.ScanControl
