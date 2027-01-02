module
public import Penalised.FastScanHungarian
public import Penalised.FastScanFreeze
public import Penalised.FastScanMeshSwap
import Mathlib.Tactic

/-! Transfer the empirical bridge approximation through the exchange.
N is the frozen expected count per unit in tile coordinates, P the
expected tile count, and m the observed count in the tile. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanTransfer
open MeasureTheory ProbabilityTheory Filter Topology Set Real ScanClock ScanHungarian
open ScanMeshSwap OracleCount.Penalised.Local

variable {m : ℕ} {G : ScanClock.Weight} {τ σ N P K R M A L h q D ε η : ℝ}
  {u : Input m} {Y : ℝ → ℝ} {s t : ℝ}

def fluct (m : ℕ) (σ N P : ℝ) := σ*((m:ℝ)-P)/√N
def drift (G : ScanClock.Weight) (σ N P t : ℝ) := σ*(P*time G t-N*t)/√N
def smooth (G : ScanClock.Weight) (τ σ N P : ℝ) (u : Input m) (t : ℝ) :=
  σ*(√(m:ℝ)/√N)*integralBridge G τ t (paths u).1 + fluct m σ N P * time G t

/-- The two equations are valid at every physical time, in particular
also at the random cut selected from a continuum. -/
structure Fit (G : ScanClock.Weight) (τ σ N P : ℝ) (u : Input m) (Y : ℝ → ℝ) : Prop where
  pos : 0 < N
  sign : |σ| = 1
  empirical : ∀ t ∈ Icc 0 τ, Y t =
    σ*((m:ℝ)*leftCDF (sample u) (time G t) - N*t)/√N
  coupled : ∀ t ∈ Icc 0 τ,
    |(m:ℝ)*(leftCDF (sample u) (time G t)-time G t) -
      √(m:ℝ)*integralBridge G τ t (paths u).1| ≤ envelope u

theorem residual (hf : Fit G τ σ N P u Y) (ht : t ∈ Icc 0 τ) :
    |Y t - drift G σ N P t - smooth G τ σ N P u t| ≤ envelope u / √N := by
  have he : Y t - drift G σ N P t - smooth G τ σ N P u t =
      σ * ((m:ℝ)*(leftCDF (sample u) (time G t)-time G t) -
      √(m:ℝ)*integralBridge G τ t (paths u).1) / √N := by
    rw [hf.empirical t ht, drift, smooth, fluct]
    ring
  rw [he,abs_div,abs_of_nonneg (sqrt_nonneg N),abs_mul,hf.sign,one_mul]
  exact div_le_div_of_nonneg_right (hf.coupled t ht) (sqrt_nonneg _)

def pair (hp : 0 < h) (τ : ℝ) (u : Input m) :=
  swap hp (ScanMeshSwap.count τ h) (paths u)

/-- The linear correction uses the terminal point of the exchanged
long motion. It remains visible, even on a mesh extending past τ. -/
def slope (hp : 0 < h) (τ σ N P : ℝ) (u : Input m) :=
  (fluct m σ N P - (pair hp τ u).1 τ)/τ

theorem long (hf : Fit G τ σ N P u Y) (hp : 0 < h)
    (hb : ScanFreeze.Bounds G (paths u).1 τ σ (√(m:ℝ)/√N) ε R)
    (hτ : time G τ = 1) (hc : paths u ∈ controlled hp (ScanMeshSwap.count τ h) A)
    (ht : t ∈ Icc 0 τ) (hj : |time G t - t/τ| ≤ η)
    {g ρ : ℝ} (hd : |drift G σ N P t - g*√L*t^2/2| ≤ ρ) :
    |Y t - g*√L*t^2/2 - ((pair hp τ u).1 t + slope hp τ σ N P u*t)| ≤
      envelope u/√N + ρ + (2*ε*(1+τ)*R + η*(|fluct m σ N P|+R)) + 4*A := by
  have hw (x) (hx : x ∈ Icc 0 τ) : |(pair hp τ u).1 x - (paths u).1 x| ≤ 2*A :=
    (on_tile hp hb.positive hc).1 x hx
  have hl := hw t ht
  have he := hw τ ⟨hb.positive.le,le_rfl⟩
  have hend : |((pair hp τ u).1 τ - (paths u).1 τ)*(t/τ)| ≤ 2*A := by
    rw [abs_mul,abs_of_nonneg (div_nonneg ht.1 hb.positive.le)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (div_le_one_of_le₀ ht.2 hb.positive.le)).trans he
  have hx : |smooth G τ σ N P u t -
      ((paths u).1 t+t*(fluct m σ N P-(paths u).1 τ)/τ)| ≤
      2*ε*(1+τ)*R + η*(|fluct m σ N P|+R) :=
    ScanFreeze.cumulative hb hτ ht hj _
  unfold slope
  have hr := residual hf ht
  rw [abs_le] at hr hd hl hend hx ⊢
  simp only [div_eq_mul_inv] at hr hd hl hend hx ⊢
  constructor <;> linarith only [hr.1,hr.2,hd.1,hd.2,hl.1,hl.2,hend.1,hend.2,hx.1,hx.2]


theorem short (hf : Fit G τ σ N P u Y) (hp : 0 < h)
    (hb : ScanFreeze.Bounds G (paths u).1 τ σ (√(m:ℝ)/√N) ε R)
    (hc : paths u ∈ controlled hp (ScanMeshSwap.count τ h) A)
    (hg : ∀ z ∈ Icc 0 τ, G.g z ^ 2 ≤ M)
    (hs : 0 ≤ s) (ht : t ≤ τ) (hq : 0 < q) (hw : t-s ∈ Icc q (h^2))
    (hk : |((paths u).1 t-(paths u).1 s)/√(t-s)| ≤ K)
    (hd : |drift G σ N P t - drift G σ N P s| ≤ D*(t-s)) :
    |(Y t-Y s)/√(t-s) -
      ((pair hp τ u).2 t-(pair hp τ u).2 s)/√(t-s)| ≤
    2*(envelope u/√N)/√q + D*h + (ε*K + h*ScanFreeze.cost τ ε R M (fluct m σ N P)) +
      2*A := by
  have hst := hq.trans_le hw.1
  have hpos := sqrt_pos.mpr hst
  have hD := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hd) hst
  have hdt : |(drift G σ N P t - drift G σ N P s)/√(t-s)| ≤ D*h := by
    rw [abs_div,abs_of_pos hpos]
    refine (div_le_div_of_nonneg_right hd hpos.le).trans ?_
    rw [mul_div_assoc,show (t-s)/√(t-s) = √(t-s) by
      rw [div_eq_iff hpos.ne',← sq,sq_sqrt hst.le]]
    exact mul_le_mul_of_nonneg_left ((sqrt_le_sqrt hw.2).trans_eq (sqrt_sq hp.le)) hD
  have hbk : |(smooth G τ σ N P u t - smooth G τ σ N P u s)/√(t-s) -
      ((paths u).1 t-(paths u).1 s)/√(t-s)| ≤
      ε*K + h*ScanFreeze.cost τ ε R M (fluct m σ N P) := by
    have he := ScanFreeze.standardised hb hg hs (sub_pos.mp hst) ht hw.2 hk (fluct m σ N P)
    rw [sqrt_sq hp.le] at he
    simp only [smooth,integralBridge,ScanFreeze.bridge] at he ⊢
    convert he using 4
    ring
  have hswap : |(((pair hp τ u).2 t-(pair hp τ u).2 s) -
       ((paths u).1 t-(paths u).1 s))/√(t-s)| ≤ 2*A := by
    rw [abs_div,abs_of_pos hpos]
    exact standardized hp hc hs (sub_pos.mp hst) (ht.trans (covers hp _)) hw.2
  have h₁ := residual hf (show t ∈ Icc 0 τ from ⟨hs.trans (sub_pos.mp hst).le,ht⟩)
  have h₂ := residual hf (show s ∈ Icc 0 τ from ⟨hs,(sub_pos.mp hst).le.trans ht⟩)
  have hr : |((Y t - drift G σ N P t - smooth G τ σ N P u t) -
      (Y s - drift G σ N P s - smooth G τ σ N P u s))/√(t-s)| ≤
      2*(envelope u/√N)/√q := by
    rw [abs_div,abs_of_pos hpos]
    refine (div_le_div_of_nonneg_right
      ((abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)) hpos.le).trans ?_
    exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) ((abs_nonneg _).trans h₁))
      (sqrt_pos.mpr hq) (sqrt_le_sqrt hw.1)
  simp only [sub_div,abs_le] at hdt hbk hswap hr ⊢
  constructor <;> linarith only [hdt.1,hdt.2,hbk.1,hbk.2,hswap.1,hswap.2,hr.1,hr.2]

theorem pair_law {C c : ℝ} {μ : Measure (Input m)} (hm : Experiment G τ C c μ)
    (hp : 0 < h) : MeasurePreserving (pair hp τ) μ ScanExchange.law :=
  hm.motions _

theorem failure {C c x : ℝ} {μ : Measure (Input m)} (hm : Experiment G τ C c μ)
    (hL : 1 ≤ L) (hτ : 0 < τ) (hh : h = 1/L^3) (hp : 0 < h) (hx : 0 ≤ x) :
    μ.real {u | C*log m + x < envelope u ∨
      paths u ∉ controlled hp (ScanMeshSwap.count τ h) (√72*√(h*log L))} ≤
      C * exp (-c*x) + 8*(τ+1)/L^6 := by
  have := hm.prob
  refine (measureReal_union_le {u | C*log m + x < envelope u}
    (paths ⁻¹' (controlled hp (ScanMeshSwap.count τ h) (√72*√(h*log L)))ᶜ)).trans
    (add_le_add (hm.tail x hx) ?_)
  rw [hm.raw.measureReal_preimage (controlled_meas ..).compl.nullMeasurableSet]
  exact tile_tail hL hτ hh hp

end OracleCount.Penalised.Extreme.Fast.ScanTransfer
