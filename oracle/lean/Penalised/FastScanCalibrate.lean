module
public import Penalised.FastScanPooled
public import Penalised.FastScanSpeed
import Mathlib.Tactic

/-! Count tolerances for the physical coupling, uniform over positions,
sample sizes, arrays of interior labels and their coupling laws. -/

noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanCalibrate

open MeasureTheory Real Filter Set ScanPooled ScanTransfer ScanHungarian ScanDensityClock

variable {n m : ℕ} {f D : ℝ → ℝ} {y h τ σ C c L b B p K u : ℝ}
  {A : Finset (Fin n)} {P : Measure (Input A.card)}

/-- Constants corresponding to the count ratio, frozen fluctuation and KMT
envelope respectively. They do not depend on the asymptotic regime. -/
def cutoff (τ b B C c : ℝ) :=
  max (8 / √(τ*b)) (max (8 * √(τ*B) / √b) (C + 8/c))

theorem cutoff_nonneg (τ b B C c : ℝ) : 0 ≤ cutoff τ b B C c :=
  le_max_of_le_left (by positivity)

theorem mass_bounds (H : Tile f D y h τ)
    (hmin : ∀ x ∈ Icc y (y+h*τ), b ≤ f x)
    (hmax : ∀ x ∈ Icc y (y+h*τ), f x ≤ B) (n : ℕ) :
    (n:ℝ)*h*(τ*b) ≤ n * ScanDensityClock.mass f y h τ ∧
    n * ScanDensityClock.mass f y h τ ≤ n*h*(τ*B) := by
  obtain ⟨z,hz,he⟩ := H.mean
  simp only [he,← mul_assoc]
  have hn := Nat.cast_nonneg (α := ℝ) n
  have ht := H.length
  have hh := H.scale
  constructor
  · exact mul_le_mul_of_nonneg_left (hmin _ hz) (by positivity)
  · exact mul_le_mul_of_nonneg_left (hmax _ hz) (by positivity)

theorem log_bound (hL : 1 < L) (hl : L ≤ 4/3 * log n)
    (hC : 0 ≤ C) (hc : 0 < c) (hm : 0 < m) (hmn : m ≤ n) (hK : C+8/c ≤ K) :
    0 ≤ C*log m + 6*log L/c ∧ C*log m + 6*log L/c ≤ K * log n := by
  have hlog := log_pos hL
  have hm' := log_natCast_nonneg m
  have hn := log_natCast_nonneg n
  have hu : log (m:ℝ) ≤ log n := log_le_log (by positivity) (by exact_mod_cast hmn)
  have hx : 6*log L ≤ 8*log n := by
    linarith [log_le_sub_one_of_pos (zero_lt_one.trans hL)]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ C*log n + (8*log n)/c :=
      add_le_add (mul_le_mul_of_nonneg_left hu hC) (div_le_div_of_nonneg_right hx hc.le)
    _ = (C+8/c)*log n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hK hn

theorem fluct_bound (hc : ScanBinomial.Good L p m) (hl : 0 ≤ log L) (hs : |σ| = 1)
    (hu : 0 < u) (hb : 0 < b) (ht : 0 < τ) (hB : 0 < B)
    (hp : p ≤ u*(τ*B)) (hmin : b ≤ y)
    (hK : 8 * √(τ*B)/√b ≤ K) :
    |fluct m σ (u*y) p| ≤ K * √(log L) := by
  rw [fluct,abs_div,abs_mul,hs,one_mul,abs_of_nonneg (sqrt_nonneg _)]
  have hy := hb.trans_le hmin
  calc
    _ ≤ 8 * √(p*log L) / √(u*b) := by
      exact div_le_div₀ (by positivity) hc (by positivity)
        (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmin hu.le))
    _ ≤ 8 * √((u*(τ*B))*log L) / √(u*b) := by
      gcongr
    _ = (8 * √(τ*B)/√b) * √(log L) := by
      rw [sqrt_mul (by positivity : 0 ≤ u*(τ*B)), sqrt_mul hu.le, sqrt_mul hu.le]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hK (sqrt_nonneg _)


theorem relative_bound (hc : ScanBinomial.Good L p m) (hL : 1 < L)
    (hu : 0 < (n:ℝ)*h) (hb : 0 < b) (ht : 0 < τ)
    (hp : n*h*(τ*b) ≤ p) (hK : 8 / √(τ*b) ≤ K) :
    |(m : ℝ)/p - 1| ≤ ScanSpeed.relative n L h K := by
  have hl := log_pos hL
  have hl' : log L ≤ L :=
    (log_le_sub_one_of_pos (zero_lt_one.trans hL)).trans (sub_le_self _ zero_le_one)
  have hv := mul_pos hu (mul_pos ht hb)
  refine (hc.relative (hv.trans_le hp)).trans ?_
  calc
    _ ≤ 8 * √(L/(n*h*(τ*b))) := by
      have hL' := zero_lt_one.trans hL
      gcongr
    _ = (8 / √(τ*b)) * √L / √((n:ℝ)*h) := by
      rw [sqrt_div (zero_lt_one.trans hL).le, sqrt_mul hu.le]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (sqrt_nonneg _)) (sqrt_nonneg _)

/-- Any larger constant works simultaneously in the three estimates. -/
theorem bounds (s : ScanPooled.Setup f D y h τ σ C c L n) (k : Coupled s A P)
    (hb : 0 < b) (hmin : ∀ x ∈ Icc y (y+h*τ), b ≤ ext f x)
    (hmax : ∀ x ∈ Icc y (y+h*τ), ext f x ≤ B)
    (hl : L ≤ 4/3 * log n) (hK : cutoff τ b B C c ≤ K) :
    let p := ScanDensityClock.mass (ext f) y h τ
    |(A.card:ℝ)/(n*p) - 1| ≤ ScanSpeed.relative n L h K ∧
    |fluct A.card σ (n*h*ext f y) (n*p)| ≤ K*√(log L) ∧
    0 ≤ C*log A.card + 6*log L/c ∧ C*log A.card + 6*log L/c ≤ K*log n := by
  have hA := k.count.pos s.ready.large s.size
  have hnA : A.card ≤ n := by simpa using A.card_le_univ
  have hn : 0 < (n : ℝ) := by exact_mod_cast hA.trans_le hnA
  have hu := mul_pos hn s.tile.scale
  have hy := left_mem_Icc.mpr
    (le_add_of_nonneg_right (a := y) (mul_nonneg s.tile.scale.le s.tile.length.le))
  have hB := s.tile.start.trans_le (hmax y hy)
  obtain ⟨hd,he⟩ := mass_bounds s.tile hmin hmax n
  obtain ⟨h₁,h₂,h₃⟩ := (show 8 / √(τ*b) ≤ K ∧ 8 * √(τ*B)/√b ≤ K ∧ C+8/c ≤ K by
    simpa only [cutoff,max_le_iff] using hK)
  exact ⟨relative_bound k.count s.ready.large hu hb s.tile.length hd h₁,
    fluct_bound k.count (log_pos s.ready.large).le s.sign hu hb s.tile.length hB he
      (hmin _ hy) h₂,
    log_bound s.ready.large hl s.coef s.rate hA hnA h₃⟩

theorem exists_uniform (τ B C c : ℝ) (hb : 0 < b) :
    ∃ K ≥ (0:ℝ), ∀ K' ≥ K, ∀ {n : ℕ} {f D : ℝ → ℝ} {y h σ L : ℝ}
      {A : Finset (Fin n)} {P : Measure (Input A.card)} (s : ScanPooled.Setup f D y h τ σ C c L n),
      Coupled s A P → (∀ x ∈ Icc y (y+h*τ), b ≤ ext f x) →
      (∀ x ∈ Icc y (y+h*τ), ext f x ≤ B) → L ≤ 4/3 * log n →
      let p := ScanDensityClock.mass (ext f) y h τ
      |(A.card:ℝ)/(n*p) - 1| ≤ ScanSpeed.relative n L h K' ∧
      |fluct A.card σ (n*h*ext f y) (n*p)| ≤ K'*√(log L) ∧
      0 ≤ C*log A.card + 6*log L/c ∧ C*log A.card + 6*log L/c ≤ K'*log n := by
  exact ⟨_, cutoff_nonneg τ b B C c, fun _ hk _ _ _ _ _ _ _ _ _ s k hd he hl =>
    bounds s k hb hd he hl hk⟩

section Regime
open GeneralPilot HaarRisk Topology
variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {V H w : ι → ℝ}

/-- The size assumption in the pooled experiment eventually holds on all
tiles with a common positive floor. -/
theorem eventually_size (r : ScanSampleRate.Regime l N V H w) (ht : 0 < τ) (hb : 0 < b) :
    ∀ᶠ i in l, ∀ {f D : ℝ → ℝ} {y : ℝ}, Tile f D y (H i) τ →
      (∀ x ∈ Icc y (y+H i*τ), b ≤ f x) →
      256 * log (V i) ≤ N i * ScanDensityClock.mass f y (H i) τ := by
  have hv := (r.div_sqrt_count 1).eventually
    (gt_mem_nhds (show 0 < τ*b/256 by positivity))
  filter_upwards [hv, r.count_top.eventually (eventually_ge_atTop 1),
    r.level.eventually (eventually_gt_atTop 0)] with i hi hc hs f D y t hmin
  rw [rpow_one,div_lt_iff₀ (sqrt_pos.mpr (zero_lt_one.trans_le hc))] at hi
  have hd : √((N i : ℝ)*H i) ≤ (N i : ℝ)*H i := by
    rw [sqrt_le_iff]
    exact ⟨zero_le_one.trans hc, by nlinarith⟩
  obtain ⟨z,hz,he⟩ := t.mean
  rw [he]
  have hu := mul_le_mul_of_nonneg_left (hmin z hz)
    (mul_nonneg (zero_le_one.trans hc) ht.le)
  linarith only [log_le_sub_one_of_pos hs,hi,
    mul_le_mul_of_nonneg_left hd (mul_pos ht hb).le,hu]

theorem eventually_setup (r : ScanSampleRate.Regime l N V H w) (ht : 0 < τ) (hb : 0 < b)
    (hk : UniformKMT C c) (hC : 0 ≤ C) (hc : 0 < c) :
    ∀ᶠ i in l, ∀ {f D : ℝ → ℝ} {y σ : ℝ}, H1Density f → Tile (ext f) D y (H i) τ →
      0 ≤ y → y+H i*τ ≤ 1 → |σ| = 1 → (∀ x ∈ Icc y (y+H i*τ), b ≤ ext f x) →
      ScanPooled.Setup f D y (H i) τ σ C c (V i) (N i) := by
  filter_upwards [eventually_size r ht hb, r.level.eventually eventually_ready]
    with i hi hr f D y σ hf t hy hz hσ hmin
  exact ⟨hr,hk,hC,hc,hf,t,hy,hz,hσ,hi t hmin⟩

end Regime
end OracleCount.Penalised.Extreme.Fast.ScanCalibrate
