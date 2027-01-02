module
public import Penalised.FastSlopeBlockBudget
import Mathlib.Tactic

/-! Local signed scale and uniform constants for a closed Hölder slope piece. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockSlope
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace SlopeBlockPatch SlopeBlockCompare SlopeBlockKmt SlopeBlockClock SlopeBlockMesh SlopeBlockEvent SlopeBlockSite SlopeBlockIncrements SlopeBlockHeight SlopeBlockRate ScanSampleRate SlopeBlockBudget
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}
variable {B : Path} {Z T σ : ℝ}
variable {m ε : ℝ}

variable {N : ℕ → ℕ} {V H U Y : ℕ → ℝ} {l A : ℝ}
variable {F : ℝ → ℝ} {s β J R q : ℝ}

def radius (u m : ℝ) := (6*u/m^2)^((1:ℝ)/3)
def slope (u m : ℝ) := m*radius u m/√6
def lower (l J : ℝ) := radius l J
def upper (A s : ℝ) := radius A s

theorem radius_pos (hu : 0 < u) (hm : 0 < |m|) : 0 < radius u m := by
  have := abs_pos.mp hm
  unfold radius
  positivity

theorem bounds (hl : 0 < l) (hu : u ∈ Icc l A) (hs : 0 < s) (hm : |m| ∈ Icc s J) :
    radius u m ∈ Icc (lower l J) (upper A s) := by
  have hm' := hs.trans_le hm.1
  have hJ := hm'.trans_le hm.2
  have hp := hl.trans_le hu.1
  have hA := hp.trans_le hu.2
  unfold lower upper radius
  rw [← sq_abs m]
  constructor <;> gcongr
  all_goals first | exact hm.2 | exact hm.1 | exact hu.1 | exact hu.2

theorem scale (hu : 0 < u) (hm : 0 < |m|) (hh : 0 < h) (hL : 0 < L) :
    Scale (slope u m) u (radius u m) h L := by
  have hn := abs_pos.mp hm
  have he : radius u m ^ 3 = 6*u/m^2 := PressureBase.cube (by positivity)
  refine ⟨hu,radius_pos hu hm,hh,hL,?_⟩
  rw [slope,div_pow,sq_sqrt (by norm_num),
    show radius u m * ((m*radius u m)^2/6) = m^2*radius u m ^ 3/6 by ring,he]
  field_simp

def remainder (M β h Z : ℝ) := M*(Z^2)^⌈1+β⌉₊ * h^β

theorem rapid_remainder (reg : Regime atTop N V H U) (hβ : 0 < β) (M : ℝ) :
    Rapid N (fun i => remainder M β (H i) (capN (N i))) := by
  exact (((rapid_h reg hβ).shift (2*⌈1+β⌉₊)).const M).change fun i => by
    rw [remainder,pow_mul]
    ring

theorem site (hf : H1Density f) (P : RawSmooth.Piece f F a q l A s J M β)
    (hl : 0 < l) (hs : 0 < s) (hβ : 0 < β) (hy : y ∈ Icc a q)
    (hz : 1 ≤ Z) (hL : 1 ≤ L) (hh : 0 < h) (hh' : h ≤ 1)
    (h₁ : 1 ≤ lower l J * Z) (h₂ : upper A s ≤ Z) (h₃ : A ≤ Z) (h₄ : J ≤ Z)
    (ht : T ∈ Icc 0 Z) (hend : coord y h (radius (ext f y) (F y)) T ≤ q)
    (hclk : coarse h Z ≤ 1) :
    Site (ext f) (slope (ext f y) (F y)) (F y) (ext f y) y h (radius (ext f y) (F y))
      L Z T (remainder M β h Z) := by
  have hu := hl.trans_le (P.lower _ hy)
  have hm := hs.trans_le (P.steep _ hy)
  have hM := ((abs_nonneg _).trans (P.slope _ hy)).trans P.ceiling
  have hz' := zero_lt_one.trans_le hz
  let r := radius (ext f y) (F y)
  have hc := scale hu hm hh (zero_lt_one.trans_le hL)
  obtain ⟨hlo,hhi⟩ := bounds hl ⟨P.lower _ hy,P.upper _ hy⟩ hs ⟨P.steep _ hy,P.slope _ hy⟩
  have hr : r ≤ Z := hhi.trans h₂
  have hlen : |coord y h r T-y| ≤ Z^2*h := by
    have := ht.1
    have : 0 < r := hc.length
    rw [coord,add_sub_cancel_left,abs_of_nonneg (by positivity)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hr hh.le) ht.2 ht.1
      (by positivity)).trans_eq (by ring)
  refine ⟨hc,by rw [slope,div_mul_cancel₀ _ (by positivity)],hz,hL,hh',
    h₁.trans (mul_le_mul_of_nonneg_right hlo hz'.le),hr,(P.upper _ hy).trans h₃,ht.2,
    P.left.trans hy.1,hend.trans P.right,P.cont,fun x hx => ⟨prim_zero.symm.trans_le
      (hf.dens.mono hx.1),(hf.dens.mono hx.2).trans_eq hf.dens.prim_one⟩,?_,?_,hclk⟩
  · intro x hx
    refine (P.lip _ ⟨hy.1.trans hx.1,hx.2.trans hend⟩ _ hy).trans ?_
    have hx' : |x-y| ≤ Z^2*h := (by
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
      exact (sub_le_sub hx.2 (le_refl y)).trans ((le_abs_self _).trans hlen))
    exact (mul_le_mul h₄ hx' (abs_nonneg _) hz'.le).trans
      (le_trans (le_of_eq (by ring : Z*(Z^2*h) = h*Z^3))
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by decide)) hh.le))
  intro x hx
  have hlin := ShapeLinear.taylor P.cont.continuousOn P.ext_deriv
    (fun z ht => P.holder z (Ioo_subset_Icc_self ht) y hy) hy hM hβ hh
    (by rw [sub_self,abs_zero];positivity : |y-y| ≤ Z^2*h) hlen hy.1 hend x hx
  refine hlin.trans ?_
  have hrp : (Z^2)^(1+β) ≤ (Z^2)^⌈1+β⌉₊ := by
    rw [← rpow_natCast (Z^2) ⌈1+β⌉₊]
    exact rpow_le_rpow_of_exponent_le (one_le_pow₀ hz) (Nat.le_ceil _)
  rw [rpow_add hh,rpow_one]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp hM)
    (by positivity : 0 ≤ h*h^β)).trans_eq (by unfold remainder;ring)

end OracleCount.Penalised.Extreme.Fast.SlopeBlockSlope
