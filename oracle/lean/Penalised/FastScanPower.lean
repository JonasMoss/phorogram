module
public import Penalised.FastScore
public import Penalised.FastScanTest
import Mathlib.Tactic

/-! Power scores on a tile in units of the frozen height raised to
the fitting power. The affine contribution includes the part of the
price proportional to empirical mass, which telescopes exactly.
The estimates include twice KL at power zero. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanPower
open Real Set Bias ScanBlocks ScanTest
open OracleCount.Penalised.Local

variable {n : ℕ} {X : Fin n → ℝ} {a p f l t r ρ Z δ v : ℝ}

/-- One term of the actual penalised criterion, in local units.
The endpoints are in physical coordinates. -/
def actual (a p f : ℝ) (X : Fin n → ℝ) (l r : ℝ) :=
  ((n:ℝ)*(r-l)*phi a (sampleHeight X l r) -
    p*(sampleHeight X l r ^ a * (1-sampleMass X l r))) / f^a

theorem sum_actual (a p f : ℝ) (X : Fin n → ℝ) (D : Bins) :
    ∑ e ∈ D, actual a p f X e.1 e.2 = criterion a p X D / f^a := by
  unfold actual criterion penalty
  simp only [← Finset.sum_div,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

def tangent (a f : ℝ) (X : Fin n → ℝ) (l r : ℝ) :=
  (n:ℝ)*((r-l)*phi a f + psi a f * (sampleMass X l r - (r-l)*f)) / f^a

def affine (a p f : ℝ) (X : Fin n → ℝ) (l r : ℝ) :=
  tangent a f X l r + p*sampleMass X l r

theorem affine_split (a p f : ℝ) (X : Fin n → ℝ) (hl : l ≤ t) (hr : t ≤ r) :
    affine a p f X l t + affine a p f X t r = affine a p f X l r := by
  unfold affine tangent
  rw [← sampleMass_split X hl hr]
  ring

/-- Standardised count centred at the frozen height, with no sign
change for a decreasing tile. -/
def increment (f : ℝ) (X : Fin n → ℝ) (l r : ℝ) :=
  (n:ℝ)*(sampleMass X l r - (r-l)*f) / √((n:ℝ)*(r-l)*f)

theorem increment_sq (hn : 0 < n) (hf : 0 < f) (hl : l < r) (a : ℝ) (X : Fin n → ℝ) :
    increment f X l r ^ 2 =
      ((n:ℝ)*(r-l)/f^a)*(f^(a-1)*(sampleHeight X l r-f)^2) := by
  have h := sub_pos.mpr hl
  have hf' := rpow_pos_of_pos hf a
  rw [increment,div_pow,sq_sqrt (by positivity),sampleHeight,rpow_sub hf,rpow_one]
  field_simp

/-- The same modulus works for every tile and every sample size. -/
def modulus (a : ℝ) := Classical.choose (power_modulus a)

theorem mod_nonneg (a : ℝ) : 0 ≤ modulus a :=
  (Classical.choose_spec (power_modulus a)).1

theorem mod_bound (a : ℝ) (x : ℝ) (h : |x-1| ≤ 1/2) :
    |x^a-1| ≤ modulus a * |x-1| :=
  (Classical.choose_spec (power_modulus a)).2 x h

theorem local_identity (hl : l < r) (hf : 0 < f) (a p : ℝ) (X : Fin n → ℝ) :
    actual a p f X l r - affine a p f X l r =
      (n*(r-l)/f^a)*Bias.residual (phi a) (psi a) (sampleHeight X l r) f - p -
      p*((sampleHeight X l r / f)^a-1)*(1-sampleMass X l r) := by
  have hh : 0 ≤ sampleHeight X l r := div_nonneg (mass_bounds X l r).1 (sub_nonneg.mpr hl.le)
  have he : (r-l)*sampleHeight X l r = sampleMass X l r :=
    mul_div_cancel₀ _ (sub_pos.mpr hl).ne'
  unfold actual affine tangent Bias.residual
  rw [div_rpow hh hf.le,← he]
  ring

/-- The two errors from curvature and price. The empirical mass
correction is exact in `affine`, including when a = 0. -/
theorem cell (hn : 0 < n) (ha : 0 ≤ a) (hf : 0 < f) (hl : l < r)
    (hρ : ρ ≤ 1/2) (hh : |sampleHeight X l r / f - 1| ≤ ρ) (p : ℝ) :
    |actual a p f X l r - affine a p f X l r - (increment f X l r ^ 2 - p)| ≤
      modulus (a-1)*ρ*increment f X l r ^ 2 + |p| * (modulus a*ρ) := by
  have hw : 0 ≤ (n:ℝ)*(r-l)/f^a :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hl.le)) (rpow_nonneg hf.le _)
  have hp := (mod_bound a _ (hh.trans hρ)).trans
    (mul_le_mul_of_nonneg_left hh (mod_nonneg a))
  have hpen : |p*((sampleHeight X l r / f)^a-1)*(1-sampleMass X l r)| ≤
      |p| * (modulus a*ρ) := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (mass_bounds X l r).2)]
    exact (mul_le_of_le_one_right (by positivity) (sub_le_self _ (mass_bounds X l r).1)).trans
      (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
  rw [local_identity hl hf,increment_sq hn hf hl a]
  rw [show ∀ x y z : ℝ, x-p-y-(z-p) = (x-z)-y by intros; ring]
  refine (abs_sub ..).trans (add_le_add ?_ hpen)
  rw [← mul_sub,abs_mul,abs_of_nonneg hw]
  exact (mul_le_mul_of_nonneg_left
    (relative_curvature ha hf (mod_nonneg (a-1)) (mod_bound (a-1)) hρ hh) hw).trans_eq (by ring)

/-- Absolute values allow for the orientation of a decreasing slope. -/
theorem perturb {z : ℝ} (hz : |z| ≤ Z) (hv : |(|z| - |v|)| ≤ δ) :
    |z^2 - v^2| ≤ δ*(2*Z+δ) := by
  rw [← sq_abs z,← sq_abs v,show |z|^2 - |v|^2 = (|z|-|v|)*(|z|+|v|) by ring]
  have ha := (abs_le.mp hv).1
  rw [abs_mul,abs_of_nonneg (add_nonneg (abs_nonneg z) (abs_nonneg v))]
  exact mul_le_mul hv (by linarith) (by positivity) ((abs_nonneg _).trans hv)

def budget (a p ρ Z δ : ℝ) :=
  modulus (a-1)*ρ*Z^2 + |p| * (modulus a*ρ) + δ*(2*Z+δ)

/-- Uniform conditions on one physical bin and its proposed
standardised proxy increment v. -/
structure Accurate (f ρ Z δ : ℝ) (X : Fin n → ℝ) (l r v : ℝ) : Prop where
  proper : l < r
  height : |sampleHeight X l r / f - 1| ≤ ρ
  bound : |increment f X l r| ≤ Z
  coupled : |(|increment f X l r| - |v|)| ≤ δ

theorem replaced (hn : 0 < n) (ha : 0 ≤ a) (hf : 0 < f) (hρ : ρ ≤ 1/2)
    (h : Accurate f ρ Z δ X l r v) (p : ℝ) :
    |actual a p f X l r - affine a p f X l r - (v^2 - p)| ≤ budget a p ρ Z δ := by
  have hρ' := (abs_nonneg _).trans h.height
  have hz : increment f X l r ^ 2 ≤ Z^2 := by
    rw [← sq_abs (increment f X l r)]
    exact pow_le_pow_left₀ (abs_nonneg _) h.bound _
  have h₁ := (cell hn ha hf h.proper hρ h.height p).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hz (mul_nonneg (mod_nonneg _) hρ')) _)
  have h₂ := perturb h.bound h.coupled
  exact (abs_sub_le _ (increment f X l r ^ 2-p) _).trans
    (add_le_add h₁ (by rwa [sub_sub_sub_cancel_right]))

/-- Same estimate with the bare Taylor tangent from the notes. -/
theorem replaced_tangent (hn : 0 < n) (ha : 0 ≤ a) (hf : 0 < f) (hρ : ρ ≤ 1/2)
    (h : Accurate f ρ Z δ X l r v) (p : ℝ) :
    |actual a p f X l r - tangent a f X l r - (v^2 - p)| ≤
      budget a p ρ Z δ + |p| * sampleMass X l r := by
  rw [show actual a p f X l r - tangent a f X l r - (v^2 - p) =
    actual a p f X l r - affine a p f X l r - (v^2 - p) + p*sampleMass X l r by
      unfold affine; ring]
  exact (abs_add_le ..).trans (add_le_add (replaced hn ha hf hρ h p)
    (by rw [abs_mul,abs_of_nonneg (mass_bounds X l r).1]))

/-- Empty and marked scores with a common exterior C, already rescaled.
The map s gives the physical cut. The map e gives the right endpoint
of a short of local width d. Both long proxies use the collapsed cut. -/
def scores {T : ℝ} (a p f C l r : ℝ) (X : Fin n → ℝ)
    (s : Time T → ℝ) (e : Time T → ℝ → ℝ) (P Q : Time T → ℝ) : Scores T where
  proxy t := C + affine a p f X l r - 2*p + (P t ^ 2 + Q t ^ 2)
  empty t := C + actual a p f X l (s t) + actual a p f X (s t) r
  marked t d := C + actual a p f X l (s t) + actual a p f X (s t) (e t d) +
    actual a p f X (e t d) r

def short {T : ℝ} (o : ℝ) (U : Path) (t : Time T) (d : ℝ) :=
  (U (o+t.val+d)-U (o+t.val))/√d

theorem short_sq {T d : ℝ} (o : ℝ) (U : Path) (t : Time T) (hd : 0 ≤ d) :
    short o U t d ^ 2 = square o U t d := by
  rw [short,div_pow,sq_sqrt hd,square]

variable {T L x o C ε : ℝ} {s P Q : Time T → ℝ} {e : Time T → ℝ → ℝ} {U : Path}

/-- Turn simultaneous control of the standardised increments into the
score approximation used by the two deterministic mark tests. -/
theorem approx (hn : 0 < n) (ha : 0 ≤ a) (hf : 0 < f) (hρ : ρ ≤ 1/2)
    (hleft : ∀ t, Accurate f ρ Z δ X l (s t) (P t))
    (hright : ∀ t, Accurate f ρ Z δ X (s t) r (Q t))
    (hshort : ∀ t, ∀ d ∈ Icc (width L) (1/L^6),
      Accurate f ρ Z δ X (s t) (e t d) (short o U t d))
    (hmove : ∀ t, ∀ d ∈ Icc (width L) (1/L^6), Accurate f ρ Z δ X (e t d) r (Q t))
    (he : 3 * budget a (ScanBlocks.threshold L x 0) ρ Z δ ≤ ε) (C : ℝ) :
    Approx (scores a (ScanBlocks.threshold L x 0) f C l r X s e P Q) L x o ε U := by
  let p := ScanBlocks.threshold L x 0
  constructor
  · intro t
    have hl := abs_le.mp (replaced hn ha hf hρ (hleft t) p)
    have hr := abs_le.mp (replaced hn ha hf hρ (hright t) p)
    have heq := affine_split a p f X (hleft t).proper.le (hright t).proper.le
    change |C + actual a p f X l (s t) + actual a p f X (s t) r -
      (C + affine a p f X l r - 2*p + (P t ^ 2 + Q t ^ 2))| ≤ ε
    rw [abs_le]
    constructor <;> linarith only [hl.1,hl.2,hr.1,hr.2,heq,he]
  intro t d hd
  have hl := abs_le.mp (replaced hn ha hf hρ (hleft t) p)
  have hm := abs_le.mp (replaced hn ha hf hρ (hshort t d hd) p)
  have hr := abs_le.mp (replaced hn ha hf hρ (hmove t d hd) p)
  have heq := affine_split a p f X (hleft t).proper.le (hright t).proper.le
  have heq' := affine_split a p f X (hshort t d hd).proper.le (hmove t d hd).proper.le
  have hd' : 0 ≤ d := (exp_pos _).le.trans hd.1
  rw [short_sq o U t hd'] at hm
  change |C + actual a p f X l (s t) + actual a p f X (s t) (e t d) +
    actual a p f X (e t d) r -
    (C + affine a p f X l r - 2*p + (P t ^ 2 + Q t ^ 2) + square o U t d - p)| ≤ ε
  rw [abs_le]
  constructor <;> linarith only [hl.1,hl.2,hm.1,hm.2,hr.1,hr.2,heq,heq',he]

/-- The same uniform noise bound controls the relative height error
when the minimum frozen expected count is large. -/
theorem height_of_bound (hn : 0 < n) (hf : 0 < f) (hl : l < r)
    (hz : |increment f X l r| ≤ Z) (hZ : Z ≤ ρ * √((n:ℝ)*(r-l)*f)) :
    |sampleHeight X l r / f - 1| ≤ ρ := by
  have hw := sub_pos.mpr hl
  have hpos : 0 < √((n:ℝ)*(r-l)*f) := by positivity
  have he : increment f X l r = (sampleHeight X l r / f - 1) * √((n:ℝ)*(r-l)*f) := by
    rw [increment,sampleHeight,div_eq_iff hpos.ne',mul_assoc,← sq,sq_sqrt (by positivity)]
    field_simp
  rw [he,abs_mul,abs_of_pos hpos] at hz
  exact le_of_mul_le_mul_right (hz.trans hZ) hpos

theorem accurate_of_oriented {σ : ℝ} (hn : 0 < n) (hf : 0 < f) (hl : l < r)
    (hz : |increment f X l r| ≤ Z) (hZ : Z ≤ ρ * √((n:ℝ)*(r-l)*f))
    (hσ : |σ| = 1) (hv : |σ * increment f X l r - v| ≤ δ) :
    Accurate f ρ Z δ X l r v := by
  refine ⟨hl,height_of_bound hn hf hl hz hZ,hz,?_⟩
  have h := (abs_abs_sub_abs_le_abs_sub _ _).trans hv
  rwa [abs_mul,hσ,one_mul] at h

/-- The centred long increments in the two fixed-anchor scores. -/
def long (A B g u w : ℝ) := (g*(B^2-A^2)/2 + w-u)/√(B-A)

theorem proxy_eq (a p f C l r : ℝ) (X : Fin n → ℝ)
    (s : Time T → ℝ) (e : Time T → ℝ → ℝ)
    (W : ScanExtend.Segment T) (o m j A B g L u w : ℝ)
    (hA : A ≤ o) (hB : o+T ≤ B) :
    (scores a p f C l r X s e
      (fun t => long A (o+t.val) (g*√L) u (ScanTest.noise W o m j t))
      (fun t => long (o+t.val) B (g*√L) (ScanTest.noise W o m j t) w)).proxy =
    anchored W o m j (C + affine a p f X l r - 2*p) A B g L u w := by
  funext t
  have hl : 0 ≤ o+t.val-A := by linarith [t.property.1]
  have hr : 0 ≤ B-(o+t.val) := by linarith [t.property.2]
  simp only [scores,long,anchored,ScanProxy.score,div_pow,sq_sqrt hl,sq_sqrt hr]

/-- Oriented empirical cumulative counts in tile coordinates. Using
left CDF differences also covers neighbours to the left of the tile. -/
def observed (X : Fin n → ℝ) (f σ y h : ℝ) (t : ℝ) :=
  σ * ((n:ℝ)*(leftCDF X (y+h*t)-leftCDF X y - h*t*f)) / √((n:ℝ)*h*f)

theorem observed_inc (X : Fin n → ℝ) {A B h : ℝ} (hAB : A ≤ B)
    (hh : 0 ≤ h) (hf : 0 ≤ f) (σ y : ℝ) :
    (observed X f σ y h B - observed X f σ y h A) / √(B-A) =
      σ * increment f X (y+h*A) (y+h*B) := by
  have ht : y+h*A ≤ y+h*B := add_le_add_right (mul_le_mul_of_nonneg_left hAB hh) _
  rw [observed,observed,increment,sampleMass_eq X ht,← sub_div,div_div,
    show (n:ℝ)*(y+h*B-(y+h*A))*f = (n:ℝ)*h*f*(B-A) by ring,
    sqrt_mul (by positivity : 0 ≤ (n:ℝ)*h*f)]
  ring

open Filter Topology

/-- The score error vanishes if the relative height error times the
squared scan envelope and the price both vanish, and the standardised
coupling error is little-o of the inverse envelope. -/
theorem budget_zero (a : ℝ) {p ρ Z δ : ℕ → ℝ}
    (hz : Tendsto (fun n => ρ n * Z n ^ 2) atTop (𝓝 0))
    (hp : Tendsto (fun n => |p n| * ρ n) atTop (𝓝 0))
    (hc : Tendsto (fun n => δ n * Z n) atTop (𝓝 0))
    (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => budget a (p n) (ρ n) (Z n) (δ n)) atTop (𝓝 0) := by
  have h := ((hz.const_mul (modulus (a-1))).add (hp.const_mul (modulus a))).add
    ((hc.const_mul 2).add (hδ.mul hδ))
  simp only [mul_zero,add_zero] at h
  exact h.congr (fun n => by unfold budget; ring)

end OracleCount.Penalised.Extreme.Fast.ScanPower
