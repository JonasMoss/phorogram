module
public import Penalised.FastShapeHeight
public import Penalised.FastShapeMerge
import Mathlib.Tactic

/-! The cost of a small selected bin relative to a nearby height.
The reference may itself depend on the data, for instance when
absorbing the bin into a neighbouring long bin. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ShapeResidual
open Real Set Filter Topology ScanPower ScanSampleRate

variable {n : ℕ} {X : Fin n → ℝ} {f g : ℝ → ℝ}
  {b U l r v α z h w K M L t δ : ℝ}

def avg (f : ℝ → ℝ) (l r : ℝ) := (prim f r-prim f l)/(r-l)

theorem score_eq (hf : Dens f g) (hs : Slopes f b U) (hb : 0 < b) (hn : 2 ≤ n)
    (hl : 0 ≤ l) (he : l < r) (hr : r ≤ 1) (X : Fin n → ℝ) :
    (n:ℝ)*(r-l)*(sampleHeight X l r - avg f l r)^2 =
      score (densLaw f) (Ico l r) X ^ 2 * avg f l r := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hw := sub_pos.mpr he
  have hp := (mul_pos hb hw).trans_le (hs l r hl he.le hr).1
  rw [score, mass_eq hf hn hl he.le hr,div_pow,sq_sqrt (by positivity),
    avg,sampleHeight,← count_Ico]
  field_simp

theorem increment_eq (hn : 2 ≤ n) (he : l < r) (hv : 0 < v) (X : Fin n → ℝ) :
    (n:ℝ)*(r-l)*(sampleHeight X l r - v)^2 = increment v X l r ^ 2 * v := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hw := sub_pos.mpr he
  rw [increment,div_pow,sq_sqrt (by positivity),sampleHeight]
  field_simp

def drift (b M : ℝ) := 2*M^2/b
def cutoff (b M : ℝ) := 1/(10000*(1+drift b M))

theorem drift_nonneg (hb : 0 < b) (M : ℝ) : 0 ≤ drift b M := by unfold drift; positivity
theorem cutoff_pos (hb : 0 < b) (M : ℝ) : 0 < cutoff b M := by
  have := drift_nonneg hb M
  unfold cutoff
  positivity

theorem young (ht : 0 < t) (x y v : ℝ) :
    (x-v)^2 ≤ (1+1/t)*(x-y)^2+(1+t)*(y-v)^2 := by
  field_simp
  linarith only [sq_nonneg ((x-y)-t*(y-v))]

theorem comparison (hf : Dens f g) (hs : Slopes f b U) (hb : 0 < b) (hn : 2 ≤ n)
    (hl : 0 ≤ l) (he : l < r) (hr : r ≤ 1) (hv : b/2 ≤ v)
    (hh : 0 < h) (hc : (n:ℝ)*h^3 = L) (hm : 0 ≤ M) (hm' : 2*L*(M*h) ≤ b/2)
    (ha : |avg f l r-v| ≤ M*h) (hZ : score (densLaw f) (Ico l r) X ^ 2 ≤ 2*L)
    (hlen : r-l ≤ δ*h) (ht : 0 < t) :
    increment v X l r ^ 2 ≤ (1+1/t)*(score (densLaw f) (Ico l r) X ^ 2+1)
      + (1+t)*(drift b M * L * δ) := by
  have hv' := (half_pos hb).trans_le hv
  have hw := sub_pos.mpr he
  have hd : 0 ≤ δ := nonneg_of_mul_nonneg_left (hw.le.trans hlen) hh
  have h₁ : (n:ℝ)*(r-l)*(sampleHeight X l r - avg f l r)^2 ≤
      (score (densLaw f) (Ico l r) X ^ 2+1)*v := by
    rw [score_eq hf hs hb hn hl he hr]
    have hA := mul_le_mul_of_nonneg_left (abs_le.mp ha).2
      (sq_nonneg (score (densLaw f) (Ico l r) X))
    linarith only [hA,mul_le_mul_of_nonneg_right hZ (mul_nonneg hm hh.le),hm',hv]
  have h₂ : (n:ℝ)*(r-l)*(avg f l r-v)^2 ≤ drift b M * L * δ * v := by
    calc
      _ ≤ (n:ℝ)*(δ*h)*(M*h)^2 := by
        rw [← sq_abs (avg f l r-v)]
        gcongr
      _ = drift b M * L * δ * (b/2) := by rw [← hc,drift]; field_simp
      _ ≤ _ := by rw [← hc]; have := drift_nonneg hb M; gcongr
  apply le_of_mul_le_mul_right _ hv'
  rw [← increment_eq hn he hv' X]
  linarith only [mul_le_mul_of_nonneg_left (young ht (sampleHeight X l r) (avg f l r) v)
    (show 0 ≤ (n:ℝ)*(r-l) by positivity),
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1+1/t by positivity),
    mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1+t by positivity)]

def relative (n : ℕ) (w K b M h : ℝ) := (ShapeHeight.rate n w K + M*h)/(b/2)

structure Ready (n : ℕ) (w K α b M h L : ℝ) : Prop where
  size : 2 ≤ n
  level : 100 ≤ L
  pos : 0 < h
  cube : (n:ℝ)*h^3 = L
  shift : 2*L*(M*h) ≤ b/2
  tiny : 2*drift b M ≤ L
  radius : relative n w K b M h ≤ 1/2
  error : (3*modulus (α-1)+2*modulus α)* (relative n w K b M h * L) ≤ 1

theorem eventually_ready {ι : Type*} {u : Filter ι} {N : ι → ℕ} {V H W : ι → ℝ}
    (reg : Regime u N V H W) (hb : 0 < b) (hk : 0 ≤ K) (M α : ℝ) :
    ∀ᶠ i in u, Ready (N i) (W i) K α b M (H i) (V i) := by
  have hh : Tendsto (fun i => H i * V i) u (𝓝 0) := by
    simpa only [rpow_one] using reg.h_pow (by norm_num : (0:ℝ)<1) 1
  have hr : Tendsto (fun i => relative (N i) (W i) K b M (H i)) u (𝓝 0) := by
    simpa only [relative,mul_zero,add_zero,zero_div] using
      ((ShapeHeight.rate_limit reg K).add (reg.h_zero.const_mul M)).div_const (b/2)
  have ht : Tendsto (fun i => relative (N i) (W i) K b M (H i)*V i) u (𝓝 0) := by
    have h₁ := ((ShapeHeight.rate_level_limit reg hk).add (hh.const_mul M)).div_const (b/2)
    rw [mul_zero,add_zero,zero_div] at h₁
    exact h₁.congr fun i => by unfold relative; ring
  have hm := hh.const_mul (2*M)
  have he := ht.const_mul (3*modulus (α-1)+2*modulus α)
  rw [mul_zero] at hm he
  filter_upwards [reg.size.eventually (eventually_ge_atTop 2),
    reg.level.eventually (eventually_ge_atTop 100), reg.pos,reg.cube,
    hm.eventually (gt_mem_nhds (half_pos hb)),
    reg.level.eventually (eventually_ge_atTop (2*drift b M)),
    hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    he.eventually (gt_mem_nhds zero_lt_one)] with i hn hl hp hc hs hd hrel he'
  exact ⟨hn,hl,hp,hc,by linarith only [hs],hd,hrel.le,he'.le⟩

theorem envelope (ready : Ready n w K α b M h L) (ha : 0 ≤ α) (hb : 0 < b)
    (hw : 0 < w) (hg : ShapeHeight.Heights f X w b U K)
    (hl : 0 ≤ l) (hr : r ≤ 1) (he : w ≤ r-l)
    (hv : b/2 ≤ v) (hm : |avg f l r-v| ≤ M*h) (hz : z ∈ Icc 0 (2*L)) :
    -1 ≤ ShapeMerge.cost α z v X l r ∧ (increment v X l r ^ 2 ≤ 3*L →
    ShapeMerge.cost α z v X l r ≤ increment v X l r ^ 2 + 1) := by
  have hv' := (half_pos hb).trans_le hv
  have ht : |sampleHeight X l r / v-1| ≤ relative n w K b M h := by
    have h₁ := (abs_sub_le (sampleHeight X l r) (avg f l r) v).trans
      (add_le_add (hg l r hl hr he).2.1 hm)
    rw [div_sub_one hv'.ne',abs_div,abs_of_pos hv']
    exact div_le_div₀ ((abs_nonneg _).trans h₁) h₁ (half_pos hb) hv
  have hh := (abs_nonneg _).trans ht
  have he' := sub_pos.mp (hw.trans_le he)
  have hd := abs_le.mp (cell (by have := ready.size; omega) ha hv' he' ready.radius ht z)
  rw [abs_of_nonneg hz.1] at hd
  have hc := mul_nonneg (mod_nonneg (α-1)) hh
  have hL : 1 ≤ L := by linarith [ready.level]
  have hp := mul_le_mul_of_nonneg_right hz.2 (mul_nonneg (mod_nonneg α) hh)
  have hv₁ := mul_nonneg hc (zero_le_one.trans hL)
  have hv₂ := mul_nonneg (mul_nonneg (mod_nonneg α) hh) (zero_le_one.trans hL)
  have hf : modulus (α-1)*relative n w K b M h ≤ 1 := by
    linarith only [ready.error,hv₂,mul_le_mul_of_nonneg_left hL hc,hv₁]
  unfold ShapeMerge.cost
  constructor
  · linarith only [hd.1,ready.error,hv₁,hp,mul_le_mul_of_nonneg_right hf
      (sq_nonneg (increment v X l r))]
  intro h₁
  linarith only [hd.2,ready.error,hp,mul_le_mul_of_nonneg_left h₁ hc]

theorem small (ready : Ready n w K α b M h L) (ha : 0 ≤ α) (hb : 0 < b)
    (hw : 0 < w) (hg : ShapeHeight.Heights f X w b U K) (hf : Dens f g) (hs : Slopes f b U)
    (hl : 0 ≤ l) (hr : r ≤ 1) (he : w ≤ r-l)
    (hv : b/2 ≤ v) (hM : 0 ≤ M) (hm : |avg f l r-v| ≤ M*h) (hz : z ∈ Icc 0 (2*L))
    (hZ : score (densLaw f) (Ico l r) X ^ 2 ≤ 2*L) (hlen : r-l ≤ cutoff b M*h) :
    ShapeMerge.cost α z v X l r ≤ score (densLaw f) (Ico l r) X ^ 2 + L/10 := by
  have hL := ready.level
  have hL' : 0 < L := by linarith
  have hm' := comparison hf hs hb ready.size hl (sub_pos.mp (hw.trans_le he)) hr hv
    ready.pos ready.cube hM ready.shift hm hZ hlen (by norm_num : (0:ℝ)<100)
  have hd := drift_nonneg hb M
  have ht : drift b M * L * cutoff b M ≤ L/10000 := by
    unfold cutoff
    field_simp
    linarith
  have hu := (envelope ready ha hb hw hg hl hr he hv hm hz).2 (by
    linarith only [hm',hZ,ht,hL])
  linarith only [hu,hm',hZ,ht,hL]

theorem tiny (ready : Ready n w K α b M h L) (ha : 0 ≤ α) (hb : 0 < b)
    (hw : 0 < w) (hg : ShapeHeight.Heights f X w b U K) (hf : Dens f g) (hs : Slopes f b U)
    (hl : 0 ≤ l) (hr : r ≤ 1) (he : w ≤ r-l)
    (hv : b/2 ≤ v) (hM : 0 ≤ M) (hm : |avg f l r-v| ≤ M*h) (hz : z ∈ Icc 0 (2*L))
    (hZ : score (densLaw f) (Ico l r) X ^ 2 ≤ 2*L) (hlen : r-l ≤ h/L^6) :
    ShapeMerge.cost α z v X l r ≤ score (densLaw f) (Ico l r) X ^ 2 + 6 := by
  have hL := ready.level
  have hL' : 0 < L := by linarith
  have h₁ : 1 ≤ L := by linarith
  rw [show h/L^6 = (1/L^6)*h by ring] at hlen
  have hm' := comparison hf hs hb ready.size hl (sub_pos.mp (hw.trans_le he)) hr hv
    ready.pos ready.cube hM ready.shift hm hZ hlen hL'
  have hd := drift_nonneg hb M
  have ht : (1+L)*(drift b M * L * (1/L^6)) ≤ 1 := by
    field_simp
    have h₂ := mul_le_mul (show 1+L ≤ 2*L by linarith) (show drift b M ≤ L/2 by
      linarith [ready.tiny]) hd (by positivity)
    linarith only [h₂,pow_le_pow_right₀ h₁ (by decide : 2 ≤ 5)]
  have h₃ : (1+1/L)*(score (densLaw f) (Ico l r) X ^ 2+1) ≤
      score (densLaw f) (Ico l r) X ^ 2 + 4 := by
    field_simp
    linarith
  have hu := (envelope ready ha hb hw hg hl hr he hv hm hz).2 (by
    linarith only [hm',hZ,ht,hL,h₃])
  linarith only [hu,hm',ht,h₃]

end OracleCount.Penalised.Extreme.Fast.ShapeResidual
