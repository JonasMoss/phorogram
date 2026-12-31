module
public import HistogramAIC.LikelihoodBroadWindows
public import HistogramAIC.LikelihoodSchedule
import Mathlib.Tactic

/-! Broad activation at the prescribed rank and time scales.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad

open MeasureTheory Rate

def block (n : ℕ) := Pair.width (Pair.joins n)
def groupSize (n : ℕ) := ⌊(n:ℝ)*Pair.cell n 1/(log n)^100⌋₊
def cutoff (n : ℕ) := ⌊3*(n:ℝ)*block n⌋₊
def floorWeight (n : ℕ) := fraction * groupSize n / 8
def duration (n : ℕ) := 1/(n:ℝ)^(3/50:ℝ)

theorem group_lower :
    ∀ᶠ n : ℕ in atTop, √(n:ℝ)*(log n)^2 ≤ groupSize n := by
  have grow := ((isLittleO_log_rpow_rpow_atTop (102:ℝ) (show (0:ℝ) < 1/6 by norm_num)).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (by norm_num : (0:ℝ) < 1/2)
  have top : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [grow,scales.2.1.eventually_ge_atTop 1,top.eventually_ge_atTop 1,
    eventually_gt_atTop 1] with n hg hf hl hn
  have hp : 1 < (n:ℝ) := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith
  have hl' : 0 < log n := by linarith
  have hpow : 2*(log n)^102 ≤ (n:ℝ)^(1/6:ℝ) := by
    have h : (log n)^102 ≤ 1/2*(n:ℝ)^(1/6:ℝ) := by
      simpa only [Function.comp_apply,show (102:ℝ) = ((102:ℕ):ℝ) by norm_num,rpow_natCast,
        Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(1/6:ℝ)),
        Real.norm_of_nonneg (by positivity : 0 ≤ (log n)^102)] using hg
    linarith
  have hr : 0 < root n := by unfold root; positivity
  have hs : 0 < scale n := div_pos hr (by linarith)
  have hsr : scale n ≤ root n := div_le_self hr.le hf
  have he : √(n:ℝ)*(n:ℝ)^(1/6:ℝ)*root n = n := by
    unfold root
    rw [sqrt_eq_rpow,← rpow_add hn',← rpow_add hn']
    norm_num
  have hu : 2*(√(n:ℝ)*(log n)^2) ≤ (n:ℝ)*Pair.cell n 1/(log n)^100 := by
    unfold Pair.cell
    rw [le_div_iff₀ (by positivity),← mul_div_assoc,le_div_iff₀ hs,mul_one]
    calc
      _ = √(n:ℝ)*(2*(log n)^102)*scale n := by ring
      _ ≤ √(n:ℝ)*(n:ℝ)^(1/6:ℝ)*root n := by gcongr
      _ = _ := he
  have h1 : 1 ≤ √(n:ℝ)*(log n)^2 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hp.le) (one_le_pow₀ hl)
  unfold groupSize
  linarith [Nat.lt_floor_add_one ((n:ℝ)*Pair.cell n 1/(log n)^100)]

structure Sizes (n : ℕ) : Prop where
  sample : 1 < (n:ℝ)
  logLarge : 1024 ≤ log n
  tails : 16 ≤ fraction * log n
  count : √(n:ℝ)*(log n)^2 ≤ groupSize n
  length : 128*(groupSize n:ℝ) ≤ n*block n
  time : 0 < duration n
  short : 18*duration n ≤ 1
  tiny : 1000*duration n ≤ fraction

theorem sizes : ∀ᶠ n in atTop, Sizes n := by
  have top : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto duration atTop (𝓝 0) := by
    unfold duration
    simp only [one_div]
    exact ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/50)).comp
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  filter_upwards [Pair.geometry le_rfl,group_lower,top.eventually_ge_atTop 1024,
    (top.const_mul_atTop fraction_pos).eventually_ge_atTop 16,
    ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/18)),
    ht.eventually (ge_mem_nhds (div_pos fraction_pos (by norm_num : (0:ℝ) < 1000)))]
    with n g hm hl he ht₁ ht₂
  have hn := g.sample
  have hp : 1 < (n:ℝ) := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ) := by linarith
  refine ⟨hp,hl,he,hm,?_,by unfold duration; positivity,by linarith,by linarith⟩
  have hd := g.pos
  have hu : (groupSize n:ℝ) ≤ n*Pair.cell n 1 :=
    (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)*Pair.cell n 1/(log n)^100)).trans
      (div_le_self (by positivity) (one_le_pow₀ (by linarith : 1 ≤ log n)))
  unfold block
  linarith [mul_le_mul_of_nonneg_left g.wide hpos.le]


namespace Sizes
variable {n : ℕ} (h : Sizes n)
include h

theorem pos : 0 < (n:ℝ) := zero_lt_one.trans h.sample

omit h in
theorem length_mem (n : ℕ) : block n ∈ Ioc (0:ℝ) 1 := by
  unfold block Pair.width
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by simp)⟩

theorem level : 1 ≤ scanLevel n ∧ scanLevel n ≤ 12*log n := by
  have hn := h.pos
  unfold scanLevel
  rw [log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  constructor <;> linarith [h.logLarge,log_nonneg (show (1:ℝ) ≤ 507 by norm_num),
    log_le_sub_one_of_pos (show (0:ℝ) < 507 by norm_num)]

theorem large : (log n)^2 ≤ (groupSize n:ℝ) :=
  (le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_sqrt.mpr h.sample.le)).trans h.count

theorem four : 4 ≤ groupSize n := by
  have hh : (4:ℝ) ≤ groupSize n := by nlinarith [h.large,h.logLarge]
  exact_mod_cast hh

theorem small_level : 8*scanLevel n+1 ≤ (groupSize n:ℝ) := by
  nlinarith [h.logLarge,h.level.2,h.large]

theorem wide : 1/(n:ℝ) ≤ block n := by
  rw [div_le_iff₀ h.pos]
  have hf : (4:ℝ) ≤ groupSize n := by exact_mod_cast h.four
  linarith [h.length]

theorem cutoff_bound : 2*n*block n+7*scanLevel n ≤ cutoff n := by
  have e := Nat.lt_floor_add_one (3*(n:ℝ)*block n)
  unfold cutoff
  linarith [h.small_level,h.length,h.level.1]

theorem group_bound : (groupSize n:ℝ)+scanLevel n ≤ n*block n/4 := by
  linarith [h.small_level,h.length,h.level.1]

theorem error_le {k : ℕ} (hk : (k:ℝ) ≤ 4*n) : error k (scanLevel n) ≤ groupSize n := by
  have h₁ : √(k:ℝ) ≤ 2*√(n:ℝ) := by
    apply (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
  have h₂ : √(scanLevel n) ≤ 12*log n := by
    apply le_trans _ h.level.2
    exact sqrt_le_iff.mpr ⟨by linarith [h.level.1],by nlinarith [h.level.1]⟩
  have h₃ : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr h.sample.le
  have h₄ : 48*log n*√(n:ℝ) + (6*scanLevel n+4) ≤ √(n:ℝ)*(log n)^2 := by
    have hu : 6*scanLevel n+4 ≤ (log n)^2 - 48*log n := by
      nlinarith [h.level.2,h.logLarge]
    linarith [hu,le_mul_of_one_le_right
      (show 0 ≤ (log n)^2 - 48*log n by linarith [h.level.1]) h₃]
  unfold error
  linarith [h.count,mul_le_mul h₂ h₁ (sqrt_nonneg _) ((sqrt_nonneg _).trans h₂)]

theorem group_err : error (2*groupSize n) (scanLevel n) ≤ groupSize n := by
  apply h.error_le
  push_cast
  linarith [h.length,mul_le_of_le_one_right h.pos.le (length_mem n).2,h.pos]

theorem cap_err : error (cutoff n) (scanLevel n) ≤ groupSize n := by
  apply h.error_le
  have hp := (length_mem n).1
  apply le_trans (Nat.floor_le (show 0 ≤ 3*(n:ℝ)*block n by positivity))
  linarith [mul_le_of_le_one_right h.pos.le (length_mem n).2,h.pos]

theorem cap_noise : noise n (cutoff n) (scanLevel n) ≤ block n := by
  rw [noise,div_le_iff₀ h.pos]
  linarith [h.cap_err,h.length,Nat.cast_nonneg (α:=ℝ) (groupSize n)]


theorem floor_pos : 0 < floorWeight n := by
  have hm : 0 < groupSize n := by linarith [h.four]
  have hp := fraction_pos
  unfold floorWeight
  positivity

theorem floor_bound : 3*floorWeight n ≤ fraction*((groupSize n-2:ℕ):ℝ) := by
  have hf : (4:ℝ) ≤ groupSize n := by exact_mod_cast h.four
  rw [Nat.cast_sub (by linarith [h.four] : 2 ≤ groupSize n)]
  unfold floorWeight
  push_cast
  nlinarith [fraction_pos]

theorem budget :
    let B := 2*noise n (cutoff n) (scanLevel n)
    let D := bridgeBudget n (cutoff n) (2*groupSize n) (scanLevel n) (block n)
    (D+36*B*duration n)/floorWeight n*duration n ≤ 1/(n:ℝ) := by
  let J := scanLevel n
  let m := groupSize n
  let b := noise n (cutoff n) J
  let z := duration n
  have hn := h.pos
  have hj : 0 ≤ J := by unfold J; linarith [h.level.1]
  have hb : 0 ≤ b := by unfold b noise error; positivity
  have hz : 0 < z := h.time
  have hu : b ≤ block n := h.cap_noise
  have he : 2*b+b/block n ≤ 3 := by
    linarith [(length_mem n).2,(div_le_one (length_mem n).1).mpr hu]
  have hne : noise n (2*m) J * n ≤ 2*m := by
    rw [noise,div_mul_cancel₀ _ hn.ne']
    exact mul_le_mul_of_nonneg_left h.group_err (by norm_num)
  have hsp : span n (2*m) J * n ≤ 6*m := by
    rw [span,div_mul_cancel₀ _ hn.ne']
    push_cast
    have hg : error (2*m) J ≤ m := h.group_err
    linarith
  have hb' : b*n ≤ 2*m := by
    rw [show b = 2*error (cutoff n) J/n from rfl,div_mul_cancel₀ _ hn.ne']
    exact mul_le_mul_of_nonneg_left h.cap_err (by norm_num)
  have hs : 0 ≤ span n (2*m) J*n := by unfold span error; positivity
  have ht : 18*z ≤ 1 := h.short
  have hD : (bridgeBudget n (cutoff n) (2*m) J (block n)+36*(2*b)*z)*n ≤ 28*m := by
    change (noise n (2*m) J + (2*b+b/block n)*span n (2*m) J+36*(2*b)*z)*n ≤ _
    linarith [mul_le_mul_of_nonneg_right he hs,
      mul_le_mul_of_nonneg_left ht (mul_nonneg hb hn.le)]
  have hd := h.floor_pos
  dsimp only
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hd hn]
  have ht' : 1000*z ≤ fraction := h.tiny
  have hh := mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α:=ℝ) m)
  have hmul := mul_le_mul_of_nonneg_right hD hz.le
  change (bridgeBudget n (cutoff n) (2*m) J (block n)+36*(2*b)*z)*z*n ≤
    1*(fraction*m/8)
  linarith [mul_nonneg hz.le (Nat.cast_nonneg (α:=ℝ) m)]

theorem tail : failure n (groupSize n-2) ≤ 1/(n:ℝ)^4 := by
  have hn := h.pos
  have hl : 1 ≤ log n := by linarith [h.logLarge]
  have ha : exp 1 ≤ (n:ℝ) := (exp_le_exp.mpr hl).trans_eq (exp_log hn)
  have hb : √(n:ℝ) ≤ n := sqrt_le_iff.mpr ⟨hn.le,by nlinarith [h.sample]⟩
  have hg : 8*log n ≤ fraction*((groupSize n-2:ℕ):ℝ) := by
    rw [Nat.cast_sub (show 2 ≤ groupSize n by linarith [h.four])]
    push_cast
    have hh : (log n)^2/2 ≤ (groupSize n:ℝ)-2 := by nlinarith [h.large,h.logLarge]
    linarith [mul_le_mul_of_nonneg_left hh fraction_pos.le,
      mul_le_mul_of_nonneg_right h.tails (by linarith : 0 ≤ log n)]
  have he : exp (-fraction*((groupSize n-2:ℕ):ℝ)) ≤ 1/(n:ℝ)^8 := by
    rw [← exp_log (show 0 < (n:ℝ)^8 by positivity),log_pow,one_div,← exp_neg,exp_le_exp]
    push_cast
    linarith
  unfold failure
  calc
    _ ≤ (n:ℝ)^2 * ((n:ℝ)*n*(1/(n:ℝ)^8)) := by gcongr
    _ = _ := by field_simp

end Sizes


open PoissonGrid

def amplitude (n : ℕ) := 2*noise n (cutoff n) (scanLevel n)
def increment (n : ℕ) := bridgeBudget n (cutoff n) (2*groupSize n) (scanLevel n) (block n)

def Ready (n : ℕ) [NeZero n] (hd : 0 < floorWeight n) (X : Sample n) :=
  ∀ i : Fin (Pair.joins n+1),
    let Y := decode n (record i (draw n X))
    let p := plan n (binCount Y (start i) (stop i)) (groupSize n) (cutoff n)
    Initial p Y (start i) (stop i) (amplitude n) (increment n) ∧
      Witnesses p Y (start i) (stop i) (floorWeight n) ∧
      ∀ s ∈ Icc (-(duration n)) (duration n), enable p (start i) (stop i) (floorWeight n)
        ((choose (groupSize n) (cutoff n) ((equal_blocks _).2 i).le hd Y).points Y s) = 1

theorem scheduled_event : ∀ᶠ n : ℕ in atTop, ∃ h : Sizes n,
    ∀ [NeZero n], ∃ E : Set (Sample n), MeasurableSet E ∧ (iid n).real E ≤ 2/(n:ℝ)^4 ∧
      ∀ X ∉ E, Regular X ∧ Scan X n (scanLevel n) ∧ Ready n h.floor_pos X := by
  filter_upwards [sizes] with n h
  refine ⟨h,?_⟩
  intro hn
  obtain ⟨E,hE,hp,he⟩ := activation_event n (groupSize n) (by linarith [h.four])
  refine ⟨E,hE,(hp.trans (add_le_add le_rfl h.tail)).trans_eq (by ring),?_⟩
  intro X hx
  obtain ⟨reg,scan,ha⟩ := he X hx
  refine ⟨reg,scan,?_⟩
  intro i
  have hw : stop i-start i = block n := Pair.block_width i
  have hh := ha _ i (cutoff n) (floorWeight n) (duration n) h.floor_pos
  dsimp only at hh
  exact hh (hw.symm ▸ h.wide) (by rw [hw]; exact h.cutoff_bound)
    (hw.symm ▸ h.cap_noise) (by rw [hw]; exact h.group_bound) h.floor_bound h.short
    (by rw [hw]; exact h.budget) |>.imp_left fun hi => by
      rw [hw] at hi
      exact hi

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad
