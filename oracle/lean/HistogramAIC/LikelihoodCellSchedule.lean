module
public import HistogramAIC.LikelihoodBroadBound
public import HistogramAIC.LikelihoodCellMeasurable
import Mathlib.Tactic

/-! Short motion on the scheduled blocks and cells.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short


open Rate PoissonGrid MeasureTheory Broad

variable {n m E : ℕ} {X : Sample n} {a b J : ℝ} {A B : Fin m → ℝ}

theorem speed [NeZero n] (w : Window X a b J) (layout : Rule.Layout A B a b)
    (g : Rule) (K : ℕ) {τ : ℝ} (ht : 0 < τ) (hu : τ ≤ 1) :
    let φ := g.path X A B a b
    Speed X K a b τ (charge J (radius g.cap)) 0 φ (g.field X a b A B φ) :=
  g.path_speed K layout w.left w.right w.lt.le w.level ht hu
    (fun _ _ hx hy e => w.upper hx hy e.width)

def size (n E : ℕ) := (log n)^E
def pieces (n E : ℕ) := ⌊(n:ℝ)*Broad.block n/size n E⌋₊
def step (n E : ℕ) := Broad.block n / pieces n E
def lower (E : ℕ) (i : Fin (Pair.joins n+1)) (j : Fin (pieces n E)) :=
  start i + j.val*step n E
def upper (E : ℕ) (i : Fin (Pair.joins n+1)) (j : Fin (pieces n E)) :=
  start i + (j.val+1:ℝ)*step n E

structure Scale (n E : ℕ) : Prop where
  base : Sizes n
  level : 10*scanLevel n ≤ size n E
  many : 11*size n E ≤ (n:ℝ)*Broad.block n

theorem scales (hE : 2 ≤ E) : ∀ᶠ n : ℕ in atTop, Scale n E := by
  have small := (((Growth.logPower E).scale 11).mul
    (Growth.invSample.mul Growth.block_lower)).vanish (by norm_num)
  filter_upwards [sizes,small.eventually (ge_mem_nhds zero_lt_one)] with n hs h
  refine ⟨hs,?_,?_⟩
  · unfold size
    have he := pow_le_pow_right₀ (show 1 ≤ log n by linarith [hs.logLarge]) hE
    nlinarith [hs.logLarge,hs.level.2]
  have hn := hs.pos
  have hb := (Sizes.length_mem n).1
  change 11*(log n)^E*((n:ℝ)⁻¹*(Broad.block n)⁻¹) ≤ 1 at h
  rw [← mul_inv,← div_eq_mul_inv,div_le_iff₀ (mul_pos hn hb),one_mul] at h
  exact h

namespace Scale
variable (h : Scale n E)
include h

theorem size_pos : 0 < size n E := by linarith [h.level,h.base.level.1]

theorem count : 10 ≤ (pieces n E:ℝ) := by
  have he := (le_div_iff₀ h.size_pos).mpr h.many
  have hf := Nat.lt_floor_add_one ((n:ℝ)*Broad.block n/size n E)
  unfold pieces
  linarith

theorem step_bounds :
    size n E ≤ n*step n E ∧ n*step n E ≤ 11/10*size n E := by
  have hp : 0 < (pieces n E:ℝ) := by linarith [h.count]
  have hn := h.base.pos
  have hb := (Sizes.length_mem n).1
  have hu := h.size_pos
  unfold step
  rw [← mul_div_assoc,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · rw [mul_comm]
    exact (le_div_iff₀ hu).mp (Nat.floor_le (by positivity))
  have ht : (n:ℝ)*Broad.block n/size n E < (pieces n E:ℝ)+1 := Nat.lt_floor_add_one _
  linarith [(div_lt_iff₀ hu).mp ht,mul_le_mul_of_nonneg_left h.count hu.le]

end Scale


theorem length (i : Fin (Pair.joins n+1)) (j : Fin (pieces n E)) :
    upper E i j-lower E i j = step n E := by unfold upper lower; ring

theorem layout (i : Fin (Pair.joins n+1)) :
    Rule.Layout (lower E i) (upper E i) (start i) (stop i) := by
  have hs : 0 ≤ step n E := div_nonneg (Sizes.length_mem n).1.le (Nat.cast_nonneg _)
  have before (j k : Fin (pieces n E)) (h : j < k) : upper E i j ≤ lower E i k := by
    unfold upper lower
    have hh : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast (show j.val+1 ≤ k.val from h)
    gcongr
  constructor
  · intro j
    have hp : 0 < (pieces n E:ℝ) := by exact_mod_cast (Nat.zero_le j.val).trans_lt j.isLt
    have hw : stop i-start i = Broad.block n := Pair.block_width i
    have he : (pieces n E:ℝ)*step n E = Broad.block n := mul_div_cancel₀ _ hp.ne'
    have hj : (j.val:ℝ)+1 ≤ pieces n E := by exact_mod_cast j.isLt
    unfold lower upper
    exact ⟨le_add_of_nonneg_right (by positivity),
      by linarith [mul_le_mul_of_nonneg_right hj hs]⟩
  · intro j k h
    exact (lt_or_gt_of_ne h).imp (before j k) (before k j)
  intro j
  exact sub_nonneg.mp ((length i j).symm ▸ hs : 0 ≤ upper E i j-lower E i j)

def limit (n E : ℕ) := ⌊4*size n E⌋₊

theorem Scale.count_le [NeZero n] (h : Scale n E) {i : Fin (Pair.joins n+1)}
    (w : Window X (start i) (stop i) (scanLevel n)) (j : Fin (pieces n E)) :
    binCount X (lower E i j) (upper E i j) ≤ limit n E := by
  have hw : 1/(n:ℝ) ≤ upper E i j-lower E i j := by
    rw [length,div_le_iff₀ h.base.pos]
    linarith [h.step_bounds.1,h.level,h.base.level.1]
  obtain ⟨hl,hr⟩ := (layout i).inside j
  have he := w.upper hl hr hw
  rw [length] at he
  apply Nat.le_floor
  linarith [h.step_bounds.2,h.level]


variable {D P : ℕ}

def rule (h : Scale n E) (D P : ℕ) (θ : ℝ) : Rule where
  ranks := ⌊size n (D+2)⌋₊
  cap := size n (D+4)
  limit := limit n E
  threshold := θ-1/size n P
  δ := 1/size n P/n
  pos := by
    have := h.base.pos
    have hl := log_pos h.base.sample
    unfold size
    positivity
  large := one_le_pow₀ (by linarith [h.base.logLarge] : 1 ≤ log n)
  bounds := by
    have hl : 1 ≤ log n := by linarith [h.base.logLarge]
    have := zero_lt_one.trans_le hl
    exact (Nat.floor_le (by unfold size; positivity)).trans (pow_le_pow_right₀ hl (by omega))

def pulseError (n D : ℕ) :=
  let C := size n (D+4)
  3*C^2*(1+log (2*C))/n + 6*C^2/n + 16*C^2*log (2*C)*duration n

theorem pulse_limit (D : ℕ) : Tendsto (fun n => pulseError n D) atTop (𝓝 0) := by
  have hc := Growth.logPower (D+4)
  have hl : Growth.Bound (fun n => log (2*size n (D+4))) 0 ↑(D+4:ℕ) := by
    apply (hc.scale 2).smaller
    filter_upwards [sizes] with n h
    have hp : 1 ≤ size n (D+4) := one_le_pow₀ (by linarith [h.logLarge] : 1 ≤ log n)
    exact ⟨log_nonneg (by linarith), (log_le_sub_one_of_pos
      (show 0 < 2*size n (D+4) by linarith)).trans (sub_le_self _ zero_le_one)⟩
  have ho := ((Growth.const 1).fit (r:=0) (s:=↑(D+4:ℕ)) (by simp; positivity)).add hl
  have h₁ := (((hc.sq.scale 3).mul ho).div Growth.invSample).vanish (.inl (by norm_num))
  have h₂ := ((hc.sq.scale 6).div Growth.invSample).vanish (.inl (by norm_num))
  have h₃ := (((hc.sq.scale 16).mul hl).mul Growth.time).vanish (.inl (by norm_num))
  simpa only [pulseError,size,add_zero] using (h₁.add h₂).add h₃

def Budget (g : Rule) (n : ℕ) :=
  n*g.δ ≤ 1 ∧ 4*(2*g.cap+1)*(duration n*radius g.cap) ≤ n*g.δ

theorem budgets (D P E : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ h : Scale n E, ∀ θ,
    Budget (rule h D P θ) n := by
  have hc := Growth.logPower (D+4)
  have small := ((((hc.scale 24).mul (Growth.time.mul hc.sq)).mul
    (Growth.logPower P))).vanish (.inl (by norm_num))
  filter_upwards [small.eventually (ge_mem_nhds zero_lt_one)] with n ht
  intro h θ
  let C := size n (D+4)
  have hn := h.base.pos
  have hl : 1 ≤ log n := by linarith [h.base.logLarge]
  have hp : 1 ≤ size n P := one_le_pow₀ hl
  have hp' : 0 < size n P := by linarith
  have hC : 1 ≤ C := one_le_pow₀ hl
  have hC' : 0 < C := by linarith
  have hτ := h.base.time
  have hr : radius C ≤ 2*C^2 := by
    unfold radius
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (show 0 < 2*C by positivity)) hC'.le]
  unfold Budget
  change (n:ℝ)*(1/size n P/n) ≤ 1 ∧
    4*(2*C+1)*(duration n*radius C) ≤ n*(1/size n P/n)
  rw [mul_div_cancel₀ _ hn.ne']
  refine ⟨(div_le_one hp').mpr hp,?_⟩
  have hu : 24*C*(duration n*C^2) ≤ 1/size n P := (le_div_iff₀ hp').mpr ht
  apply le_trans _ hu
  have := radius_nonneg hC
  exact (mul_le_mul (show 4*(2*C+1) ≤ 12*C by linarith)
    (mul_le_mul_of_nonneg_left hr hτ.le) (by positivity) (by positivity)).trans_eq (by ring)


theorem Scale.small_pair [NeZero n] (h : Scale n E) (hD : 1 ≤ D)
    (w : Window X a b (scanLevel n)) {l r : ℝ} (hl : a ≤ l) (hr : r ≤ b)
    (e : Bin X l r) (tiny : Rate.mass n l r ≤ size n D) :
    binCount X l r ≤ ⌊size n (D+2)⌋₊ ∧ (n:ℝ)*(r-l) ≤ size n (D+4)/4 := by
  have hn := h.base.pos
  have hm : (n:ℝ)*(r-l) ≤ 2*size n D := by
    have he : (r-l)/2 ≤ cdf r-cdf l := by unfold cdf; nlinarith [e.lt,w.left]
    unfold Rate.mass at tiny
    linarith [mul_le_mul_of_nonneg_left he hn.le]
  have hs : 1 ≤ log n := by linarith [h.base.logLarge]
  have ht : log n ≤ size n D := le_self_pow₀ hs (by omega)
  have hu : 78*size n D ≤ size n (D+2) := by
    unfold size
    rw [pow_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by nlinarith [h.base.logLarge]) (pow_nonneg
      (zero_le_one.trans hs) _)
  have hv : size n (D+2) ≤ size n (D+4) := pow_le_pow_right₀ hs (by omega)
  constructor
  · apply Nat.le_floor
    linarith [w.upper hl hr e.width,h.base.level.2]
  linarith

def Controlled (n : ℕ) [NeZero n] (E : ℕ) (g : Rule) (X : Sample n) (ε : ℝ) :=
  ∀ i : Fin (Pair.joins n+1),
    let Y := decode n (record i (draw n X))
    let A := lower E i
    let B := upper E i
    let φ := g.path Y A B (start i) (stop i)
    let v := g.field Y (start i) (stop i) A B φ
    (∀ K, Speed Y K (start i) (stop i) (duration n)
      (charge (scanLevel n) (radius g.cap)) 0 φ v) ∧
    (∀ t, Stable Y (start i) (stop i) (φ t)) ∧
    (∀ j, binCount Y (A j) (B j) ≤ g.limit) ∧
    ∀ j z, g.Initial Y (A j) (B j) z → ∀ t ∈ Icc (-(duration n)) (duration n),
      |slope Y φ v (Y z.1) (Y z.2) t - binGap Y (Y z.1) (Y z.2)| ≤ ε

theorem Scale.controlled [NeZero n] (h : Scale n E) (scan : Scan X n (scanLevel n))
    {θ ε : ℝ} (hbud : Budget (rule h D P θ) n) (he : pulseError n D ≤ ε) :
    Controlled n E (rule h D P θ) X ε := by
  intro i Y A B φ v
  let g := rule h D P θ
  have hw : stop i-start i = Broad.block n := Pair.block_width i
  have w := decode_window scan (scanLevel_pos (NeZero.pos n)).le
    (show 1/(n:ℝ) ≤ stop i-start i by rw [hw]; exact h.base.wide)
  have lay : Rule.Layout A B (start i) (stop i) := layout i
  refine ⟨fun K => speed w lay g K h.base.time (by linarith [h.base.short]),
    fun t => g.motion_stable Y A B _ _ lay t, h.count_le w,?_⟩
  intro j z hinit t ht
  exact (hinit.path_error (i:=j) lay hbud.1 hbud.2 w.left w.right ht).trans he

theorem scheduled {M γ ε : ℝ} (hM : 0 < M) (hg : 0 < γ) (he : 0 < ε)
    (D P : ℕ) (hE : 2 ≤ E) :
    ∀ᶠ n : ℕ in atTop, ∃ h : Scale n E, ∀ [NeZero n],
    ∃ F : Set (Sample n), MeasurableSet F ∧ (iid n).real F ≤ 2/(n:ℝ)^4 ∧
      ∀ X ∉ F, ∀ θ : ℝ,
        let g := rule h D P θ
        duration n * charge (scanLevel n) (radius g.cap) ≤
          Pair.bottom n (1/(2*M*scale n)) γ - Pair.price n ∧
        Controlled n E g X ε := by
  filter_upwards [scales hE,budgets D P E,Broad.scheduled_event,
    (pulse_limit D).eventually (ge_mem_nhds he),
    margin (show 1 ≤ D+4 by omega) hM hg (show (0:ℝ) < 3/50 by norm_num)]
      with n h hb hs hp hm
  refine ⟨h,?_⟩
  intro hn
  obtain ⟨_,hs⟩ := hs
  obtain ⟨F,hF,hq,ha⟩ := hs
  refine ⟨F,hF,hq,?_⟩
  intro X hx θ
  exact ⟨hm,h.controlled (ha X hx).2.1 (hb h θ) hp⟩

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
