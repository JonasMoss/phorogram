module
public import HistogramAIC.LikelihoodSecant
public import HistogramAIC.LikelihoodMove
import Mathlib.Tactic

/-! The short-bin dilation and the centred likelihood gap.
See oracle/notes/likelihood-count.md, "Consistency of the random correction". -/
open Set MeasureTheory Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation

variable {n : ℕ} {X : Sample n} {l r : ℝ}

def binGap (X : Sample n) (l r : ℝ) :=
  let f := fun x => log (Trade.ht X l r / density x)
  (∑ i, if X i ∈ Ioc l r then f (X i) else 0) -
    n * ∫ x in Ioc l r, f x ∂linearLaw

def rate (X : Sample n) (l r : ℝ) := log (Rate.mass n l r / binCount X l r)

theorem observed_bound (X : Sample n) {f : ℝ → ℝ} {B : ℝ}
    (h : ∀ x ∈ Ioc l r, |f x| ≤ B) :
    |∑ i, if X i ∈ Ioc l r then f (X i) else 0| ≤ (binCount X l r:ℝ)*B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold binCount
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  split
  · simpa using h _ (by assumption : X i ∈ Ioc l r)
  simp

theorem mass_eq (n : ℕ) (hl : 0 ≤ l) (h : l ≤ r) (hr : r ≤ 1) :
    Rate.mass n l r = n * linearLaw.real (Ioc l r) := by
  rw [affine_mass hl h hr]
  unfold Rate.mass cdf density
  ring

theorem log_bound (e : Bin X l r) (hl : 0 ≤ l) {x : ℝ} (hx : x ∈ Ioc l r) :
    |log (Trade.ht X l r / density x) + rate X l r| ≤ r-l := by
  have hn : 0 < (n:ℝ) := by obtain ⟨i,_⟩ := e.occ; exact_mod_cast i.pos
  have hk : 0 < (binCount X l r:ℝ) := by exact_mod_cast (show 0 < binCount X l r from e.count)
  have hw := sub_pos.mpr e.lt
  let m := density ((l+r)/2)
  have hm : 1/2 ≤ m := by unfold m density; linarith
  have hp : 0 < m := by linarith
  have hd : 1/2 ≤ density x := by unfold density; linarith [hx.1]
  have hd' : 0 < density x := by linarith
  have he : Rate.mass n l r = n*(r-l)*m := by unfold Rate.mass cdf m density; ring
  rw [rate,he,Trade.ht,← log_mul (by positivity) (by positivity),
    show (binCount X l r:ℝ)/n/(r-l)/density x*(n*(r-l)*m/binCount X l r) = m/density x by field_simp]
  apply abs_le.mpr
  constructor
  · have hh := log_le_sub_one_of_pos (div_pos hd' hp)
    rw [log_div hd'.ne' hp.ne'] at hh
    rw [log_div hp.ne' hd'.ne']
    have ht : density x / m ≤ r-l+1 := by
      rw [div_le_iff₀ hp]
      have := mul_le_mul_of_nonneg_left hm hw.le
      unfold m density at *
      linarith [hx.2]
    linarith
  · refine (log_le_sub_one_of_pos (div_pos hp hd')).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hd']
    have := mul_le_mul_of_nonneg_left hd hw.le
    unfold m density at *
    linarith [hx.1]

def leading (X : Sample n) (l r : ℝ) :=
  (Rate.mass n l r - binCount X l r)*rate X l r

theorem gap_bound (e : Bin X l r) (hl : 0 ≤ l) (hr : r ≤ 1) :
    |binGap X l r - leading X l r| ≤
      ((binCount X l r:ℝ) + Rate.mass n l r)*(r-l) := by
  let f := fun x => log (Trade.ht X l r / density x)
  let q := rate X l r
  have hf : IntegrableOn f (Ioc l r) linearLaw := by
    have hn : 0 < (n:ℝ) := by obtain ⟨i,_⟩ := e.occ; exact_mod_cast i.pos
    have hk : 0 < (binCount X l r:ℝ) := by exact_mod_cast (show 0 < binCount X l r from e.count)
    have hw := sub_pos.mpr e.lt
    have hg : 0 < Trade.ht X l r := by unfold Trade.ht; positivity
    have hc : ContinuousOn f (Icc l r) := by
      have hd (x : ℝ) (hx : x ∈ Icc l r) : 0 < density x := by unfold density; linarith [hx.1]
      exact (continuousOn_const.div (by unfold density; fun_prop)
        (fun x hx => (hd x hx).ne')).log (fun x hx => (div_pos hg (hd x hx)).ne')
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hb (x : ℝ) (hx : x ∈ Ioc l r) : |f x + q| ≤ r-l := log_bound e hl hx
  have ho := observed_bound X hb
  have hs : (∑ i, if X i ∈ Ioc l r then f (X i)+q else 0) =
      (∑ i, if X i ∈ Ioc l r then f (X i) else 0) + (binCount X l r:ℝ)*q := by
    unfold binCount
    push_cast
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split <;> simp
  rw [hs] at ho
  have hi := norm_integral_le_of_norm_le_const (μ:=linearLaw.restrict (Ioc l r))
    (f:=fun x => f x+q) (C:=r-l) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs]; exact hb x hx)
  rw [Real.norm_eq_abs,integral_add hf (integrable_const _),integral_const,smul_eq_mul,
    Measure.real_def,Measure.restrict_apply_univ] at hi
  change |(∫ x in Ioc l r, f x ∂linearLaw) + linearLaw.real (Ioc l r)*q| ≤
    (r-l)*linearLaw.real (Ioc l r) at hi
  have h := mul_le_mul_of_nonneg_left (abs_le.mp hi).1 (Nat.cast_nonneg (α:=ℝ) n)
  have h' := mul_le_mul_of_nonneg_left (abs_le.mp hi).2 (Nat.cast_nonneg (α:=ℝ) n)
  unfold binGap leading
  dsimp only
  rw [mass_eq n hl e.lt.le hr]
  unfold f q at *
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp ho]

/-- The winning gap dilates about its left anchor. -/
def velocity (X : Sample n) (l r x : ℝ) := (x-l)*rate X l r

theorem dilation_bound (e : Bin X l r) (hl : 0 ≤ l)
    {φ v : Map} {t : ℝ} (hi : ∀ x ∈ Icc l r, φ t x = x)
    (hv : ∀ x ∈ Icc l r, v t x = velocity X l r x) :
    |slope X φ v l r t - leading X l r| ≤
      ((n:ℝ)*(r-l)^2/2 + 2*binCount X l r*(r-l))*|rate X l r| := by
  let q := rate X l r
  let f := fun x => velocity X l r x / density x
  have hw := sub_pos.mpr e.lt
  have hb (x : ℝ) (hx : x ∈ Ioc l r) : |f x| ≤ 2*(r-l)*|q| := by
    have hd : 1/2 ≤ density x := by unfold density; linarith [hx.1]
    have hh : 0 < density x := by linarith
    have hx' : (x-l)/density x ≤ 2*(r-l) := by
      rw [div_le_iff₀ hh]
      nlinarith [hx.2]
    unfold f velocity
    rw [abs_div,abs_mul,abs_of_pos (sub_pos.mpr hx.1),abs_of_pos hh,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hx' (abs_nonneg _)
  have ho := observed_bound X hb
  have he : (∑ i, if X i ∈ Ioc l r then v t (X i)/density (φ t (X i)) else 0) =
      ∑ i, if X i ∈ Ioc l r then f (X i) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    split
    · rename_i h
      rw [hv _ (Ioc_subset_Icc_self h),hi _ (Ioc_subset_Icc_self h)]
    rfl
  have h1 : l ∈ Icc l r := ⟨le_rfl,e.lt.le⟩
  have h2 : r ∈ Icc l r := ⟨e.lt.le,le_rfl⟩
  have h : slope X φ v l r t - leading X l r =
      (n:ℝ)*(r-l)^2/2*q - ∑ i, if X i ∈ Ioc l r then f (X i) else 0 := by
    rw [slope,he,hi l h1,hi r h2,hv l h1,hv r h2,velocity,velocity,sub_self,zero_mul,
      sub_zero,mul_div_cancel_left₀ _ hw.ne']
    unfold leading Rate.mass density cdf q
    ring
  rw [h]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*(r-l)^2/2)]
  unfold q at *
  linarith

theorem short_error (e : Bin X l r) (hl : 0 ≤ l) (hr : r ≤ 1)
    {φ v : Map} {t : ℝ} (hi : ∀ x ∈ Icc l r, φ t x = x)
    (hv : ∀ x ∈ Icc l r, v t x = velocity X l r x) :
    |slope X φ v l r t - binGap X l r| ≤
      ((n:ℝ)*(r-l)^2/2 + 2*binCount X l r*(r-l))*|rate X l r| +
      ((binCount X l r:ℝ) + Rate.mass n l r)*(r-l) := by
  refine (abs_sub_le _ (leading X l r) _).trans (add_le_add (dilation_bound e hl hi hv) ?_)
  rw [abs_sub_comm]
  exact gap_bound e hl hr

theorem leading_eq (e : Bin X l r) (hl : 0 ≤ l) :
    leading X l r = Rate.excess X l r + Rate.dev (Rate.mass n l r) (binCount X l r) := by
  have hn : 0 < (n:ℝ) := by obtain ⟨i,_⟩ := e.occ; exact_mod_cast i.pos
  have hk : 0 < (binCount X l r:ℝ) := by exact_mod_cast (show 0 < binCount X l r from e.count)
  have hm : 0 < Rate.mass n l r := by
    have he : Rate.mass n l r = n*(r-l)*density ((l+r)/2) := by
      unfold Rate.mass density cdf; ring
    rw [he]
    exact mul_pos (mul_pos hn (sub_pos.mpr e.lt)) (by unfold density; linarith [e.lt])
  unfold leading rate Rate.excess Rate.dev
  rw [log_div hm.ne' hk.ne',log_div hk.ne' hm.ne']
  ring

private theorem small_bin (e : Bin X l r) (hl : 0 ≤ l) (hr : r ≤ 1)
    {P : ℝ} (hk : (binCount X l r:ℝ) ≤ P) (hw : (n:ℝ)*(r-l) ≤ P) :
    1/2 ≤ Rate.mass n l r ∧ Rate.mass n l r ≤ 2*P ∧
    |binGap X l r - leading X l r| ≤ 3*P^2/n := by
  have hn : 0 < (n:ℝ) := by obtain ⟨i,_⟩ := e.occ; exact_mod_cast i.pos
  have hx := sub_pos.mpr e.lt
  have hp := (mul_pos hn hx).trans_le hw
  obtain ⟨ha,hb⟩ := Blocks.mass hl e.lt.le hr
  have he := (div_le_iff₀ hn).mp e.width
  have hu : Rate.mass n l r ≤ 2*P := by
    rw [mass_eq n hl e.lt.le hr]
    linarith [mul_le_mul_of_nonneg_left hb hn.le]
  refine ⟨?_,hu,(gap_bound e hl hr).trans ?_⟩
  · rw [mass_eq n hl e.lt.le hr]
    linarith [mul_le_mul_of_nonneg_left ha hn.le]
  rw [le_div_iff₀ hn]
  linarith [mul_le_mul (show (binCount X l r:ℝ)+Rate.mass n l r ≤ 3*P by linarith)
    hw (by positivity) (by positivity)]

theorem rate_bound (e : Bin X l r) (hl : 0 ≤ l) (hr : r ≤ 1)
    {P : ℝ} (hk : (binCount X l r:ℝ) ≤ P) (hw : (n:ℝ)*(r-l) ≤ P) :
    |rate X l r| ≤ log (2*P) := by
  have h1 : 1 ≤ (binCount X l r:ℝ) := by exact_mod_cast e.count
  have hp : 1 ≤ P := h1.trans hk
  have hy := small_bin e hl hr hk hw
  have hm : 0 < Rate.mass n l r := by linarith [hy.1]
  have hc : 0 < (binCount X l r:ℝ) := by linarith
  unfold rate
  apply abs_le.mpr
  constructor
  · rw [neg_le,← log_inv,inv_div]
    exact log_le_log (by positivity) ((div_le_iff₀ hm).mpr (by nlinarith [hy.1]))
  exact log_le_log (by positivity) ((div_le_iff₀ hc).mpr (by nlinarith [hy.2.1]))

theorem capped_error (e : Bin X l r) (hl : 0 ≤ l) (hr : r ≤ 1)
    {φ v : Map} {t P : ℝ} (hi : ∀ x ∈ Icc l r, φ t x = x)
    (hv : ∀ x ∈ Icc l r, v t x = velocity X l r x)
    (hk : (binCount X l r:ℝ) ≤ P) (hw : (n:ℝ)*(r-l) ≤ P) :
    |slope X φ v l r t - binGap X l r| ≤ 3*P^2*(1+log (2*P))/n := by
  have hn : 0 < (n:ℝ) := by obtain ⟨i,_⟩ := e.occ; exact_mod_cast i.pos
  have h1 : 1 ≤ (binCount X l r:ℝ) := by exact_mod_cast e.count
  have hp : 1 ≤ P := h1.trans hk
  have hp' : 0 < P := by linarith
  have hx := sub_pos.mpr e.lt
  have hy := small_bin e hl hr hk hw
  have hq := rate_bound e hl hr hk hw
  have ha : (n:ℝ)*(r-l)^2/2 + 2*binCount X l r*(r-l) ≤ 3*P*(r-l) := by
    linarith [mul_le_mul_of_nonneg_right hw hx.le,mul_le_mul_of_nonneg_right hk hx.le,
      mul_pos hp' hx]
  have hb : ((binCount X l r:ℝ) + Rate.mass n l r)*(r-l) ≤ 3*P*(r-l) :=
    mul_le_mul_of_nonneg_right (by linarith [hy.2.1]) hx.le
  have hh : 0 ≤ log (2*P) := (abs_nonneg _).trans hq
  refine (short_error e hl hr hi hv).trans ((add_le_add
    (mul_le_mul ha hq (abs_nonneg _) (by positivity)) hb).trans ?_)
  rw [le_div_iff₀ hn]
  linarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ 3*P*(1+log (2*P)) by positivity)]

/-- Evaluate the short velocity at the current configuration. The target
here is the current gap, before comparison with the starting sample. -/
theorem moved_error (e : Bin X l r) {φ v : Map} {t P : ℝ}
    (hm : StrictMono (φ t)) (hl : 0 ≤ φ t l) (hr : φ t r ≤ 1)
    (hw : 1/(n:ℝ) ≤ φ t r - φ t l)
    (hv : ∀ x ∈ Icc l r, v t x =
      velocity (φ t ∘ X) (φ t l) (φ t r) (φ t x))
    (hk : (binCount X l r:ℝ) ≤ P) (hp : (n:ℝ)*(φ t r - φ t l) ≤ P) :
    |slope X φ v l r t - binGap (φ t ∘ X) (φ t l) (φ t r)| ≤
      3*P^2*(1+log (2*P))/n := by
  let V := velocity (φ t ∘ X) (φ t l) (φ t r)
  have b : Bin (φ t ∘ X) (φ t l) (φ t r) := by
    obtain ⟨i,h⟩ := e.occ
    exact ⟨hw,i,hm h.1,hm.monotone h.2⟩
  have he : slope X φ v l r t =
      slope (φ t ∘ X) (fun _ => id) (fun _ => V) (φ t l) (φ t r) t := by
    unfold slope
    rw [count_eq hm,hv l ⟨le_rfl,e.lt.le⟩,hv r ⟨e.lt.le,le_rfl⟩]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply,id_eq,mem_Ioc,hm.lt_iff_lt,hm.le_iff_le]
    split
    · rename_i hi
      rw [hv _ ⟨hi.1.le,hi.2⟩]
    rfl
  rw [he]
  exact capped_error b hl hr (fun _ _ => rfl) (fun _ _ => rfl) (by rwa [count_eq hm]) hp

private theorem log_lip {a b : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b) :
    log a - log b ≤ 2*|a-b| := by
  have hp : 0 < b := by linarith
  rw [← log_div (by linarith) hp.ne']
  refine (log_le_sub_one_of_pos (div_pos (by linarith) hp)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  nlinarith [le_abs_self (a-b),abs_nonneg (a-b)]

private theorem main_change {a b k P : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b)
    (hk : 1 ≤ k) (hu : k ≤ P) (hu' : a ≤ 2*P) (hu'' : b ≤ 2*P) :
    |(a-k)*log (a/k) - (b-k)*log (b/k)| ≤ 8*P*|a-b| := by
  have hp : 0 < P := by linarith
  have h1 : |a-k| ≤ 2*P := abs_le.mpr ⟨by linarith,by linarith⟩
  have h2 : |log a-log b| ≤ 2*|a-b| := by
    have := log_lip hb ha
    rw [abs_sub_comm b] at this
    exact abs_le.mpr ⟨by linarith,log_lip ha hb⟩
  have h3 : |log b-log k| ≤ 4*P := by
    have h := log_lip hb (show 1/2 ≤ k by linarith)
    have h' := log_lip (show 1/2 ≤ k by linarith) hb
    rw [abs_sub_comm k] at h'
    have hs : |b-k| ≤ 2*P := abs_le.mpr ⟨by linarith,by linarith⟩
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [log_div (by linarith) (by linarith),log_div (by linarith) (by linarith),
    show (a-k)*(log a-log k) - (b-k)*(log b-log k) =
      (a-k)*(log a-log b)+(a-b)*(log b-log k) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul h1 h2 (abs_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_left h3 (abs_nonneg (a-b))]

theorem initial_error (e : Bin X l r) {φ v : Map} {t P : ℝ}
    (hl : 0 ≤ l) (hr : r ≤ 1) (hw : (n:ℝ)*(r-l) ≤ P)
    (hm : StrictMono (φ t)) (hl' : 0 ≤ φ t l) (hr' : φ t r ≤ 1)
    (hw' : 1/(n:ℝ) ≤ φ t r - φ t l)
    (hv : ∀ x ∈ Icc l r, v t x =
      velocity (φ t ∘ X) (φ t l) (φ t r) (φ t x))
    (hk : (binCount X l r:ℝ) ≤ P) (hp : (n:ℝ)*(φ t r - φ t l) ≤ P) :
    |slope X φ v l r t - binGap X l r| ≤
      3*P^2*(1+log (2*P))/n + 6*P^2/n +
      8*P*|Rate.mass n (φ t l) (φ t r) - Rate.mass n l r| := by
  have b : Bin (φ t ∘ X) (φ t l) (φ t r) := by
    obtain ⟨i,h⟩ := e.occ
    exact ⟨hw',i,hm h.1,hm.monotone h.2⟩
  obtain ⟨ha,hu,hs⟩ := small_bin b hl' hr' (by rw [count_eq hm]; exact hk) hp
  obtain ⟨hb,hu',hs'⟩ := small_bin e hl hr hk hw
  have h := main_change ha hb (by exact_mod_cast e.count : 1 ≤ (binCount X l r:ℝ)) hk hu hu'
  have hm' := moved_error e hm hl' hr' hw' hv hk hp
  unfold leading rate at hs hs'
  rw [count_eq hm] at hs
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp hs,abs_le.mp hs',abs_le.mp h,abs_le.mp hm',
    show 6*P^2/(n:ℝ) = 2*(3*P^2/n) by ring]

/-- Uniform comparison to the original bin throughout the active part of
the short motion. Both time directions use the same mass derivative bound. -/
theorem active_error (e : Bin X l r) {φ v : Map} {t P τ : ℝ}
    (hz : ∀ x, φ 0 x = x) (ht : t ∈ Icc (-τ) τ)
    (hm : ∀ s ∈ Icc (-τ) τ, StrictMono (φ s))
    (hl : ∀ s ∈ Icc (-τ) τ, 0 ≤ φ s l) (hr : ∀ s ∈ Icc (-τ) τ, φ s r ≤ 1)
    (hw : ∀ s ∈ Icc (-τ) τ, 1/(n:ℝ) ≤ φ s r - φ s l)
    (hd : ∀ s ∈ Icc (-τ) τ, ∀ x ∈ Icc l r, HasDerivAt (fun u => φ u x) (v s x) s)
    (hv : ∀ s ∈ Icc (-τ) τ, ∀ x ∈ Icc l r, v s x =
      velocity (φ s ∘ X) (φ s l) (φ s r) (φ s x))
    (hk : (binCount X l r:ℝ) ≤ P)
    (hp : ∀ s ∈ Icc (-τ) τ, (n:ℝ)*(φ s r - φ s l) ≤ P) :
    |slope X φ v l r t - binGap X l r| ≤
      3*P^2*(1+log (2*P))/n + 6*P^2/n + 16*P^2*log (2*P)*τ := by
  have h0 : (0:ℝ) ∈ Icc (-τ) τ := by constructor <;> linarith [ht.1,ht.2]
  have hp1 : 1 ≤ P := le_trans (by exact_mod_cast e.count) hk
  have hP : 0 < P := by linarith
  let f := fun s => Rate.mass n (φ s l) (φ s r)
  let d := fun s => (n:ℝ)*(density (φ s r)*v s r-density (φ s l)*v s l)
  have df (s) (hs : s ∈ Icc (-τ) τ) : HasDerivWithinAt f (d s) (Icc (-τ) τ) s :=
    (((cdf_deriv (hd s hs r ⟨e.lt.le,le_rfl⟩)).fun_sub
      (cdf_deriv (hd s hs l ⟨le_rfl,e.lt.le⟩))).const_mul (n:ℝ)).hasDerivWithinAt
  have bd (s) (hs : s ∈ Icc (-τ) τ) : ‖d s‖ ≤ 2*P*log (2*P) := by
    have b : Bin (φ s ∘ X) (φ s l) (φ s r) := by
      obtain ⟨i,h⟩ := e.occ
      exact ⟨hw s hs,i,hm s hs h.1,(hm s hs).monotone h.2⟩
    have hb := rate_bound b (hl s hs) (hr s hs) (by rwa [count_eq (hm s hs)]) (hp s hs)
    have ha : 0 ≤ density (φ s r) := by unfold density; linarith [hl s hs,b.lt]
    have hu : density (φ s r) ≤ 2 := by unfold density; linarith [hr s hs]
    have hw' := sub_pos.mpr b.lt
    unfold d
    rw [Real.norm_eq_abs,hv s hs l ⟨le_rfl,e.lt.le⟩,hv s hs r ⟨e.lt.le,le_rfl⟩,
      velocity,velocity,sub_self,zero_mul,mul_zero,sub_zero,← mul_assoc,← mul_assoc,
      mul_comm (n:ℝ),mul_assoc (density _),abs_mul,abs_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_mul hu (hp s hs) (by positivity) (by norm_num)) hb
      (abs_nonneg _) (by positivity)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le df bd (convex_Icc _ _) h0 ht
  unfold f at h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,hz,hz] at h
  have hq := log_nonneg (by linarith : 1 ≤ 2*P)
  refine (initial_error e (by simpa only [hz] using hl 0 h0) (by simpa only [hz] using hr 0 h0)
    (by simpa only [hz] using hp 0 h0) (hm t ht) (hl t ht) (hr t ht) (hw t ht)
    (hv t ht) hk (hp t ht)).trans (add_le_add le_rfl ?_)
  have hh := h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by positivity))
  linarith [mul_le_mul_of_nonneg_left hh hP.le]

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation
