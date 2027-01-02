module
public import Penalised.FastScanTiling
public import Penalised.FastScanGrowing
import Mathlib.Tactic

/-! Duration weights and summation over the endpoint squares. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanCompact
open MeasureTheory Real Set Filter Topology
open OracleCount.Penalised.Local ScanCover ScanSquare

def weight (k : ℕ × ℕ) := 1 / (k.2:ℝ)^2

theorem weight_bounds {A B : ℕ} (ha : 1 < (A:ℝ)) (hab : A ≤ B) :
    1/(A:ℝ) - 1/B ≤ ∑ j ∈ Finset.Ico A B, 1/(j:ℝ)^2 ∧
    (∑ j ∈ Finset.Ico A B, 1/(j:ℝ)^2) ≤ 1/((A:ℝ)-1) - 1/((B:ℝ)-1) := by
  have h (j : ℕ) (hj : j ∈ Finset.Ico A B) : 1 < (j:ℝ) :=
    ha.trans_le (Nat.cast_le.mpr (Finset.mem_Ico.mp hj).1)
  constructor
  · have he := Finset.sum_Ico_sub (fun i => -(1/(i:ℝ))) hab
    rw [show 1/(A:ℝ)-1/B = -(1/(B:ℝ))- -(1/A) by ring, ← he]
    refine Finset.sum_le_sum fun j hj => ?_
    have hp : 0 < (j:ℝ) := zero_lt_one.trans (h j hj)
    push_cast
    field_simp
    linarith
  have he := Finset.sum_Ico_sub (fun i => -(1/((i:ℝ)-1))) hab
  rw [show 1/((A:ℝ)-1)-1/((B:ℝ)-1) = -(1/((B:ℝ)-1))- -(1/((A:ℝ)-1)) by ring, ← he]
  refine Finset.sum_le_sum fun j hj => ?_
  have hp := sub_pos.mpr (h j hj)
  have hp' : 0 < (j:ℝ) := zero_lt_one.trans (h j hj)
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  field_simp
  linarith

variable {M : ℝ} {p q u : ℕ → ℝ} {N A B : ℕ → ℕ}

structure Layout (M : ℝ) (p : ℕ → ℝ) (N A B : ℕ → ℕ) : Prop where
  pos : ∀ᶠ n in atTop, 0 < p n
  small : Tendsto p atTop (𝓝 0)
  starts : Tendsto (fun n => (N n:ℝ)*p n) atTop (𝓝 (M^2))
  low : Tendsto (fun n => (A n:ℝ)*p n) atTop (𝓝 1)
  high : Tendsto (fun n => (B n:ℝ)*p n) atTop (𝓝 M)

theorem Layout.valid (l : Layout M p N A B) (hm : 1 < M) :
    ∀ᶠ n in atTop, 0 < p n ∧ 1 < (A n:ℝ) ∧ A n < B n ∧
      1/2 < (A n:ℝ)*p n ∧ (B n:ℝ)*p n < M+1 := by
  filter_upwards [l.pos,l.small.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    l.low.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)),
    l.high.eventually (gt_mem_nhds (lt_add_one M)),l.low.eventually_lt l.high hm]
    with n hn hs ha hb hd
  exact ⟨hn,lt_of_mul_lt_mul_right (by simpa using hs.trans ha :
    1*p n < (A n:ℝ)*p n) hn.le, Nat.cast_lt.mp (lt_of_mul_lt_mul_right hd hn.le),ha,hb⟩

theorem weight_limit (l : Layout M p N A B) (hm : 1 < M) :
    Tendsto (fun n => ∑ k ∈ cells (N n) (A n) (B n), weight k)
      atTop (𝓝 (M^2*(1-1/M))) := by
  have hM := zero_lt_one.trans hm
  have h₁ := l.starts.mul (((tendsto_const_nhds (x := (1:ℝ))).div l.low one_ne_zero).sub
    (tendsto_const_nhds.div l.high hM.ne' (a := (1:ℝ))))
  have h₂ := l.starts.mul (((tendsto_const_nhds (x := (1:ℝ))).div (l.low.sub l.small)
    (by norm_num)).sub ((tendsto_const_nhds (x := (1:ℝ))).div (l.high.sub l.small)
    (by simpa using hM.ne')))
  rw [div_one] at h₁
  rw [sub_zero,sub_zero,div_one] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [l.valid hm] with n hn
    obtain ⟨hp,ha,hb,_⟩ := hn
    simp only [Pi.div_apply,cells,Finset.sum_product,weight, Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (weight_bounds ha hb.le).1
      (Nat.cast_nonneg (N n)))
    rw [mul_assoc, mul_sub, div_mul_eq_div_div, div_mul_eq_div_div,
      mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne']
  filter_upwards [l.valid hm] with n hn
  obtain ⟨hp,ha,hb,_⟩ := hn
  simp only [Pi.div_apply,cells,Finset.sum_product,weight, Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (weight_bounds ha hb.le).2
    (Nat.cast_nonneg (α := ℝ) (N n))).trans_eq ?_
  rw [mul_assoc (↑(N n)) (p n),mul_sub (p n),
    show (A n:ℝ)*p n-p n = ((A n:ℝ)-1)*p n by ring,
    show (B n:ℝ)*p n-p n = ((B n:ℝ)-1)*p n by ring]
  rw [div_mul_eq_div_div, div_mul_eq_div_div, mul_div_cancel₀ _ hp.ne',
    mul_div_cancel₀ _ hp.ne']


structure Width (u p q : ℕ → ℝ) : Prop where
  admissible : ∀ᶠ n in atTop, 0 < q n ∧ q n ≤ p n
  large : Tendsto (fun n => u n ^ 2 * q n) atTop atTop
  short : Tendsto (fun n => u n * q n) atTop (𝓝 0)
  ratio : Tendsto (fun n => q n/p n) atTop (𝓝 1)

def coeff (p q u : ℝ) (k : ℕ × ℕ) :=
  wiener.real (entry p q u k) / scale u / weight k

theorem coeff_limit (hu : Tendsto u atTop atTop) (hm : 1 < M)
    (l : Layout M p N A B) (w : Width u p q) {k : ℕ → ℕ × ℕ}
    (hk : ∀ᶠ n in atTop, k n ∈ cells (N n) (A n) (B n)) :
    Tendsto (fun n => coeff (p n) (q n) (u n) (k n)) atTop (𝓝 (1/4)) := by
  let r := fun n => ((k n).2:ℝ)*p n
  have hr : ∀ᶠ n in atTop, 1/2 < r n ∧ r n < M+1 := by
    filter_upwards [l.valid hm,hk] with n hn h
    obtain ⟨hj,hj'⟩ := Finset.mem_Ico.mp (Finset.mem_product.mp h).2
    exact ⟨hn.2.2.2.1.trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hn.1.le),
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj'.le) hn.1.le).trans_lt hn.2.2.2.2⟩
  have ht : Tendsto (fun n => u n ^ 2 * q n / r n) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (w.large.atTop_div_const
      (by linarith : 0 < M+1))
    filter_upwards [hr,w.admissible] with n hn hq
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hq.1.le) (by linarith [hn.1]) hn.2.le
  have ht' : Tendsto (fun n => u n * q n / r n) atTop (𝓝 0) := by
    have h := w.short.div_const (1/2)
    rw [zero_div] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
    · filter_upwards [hu.eventually (eventually_gt_atTop 0),w.admissible,hr] with n hn hq hr'
      exact div_nonneg (mul_nonneg hn.le hq.1.le) (by linarith [hr'.1])
    filter_upwards [hu.eventually (eventually_gt_atTop 0),w.admissible,hr] with n hn hq hr'
    exact div_le_div_of_nonneg_left (mul_nonneg hn.le hq.1.le) (by norm_num) hr'.1.le
  have ha : ∀ᶠ n in atTop, q n ≤ base (p n) (k n).1 := by
    filter_upwards [w.admissible,l.pos] with n hq hp
    unfold base
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (k n).1) hp.le]
  have h := (wiener_growing_box hu ht ht'
    (hr.mono fun _ h => by linarith [h.1]) ha).mul (w.ratio.pow 2)
  rw [one_pow,mul_one] at h
  refine h.congr' ?_
  filter_upwards [w.admissible,l.pos,hr,hu.eventually (eventually_gt_atTop 0)]
    with n hq hp hr' hn
  have hj : 0 < ((k n).2:ℝ) := pos_of_mul_pos_left (show 0 < r n by linarith [hr'.1]) hp.le
  have hv := hq.1
  have hf := prefactor_pos hn
  unfold coeff entry scale weight r
  field_simp

private theorem extremes {ι : Type*} [Nonempty ι] (s : ℕ → Finset ι) (f : ℕ → ι → ℝ)
    (hs : ∀ᶠ n in atTop, (s n).Nonempty) :
    ∃ i j : ℕ → ι, ∀ᶠ n in atTop, i n ∈ s n ∧ j n ∈ s n ∧
      ∀ k ∈ s n, f n (i n) ≤ f n k ∧ f n k ≤ f n (j n) := by
  classical
  have h (n : ℕ) : ∃ i j, (s n).Nonempty → i ∈ s n ∧ j ∈ s n ∧
      ∀ k ∈ s n, f n i ≤ f n k ∧ f n k ≤ f n j := by
    by_cases he : (s n).Nonempty
    · obtain ⟨i,hi,hmin⟩ := (s n).exists_min_image (f n) he
      obtain ⟨j,hj,hmax⟩ := (s n).exists_max_image (f n) he
      exact ⟨i,j,fun _ => ⟨hi,hj,fun k hk => ⟨hmin k hk,hmax k hk⟩⟩⟩
    exact ⟨Classical.arbitrary _,Classical.arbitrary _,fun hx => (he hx).elim⟩
  choose i j hij using h
  exact ⟨i,j,hs.mono hij⟩


theorem mass_limit (hu : Tendsto u atTop atTop) (hm : 1 < M)
    (l : Layout M p N A B) (w : Width u p q) :
    Tendsto (fun n => totalMass (N n) (A n) (B n) (p n) (q n) (u n)/scale (u n))
      atTop (𝓝 (M^2*(1-1/M)/4)) := by
  let s := fun n => cells (N n) (A n) (B n)
  let f := fun n => coeff (p n) (q n) (u n)
  have hs : ∀ᶠ n in atTop, (s n).Nonempty := by
    filter_upwards [l.valid hm,l.starts.eventually (lt_mem_nhds (by nlinarith : 0 < M^2))]
      with n hn h
    have hv := pos_of_mul_pos_left h hn.1.le
    exact ⟨(0,A n),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by exact_mod_cast hv),
      Finset.mem_Ico.mpr ⟨le_rfl,hn.2.2.1⟩⟩⟩
  obtain ⟨i,j,hij⟩ := extremes s f hs
  have hl := (weight_limit l hm).mul (coeff_limit hu hm l w (hij.mono fun _ h => h.1))
  have hr := (weight_limit l hm).mul (coeff_limit hu hm l w (hij.mono fun _ h => h.2.1))
  rw [← div_eq_mul_one_div] at hl hr
  have haux (n) (hn : 1 < (A n:ℝ)) (k) (hk : k ∈ s n) :
      0 < weight k ∧ weight k * f n k =
      wiener.real (entry (p n) (q n) (u n) k)/scale (u n) := by
    have h₁ : 0 < (k.2:ℝ) := (zero_lt_one.trans hn).trans_le
      (Nat.cast_le.mpr (Finset.mem_Ico.mp (Finset.mem_product.mp hk).2).1)
    have h₂ : 0 < weight k := by unfold weight; positivity
    exact ⟨h₂,mul_div_cancel₀ _ h₂.ne'⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr ?_ ?_
  · filter_upwards [l.valid hm,hij] with n hn h
    rw [totalMass,Finset.sum_div,Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk₁,hk₂⟩ := haux n hn.2.1 k hk
    exact (mul_le_mul_of_nonneg_left (h.2.2 k hk).1 hk₁.le).trans_eq hk₂
  filter_upwards [l.valid hm,hij] with n hn h
  rw [totalMass,Finset.sum_div,Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨hk₁,hk₂⟩ := haux n hn.2.1 k hk
  exact hk₂.symm.le.trans (mul_le_mul_of_nonneg_left (h.2.2 k hk).2 hk₁.le)

end OracleCount.Penalised.Extreme.Fast.ScanCompact
