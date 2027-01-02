module

public import PseudoRegular.NormalMenu
public import PseudoRegular.CountOverlap
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open GeneralPilot Real

open SharpRisk

/-- The gcd correction can cost at most two thirds of the count gap. -/
theorem count_separation {m k : ℕ} (hm : 0 < m) (h : m < k) :
    2*(m:ℝ)/3 + (k-(m:ℝ))/3 ≤ (m:ℝ)+k-2*countOverlap m k := by
  have hd := Nat.le_of_dvd (Nat.sub_pos_of_lt h)
    (Nat.dvd_sub (Nat.gcd_dvd_right m k) (Nat.gcd_dvd_left _ _))
  have hg : (Nat.gcd m k:ℝ) ≤ (k:ℝ)-m := by
    rw [← Nat.cast_sub h.le]
    exact_mod_cast hd
  have hk := hm.trans h
  rw [countOverlap_eq hm h.le]
  field_simp
  nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hg 2]

/-- Finite comparison still needed. D is a lower bound for the squared
projection distance. The tolerance allows a constant times the square root
of the largest count, independently of the common refinement. -/
def MenuComparison : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n m Q : ℕ) (q w : Fin n → ℕ) (D : ℝ),
    0 < n → n ≤ Q → 0 < D → StrictMono q →
    (∀ i, 0 < q i ∧ q i ≤ Q ∧ 0 < w i ∧ q i*w i = m) →
    (∀ i j, i < j → D ≤ (q i:ℝ)+q j-2*countOverlap (q i) (q j)) →
    ∀ Z : (ℕ → ℝ) → ℝ, Integrable Z gaussLaw → (∀ g, ∃ i : Fin n, Z g ≤ g i) →
    ∃ Y : (ℕ → ℝ) → ℝ, Integrable Y gaussLaw ∧
      √D * (∫ g, Z g ∂gaussLaw) - C*√Q ≤ (∫ g, Y g ∂gaussLaw) ∧
      ∀ᵐ g ∂gaussLaw, ∃ i, Y g ≤ countGain g (w i) (q i)

theorem menuSize_sq {H : ℝ} (hh : 0 < H) : (menuSize H:ℝ)^2 ≤ H*√H := by
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity :
    0 ≤ H^(3/4:ℝ))) 2).trans_eq ?_
  rw [← Real.rpow_mul_natCast hh.le, Real.sqrt_eq_rpow,
    show (3/4:ℝ)*↑(2:ℕ) = 1/2+1 by norm_num,Real.rpow_add_one hh.ne',mul_comm]

/-- One common grid realizes all candidate counts exactly. -/
theorem menu_grid {H : ℝ} (hh : 1 ≤ H) :
    ∃ m Q : ℕ, 0 < m ∧ menuSize H ≤ Q ∧ (Q:ℝ) ≤ (binRate+2)*H ∧
    ∃ q w : Fin (menuSize H) → ℕ, StrictMono q ∧
      (∀ i, 0 < q i ∧ q i ≤ Q ∧ 0 < w i ∧ q i*w i = m) ∧
      (∀ i, binRate*H ≤ q i ∧ ((q i:ℝ)-binRate*H)^2 ≤ H*√H) ∧
      ∀ i j, i < j → 2*binRate*H/3 ≤ (q i:ℝ)+q j-2*countOverlap (q i) (q j) := by
  let L := ⌈binRate*H⌉₊
  let Q := L + menuSize H
  let q := fun i : Fin (menuSize H) => L + i.val
  have hv := binRate_pos
  have hH : 0 < H := by linarith
  have hl : binRate*H ≤ L := Nat.le_ceil _
  have hu : (L:ℝ) < binRate*H + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn : (menuSize H:ℝ) ≤ H :=
    (Nat.floor_le (by positivity : 0 ≤ H^(3/4:ℝ))).trans
      (Real.rpow_le_self_of_one_le hh (by norm_num))
  have hq (i) : 0 < q i ∧ q i ≤ Q := by
    have hl' : 0 < L := by exact_mod_cast (mul_pos hv hH).trans_le hl
    exact ⟨Nat.add_pos_left hl' _,Nat.add_le_add_left i.isLt.le _⟩
  have hi (i) : binRate*H ≤ q i ∧ ((q i:ℝ)-binRate*H)^2 ≤ H*√H := by
    have ht : (i.val:ℝ)+1 ≤ menuSize H := by exact_mod_cast i.isLt
    simp only [q,Nat.cast_add]
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.val],
      (pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) i.val])
        (show (L:ℝ)+i.val-binRate*H ≤ menuSize H by linarith) 2).trans (menuSize_sq hH)⟩
  have hs : StrictMono q := fun _ _ h => Nat.add_lt_add_left h _
  let m := Q.factorial
  refine ⟨m,Q,Nat.factorial_pos _,Nat.le_add_left _ _,?_,q,fun i => m / q i,hs,?_,hi,?_⟩
  · unfold Q
    rw [Nat.cast_add]
    linarith
  · intro i
    have he : q i * (m / q i) = m := Nat.mul_div_cancel' (Nat.dvd_factorial (hq i).1 (hq i).2)
    exact ⟨(hq i).1,(hq i).2,Nat.pos_of_ne_zero (fun h => by
      change m / q i = 0 at h; rw [h,mul_zero] at he; exact (Nat.factorial_pos Q).ne he),he⟩
  intro i j hij
  exact le_trans (by linarith [(hi i).1,show (q i:ℝ) < q j by exact_mod_cast hs hij])
    (count_separation (hq i).1 (hs hij))


/-- No loss in the leading constant when passing from the independent
benchmark to the histogram search under the finite comparison. -/
theorem MenuComparison.maximum (h : MenuComparison) : MenuMaximum := by
  obtain ⟨C,hC,hcomp⟩ := h
  intro b hb
  obtain ⟨a,hba,ha⟩ := exists_between hb
  have hv := binRate_pos
  have ht := (tendsto_sqrt_atTop.comp (tendsto_log_atTop.const_mul_atTop hv)).const_mul_atTop
    (sub_pos.mpr hba)
  filter_upwards [normal_menu ha, eventually_gt_atTop 1,
    ht.eventually (eventually_ge_atTop (C*√(binRate+2)))] with H hz hh ht'
  have hH : 0 < H := by linarith
  have hl := log_pos hh
  obtain ⟨Z,hZ,hz',hz''⟩ := hz
  obtain ⟨m,Q,hm,hn,hQ,q,w,hs,hq,hw,hd⟩ := menu_grid hh.le
  obtain ⟨Y,hY,hy,hy'⟩ := hcomp _ _ _ q w _ (menuSize_pos hh.le) hn (by positivity) hs hq hd
    Z hZ hz''
  refine ⟨m,hm,Y,hY,?_,?_⟩
  · have he : C*√Q ≤ (a-b)*√(binRate*H*log H) := by
      calc
        _ ≤ C*√((binRate+2)*H) := by gcongr
        _ = C*√(binRate+2)*√H := by rw [Real.sqrt_mul (by positivity),mul_assoc]
        _ ≤ (a-b)*√(binRate*log H)*√H := mul_le_mul_of_nonneg_right ht' (sqrt_nonneg _)
        _ = _ := by rw [mul_assoc,← Real.sqrt_mul (by positivity)]; ring_nf
    have hi := mul_le_mul_of_nonneg_left hz' (sqrt_nonneg (2*binRate*H/3))
    rw [mul_left_comm,← Real.sqrt_mul (by positivity),
      show 2*binRate*H/3*(3/2*log H) = binRate*H*log H by ring] at hi
    linarith
  filter_upwards [hy'] with g hg
  obtain ⟨i,hi⟩ := hg
  exact ⟨w i,q i,(hq i).2.2.1,(hq i).1,(hq i).2.2.2,(hw i).1,(hw i).2,hi⟩

theorem largePrice_of_comparison (h : MenuComparison) (hw : WindowExcess) : LargePrice :=
  largePrice_of_windows h.maximum hw

end OracleCount.PseudoRegular
