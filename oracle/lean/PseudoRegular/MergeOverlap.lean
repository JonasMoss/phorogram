module

public import PseudoRegular.ThinDecompose
public import PseudoRegular.PathLaw
import Mathlib.Tactic

/-! # Overlap lengths and linear interpolation on arbitrary partitions -/

open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular

open AlmostSure

variable {B : Bins} {a b u v x y L : ℝ} {e f : ℝ × ℝ} {W : ℝ → ℝ}

theorem bin_telescope (hb : PartOn a b B) (hab : a ≤ b) (F : ℝ → ℝ) :
    ∑ e ∈ B, (F e.2 - F e.1) = F b - F a := by
  induction B using Finset.strongInductionOn generalizing a with
  | _ B ih =>
    rcases hab.eq_or_lt with rfl|h
    · have he : B = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_
        have := hb.proper e he
        linarith
      simp [he]
    obtain ⟨e,he,hl,_⟩ := hb.covers a ⟨le_rfl,h⟩
    have ha : e.1 = a := le_antisymm hl (hb.proper _ he).1
    subst a
    rw [← Finset.add_sum_erase B _ he,
      ih _ (Finset.erase_ssubset he) (thin_erase_first hb he) (hb.proper _ he).2.2]
    ring

def binClip (e : ℝ × ℝ) (x : ℝ) : ℝ := min e.2 (max e.1 x)

def binWeight (e : ℝ × ℝ) (u v : ℝ) : ℝ := binClip e v - binClip e u

theorem binClip_mono (e : ℝ × ℝ) : Monotone (binClip e) :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

theorem binWeight_nonneg (e : ℝ × ℝ) (h : u ≤ v) : 0 ≤ binWeight e u v :=
  sub_nonneg.mpr (binClip_mono e h)

theorem binWeight_le (e : ℝ × ℝ) (h1 : x ≤ u) (h2 : v ≤ y) :
    binWeight e u v ≤ binWeight e x y :=
  sub_le_sub (binClip_mono e h2) (binClip_mono e h1)

theorem binWeight_pos (he : e.1 ≤ e.2) (h : 0 < binWeight e u v) :
    e.1 < v ∧ u < e.2 := by
  unfold binWeight binClip at h
  constructor
  · by_contra! hn
    rw [max_eq_left hn,min_eq_right he] at h
    exact h.not_ge (sub_nonpos.mpr (le_min he (le_max_left _ _)))
  by_contra! hn
  rw [min_eq_left (hn.trans (le_max_right _ _))] at h
  exact h.not_ge (sub_nonpos.mpr (min_le_left _ _))

theorem binClip_eq (he : e.1 ≤ e.2) (x : ℝ) :
    binClip e x - e.1 = min e.2 x - min e.1 x := by
  unfold binClip
  rcases le_total e.1 x with h|h
  · rw [max_eq_right h,min_eq_left h]
  rw [max_eq_left h,min_eq_right he,min_eq_right h,min_eq_right (h.trans he),sub_self,sub_self]

theorem binWeight_sum (hb : PartOn a b B) (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) :
    ∑ e ∈ B, binWeight e u v = v-u := by
  have hx (x : ℝ) (hl : a ≤ x) (hr : x ≤ b) :
      ∑ e ∈ B, (binClip e x - e.1) = x-a := by
    simp_rw [Finset.sum_congr rfl (fun e he => binClip_eq (hb.proper e he).2.1.le x)]
    simpa only [min_eq_right hr,min_eq_left hl] using
      bin_telescope hb (hl.trans hr) (fun t => min t x)
  rw [show v-u = (v-a)-(u-a) by ring,← hx v (hu.trans huv) hv,
    ← hx u hu (huv.trans hv),← Finset.sum_sub_distrib]
  simp only [binWeight,sub_sub_sub_cancel_right]

theorem binWeight_sum_range (e : ℝ × ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, binWeight e i (i+1) = binWeight e 0 N := by
  simpa [binWeight] using Finset.sum_range_sub (fun i : ℕ => binClip e i) N

/-- Three consecutive unit cells count each point at most three times. -/
theorem binWeight_sum_wide (he : e.1 ≤ e.2) (N : ℕ) :
    ∑ i ∈ Finset.range N, binWeight e (i-1) (i+2) ≤ 3 * (e.2-e.1) := by
  let F := fun i : ℕ => binClip e (i-1) + binClip e i + binClip e (i+1)
  have heq (i : ℕ) : binWeight e (i-1) (i+2) = F (i+1) - F i := by
    simp only [F,binWeight,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,
      show (i:ℝ)+1+1 = i+2 by ring]
    ring
  have hlo (x) : e.1 ≤ binClip e x := le_min he (le_max_left _ _)
  have hhi (x) : binClip e x ≤ e.2 := min_le_left _ _
  simp_rw [heq]
  rw [Finset.sum_range_sub]
  unfold F
  simp only [Nat.cast_zero,zero_add]
  linarith [hlo 0,hlo 1,hlo (0-1),hhi N,hhi (N-1),hhi (N+1)]

theorem binWeight_wide_ge_one (h1 : e.1 < x+1) (h2 : x < e.2) (h3 : 1 ≤ e.2-e.1) :
    1 ≤ binWeight e (x-1) (x+2) := by
  unfold binWeight binClip
  rw [max_eq_right (show e.1 ≤ x+2 by linarith),
    min_eq_right (max_le (by linarith) (by linarith)),le_sub_iff_add_le,le_min_iff]
  rcases le_total e.1 (x-1) with h|h
  · rw [max_eq_right h]
    constructor <;> linarith
  rw [max_eq_left h]
  constructor <;> linarith

def binSlope (W : ℝ → ℝ) (e : ℝ × ℝ) := (W e.2 - W e.1) / (e.2-e.1)

/-- Linear through the knot values of W, constant outside the partition
interval. The anchor is the left endpoint. -/
def mergeCurve (B : Bins) (W : ℝ → ℝ) (x : ℝ) :=
  W 0 + ∑ e ∈ B, (binClip e x - e.1) * binSlope W e

theorem mergeCurve_continuous (B : Bins) (W : ℝ → ℝ) : Continuous (mergeCurve B W) := by
  unfold mergeCurve binClip
  fun_prop

theorem mergeCurve_sub (B : Bins) (W : ℝ → ℝ) (u v : ℝ) :
    mergeCurve B W v - mergeCurve B W u = ∑ e ∈ B, binWeight e u v * binSlope W e := by
  unfold mergeCurve binWeight
  rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  simp only [← sub_mul,sub_sub_sub_cancel_right]

theorem mergeCurve_knot (hb : PartOn 0 L B) (W : ℝ → ℝ) (hx : x ∈ Icc 0 L)
    (hk : ∀ e ∈ B, e.2 ≤ x ∨ x ≤ e.1) : mergeCurve B W x = W x := by
  have heq (e : ℝ × ℝ) (he : e ∈ B) :
      (binClip e x - e.1) * binSlope W e = W (min e.2 x) - W (min e.1 x) := by
    have h := (hb.proper _ he).2.1
    rw [binClip_eq h.le]
    rcases hk e he with hl|hr
    · rw [min_eq_left hl,min_eq_left (h.le.trans hl),binSlope,mul_div_cancel₀ _ (sub_pos.mpr h).ne']
    rw [min_eq_right hr,min_eq_right (hr.trans h.le),sub_self,zero_mul,sub_self]
  unfold mergeCurve
  rw [Finset.sum_congr rfl heq,bin_telescope hb (hx.1.trans hx.2) (fun t => W (min t x)),
    min_eq_right hx.2,min_eq_left hx.1,add_sub_cancel]

theorem mergeCurve_left (hb : PartOn 0 L B) (W : ℝ → ℝ) (he : e ∈ B) :
    mergeCurve B W e.1 = W e.1 := by
  obtain ⟨hl,h,hr⟩ := hb.proper _ he
  refine mergeCurve_knot hb W ⟨hl,h.le.trans hr⟩ fun f hf => ?_
  rcases hb.sep f hf e he with rfl|hh|hh
  · exact Or.inr le_rfl
  · exact Or.inl hh
  exact Or.inr (h.le.trans hh)

theorem mergeCurve_right (hb : PartOn 0 L B) (W : ℝ → ℝ) (he : e ∈ B) :
    mergeCurve B W e.2 = W e.2 := by
  obtain ⟨hl,h,hr⟩ := hb.proper _ he
  refine mergeCurve_knot hb W ⟨hl.trans h.le,hr⟩ fun f hf => ?_
  rcases hb.sep f hf e he with rfl|hh|hh
  · exact Or.inl le_rfl
  · exact Or.inl (hh.trans h.le)
  exact Or.inr hh

theorem mergeCurve_linear (hb : PartOn 0 L B) (W : ℝ → ℝ) (he : e ∈ B)
    (hx : x ∈ Icc e.1 e.2) : mergeCurve B W x = W e.1 + (x-e.1)*binSlope W e := by
  rw [← mergeCurve_left hb W he,← sub_eq_iff_eq_add',mergeCurve_sub,
    Finset.sum_eq_single_of_mem _ he]
  · rw [binWeight,binClip,binClip,max_eq_right hx.1,min_eq_right hx.2,max_self,
      min_eq_right (hx.1.trans hx.2)]
  intro f hf hne
  have hn : binWeight f e.1 x = 0 := by
    refine le_antisymm (not_lt.mp fun h => ?_) (binWeight_nonneg _ hx.1)
    obtain ⟨hu,hv⟩ := binWeight_pos (hb.proper f hf).2.1.le h
    exact ((hb.sep f hf e he).resolve_left hne).elim
      (fun hh => hv.not_ge hh) (fun hh => hu.not_ge (hx.2.trans hh))
  rw [hn,zero_mul]

def mergeEnergy (B : Bins) (W : ℝ → ℝ) (u v : ℝ) :=
  ∑ e ∈ B, binWeight e u v * (binSlope W e)^2

theorem mergeEnergy_nonneg (B : Bins) (W : ℝ → ℝ) (h : u ≤ v) : 0 ≤ mergeEnergy B W u v :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (binWeight_nonneg _ h) (sq_nonneg _)

theorem mergeEnergy_add (B : Bins) (W : ℝ → ℝ) (u v x : ℝ) :
    mergeEnergy B W u v + mergeEnergy B W v x = mergeEnergy B W u x := by
  rw [mergeEnergy,mergeEnergy,mergeEnergy,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by unfold binWeight; ring

theorem mergeEnergy_total (hb : PartOn 0 L B) (W : ℝ → ℝ) :
    mergeEnergy B W 0 L = ∑ e ∈ B, (W e.2-W e.1)^2/(e.2-e.1) := by
  refine Finset.sum_congr rfl fun e he => ?_
  obtain ⟨hl,h,hr⟩ := hb.proper e he
  have hp := sub_pos.mpr h
  rw [binWeight,binClip,binClip,max_eq_right (h.le.trans hr),min_eq_left hr,
    max_eq_left hl,min_eq_right h.le,binSlope]
  field_simp

/-- Every chord of the interpolated path costs at most the energy of the
portion of the original bins that it covers. -/
theorem mergeCurve_energy (hb : PartOn 0 L B) (W : ℝ → ℝ)
    (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ L) :
    (mergeCurve B W v - mergeCurve B W u)^2 / (v-u) ≤ mergeEnergy B W u v := by
  let p := (mergeCurve B W v - mergeCurve B W u) / (v-u)
  have h : 2*p*(mergeCurve B W v - mergeCurve B W u) - (v-u)*p^2 ≤ mergeEnergy B W u v := by
    rw [mergeCurve_sub,← binWeight_sum hb hu huv.le hv,Finset.mul_sum,Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun e _ => by
      nlinarith [mul_nonneg (binWeight_nonneg e huv.le) (sq_nonneg (binSlope W e - p))]
  refine le_trans (le_of_eq ?_) h
  have hp := sub_pos.mpr huv
  unfold p
  field_simp
  ring

end OracleCount.PseudoRegular
