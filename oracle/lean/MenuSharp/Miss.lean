module

public import MenuSharp.Noise
public import MenuSharp.Ratio
import Mathlib.Tactic

/-! # The least depth of an allowed point

B is a set of allowed fine places. Stand at the fine place t, with the depths p to the left and q to
the right at the coarse points, and with a noise. `miss` is the least depth of an allowed place
within J coarse cells, cut off at 0 and T. `peakMean` is its mean, with a conditioned walk on
both sides. It does not change under a shift of B and t (`peakMean_shift`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
@[expose] public section
noncomputable section
namespace OracleCount.MenuSharp
open SharpRisk MeshExcess PhiFinite

/-- The least depth of the allowed places t ± y, for y ≤ kJ, cut off at 0 and T. The noise at t ± y
is c ± y. -/
def miss (k J : ℕ) (T : ℝ) (B : ℤ → Prop) (t : ℤ) (ν : ℕ → ℝ) (c : ℕ) (p q : ℕ → ℝ) : ℝ≥0∞ :=
  open scoped Classical in
  min (ENNReal.ofReal T) (min
    (((Finset.range (k*J+1)).filter fun y : ℕ => B (t-(y:ℤ))).inf fun y =>
      ENNReal.ofReal (lin k p y - ν (c-y)))
    (((Finset.range (k*J+1)).filter fun y : ℕ => B (t+(y:ℤ))).inf fun y =>
      ENNReal.ofReal (lin k q y - ν (c+y))))

variable {k J : ℕ} {T : ℝ} {B : ℤ → Prop} {t : ℤ} {ν : ℕ → ℝ} {c : ℕ}

theorem miss_le (p q : ℕ → ℝ) : miss k J T B t ν c p q ≤ ENNReal.ofReal T := min_le_left _ _

theorem miss_left {p q : ℕ → ℝ} {y : ℕ} (hy : y ≤ k*J) (h : B (t-y)) :
    miss k J T B t ν c p q ≤ ENNReal.ofReal (lin k p y - ν (c-y)) := by
  classical
  refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
  exact Finset.inf_le (f := fun y => ENNReal.ofReal (lin k p y - ν (c-y)))
    (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩)

theorem miss_right {p q : ℕ → ℝ} {y : ℕ} (hy : y ≤ k*J) (h : B (t+y)) :
    miss k J T B t ν c p q ≤ ENNReal.ofReal (lin k q y - ν (c+y)) := by
  classical
  refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
  exact Finset.inf_le (f := fun y => ENNReal.ofReal (lin k q y - ν (c+y)))
    (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩)

theorem le_miss {p q : ℕ → ℝ} {x : ℝ≥0∞} (hT : x ≤ ENNReal.ofReal T)
    (h1 : ∀ y : ℕ, y ≤ k*J → B (t-y) → x ≤ ENNReal.ofReal (lin k p y - ν (c-y)))
    (h2 : ∀ y : ℕ, y ≤ k*J → B (t+y) → x ≤ ENNReal.ofReal (lin k q y - ν (c+y))) :
    x ≤ miss k J T B t ν c p q := by
  classical
  refine le_min hT (le_min (Finset.le_inf fun y hy => ?_) (Finset.le_inf fun y hy => ?_))
  · obtain ⟨h, h'⟩ := Finset.mem_filter.1 hy
    exact h1 y (by have := Finset.mem_range.1 h; omega) h'
  · obtain ⟨h, h'⟩ := Finset.mem_filter.1 hy
    exact h2 y (by have := Finset.mem_range.1 h; omega) h'

theorem inf_meas {α : Type*} [MeasurableSpace α] (s : Finset ℕ) {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ y, Measurable (f y)) : Measurable fun a => s.inf fun y => f y a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert y s _ ih => simp only [Finset.inf_insert]; exact (hf y).min ih

theorem miss_measurable (k J : ℕ) (T : ℝ) (B : ℤ → Prop) (t : ℤ) (c : ℕ) :
    Measurable fun x : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) => miss k J T B t x.1 c x.2.1 x.2.2 := by
  classical
  have hp (y : ℕ) : Measurable fun x : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) => lin k x.2.1 y :=
    (lin_measurable k y).comp (measurable_fst.comp measurable_snd)
  have hq (y : ℕ) : Measurable fun x : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) => lin k x.2.2 y :=
    (lin_measurable k y).comp (measurable_snd.comp measurable_snd)
  have hn (y : ℕ) : Measurable fun x : (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) => x.1 y :=
    (measurable_pi_apply y).comp measurable_fst
  exact measurable_const.min ((inf_meas _ fun y => ((hp y).sub (hn _)).ennreal_ofReal).min
    (inf_meas _ fun y => ((hq y).sub (hn _)).ennreal_ofReal))

theorem miss_mono (hk : 0 < k) {p p' q q' : ℕ → ℝ} (h1 : p ≤ p') (h2 : q ≤ q') :
    miss k J T B t ν c p q ≤ miss k J T B t ν c p' q' :=
  le_miss (miss_le _ _)
    (fun y hy h => (miss_left hy h).trans (ENNReal.ofReal_le_ofReal
      (sub_le_sub_right (lin_mono hk y h1) _)))
    fun y hy h => (miss_right hy h).trans (ENNReal.ofReal_le_ofReal
      (sub_le_sub_right (lin_mono hk y h2) _))

theorem lin_congr {p p' : ℕ → ℝ} (h : ∀ i ≤ J+1, p i = p' i) {y : ℕ} (hy : y ≤ k*J) :
    lin k p y = lin k p' y := by
  have : y/k ≤ J := Nat.div_le_of_le_mul hy
  rw [lin, lin, h _ (by omega), h _ (by omega)]

theorem miss_congr {p p' q q' : ℕ → ℝ} (h1 : ∀ i ≤ J+1, p i = p' i)
    (h2 : ∀ i ≤ J+1, q i = q' i) : miss k J T B t ν c p q = miss k J T B t ν c p' q' := by
  refine le_antisymm (le_miss (miss_le _ _) (fun y hy h => ?_) fun y hy h => ?_)
    (le_miss (miss_le _ _) (fun y hy h => ?_) fun y hy h => ?_)
  · rw [← lin_congr h1 hy]; exact miss_left hy h
  · rw [← lin_congr h2 hy]; exact miss_right hy h
  · rw [lin_congr h1 hy]; exact miss_left hy h
  · rw [lin_congr h2 hy]; exact miss_right hy h

/-- Only the noise near c matters. -/
theorem miss_noise {ν' : ℕ → ℝ} {c' : ℕ} (h1 : ∀ y ≤ k*J, ν (c-y) = ν' (c'-y))
    (h2 : ∀ y ≤ k*J, ν (c+y) = ν' (c'+y)) {t' : ℤ} (h3 : ∀ y : ℤ, B (t+y) ↔ B (t'+y))
    (p q : ℕ → ℝ) : miss k J T B t ν c p q = miss k J T B t' ν' c' p q := by
  have h4 (y : ℕ) : B (t-y) ↔ B (t'-y) := by
    have := h3 (-y); rwa [← sub_eq_add_neg, ← sub_eq_add_neg] at this
  refine le_antisymm (le_miss (miss_le _ _) (fun y hy h => ?_) fun y hy h => ?_)
    (le_miss (miss_le _ _) (fun y hy h => ?_) fun y hy h => ?_)
  · rw [← h1 y hy]; exact miss_left hy ((h4 y).2 h)
  · rw [← h2 y hy]; exact miss_right hy ((h3 y).2 h)
  · rw [h1 y hy]; exact miss_left hy ((h4 y).1 h)
  · rw [h2 y hy]; exact miss_right hy ((h3 y).1 h)

/-- The mean of the least depth, for walks of K steps on both sides, with the noise at the coarse
point i. -/
def peakAt (k J K : ℕ) (T : ℝ) (B : ℤ → Prop) (t : ℤ) (i : ℕ) : ℝ≥0∞ :=
  ∫⁻ f, cmean2 K K (miss k J T B t (noise k f) (k*i)) ∂gaussLaw

/-- The same with the noise at a fixed point. -/
def peakMean (k J K : ℕ) (T : ℝ) (B : ℤ → Prop) (t : ℤ) : ℝ≥0∞ := peakAt k J K T B t J

theorem noise_shift (hk : 0 < k) (f : ℕ → ℝ) (a x : ℕ) :
    noise k f (k*a+x) = noise k (fun l => f (k*a+l)) x := by
  have h1 := noise_eq hk f (a+x/k) (Nat.mod_lt x hk)
  have h2 := noise_eq hk (fun l => f (k*a+l)) (x/k) (Nat.mod_lt x hk)
  rw [Nat.div_add_mod] at h2
  have h3 : k*(a+x/k)+x%k = k*a+x := by have := Nat.div_add_mod x k; rw [mul_add]; omega
  rw [h3] at h1
  rw [h1, h2]
  have h4 : setSum (blk k (a+x/k)) f = setSum (blk k (x/k)) fun l => f (k*a+l) := by
    simp only [setSum, blk]
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
      Nat.add_sub_cancel_left]
    exact Finset.sum_congr rfl fun l _ => by congr 1; ring
  rw [h4]
  congr 2
  exact Finset.sum_congr rfl fun l _ => by congr 1; ring

theorem shift_mean {F : (ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) (a : ℕ) :
    ∫⁻ f, F (fun l => f (a+l)) ∂gaussLaw = ∫⁻ f, F f ∂gaussLaw := by
  have h := SharpCount.Mesh.gaussLaw_comp (add_right_injective a)
  have h1 : Measurable fun f : ℕ → ℝ => fun l => f (a+l) := by fun_prop
  have h2 := lintegral_map (μ := gaussLaw) hF h1
  rw [h] at h2
  exact h2.symm

theorem cmean2_measurable {α : Type*} [MeasurableSpace α] (a b : ℕ)
    {Φ : α → (ℕ → ℝ) → (ℕ → ℝ) → ℝ≥0∞}
    (hΦ : Measurable fun x : α × (ℕ → ℝ) × (ℕ → ℝ) => Φ x.1 x.2.1 x.2.2) :
    Measurable fun x => cmean2 a b (Φ x) := by
  refine cmean_right a (Φ := fun x p => cmean b (Φ x p)) ?_
  refine cmean_right (α := α × (ℕ → ℝ)) b (Φ := fun x q => Φ x.1 x.2 q) ?_
  exact hΦ.comp ((measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

theorem peak_integrand (k J K : ℕ) (T : ℝ) (B : ℤ → Prop) (t : ℤ) (c : ℕ) :
    Measurable fun f => cmean2 K K (miss k J T B t (noise k f) c) := by
  have h := cmean2_measurable K K (Φ := fun ν => miss k J T B t ν c) (miss_measurable k J T B t c)
  exact h.comp (noise_measurable k)

theorem peakAt_eq (hk : 0 < k) {K i : ℕ} (hi : J ≤ i) :
    peakAt k J K T B t i = peakMean k J K T B t := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hi
  have h := shift_mean (peak_integrand k J K T B t (k*J)) (k*a)
  rw [peakMean, peakAt, peakAt, ← h]
  refine lintegral_congr fun f => ?_
  congr 1
  funext p q
  have e : k*(J+a) = k*a + k*J := by ring
  refine miss_noise (fun y hy => ?_) (fun y hy => ?_) (fun y => Iff.rfl) p q
  · rw [← noise_shift hk, e, Nat.add_sub_assoc hy]
  · rw [← noise_shift hk, e, add_assoc]

/-- The mean depends only on the places of B around t. -/
theorem peakMean_shift {K : ℕ} {t' : ℤ} {B' : ℤ → Prop} (h : ∀ y : ℤ, B (t+y) ↔ B' (t'+y)) :
    peakMean k J K T B t = peakMean k J K T B' t' := by
  refine lintegral_congr fun f => ?_
  congr 1
  funext p q
  have h4 (y : ℕ) : B (t-y) ↔ B' (t'-y) := by
    have := h (-y); rwa [← sub_eq_add_neg, ← sub_eq_add_neg] at this
  refine le_antisymm (le_miss (miss_le _ _) (fun y hy h => ?_) fun y hy h' => ?_)
    (le_miss (miss_le _ _) (fun y hy h => ?_) fun y hy h' => ?_)
  · exact miss_left hy ((h4 y).2 h)
  · exact miss_right hy ((h y).2 h')
  · exact miss_left hy ((h4 y).1 h)
  · exact miss_right hy ((h y).1 h')

theorem peakMean_le (K : ℕ) (t : ℤ) : peakMean k J K T B t ≤ ENNReal.ofReal T := by
  refine (lintegral_mono fun f => (cmean_le fun p => cmean_le fun q => miss_le p q)).trans ?_
  simp

end OracleCount.MenuSharp
