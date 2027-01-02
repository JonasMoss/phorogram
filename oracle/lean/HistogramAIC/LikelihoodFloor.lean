module
public import HistogramAIC.LikelihoodSearch
public import Count.Fit
import Mathlib.Tactic

/-! Forward KL controls truncated squared loss for occupied histograms.
See oracle/notes/likelihood-count.md, "A lower bound for hindsight". -/
open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot
variable {n k : ℕ}

abbrev unitMeasure : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

namespace Occupied
variable (a : Occupied n k)

def dev (x : ℝ) := density x * (a.ratio x - 1 - Real.log (a.ratio x))

theorem dev_int : Integrable a.dev unitMeasure := by
  let u := fun x => a.ratio x - 1 - Real.log (a.ratio x)
  have hi : Integrable u linearLaw :=
    (((a.fit 1).integrable).sub (integrable_const 1)).sub (a.fit 1).logInt
  unfold linearLaw at hi
  rw [integrable_withDensity_iff_integrable_smul' (by unfold density; fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hi
  apply hi.congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  rw [ENNReal.toReal_ofReal (show 0 ≤ density x by unfold density; linarith [hx.1])]
  rfl

theorem dev_eq (s : ℝ) : (∫ x, a.dev x ∂unitMeasure) = (a.fit s).kl := by
  have hi : Integrable (fun x => a.ratio x - 1) linearLaw :=
    (a.fit s).integrable.sub (integrable_const _)
  have hj : Integrable (fun x => Real.log (a.ratio x)) linearLaw := (a.fit s).logInt
  change (∫ x in Ioc (0:ℝ) 1, density x * (a.ratio x - 1 - Real.log (a.ratio x))) =
    -(∫ x, Real.log (a.ratio x) ∂linearLaw)
  rw [← integrate_linear (fun x => a.ratio x - 1 - Real.log (a.ratio x)),
    integral_sub hi hj, integral_sub (show Integrable a.ratio linearLaw from (a.fit s).integrable)
    (integrable_const (1:ℝ)), a.normalized]
  simp

theorem local_bounds {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    0 ≤ a.dev x ∧ a.hist x ≤ 2*a.dev x + 4 ∧
    (a.hist x - density x)^2 ≤ 2*(a.hist x + density x)*a.dev x := by
  have hf : 0 < density x := by unfold density; linarith [hx.1]
  have hv := (a.log_bounds hx).1
  set t := Real.sqrt (a.ratio x)
  have ht : t^2 = a.ratio x := Real.sq_sqrt hv.le
  have hg : a.hist x = density x * t^2 := by rw [ht, ratio, mul_div_cancel₀ _ hf.ne']
  have he : density x * (t-1)^2 ≤ a.dev x := by
    unfold dev
    apply mul_le_mul_of_nonneg_left _ hf.le
    have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hv)
    rw [Real.log_sqrt hv.le] at h
    nlinarith
  refine ⟨(by positivity : 0 ≤ density x * (t-1)^2).trans he, ?_, ?_⟩
  · rw [hg]
    have hu : density x ≤ 2 := by unfold density; linarith [hx.2]
    nlinarith [mul_nonneg hf.le (sq_nonneg (t-2))]
  · rw [hg]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
    have h := mul_nonneg (sq_nonneg (density x)) (show 0 ≤ (t-1)^4 by positivity)
    linarith

theorem kl_pos (s : ℝ) : 0 ≤ (a.fit s).kl := by
  rw [← a.dev_eq]
  exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioc).mono
    fun _ hx => (a.local_bounds hx).1)

theorem height_bound (s : ℝ) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    a.hist x ≤ 2*n*(a.fit s).kl + 4 := by
  obtain ⟨i,hi,hu⟩ := a.cover x hx
  let I := Ioc (a.left i) (a.right i)
  have hm : MeasurableSet I := measurableSet_Ioc
  have hs : I ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc (a.lo i) (a.hi i)
  have eq (y : ℝ) (hy : y ∈ I) : a.hist y = a.height i := by
    have hh := a.cover y (hs hy)
    unfold hist
    rw [Finset.sum_eq_single i, indicator_of_mem hy]
    · exact fun j _ hji => indicator_of_notMem (fun h => hji (hh.unique h hy)) _
    · simp
  have hn : 0 < (n:ℝ) := by exact_mod_cast a.pos
  have hw := a.width i
  have hlt : 0 < a.right i - a.left i := lt_of_lt_of_le (by positivity) hw
  have h : ∀ᵐ y ∂unitMeasure, I.indicator (fun _ => a.hist x - 4) y ≤ 2 * a.dev y := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
    obtain ⟨hp, hb, _⟩ := a.local_bounds hy
    by_cases hI : y ∈ I
    · rw [indicator_of_mem hI, eq x hi, ← eq y hI]
      linarith
    rw [indicator_of_notMem hI]
    positivity
  have h1 := integral_mono_ae ((integrable_const _).indicator hm) (a.dev_int.const_mul 2) h
  rw [integral_indicator hm, integral_const_mul, a.dev_eq s, setIntegral_const,
    smul_eq_mul, measureReal_def, unitMeasure, Measure.restrict_apply hm,
    inter_eq_left.mpr hs, Real.volume_Ioc, ENNReal.toReal_ofReal hlt.le] at h1
  rcases le_total (a.hist x) 4 with h2|h2
  · linarith [mul_nonneg hn.le (a.kl_pos s)]
  have h3 := (mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr h2)).trans h1
  rw [one_div, inv_mul_le_iff₀ hn] at h3
  linarith

end Occupied
namespace Occupied
variable (a : Occupied n k)

def pair (i : Fin k) := (a.left i, a.right i)
def parts := Finset.univ.image a.pair

theorem wide (i : Fin k) : a.left i < a.right i := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast a.pos
  exact sub_pos.mp (lt_of_lt_of_le (by positivity) (a.width i))

theorem partition : PartitionOn (fun _ => True) a.parts := by
  constructor
  · intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact ⟨a.lo i, a.wide i, a.hi i⟩
  · exact fun _ _ => ⟨trivial,trivial⟩
  · intro e he f hf
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hf
    by_cases h : i = j
    · exact Or.inl (by rw [h])
    right
    change a.right i ≤ a.left j ∨ a.right j ≤ a.left i
    by_contra! hn
    let x := min (a.right i) (a.right j)
    have h1 : x ∈ Ioc (a.left i) (a.right i) :=
      ⟨lt_min (a.wide i) hn.2, min_le_left _ _⟩
    have h2 : x ∈ Ioc (a.left j) (a.right j) :=
      ⟨lt_min hn.1 (a.wide j), min_le_right _ _⟩
    exact h ((a.cover x ⟨(a.lo i).trans_lt h1.1,h1.2.trans (a.hi i)⟩).unique h1 h2)
  · intro x hx
    let s := Finset.univ.filter fun i => x < a.right i
    have mem (i) : i ∈ s ↔ x < a.right i := by simp [s]
    obtain ⟨j,hj,_⟩ := a.cover 1 ⟨zero_lt_one,le_rfl⟩
    obtain ⟨i,hi,hm⟩ := Finset.exists_min_image s a.left
      ⟨j, (mem j).mpr (hx.2.trans_le hj.2)⟩
    refine ⟨a.pair i, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩, ?_, (mem i).mp hi⟩
    change a.left i ≤ x
    by_contra! h
    obtain ⟨l,hl,_⟩ := a.cover (a.left i)
      ⟨hx.1.trans_lt h, (a.wide i).le.trans (a.hi i)⟩
    exact hl.1.not_ge (hm l ((mem l).mpr (h.trans_le hl.2)))

theorem hist_eq {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) {i : Fin k}
    (hi : x ∈ Ioc (a.left i) (a.right i)) : a.hist x = a.height i := by
  unfold hist
  rw [Finset.sum_eq_single i, indicator_of_mem hi]
  · exact fun j _ hji => indicator_of_notMem (fun h => hji ((a.cover x hx).unique h hi)) _
  · simp

/-- One unit of total squared error spread uniformly on a boundary bin. -/
def edge (i : Fin k) := (Ioc (a.left i) (a.right i)).indicator
    (fun _ => 1 / (a.right i - a.left i))

theorem edge_int (i : Fin k) : Integrable (a.edge i) unitMeasure ∧
    (∫ x, a.edge i x ∂unitMeasure) = 1 := by
  refine ⟨(integrable_const _).indicator measurableSet_Ioc, ?_⟩
  have hp := sub_pos.mpr (a.wide i)
  unfold edge unitMeasure
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc (a.lo i) (a.hi i)), setIntegral_const,
    Real.volume_real_Ioc_of_le (a.wide i).le, smul_eq_mul, mul_div_cancel₀ _ hp.ne']

theorem edge_nn (i : Fin k) (x : ℝ) : 0 ≤ a.edge i x :=
  indicator_nonneg (fun _ _ => div_nonneg zero_le_one (sub_nonneg.mpr (a.wide i).le)) _

end Occupied

namespace Search
variable {X : Sample n}

def hits (X : Sample n) (x : ℝ) := ∑ i, if X i = x then (1:ℝ) else 0

theorem mass_switch {l r : ℝ} (h : l < r) :
    sampleMass X l r = ((binCount X l r : ℝ) + hits X l - hits X r) / n := by
  unfold sampleMass hits binCount
  push_cast
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [mem_Ioc]
  split_ifs <;> first | norm_num; done | exfalso; grind

theorem hits_one (hi : Function.Injective X) (j : Fin n) : hits X (X j) = 1 := by
  unfold hits
  simp [hi.eq_iff]

variable {c : Cuts n k}

theorem hits_left (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective X)
    (i : Fin (k+1)) :
    hits X (left c X i) = if i = 0 then 0 else 1 := by
  cases i using Fin.cases with
  | zero => simp [left, hits, fun i => (hx i).1.ne']
  | succ i => simp [left, hits_one hi]

theorem hits_right (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective X)
    (i : Fin (k+1)) :
    hits X (right c X i) = if i = Fin.last k then 0 else 1 := by
  cases i using Fin.lastCases with
  | last => simp [right, hits, fun i => (hx i).2.ne]
  | cast i => simp [right, hits_one hi]

variable [NeZero n]

theorem edge_cost (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective X)
    (h : Valid c X) {i : Fin (k+1)} {x : ℝ}
    (he : x ∈ Ioc ((bins h).left i) ((bins h).right i)) :
    n * (sampleHeight X ((bins h).left i) ((bins h).right i) - (bins h).height i)^2 ≤
      (bins h).edge 0 x + (bins h).edge (Fin.last k) x := by
  let a := bins h
  have hn : 0 < (n:ℝ) := by exact_mod_cast a.pos
  let w := a.right i - a.left i
  have hw : 0 < w := sub_pos.mpr (a.wide i)
  have hd : sampleHeight X (a.left i) (a.right i) - a.height i =
      ((if i = 0 then 0 else 1 : ℝ) - (if i = Fin.last k then 0 else 1)) / n / w := by
    unfold sampleHeight
    rw [mass_switch (a.wide i)]
    change (((a.count i:ℝ) + hits X (left c X i) - hits X (right c X i))/n)/w -
      ((a.count i:ℝ)/n)/w = _
    rw [hits_left hx hi, hits_right hx hi]
    ring
  have hu : (n:ℝ)*(1/(n:ℝ)/w)^2 ≤ a.edge i x := by
    have hl : 1 / (n:ℝ) ≤ w := a.width i
    unfold Occupied.edge
    rw [indicator_of_mem he]
    change _ ≤ 1/w
    field_simp at hl ⊢
    linarith
  change (n:ℝ)*(sampleHeight X (a.left i) (a.right i) - a.height i)^2 ≤ _
  rw [hd]
  have hp := a.edge_nn 0 x
  have hq := a.edge_nn (Fin.last k) x
  change _ ≤ a.edge 0 x + a.edge (Fin.last k) x
  split_ifs with h0 hk hk
  · simp only [sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
    exact add_nonneg hp hq
  · rw [zero_sub, neg_div, neg_div, neg_sq]
    rw [h0] at hu
    exact hu.trans (le_add_of_nonneg_right hq)
  · rw [sub_zero]
    rw [hk] at hu
    exact hu.trans (le_add_of_nonneg_left hp)
  · simpa using add_nonneg hp hq

theorem ise_bound (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective X)
    (h : Valid c X) (s : ℝ) :
    let a := bins h
    let D := (n:ℝ)*(a.fit s).kl
    (n:ℝ)*(∫ x in (0:ℝ)..1, (histogram X a.parts x - density x)^2) ≤
      4 + 4*(2*D + 6)*D := by
  intro a D
  let F := fun x => (histogram X a.parts x - density x)^2
  let H := 4*(2*D+6)
  have hn : 0 < (n:ℝ) := by exact_mod_cast a.pos
  have hae : ∀ᵐ x ∂unitMeasure, (n:ℝ)*F x ≤
      2*(a.edge 0 x + a.edge (Fin.last k) x) + (H*n)*a.dev x := by
    have avoid : ∀ᵐ x ∂unitMeasure, ∀ i, x ≠ a.right i :=
      ae_all_iff.mpr fun i => Measure.ae_ne unitMeasure _
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc, avoid] with x hx' ha
    obtain ⟨i,he,_⟩ := a.cover x hx'
    have hm : histogram X a.parts x = sampleHeight X (a.left i) (a.right i) :=
      a.partition.histogram_eq X (e := a.pair i)
        (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) ⟨he.1.le, he.2.lt_of_ne (ha i)⟩
    have h1 : (n:ℝ)*(histogram X a.parts x - a.hist x)^2 ≤
        a.edge 0 x + a.edge (Fin.last k) x := by
      rw [hm, a.hist_eq hx' he]
      exact edge_cost hx hi h he
    have hh : a.hist x ≤ 2*D+4 := by
      unfold D
      linarith [a.height_bound s hx']
    have hf : density x ≤ 2 := by unfold density; linarith [hx'.2]
    obtain ⟨hp,_,hs⟩ := a.local_bounds hx'
    have h2 := hs.trans (mul_le_mul_of_nonneg_right
      (show 2*(a.hist x + density x) ≤ 2*(2*D+6) by linarith) hp)
    unfold F H
    linarith [mul_le_mul_of_nonneg_left h2 hn.le, mul_nonneg hn.le
      (sq_nonneg (histogram X a.parts x - 2*a.hist x + density x))]
  have hF : Integrable F unitMeasure :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (a.partition.loss_integrable X)
  have hi1 : Integrable (fun x => 2*(a.edge 0 x + a.edge (Fin.last k) x)) unitMeasure := ((a.edge_int 0).1.add (a.edge_int (Fin.last k)).1).const_mul 2
  have hb := integral_mono_ae (hF.const_mul (n:ℝ))
    (hi1.add (a.dev_int.const_mul (H*n))) hae
  simp only [Pi.add_apply] at hb
  rw [integral_add hi1 (a.dev_int.const_mul (H*n)), integral_const_mul,
      integral_const_mul, integral_const_mul] at hb
  rw [integral_add (a.edge_int 0).1 (a.edge_int (Fin.last k)).1,
    (a.edge_int 0).2, (a.edge_int (Fin.last k)).2, a.dev_eq s] at hb
  rw [intervalIntegral.integral_of_le zero_le_one]
  change (n:ℝ)*(∫ x, F x ∂unitMeasure) ≤ _
  unfold H at hb
  unfold D at hb ⊢
  linarith

theorem entry_bound (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hi : Function.Injective X)
    (p : ℕ → ℝ) (k : ℕ) :
    let D := (n:ℝ)*loss (entry p k) X
    ∃ B, PartitionOn (fun _ => True) B ∧
      (n:ℝ)*(∫ x in (0:ℝ)..1, (histogram X B x - density x)^2) ≤
        4 + 4*(2*D + 6)*D := by
  dsimp only [loss, entry]
  by_cases h : Valid (mle n k X) X
  · rw [dite_eq_left h]
    exact ⟨_, (bins h).partition, ise_bound hx hi h (slope (sampleMean X))⟩
  · rw [dite_eq_right h]
    let c : Cuts n 0 := Fin.elim0
    have hv := valid_one (fun i => Ioo_subset_Ioc_self (hx i)) c
    have hb : bins hv = oneBin n := by
      have hl : (bins hv).left = fun _ => 0 := by
        funext i
        rw [Subsingleton.elim (α := Fin 1) i 0]
        rfl
      have hr : (bins hv).right = fun _ => 1 := by
        funext i
        rw [Subsingleton.elim (α := Fin 1) i (Fin.last 0)]
        change right c X (Fin.last 0) = _
        simp only [right, Fin.lastCases_last]
      have hc : (bins hv).count = fun _ => n := by
        have ht := (bins hv).total
        change ∑ i : Fin 1, (bins hv).count i = n at ht
        rw [Fin.sum_univ_one] at ht
        funext i
        rw [Subsingleton.elim (α := Fin 1) i 0]
        exact ht
      generalize bins hv = b at hl hr hc ⊢
      cases b
      simp only at hl hr hc
      cases hl; cases hr; cases hc
      rfl
    have ht := ise_bound hx hi hv (slope (sampleMean X))
    rw [hb] at ht
    exact ⟨_,(oneBin n).partition,ht⟩

end Search
end OracleCount.HistogramAIC.LikelihoodPilot
