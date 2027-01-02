import Greedy.GrownScore
import Penalised.Noise
import Penalised.Refine
import Penalised.DKW
import AlmostSure.Bins
import H1Counts.Public
import Count.UniformTime

/-!
# The noise of a tree, however it was grown

`tree_noise`: one random variable K bounds the noise part of the loss of every tree at once whose
bins have width at least w, and the mean of K is at most A/(nw). The bins may depend on the data in
any way. `bin_loss` splits the loss of a bin into bias and noise.
-/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised OracleCount.AlmostSure

variable {n : ℕ} {Y : Fin n → ℝ} {f g : ℝ → ℝ}

/-- Empirical minus true mass of a bin. -/
def err (f : ℝ → ℝ) {X : List ℝ} (l r : Cut X) : ℝ := mass l r - (prim f r.x - prim f l.x)

theorem countP_ofFn (Y : Fin n → ℝ) (p : ℝ → Prop) [DecidablePred p] :
    (((List.ofFn Y).countP fun y => p y : ℕ) : ℝ) = ∑ i, if p (Y i) then (1:ℝ) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons, Fin.sum_univ_succ, Nat.cast_add, ih fun i => Y i.succ]
    by_cases h : p (Y 0) <;> simp [h, add_comm]

theorem countP_split (Z : List ℝ) (t : ℝ) : Z.countP (fun y => y ≤ t) =
    Z.countP (fun y => y < t) + Z.count t := by
  induction Z with
  | nil => rfl
  | cons z Z ih =>
    rw [List.countP_cons, List.countP_cons, List.count_cons, ih]
    rcases lt_trichotomy z t with h | h | h
    · simp [h, h.le, h.ne]; omega
    · simp [h]; omega
    · simp [h.not_ge, h.not_gt, h.ne']

/-- Without ties, the count of a cut is within one of the number of observations below it. -/
theorem cut_count (hY : Function.Injective Y) (c : Cut (List.ofFn Y)) :
    leftCDF Y c.x ≤ (c.k:ℝ) / n ∧ (c.k:ℝ) / n ≤ leftCDF Y c.x + 1/n := by
  have h1 := c.below
  have h2 : (List.ofFn Y).countP (fun y => y ≤ c.x) ≤
      (List.ofFn Y).countP (fun y => y < c.x) + 1 := by
    have hc : (List.ofFn Y).count c.x ≤ 1 :=
      List.nodup_iff_count_le_one.mp (List.nodup_ofFn.mpr hY) c.x
    refine le_trans (le_of_eq ?_) (Nat.add_le_add_left hc _)
    exact countP_split _ _
  have e : leftCDF Y c.x = (((List.ofFn Y).countP fun y => y < c.x : ℕ) : ℝ) / n := by
    rw [countP_ofFn Y (fun y => y < c.x)]; rfl
  rw [e, ← add_div]
  refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast h1) n.cast_nonneg,
    div_le_div_of_nonneg_right (by exact_mod_cast c.above.trans h2) n.cast_nonneg⟩

theorem mass_eq {l r : Cut (List.ofFn Y)} : mass l r = (r.k:ℝ)/n - (l.k:ℝ)/n := by
  simp [mass, sub_div]

theorem err_sq (hY : Function.Injective Y) {l r : Cut (List.ofFn Y)} (h : l.x < r.x) :
    err f l r ^ 2 ≤ 2 * massErr f Y l.x r.x ^ 2 + 2 / (n:ℝ)^2 := by
  have h1 := cut_count hY l
  have h2 := cut_count hY r
  have e : err f l r = massErr f Y l.x r.x +
      (((r.k:ℝ)/n - leftCDF Y r.x) - ((l.k:ℝ)/n - leftCDF Y l.x)) := by
    rw [err, massErr, sampleMass_eq Y h.le, mass_eq]; ring
  set d := ((r.k:ℝ)/n - leftCDF Y r.x) - ((l.k:ℝ)/n - leftCDF Y l.x)
  have hd : d^2 ≤ (1/(n:ℝ))^2 := by
    exact sq_le_sq' (by linarith [h1.1, h1.2, h2.1, h2.2]) (by linarith [h1.1, h1.2, h2.1, h2.2])
  rw [e]
  have : 2 / (n:ℝ)^2 = 2 * (1/(n:ℝ))^2 := by ring
  rw [this]
  nlinarith [sq_nonneg (massErr f Y l.x r.x - d)]

/-- The bins of a tree as a set of intervals. -/
def bins {X : List ℝ} (l : Cut X) (T : Tree X) (r : Cut X) : Bins :=
  match T with
  | .leaf => {(l.x, r.x)}
  | .node c L R => bins l L c ∪ bins c R r

section
variable {X : List ℝ} {l r : Cut X} {T : Tree X}

theorem bins_part (h : Leaves (fun l r => l.x < r.x) l T r) : PartOn l.x r.x (bins l T r) := by
  induction T generalizing l r with
  | leaf => exact .single h
  | node c L R hL hR => exact (hL h.1).union (hR h.2) (sum_lt h.1).le (sum_lt h.2).le

theorem bins_sum (h : Leaves (fun l r => l.x < r.x) l T r) (F : ℝ × ℝ → ℝ) :
    ∑ e ∈ bins l T r, F e = T.sum (fun l r => F (l.x, r.x)) l r := by
  induction T generalizing l r with
  | leaf => simp [bins, Tree.sum]
  | node c L R hL hR =>
    rw [bins, Finset.sum_union ((bins_part h.1).disjoint (bins_part h.2)), hL h.1, hR h.2]
    rfl

theorem bins_all {P : ℝ → ℝ → Prop} (h : Leaves (fun l r => P l.x r.x) l T r) :
    ∀ e ∈ bins l T r, P e.1 e.2 := by
  induction T generalizing l r with
  | leaf => intro e he; rw [bins, Finset.mem_singleton] at he; rw [he]; exact h
  | node c L R hL hR =>
    intro e he
    exact (Finset.mem_union.mp he).elim (hL h.1 e) (hR h.2 e)
end

/-- Finer bins have more noise. -/
theorem noise_refine {B C : Bins} (hf : Continuous f) (h : Refines C B) (hb : FreePartition B)
    (hc : FreePartition C) (Y : Fin n → ℝ) :
    ∑ e ∈ B, massErr f Y e.1 e.2 ^ 2 / (e.2 - e.1) ≤
      ∑ e ∈ C, massErr f Y e.1 e.2 ^ 2 / (e.2 - e.1) := by
  rw [← h.sum_children hb hc]
  refine Finset.sum_le_sum fun b hm => ?_
  have h1 : massErr f Y b.1 b.2 = ∑ e ∈ children C b, massErr f Y e.1 e.2 := by
    simp only [massErr, prim_sub hf]
    rw [Finset.sum_sub_distrib, h.sum_sampleMass hb hc hm,
      h.sum_integral hb hc hm (hf.intervalIntegrable _ _)]
  rw [h1, ← h.sum_width hb hc hm]
  exact Finset.sq_sum_div_le_sum_sq_div _ _ fun e he =>
    sub_pos.mpr (hc.proper e (Finset.mem_filter.mp he).1).2.1

/-- One envelope for the noise of all trees with bins of width at least w. -/
theorem tree_noise (hf : Dens f g) : ∃ A : ℝ, 0 ≤ A ∧ ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ ≤ 1 ∧ ∀ n : ℕ,
    2 ≤ n → ∀ w : ℝ, 0 < w → w ≤ w₀ → 1 ≤ n*w → ∃ K : (Fin n → ℝ) → ℝ,
      Integrable K (iidLaw (densLaw f) n) ∧ (∫ Y, K Y ∂iidLaw (densLaw f) n) ≤ A / (n*w) ∧
      ∀ᵐ Y ∂iidLaw (densLaw f) n, ∀ (l r : Cut (List.ofFn Y)) (T : Tree (List.ofFn Y)),
        Root l r → Leaves (fun l r => w ≤ r.x - l.x) l T r →
        T.sum (fun l r => err f l r ^ 2 / (r.x - l.x)) l r ≤ K Y := by
  have := hf.prob
  obtain ⟨A, hA, w₀, hw₀, H⟩ := noise_bound hf
  refine ⟨2*A+2, by positivity, min w₀ 1, by positivity, min_le_right _ _,
    fun n hn w hw hw1 hnw => ?_⟩
  obtain ⟨K, hi, hm, hK, -, -⟩ := H n hn w hw (hw1.trans (min_le_left _ _)) hnw
  refine ⟨fun Y => 2 * K Y + 2/(n*w), (hi.const_mul 2).add (integrable_const _), ?_, ?_⟩
  · rw [integral_add (hi.const_mul 2) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    calc _ ≤ 2*(A/(n*w)) + 2/(n*w) := by gcongr
      _ = _ := by ring
  have hns : NullSingletonClass (densLaw f) := ⟨fun x =>
    ((withDensity_absolutelyContinuous _ _).trans
      Measure.restrict_le_self.absolutelyContinuous) (measure_singleton (μ := volume) x)⟩
  filter_upwards [hK, pi_ae_injective (μ := densLaw f) n] with Y hY hinj l r T hR hT
  have hT' : Leaves (fun l r => l.x < r.x) l T r := hT.mono fun l r h => by linarith
  have hp := bins_part hT'
  rw [hR.left, hR.right] at hp
  have hv : Valid w (bins l T r) :=
    ⟨PartOn.free.mp hp, bins_all (P := fun a b => w ≤ b - a) hT⟩
  obtain ⟨C, hC, hC2, hCB⟩ := exists_fine hv hw
  have h1 := (noise_refine hf.cont hCB hv.1 hC.1 Y).trans (hY C hC hC2)
  rw [bins_sum hT' fun e => massErr f Y e.1 e.2 ^ 2 / (e.2 - e.1)] at h1
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2 : T.sum (fun l r => err f l r ^ 2 / (r.x - l.x)) l r ≤
      T.sum (fun l r => 2 * (massErr f Y l.x r.x ^ 2 / (r.x - l.x)) +
        2/((n:ℝ)*w)^2 * (r.x - l.x)) l r := by
    refine sum_le (hT.mono fun l r h => ?_)
    have hl : 0 < r.x - l.x := hw.trans_le h
    have h3 := div_le_div_of_nonneg_right (err_sq (f := f) hinj (sub_pos.mp hl)) hl.le
    refine h3.trans ?_
    rw [add_div, mul_div_assoc]
    refine add_le_add_right ?_ _
    rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : w^2 ≤ (r.x - l.x)^2 := pow_le_pow_left₀ hw.le h 2
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2*(n:ℝ)^2)]
  rw [sum_add, sum_mul, sum_mul] at h2
  have h4 : T.sum (fun l r => r.x - l.x) l r = 1 := by
    rw [sum_tele (fun c => c.x), hR.left, hR.right, sub_zero]
  rw [h4, mul_one] at h2
  have h5 : 2/((n:ℝ)*w)^2 ≤ 2/(n*w) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  linarith

/-- Bias and noise of one bin. -/
theorem bin_loss (hf : Dens f g) {l r : Cut (List.ofFn Y)} (h : l.x < r.x) :
    loss f l [] r ≤ (r.x - l.x)^2 * (∫ x in l.x..r.x, g x ^ 2) +
      err f l r ^ 2 / (r.x - l.x) := by
  have h1 := hf.loss_le (X := Y) h
  rw [loss_centered hf.cont h (height l r)] at h1
  have e : prim f r.x - prim f l.x - height l r * (r.x - l.x) = - err f l r := by
    rw [height_mul h, err]; ring
  rw [e, neg_sq] at h1
  have e2 : loss f l [] r = ∫ x in l.x..r.x, (f x - height l r)^2 := by
    simp only [loss, hist, sub_sq_comm]
  linarith

end GrownTree
